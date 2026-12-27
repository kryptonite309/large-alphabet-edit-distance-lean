module
public import Solution.WindowBits

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

def tau : List Bool → ℝ
  | [] => 0
  | true::_ => 4/3
  | false::_ => 3/4

def back : List Bool → ℝ
  | false::_ => 3/4
  | _ => 0

theorem tau_nn (w : List Bool) : 0≤tau w := by
  cases w with
  | nil => exact le_rfl
  | cons b v => cases b <;>norm_num [tau]

theorem back_nn (w : List Bool) : 0≤back w := by
  cases w with
  | nil => exact le_rfl
  | cons b v => cases b <;>norm_num [back]

def pot (f : List Bool → ℝ) : List Bool → ℝ
  | [] => f []
  | b::v => f (b::v) + tau (b::v)*pot f v

theorem impact_zero (f : List Bool → ℝ) (b : Bool) (v : List Bool) :
    impact (pot f) (b::v) 0=impact f (b::v) 0 + back (b::v)*impact (pot f) v 0 := by
  cases b <;>simp only [impact,pot,flash,multiplier,shine,ite_true,back,tau] <;>ring

theorem impact_succ (f : List Bool → ℝ) (b : Bool) (v : List Bool) (j : ℕ) :
    impact (pot f) (b::v) (j+1)=impact f (b::v) (j+1) + tau (b::v)*impact (pot f) v j := by
  cases b <;>cases h : shine v j <;>
    simp [impact,pot,flash,multiplier,shine,tau,h] <;>ring

theorem drift_cons (f : List Bool → ℝ) (b : Bool) (v : List Bool) :
    drift (pot f) (b::v) = drift f (b::v)+back (b::v)*impact (pot f) v 0 +
      tau (b::v)*drift (pot f) v := by
  simp only [drift,List.length_cons]
  rw [sum_range_succ',sum_range_succ' (impact f (b::v))]
  simp only [impact_zero,impact_succ,sum_add_distrib,← Finset.mul_sum]
  ring

theorem drift_nil (f : List Bool → ℝ) : drift (pot f) []=drift f [] := by
  simp [drift,impact,pot,flash]


structure Profile where
  span : ℕ
  f : List Bool → ℝ
  left : List Bool → ℝ
  right : List Bool → ℝ
  gauge : List Bool → ℝ

def rate : ℝ := 57/25

namespace Profile
variable (T : Profile)

def weight := localF T.f (T.span+1)
def bag := pot T.weight

structure Row (x : List Bool) : Prop where
  small : 1 ≤ T.f x
  large : T.f x ≤ 1000000
  neg : T.gauge (x.take T.span) ≤ 0
  pos : 0 ≤ T.right (x.take T.span)
  first : impact T.f x 0 + back x*T.left x.tail ≤ T.left (x.take T.span)
  last : x.length = T.span+1 →
    impact T.f x (T.span+1)+contact T.span x*T.right (x.take T.span) ≤ tau x*T.right x.tail
  bulk : drift T.f x + back x*T.left x.tail + contact T.span x*T.right (x.take T.span) +
    tau x*T.gauge x.tail - T.gauge (x.take T.span) ≤ rate*T.f x

def Good := ∀ x : List Bool, x.length ≤ T.span+1 → T.Row x

variable {T} (h : T.Good)
include h

theorem check (w : List Bool) : T.Row (w.take (T.span+1)) := by
  exact h _ (by simp)

theorem weight_lower (w : List Bool) : 1 ≤ T.weight w := (check h w).small
theorem weight_upper (w : List Bool) : T.weight w ≤ 1000000 := (check h w).large

theorem front (w : List Bool) :
    impact T.bag w 0 ≤ T.left (w.take T.span) := by
  induction w with
  | nil =>
    have H := (h [] (by simp)).first
    simpa [bag,weight,localF,impact,pot,flash,back] using H
  | cons b v ih =>
    have H := (check h (b::v)).first
    rw [List.take_take, min_eq_left (by omega : T.span ≤ T.span+1),List.take_succ_cons,
      List.tail_cons] at H
    unfold bag
    rw [impact_zero,weight,impact_in T.f (b::v) (Nat.zero_le (T.span+1)),List.take_succ_cons]
    have he : back (b::v)=back (b::v.take T.span) := by cases b <;>rfl
    rw [← he] at H
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (back_nn _))).trans H
end Profile

end
end Words.BS.Interval
