module
public import Solution.UpperPot

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

namespace Profile
variable {T : Profile} (h : T.Good)
include h

theorem boundary (w : List Bool) :
    trail (w.drop (T.span+1)) *
      (impact T.f (w.take (T.span+1)) (T.span+1) + contact T.span w*T.right (w.take T.span)) ≤
    trail (w.drop (T.span+1)) * (tau (w.take (T.span+1))*T.right (w.take (T.span+1)).tail) := by
  by_cases hw : T.span+1 ≤ w.length
  · have H := (check h w).last (by simp [hw])
    rw [List.take_take,min_eq_left (by omega : T.span ≤ T.span+1),contact_initial] at H
    exact mul_le_mul_of_nonneg_left H (trail_nn _)
  · rw [List.drop_eq_nil_of_le (by omega : w.length ≤ T.span+1)]
    simp [trail]

theorem global_bound (w : List Bool) :
    drift T.bag w ≤ rate*T.bag w + T.gauge (w.take T.span) -
      trail (w.drop T.span)*T.right (w.take T.span) := by
  induction w with
  | nil =>
    have H := (h [] (by simp)).bulk
    simp only [bag,drift_nil,pot,weight,drift_strip,List.take_nil,List.drop_nil]
    simp [tau,back,contact] at H
    simp [trail,localF]
    exact H
  | cons b v ih =>
    have H := (check h (b::v)).bulk
    have E := boundary h (b::v)
    have he : back (b::v)=back (b::v.take T.span) := by cases b <;>rfl
    have hf : tau (b::v)=tau (b::v.take T.span) := by cases b <;>rfl
    rw [List.take_take, min_eq_left (by omega : T.span ≤ T.span+1),contact_initial] at H
    simp only [List.take_succ_cons,List.tail_cons,List.drop_succ_cons,← he,← hf] at H E
    have I := mul_le_mul_of_nonneg_left (front h v) (back_nn (b::v))
    have J := mul_le_mul_of_nonneg_left ih (tau_nn (b::v))
    change drift (pot T.weight) _ ≤ rate*pot T.weight _ + _ - _
    rw [drift_cons,pot,trail_step]
    conv_lhs => lhs;lhs;rw [weight,drift_strip]
    have e : T.weight (b::v) = T.f (b::v.take T.span) := rfl
    rw [e,List.take_succ_cons,List.drop_succ_cons]
    change _ + _ * impact T.bag v 0 + _ * drift T.bag v ≤
      rate * (_ + _ * T.bag v) + _ - _
    linarith only [H,E,I,J]

theorem super (w : List Bool) : drift T.bag w ≤ rate*T.bag w := by
  have H := check h w
  have g := H.neg
  have r := H.pos
  rw [List.take_take,min_eq_left (by omega : T.span ≤ T.span+1)] at g r
  linarith only [global_bound h w,g,mul_nonneg (trail_nn (w.drop T.span)) r]
end Profile

end
end Words.BS.Interval
