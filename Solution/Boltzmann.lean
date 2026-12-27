module
public import Solution.UpperDrift

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

open Real

def temperature : ℝ := log (4/3)
def wave (x : ℝ) := exp (temperature*x)

theorem temperature_pos : 0<temperature := log_pos (by norm_num)
theorem wave_pos (x : ℝ) : 0<wave x := exp_pos _
theorem wave_add (x y : ℝ) : wave (x+y) = wave x*wave y := by
  simp [wave,mul_add,exp_add]
@[simp] theorem wave_zero : wave 0=1 := by simp [wave]
@[simp] theorem wave_one : wave 1=4/3 := by
  simp [wave,temperature,exp_log (by norm_num : (0:ℝ)<4/3)]
theorem wave_drop (h : ℝ) (u : h≤0) : wave h ≤ 1 := by
  rw [← wave_zero]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left u temperature_pos.le)

theorem wave_grad (b : Bool) (v : List Bool) : wave (grad b)=tau (b::v) := by
  cases b
  · have u : wave (-1)=(wave 1)⁻¹ := by simp [wave,exp_neg]
    norm_num [grad,tau,u]
  · simp [grad,tau]

theorem wave_rise (w : List Bool) (j : ℕ) : wave (rise w j)=multiplier w j := by
  have u := wave_add 1 1
  norm_num at u
  cases he : shine w j <;>simp [rise,multiplier,he,u]

namespace Profile
variable (T : Profile)

def energy (s : State) := wave s.1*T.bag s.2

theorem energy_cons (b : Bool) (v : List Bool) (x : ℝ) :
    T.energy (x,b::v) = wave x * T.weight (b::v) + T.energy (x+grad b,v) := by
  simp only [energy,wave_add,wave_grad b v,bag,pot]
  ring

variable {T} (h : T.Good)
include h

theorem energy_root (w : List Bool) (x : ℝ) : wave x ≤ T.energy (x,w) := by
  induction w generalizing x with
  | nil =>
    have a := weight_lower h []
    change wave x ≤ wave x * T.weight []
    exact le_mul_of_one_le_right (wave_pos _).le a
  | cons b v ih =>
    rw [energy_cons]
    exact (le_mul_of_one_le_right (wave_pos _).le (weight_lower h _)).trans
      (le_add_of_nonneg_right ((wave_pos _).le.trans (ih _)))

theorem energy_point (w : List Bool) (x : ℝ) {i : ℕ} (hi : i≤w.length) :
    wave (x+alt w i) ≤ T.energy (x,w) := by
  induction w generalizing i x with
  | nil =>
    have e : i=0 := by simp at hi;exact hi
    simpa [e,alt] using energy_root h [] x
  | cons b v ih =>
    cases i with
    | zero => simpa [alt] using energy_root h (b::v) x
    | succ j =>
      rw [alt,← add_assoc,energy_cons]
      exact (ih _ (Nat.le_of_succ_le_succ hi)).trans
        (le_add_of_nonneg_left (mul_nonneg (wave_pos _).le (zero_le_one.trans (weight_lower h _))))

theorem energy_small (w : List Bool) (x : ℝ)
    (hh : ∀ i, i≤w.length → x+alt w i≤0) :
    T.energy (x,w) ≤ ((w.length:ℝ)+1)*1000000 := by
  have rootBound (u : List Bool) (a : ℝ) (ha : ∀ i, i≤u.length → a+alt u i≤0) :
      wave a*T.weight u≤1000000 := by
    have hx : a≤0 := by simpa [alt] using ha 0 (Nat.zero_le _)
    calc
      _ ≤ 1 * 1000000 :=
        mul_le_mul (wave_drop _ hx) (weight_upper h _) (zero_le_one.trans (weight_lower h _))
          zero_le_one
      _ = _ := one_mul _
  induction w generalizing x with
  | nil => simpa [energy,bag,pot] using rootBound _ _ hh
  | cons b v ih =>
    rw [energy_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hh' : ∀ i, i≤v.length → x+grad b+alt v i ≤ 0 := by
      intro i hi;rw [add_assoc]
      exact hh (i+1) (Nat.succ_le_succ hi)
    have root := rootBound _ _ hh
    have B := ih _ hh'
    linarith only [root,B]
end Profile

end
end Words.BS.Interval
