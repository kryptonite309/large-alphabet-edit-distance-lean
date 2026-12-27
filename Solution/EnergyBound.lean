module
public import Solution.Boltzmann

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

open Real

theorem put_full {s : State} (h : s.2.length=2*R) (hi : i<width R) :
    putAt R (label R i) s=shiftBy s.1 s.2 i := by
  unfold width at hi
  have a : inside R (label R i) s.2 := by unfold inside label;omega
  rw [putAt,ite_eq_left a,label,sub_sub_cancel,Int.toNat_natCast]

namespace Profile
variable (T : Profile)

theorem delta (s : State) (j : ℕ) :
    T.energy (shiftBy s.1 s.2 j) - T.energy s = wave s.1*impact T.bag s.2 j := by
  simp only [energy,shiftBy,wave_add,wave_rise,impact]
  ring

def atRun (R : ℕ) (z : List ℤ) := T.energy (run R (peak R) z)

variable {T} (h : T.Good)
include h

theorem energy_drift (R : ℕ) (z : List ℤ) :
    (∑ i ∈ range (width R), (T.atRun R (label R i::z)-T.atRun R z)) ≤ rate*T.atRun R z := by
  let s := run R (peak R) z
  have e : s.2.length=2*R := by simp [s]
  calc
    _ = wave s.1*drift T.bag s.2 := by
      rw [drift,e,Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      change T.energy (putAt R (label R i) s)-T.energy s=_
      rw [put_full e (mem_range.mp hi),delta]
    _ ≤ wave s.1*(rate*T.bag s.2) := mul_le_mul_of_nonneg_left (super h _) (wave_pos _).le
    _ = _ := by change _ = rate*(wave s.1*T.bag s.2);ring

theorem energy_start (R : ℕ) :
    T.atRun R [] ≤ (width R:ℝ)*1000000 := by
  have a : ∀ i,i≤(peak R).length → -fee R 0 + alt (peak R) i≤0 := by
    intro i hi;rw [peak_cone R _ hi,neg_nonpos]
    unfold fee;positivity
  have y := energy_small h _ _ a
  simpa [atRun,run,width] using y

theorem energy_read (z : List ℤ) (hz : legal R z) :
    wave (value 0 0 z) ≤ T.atRun R z := by
  rw [← peak_value R z hz]
  have u : R ≤ (run R (peak R) z).2.length := by rw [run_length,peak_length];omega
  exact energy_point h _ _ u

theorem energy_moment {p : ℝ} (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (t : ℕ) :
    ideal R p t (T.atRun R) ≤ exp ((t:ℝ)*p*rate) * ((width R:ℝ)*1000000) := by
  have hr : 0≤rate := by norm_num [rate]
  have hq : 0≤1+p*rate := by positivity
  refine (drift_high hp hw hr (fun z _ => energy_drift h R z) t).trans ?_
  have start := energy_start h R
  refine (mul_le_mul_of_nonneg_left start (pow_nonneg hq t)).trans ?_
  rw [mul_assoc (t:ℝ) p rate,exp_nat_mul]
  have a : 1+p*rate≤exp (p*rate) := by rw [add_comm];exact add_one_le_exp _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq a _) (by positivity)
end Profile


private theorem tangent (A x : ℝ) :
    exp A*((1-A)+temperature*x) ≤ wave x := by
  have t := add_one_le_exp (temperature*x-A)
  rw [show (1-A)+temperature*x=temperature*x-A+1 by ring]
  refine (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_
  rw [← exp_add,add_sub_cancel,wave]

theorem from_upper {T : Profile} (h : T.Good) {p : ℝ} (hp : 0≤p) (hw : (width R:ℝ)*p≤1)
    (t : ℕ) :
    temperature*ideal R p t (value 0 0) ≤ (t:ℝ)*p*rate + log ((width R:ℝ)*1000000) := by
  let A := temperature*ideal R p t (value 0 0)
  let f : Test := fun z => exp A*((1-A)+temperature*value 0 0 z)
  have first : ideal R p t f = exp A := by
    unfold f
    rw [ideal_mul,ideal_add,ideal_const,ideal_mul]
    change exp A*(1-A+A) = _
    ring
  have g : ∀ z, legal R z → f z ≤ T.atRun R z :=
    fun z hz => (tangent A _).trans (Profile.energy_read h z hz)
  have lo := ideal_mono hp hw t g
  rw [first] at lo
  have key : 0<width R := Nat.succ_pos _
  rw [← exp_le_exp,exp_add,exp_log (by positivity)]
  exact lo.trans (Profile.energy_moment h hp hw t)

end
end Words.BS.Interval
