module
public import Solution.IntervalRun

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

variable {z : List ℤ} {p : ℝ} {f g : Test} {t : ℕ}

def legal (R : ℕ) (z : List ℤ) := ∀ e ∈ z, inside R e (peak R)

theorem legal_step (h : legal R z) (hi : i<width R) : legal R (label R i::z) := by
  intro e he
  rcases List.mem_cons.mp he with a|a
  · rw [a]; unfold inside label;rw [peak_length]
    unfold width at hi;omega
  · exact h e a

theorem ideal_mono (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (t : ℕ)
    (h : ∀ z,legal R z → f z≤g z) :
    ideal R p t f ≤ ideal R p t g := by
  induction t generalizing f g with
  | zero => exact h _ (by simp [legal])
  | succ t ih =>
    rw [ideal,ideal]
    refine ih fun z hz => ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ hz) (sub_nonneg.mpr hw))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun _ hi =>
        h _ (legal_step hz (mem_range.mp hi))) hp)

@[simp] theorem ideal_const (R : ℕ) (p : ℝ) (t : ℕ) (c : ℝ) :
    ideal R p t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : tick R p (fun _ => c) = (fun _ => c) := by funext z;simp [tick_inc]
    rw [ideal,e,ih]

theorem ideal_add (R : ℕ) (p : ℝ) (t : ℕ) (f g : Test) :
    ideal R p t (fun z => f z + g z)=ideal R p t f+ideal R p t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [ideal,ideal,ideal,←ih]
    congr 1; funext z;simp only [tick,sum_add_distrib];ring

theorem ideal_mul (R : ℕ) (p : ℝ) (t : ℕ) (a : ℝ) (f : Test) :
    ideal R p t (fun z => a*f z)=a*ideal R p t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [ideal,ideal,←ih]
    congr 1; funext z;simp only [tick,←Finset.mul_sum];ring

theorem drift_low (hp : 0≤p) (hw : (width R:ℝ)*p≤1) {c : ℝ}
    (ha : ∀ z,legal R z → c≤∑ i ∈ range (width R), (f (label R i::z)-f z)) (t : ℕ) :
    f [] + (t:ℝ)*p*c ≤ ideal R p t f := by
  induction t with
  | zero => simp [ideal]
  | succ t ih =>
    have e := ideal_mono hp hw t (f:=fun z => f z+p*c) (g:=tick R p f)
      (fun z hz => by rw [tick_inc]; exact add_le_add_right (mul_le_mul_of_nonneg_left (ha z hz) hp) _)
    rw [ideal_add,ideal_const] at e
    rw [ideal,Nat.cast_succ]
    linarith only [ih,e]

theorem drift_high (hp : 0≤p) (hw : (width R:ℝ)*p≤1) {c : ℝ} (hc : 0≤c)
    (ha : ∀ z,legal R z → (∑ i ∈ range (width R), (f (label R i::z)-f z)) ≤ c*f z)
    (t : ℕ) :
    ideal R p t f ≤ (1+p*c)^t * f [] := by
  induction t with
  | zero => simp [ideal]
  | succ t ih =>
    have e := ideal_mono hp hw t (f:=tick R p f) (g:=fun z => (1+p*c)*f z) (fun z hz => by
      rw [tick_inc,add_mul,one_mul,mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ha z hz) hp) _)
    rw [ideal_mul] at e
    rw [ideal,pow_succ',mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left ih (by positivity))

end
end Words.BS.Interval
