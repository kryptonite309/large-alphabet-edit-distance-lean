module
public import Solution.LengthStep

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open Filter
variable {q s t : ℕ} {A : ℝ}

def capMean (A : ℝ) (t : ℕ) := 2*A*(t:ℝ)^4 - 64000000*(t:ℝ)^3

theorem Cover.dilate [NeZero q] (hq : 10000 ≤ q) (ht : 0 < t)
    (c : Cover q (q*t^4) (capMean A t)) :
    Cover q (q*(2*t)^4) (capMean A (2*t)) := by
  have u := c.step hq ht le_rfl (by omega)
  have v := u.step hq ht (by omega) (by omega)
  have w := v.step hq ht (by omega) (by omega)
  have z := w.step hq ht (by omega) (by omega)
  intro a b e
  rw [show (2*t)^4 = 2*(2*(2*(2*t^4))) by ring] at e
  apply (z a b e).trans
  unfold capMean
  push_cast
  linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 3]

theorem Cover.times [NeZero q] (hq : 10000 ≤ q) (ht : 0 < t)
    (c : Cover q (q*t^4) (capMean A t)) (j : ℕ) :
    Cover q (q*(2^j*t)^4) (capMean A (2^j*t)) := by
  induction j with
  | zero => simpa using c
  | succ j ih =>
    rw [show 2^(j+1)*t = 2*(2^j*t) by ring]
    exact ih.dilate hq (by positivity)

/-- Normalized finite square at source length qs. -/
def finite (q s : ℕ) := G q (q*s) (q*s) / (2*(s:ℝ))

theorem square_mean (q : ℕ) [NeZero q] (n : ℕ) :
    G q n n = 2*(n:ℝ) - 2 * mean q n := by
  unfold G mean E
  simp only [D,List.length_ofFn,expect_sub_distrib,Fintype.expect_const,← mul_expect]
  ring

theorem finite_eq (q : ℕ) [NeZero q] (hs : 0 < s) :
    finite q s = q*(1-mean q (q*s)/(↑(q*s:ℕ):ℝ)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h : (0:ℝ) < s := by exact_mod_cast hs
  rw [finite,square_mean,Nat.cast_mul]
  field_simp

theorem finite_le (q : ℕ) [NeZero q] (hs : 0 < s) :
    finite q s ≤ beta q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have h : alpha q ≤ mean q (q*s)/(↑(q*s:ℕ):ℝ) :=
    by
      have u := (subadd q).lim_le_div (lower q) (Nat.mul_pos hq hs).ne'
      unfold Subadditive.lim at u
      exact u
  rw [finite_eq q hs, beta]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Nat.cast_nonneg q)

theorem finite_limit (q : ℕ) [NeZero q] :
    Tendsto (finite q) atTop (nhds (beta q)) := by
  have hu : Tendsto (fun s => q*s) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne q))
  have u := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((mean_limit q).comp hu)).const_mul (q:ℝ)
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (finite_eq q hs).symm

theorem Cover.limit [NeZero q] (hq : 10000 ≤ q) (ht : 0 < t)
    (c : Cover q (q*t^4) (capMean A t)) : beta q ≤ A := by
  have grow : Tendsto (fun j : ℕ => (2^j*t)^4) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    intro j
    exact (Nat.le_mul_of_pos_right _ ht).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  apply le_of_tendsto ((finite_limit q).comp grow)
  apply Eventually.of_forall
  intro j
  let u := 2^j*t
  have h := c.times hq ht j (q*u^4) (q*u^4) (by unfold u;omega)
  change finite q (u^4) ≤ A
  change G q (q*u^4) (q*u^4) ≤ capMean A u at h
  have hp : 0 < u := by unfold u; positivity
  rw [finite,Nat.cast_pow, div_le_iff₀ (by positivity)]
  unfold capMean at h
  linarith only [h,pow_nonneg (Nat.cast_nonneg (α:=ℝ) u) 3]

/-- Uniform in the alphabet. The large numerical coefficient is for convergence only. -/
theorem uniform_length (hq : 10000 ≤ q) (ht : 0 < t) :
    finite q (2*t^4) ≤ beta q ∧ beta q ≤ finite q (2*t^4) + 32000000/(t:ℝ) := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨finite_le q (by positivity), Cover.limit hq ht ?_⟩
  have h : capMean (finite q (2*t^4) + 32000000/(t:ℝ)) t =
      G q (2*(q*t^4)) (2*(q*t^4)) / 2 := by
    have u : (0:ℝ)<t := by exact_mod_cast ht
    rw [capMean,finite,show q*(2*t^4) = 2*(q*t^4) by ring]
    push_cast
    field_simp
    ring
  rw [h]
  exact Cover.start q _

end
end Words.BS
