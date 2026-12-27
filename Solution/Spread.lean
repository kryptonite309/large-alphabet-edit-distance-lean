module
public import Solution.Uniform

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

def spread (f : ι → ℝ) := (𝔼 i, (f i)^2) - (𝔼 i, f i)^2
def downside (r : ℝ) := (max 0 r)^2

theorem centered (f : ι → ℝ) (c : ℝ) :
    (𝔼 i, (f i - c)^2) = (𝔼 i, (f i)^2) - 2*c*(𝔼 i, f i) + c^2 := by
  simp only [show ∀ x : ℝ, (x-c)^2 = x^2 - 2*c*x + c^2 from fun x => by ring,
    expect_add_distrib, expect_sub_distrib, ← mul_expect,Fintype.expect_const]

theorem spread_eq (f : ι → ℝ) :
    spread f = 𝔼 i, (f i - (𝔼 j, f j))^2 := by
  rw [spread,centered]
  ring

theorem mean_sq (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  apply sub_nonneg.mp
  rw [← spread,spread_eq]
  exact expect_nonneg (fun _ _ => sq_nonneg _)

theorem downside_zero {x : ℝ} (h : x ≤ 0) : downside x = 0 := by
  simp [downside,max_eq_left h]

theorem downside_le {x y : ℝ} (h : x ≤ y) : downside x ≤ downside y :=
  pow_le_pow_left₀ (le_max_left 0 x) (max_le_max (le_refl 0) h) 2

theorem downside_pair (x y : ℝ) : downside (x-y) + downside (y-x) = (x-y)^2 := by
  rcases le_total x y with h|h
  · rw [downside_zero (sub_nonpos.mpr h),downside,max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [downside_zero (sub_nonpos.mpr h),downside,max_eq_right (sub_nonneg.mpr h),add_zero]

theorem spread_pair (f : ι → ℝ) :
    spread f = 𝔼 i, 𝔼 j, downside (f i - f j) := by
  have h : 2 * (𝔼 i, 𝔼 j, downside (f i - f j)) =
      𝔼 i, 𝔼 j, (f i - f j)^2 := by
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [expect_comm]
    simp only [← expect_add_distrib,downside_pair]
  conv_rhs at h => rw [expect_comm]
  simp only [centered,expect_add_distrib,expect_sub_distrib, Fintype.expect_const,
    ← expect_mul, ← mul_expect] at h
  unfold spread
  linarith only [h]

theorem spread_mean (f : ι → κ → ℝ) :
    spread (fun i => 𝔼 j, f i j) ≤ 𝔼 j, spread (fun i => f i j) := by
  simp only [spread_eq]
  conv_lhs =>
    arg 2
    ext i
    rw [expect_comm, ← expect_sub_distrib]
  rw [expect_comm (f := fun j : κ => fun i : ι => (f i j - (𝔼 a, f a j))^2)]
  exact expect_le_expect fun i _ => mean_sq (fun j => f i j - (𝔼 a, f a j))

theorem tensor (f : ι → κ → ℝ) :
    (𝔼 i, 𝔼 j, (f i j)^2) - (𝔼 i, 𝔼 j, f i j)^2 ≤
      (𝔼 i, spread (f i)) + (𝔼 j, spread (fun i => f i j)) := by
  apply le_trans _ (add_le_add (le_refl _) (spread_mean f))
  simp only [spread, expect_sub_distrib]
  exact le_of_eq (by ring)

end
end Words.BS
