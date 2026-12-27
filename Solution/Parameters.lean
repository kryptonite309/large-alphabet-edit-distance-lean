module
public import Solution.OneBlock

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

/-- No rates are optimized. Take enough blocks to make their *total*
    collision cost bounded. -/
def blocks (s R : ℕ) := (s * width R)^2
def threshold (s R : ℕ) := blocks s R * (width R)^2

theorem width_pos (R : ℕ) : 0 < width R := Nat.succ_pos _

theorem blocks_pos {s : ℕ} (hs : 0 < s) (R : ℕ) : 0 < blocks s R :=
  Nat.pow_pos (Nat.mul_pos hs (width_pos R))

theorem threshold_pos {s : ℕ} (hs : 0 < s) (R : ℕ) : 0 < threshold s R :=
  Nat.mul_pos (blocks_pos hs R) (Nat.pow_pos (width_pos R))

theorem round_range (q s R k : ℕ) (hk : 0 < k) :
    k*(q*s/k-2*R) ≤ q*s ∧ q*s ≤ k*(q*s/k-2*R) + k*width R := by
  constructor
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have u : q*s/k+1 ≤ q*s/k-2*R + width R := by unfold width;omega
  rw [← Nat.mul_add]
  exact (Nat.lt_mul_div_succ _ hk).le.trans (Nat.mul_le_mul_left _ u)

theorem parameter_error {q s R k n : ℕ} (hs : 0 < s) (hk : k=blocks s R)
    (hn : n=q*s/k) (hq : threshold s R ≤ q) :
    (((n-2*R:ℕ):ℝ)/q ≤ s/(k:ℝ)) ∧ (0 ≤ (s:ℝ)/k) ∧
    ((width R:ℝ)*(s/(k:ℝ)) ≤ 1) ∧ ((k:ℝ) * ((s:ℝ)/k) = s) ∧
    (k:ℝ)*stepErr q n R (s/(k:ℝ)) ≤ 4 := by
  have qpos : 0 < q := (threshold_pos hs R).trans_le hq
  have kpos : 0 < k := hk.symm ▸ blocks_pos hs R
  have q' : (0:ℝ)<q := by exact_mod_cast qpos
  have k' : (0:ℝ)<k := by exact_mod_cast kpos
  have a : (k:ℝ)*((n-2*R:ℕ):ℝ) ≤ q*(s:ℝ) := by
    rw [hn]
    exact_mod_cast (round_range q s R k kpos).1
  have b : q*(s:ℝ) ≤ (k:ℝ)*((n-2*R:ℕ):ℝ) + k*(width R:ℝ) := by
    rw [hn]
    exact_mod_cast (round_range q s R k kpos).2
  have c : k*(width R:ℝ)^2 ≤ q := by
    rw [hk]
    unfold threshold at hq
    exact_mod_cast hq
  have d : (s*(width R:ℝ))^2 = k := by rw [hk];unfold blocks;push_cast;rfl
  have e : (width R:ℝ)*s ≤ k := by
    rw [mul_comm]
    exact_mod_cast (show s * width R ≤ k by rw [hk]; exact Nat.le_self_pow (by decide : 2≠0) _)
  refine ⟨?_, by positivity, ?_, by field_simp, ?_⟩
  · rw [div_le_div_iff₀ q' k']
    linarith only [a]
  · rw [← mul_div_assoc, div_le_iff₀ k',one_mul]
    exact e
  have h1 : (k:ℝ) * ((s/(k:ℝ) - ((n-2*R:ℕ):ℝ)/q)*(2*width R)) ≤ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (width R)),c]
  have h2 : (k:ℝ)*((pool n R).card/(q:ℝ))^2 ≤ 1 := by
    rw [pool_card,Nat.cast_mul, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ k'
    have u := pow_le_pow_left₀ (by positivity) a 2
    have v := mul_le_mul_of_nonneg_right u (sq_nonneg (width R:ℝ))
    linarith only [v,congrArg (fun x : ℝ => (q:ℝ)^2*x) d]
  unfold stepErr
  linarith only [h1,h2]

end
end Words.BS
