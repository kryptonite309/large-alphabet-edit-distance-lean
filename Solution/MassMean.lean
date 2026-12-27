module
public import Solution.Mass
public import Solution.Uniform

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q : ℕ}

theorem row_sum (q : ℕ) (y : List (Fin q)) (d : ℤ) {m : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ z, (𝔼 x : Draw q m, mass (List.ofFn x) z 0) ≤ K) :
    (𝔼 x : Draw q m, ∑ a : Fin q, row (fun z => mass (List.ofFn x) z 0) a y d) ≤ cap d * K := by
  induction y generalizing d with
  | nil => simpa [row] using mul_nonneg (cap_bound d).1 hK
  | cons b y ih =>
    simp only [row, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, expect_add_distrib,
      ← mul_expect]
    rw [← cap_step d,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb y) (discount_pos d).le) (ih _)

theorem row_mean (q : ℕ) (y : List (Fin q)) (d : ℤ) {m : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ z, (𝔼 x : Draw q m, mass (List.ofFn x) z 0) ≤ K) :
    (𝔼 x : Draw q m, 𝔼 a : Fin q, row (fun z => mass (List.ofFn x) z 0) a y d) ≤
      (3 * K) / q := by
  have h := (row_sum q y d hK hb).trans (mul_le_mul_of_nonneg_right (cap_bound d).2 hK)
  simp only [Fintype.expect_eq_sum_div_card (ι:=Fin q), Fintype.card_fin,
    div_eq_mul_inv, ← expect_mul]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Nat.cast_nonneg q))

theorem mass_mean (q : ℕ) [NeZero q] (m : ℕ) (y : List (Fin q)) (d : ℤ) :
    (𝔼 x : Draw q m, mass (List.ofFn x) y d) ≤ (1+24/(q:ℝ))^m := by
  induction m generalizing y d with
  | zero => simp [mass]
  | succ m ih =>
    have hk : (0:ℝ) ≤ (1+24/(q:ℝ))^m :=
      pow_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) (Nat.cast_nonneg q))) _
    have hr := row_mean q y d hk (fun z => ih z 0)
    rw [draw_cons (fun u => mass u y d)]
    simp only [mass, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    apply (add_le_add (ih y (d+1)) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 8))).trans_eq
    rw [pow_succ]
    ring

theorem exp_half : Real.exp (1/2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have a := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/2)).le
  rw [inv_mul_cancel₀ (Real.exp_pos (1/2)).ne'] at a
  linarith

theorem power_scale (q : ℕ) [NeZero q] {m s : ℕ} (hm : m ≤ q*s) :
    (1+24/(q:ℝ))^m ≤ (2:ℝ)^(48*s) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hn : (m:ℝ) ≤ (q:ℝ)*s := by exact_mod_cast hm
  have h : 1+24/(q:ℝ) ≤ Real.exp (24/q) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) h m).trans
  rw [← Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_half (48*s))
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
  apply Real.exp_le_exp_of_le
  apply (mul_le_mul_of_nonneg_right hn (div_nonneg (by norm_num : (0:ℝ) ≤ 24) hq.le)).trans_eq
  field_simp
  ring

def W (s : ℕ) (x y : List (Fin q)) := mass x y 0 / 2^(48*s)

theorem W_nn (s : ℕ) (x y : List (Fin q)) : 0 ≤ W s x y :=
  div_nonneg (mass_nn _ _ _) (pow_nonneg (by norm_num) _)

theorem W_mean (q : ℕ) [NeZero q] {s m : ℕ} (hm : m ≤ q*s) (n : ℕ) :
    E (q:=q) (W s) m n ≤ 1 := by
  rw [E_target]
  apply expect_le univ_nonempty
  intro y _
  simp only [W, div_eq_mul_inv, ← expect_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one (pow_pos (by norm_num) _)).mpr
    ((mass_mean q m (List.ofFn y) 0).trans (power_scale q hm))

end
end Words.BS
