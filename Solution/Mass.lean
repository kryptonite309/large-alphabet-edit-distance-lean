module
public import Solution.Alignment

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

def discount (d : ℤ) : ℝ := 1 / (2:ℝ)^d.natAbs

theorem discount_zero : discount 0 = 1 := by simp [discount]

theorem discount_pos (d : ℤ) : 0 < discount d := by
  exact div_pos one_pos (pow_pos (by norm_num) _)

theorem discount_le (d : ℤ) : discount d ≤ 1 := by
  unfold discount
  exact (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))

theorem discount_step {d s : ℤ} (h : s.natAbs ≤ d.natAbs+1) :
    discount d ≤ 2 * discount s := by
  have u : (2:ℝ)^s.natAbs ≤ 2^d.natAbs*2 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  unfold discount
  field_simp
  linarith

theorem discount_minus (d : ℤ) (h : d ≤ 0) :
    2 * discount (d-1) = discount d := by
  have u : (d-1).natAbs = d.natAbs + 1 := by omega
  rw [discount,discount,u,pow_succ]
  ring

theorem discount_plus (d : ℤ) (h : 0 < d) :
    2 * discount d = discount (d-1) := by
  have u : d.natAbs = (d-1).natAbs + 1 := by omega
  rw [discount,discount,u,pow_succ]
  ring

/-- Supremum of the remaining row sum of the kernel. -/
def cap (d : ℤ) := if d ≤ 0 then 2 * discount d else 3 - discount d

theorem cap_bound (d : ℤ) : 0 ≤ cap d ∧ cap d ≤ 3 := by
  have := discount_pos d
  have := discount_le d
  unfold cap
  split <;> constructor <;> linarith

theorem cap_step (d : ℤ) : discount d + cap (d-1) = cap d := by
  by_cases hd : d ≤ 0
  · simp only [cap, ite_eq_left hd, ite_eq_left (show d-1 ≤ 0 by omega)]
    linarith [discount_minus d hd]
  · by_cases h : d-1 ≤ 0
    · have : d=1 := by omega
      subst d
      norm_num [cap,discount]
    simp only [cap, ite_eq_right hd, ite_eq_right h]
    linarith [discount_plus d (by omega)]

variable [DecidableEq α]

/-- Sum over the first selected pair in a source row. There is no
    independence assumption about cells in that row. -/
def row (W : List α → ℝ) (a : α) : List α → ℤ → ℝ
  | [], _ => 0
  | b::y,d => (if a=b then discount d * W y else 0) + row W a y (d-1)

theorem row_nonneg {W : List α → ℝ} (hw : ∀ z, 0 ≤ W z) (a : α) (y : List α) (d : ℤ) :
    0 ≤ row W a y d := by
  induction y generalizing d with
  | nil => exact le_refl _
  | cons b y ih =>
    rw [row]
    exact add_nonneg (ite_nonneg (mul_nonneg (discount_pos d).le (hw y)) le_rfl) (ih _)

def mass : List α → List α → ℤ → ℝ
  | [],_,_ => 1
  | a::x,y,d => mass x y (d+1) + 8 * row (fun z => mass x z 0) a y d

theorem mass_one (x y : List α) (d : ℤ) : 1 ≤ mass x y d := by
  induction x generalizing y d with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [mass]
    exact (ih _ _).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (row_nonneg (fun z => zero_le_one.trans (ih _ _)) _ _ _)))

theorem mass_nn (x y : List α) (d : ℤ) : 0 ≤ mass x y d :=
  zero_le_one.trans (mass_one x y d)

theorem mass_left (x y : List α) (d : ℤ) (a : α) :
    mass x y (d+1) ≤ mass (a::x) y d := by
  rw [mass]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (row_nonneg (fun z => mass_nn x z 0) _ _ _))

theorem mass_right (x y : List α) (d : ℤ) (b : α) :
    mass x y (d-1) ≤ mass x (b::y) d := by
  induction x generalizing d with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [mass, mass, row]
    have h := ih (d+1)
    rw [show d+1-1 = d-1+1 by omega] at h
    apply add_le_add h
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact le_add_of_nonneg_left (ite_nonneg (mul_nonneg (discount_pos d).le (mass_nn _ _ _)) le_rfl)

theorem mass_hit (x y : List α) (d : ℤ) (a : α) :
    8 * (discount d * mass x y 0) ≤ mass (a::x) (a::y) d := by
  rw [mass, row, ite_eq_left rfl]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (row_nonneg (fun z => mass_nn x z 0) a y (d-1))) (by norm_num : (0:ℝ) ≤ 8)).trans
    (le_add_of_nonneg_left (mass_nn _ _ _))

theorem Plan.mass_bound (p : Plan x y r g) (d : ℤ) :
    (8:ℝ)^r * discount d ≤ 2^g * mass x y d := by
  induction p generalizing d with
  | nil => simpa [mass] using discount_le d
  | @left a x y r g _ ih =>
    rw [pow_succ]
    have u := discount_step (d:=d) (s:=d+1) (by omega)
    have v := (ih (d+1)).trans (mul_le_mul_of_nonneg_left (mass_left x y d a)
      (pow_nonneg (by norm_num) g))
    linarith only [v, mul_le_mul_of_nonneg_left u (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) r)]
  | @right b x y r g _ ih =>
    rw [pow_succ]
    have u := discount_step (d:=d) (s:=d-1) (by omega)
    have v := (ih (d-1)).trans (mul_le_mul_of_nonneg_left (mass_right x y d b)
      (pow_nonneg (by norm_num) g))
    linarith only [v, mul_le_mul_of_nonneg_left u (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) r)]
  | @cross a b x y r g _ ih =>
    have h := mass_right x y (d+1) b
    rw [add_sub_cancel_right] at h
    exact (ih d).trans (mul_le_mul_of_nonneg_left (h.trans (mass_left x _ d a))
      (pow_nonneg (by norm_num) g))
  | @hit a x y r g _ ih =>
    have u := ih 0
    rw [discount_zero, mul_one] at u
    have v := mul_le_mul_of_nonneg_left (mass_hit x y d a) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) g)
    rw [pow_succ]
    linarith only [v, mul_le_mul_of_nonneg_right u (discount_pos d).le]

theorem Plan.mass_zero (p : Plan x y r g) : (2:ℝ)^(3*r) ≤ 2^g * mass x y 0 := by
  simpa only [pow_mul, show (2:ℝ)^3 = 8 by norm_num, discount_zero, mul_one] using p.mass_bound 0

end
end Words.BS
