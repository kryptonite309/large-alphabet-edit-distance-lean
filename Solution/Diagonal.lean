module
public import Solution.Length
public import Solution.Cells

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

/-- The ordinary diagonal gives a full unit after scaling. -/
theorem diagonal_one (q : ℕ) [NeZero q] : 2 * (1/(q:ℝ)) ≤ G q 1 1 := by
  have e : E (q:=q) (fun x y => 2 * lamp (0,0) x y) 1 1 = 2 * (1/(q:ℝ)) := by
    rw [← one_match q (p:=(0,0)) (m:=1) (n:=1) (by decide) (by decide)]
    unfold E
    rw [mul_expect]
  rw [← e]
  apply E_le
  intro x y hx hy
  by_cases h : hitAt x y (0,0)
  · have u : Route x y [(0,0)] :=
      ⟨by simp,fun p hp => by rw [List.mem_singleton.mp hp];exact h⟩
    have v := u.lower (hx.trans hy.symm)
    simp only [lamp,yes,ite_eq_left h,mul_one]
    simpa [value,off,fee] using v
  · simpa [lamp,yes,h,hx,hy,skewSize] using D_min x y

theorem diagonal_all (q : ℕ) [NeZero q] (n : ℕ) :
    n*(2*(1/(q:ℝ))) ≤ G q n n := by
  induction n with
  | zero => simpa using G_balance q 0
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih (diagonal_one q)).trans (G_add q n n 1 1)

theorem beta_ge (q : ℕ) [NeZero q] : 1 ≤ beta q := by
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h := diagonal_all q q
  apply le_trans _ (finite_le q (show 0 < 1 by decide))
  rw [finite, mul_one,Nat.cast_one,mul_one,le_div_iff₀ (by norm_num)]
  apply le_trans _ h
  field_simp
  exact le_rfl

end
end Words.BS
