module
public import Solution.Collisions
public import Solution.Ideal

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open scoped Classical
variable {q n R : ℕ} {f : Test}

def addend (R : ℕ) (f : Test) (z : List ℤ) (u : P) := f (label R u.2 :: z) - f z

def linearized (n R : ℕ) (f : Test) (z : List ℤ) (x y : List (Fin q)) :=
  ∑ u ∈ pool n R, addend R f z u * seen R u x y

theorem mark_lower (h : Mild f) (z : List ℤ) (n R : ℕ) (x y : List (Fin q)) :
    f z + linearized n R f z x y - 2*collisions n R x y ≤ f ((chooseMark n R x y).map off ++ z) := by
  unfold chooseMark
  split
  · rename_i u
    have b := u.choose_spec
    have v := seen_other b.1 b.2
    let i := u.choose
    have a : seen R i x y=1 := by simp only [seen,lamp,yes,ite_eq_left b.2,i]
    have w : (∑ j ∈ (pool n R).erase i, addend R f z j * seen R j x y) ≤
        2 * ∑ j ∈ (pool n R).erase i, seen R j x y := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.bump (label R j.2) z).2
        (seen_nn _ _ _ _)
    rw [linearized,← add_sum_erase _ _ b.1]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,place_off]
    change _ ≤ f (label R i.2::z)
    unfold addend at w ⊢
    unfold i at a w ⊢
    rw [a,mul_one]
    linarith only [w,v]
  · rename_i no
    have hz : linearized n R f z x y = 0 := by
      apply sum_eq_zero
      intro u hu
      have b : ¬hitAt x y (place R u) := fun a => no ⟨u,hu,a⟩
      simp [seen,lamp,yes,b]
    simp only [List.map_nil,List.nil_append,hz]
    linarith only [collisions_nn n R x y]

theorem linear_mean (q : ℕ) [NeZero q] (n R : ℕ) (f : Test) (z : List ℤ) :
    E (q:=q) (linearized n R f z) n n =
      ((n-2*R:ℕ):ℝ)/q * ∑ w ∈ range (width R), (f (label R w :: z) - f z) := by
  unfold E linearized
  rw [expect_sum_comm]
  apply Eq.trans (b := ∑ u ∈ pool n R, addend R f z u * (1/(q:ℝ)))
  · apply sum_congr rfl
    intro u hu
    obtain ⟨a,b,_⟩ := band_mem.mp (place_band hu)
    rw [← mul_expect]
    exact congrArg (addend R f z u * ·) (one_match q a b)
  rw [← sum_mul,pool,sum_product]
  simp only [addend,sum_const,card_range,nsmul_eq_mul]
  ring

def stepErr (q n R : ℕ) (p : ℝ) :=
  (p-((n-2*R:ℕ):ℝ)/q)*(2*width R) + 2*((pool n R).card/(q:ℝ))^2

theorem one_block (q : ℕ) [NeZero q] (n R : ℕ) {p : ℝ}
    (he : ((n-2*R:ℕ):ℝ)/q ≤ p) (h : Mild f) (z : List ℤ) :
    tick R p f z - stepErr q n R p ≤
      E (q:=q) (fun x y => f ((chooseMark n R x y).map off ++ z)) n n := by
  have b : (∑ w ∈ range (width R), (f (label R w::z)-f z)) ≤ 2*(width R:ℝ) := by
    apply le_trans (b:=∑ _w ∈ range (width R), (2:ℝ))
    · exact sum_le_sum fun w _ => (h.bump (label R w) z).2
    simp [mul_comm]
  apply le_trans _ (E_le (q:=q) (fun x y => f z + linearized n R f z x y - 2*collisions n R x y)
    _ n n (fun x y _ _ => mark_lower h z n R x y))
  have a := linear_mean q n R f z
  have c := collisions_mean q n R
  rw [tick_inc, stepErr]
  unfold E at a c ⊢
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const, ← mul_expect,a]
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr he),c]

end
end Words.BS
