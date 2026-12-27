module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Uniform expectations on two words. The letters of each string are separate
   coordinates, so the ambient law is the product on letters, not on cells. -/
open Finset BigOperators Filter
namespace Words
noncomputable section
set_option autoImplicit false

abbrev Draw (q n : ℕ) := Fin n → Fin q
abbrev Pair (q m n : ℕ) := Draw q m × Draw q n
abbrev Score (q : ℕ) := List (Fin q) → List (Fin q) → ℝ

variable {q : ℕ}

def E (f : Score q) (m n : ℕ) : ℝ :=
  𝔼 p : Pair q m n, f (List.ofFn p.1) (List.ofFn p.2)

theorem E_eq (f : Score q) (m n : ℕ) :
    E f m n = (∑ x : Draw q m, ∑ y : Draw q n, f (List.ofFn x) (List.ofFn y)) /
      (q : ℝ) ^ (m+n) := by
  unfold E
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  simp [Pair, Draw, pow_add]

theorem E_le (f g : Score q) (m n : ℕ)
    (h : ∀ x y, x.length = m → y.length = n → f x y ≤ g x y) :
    E f m n ≤ E g m n :=
  Finset.expect_le_expect fun p _ => h _ _ (by simp) (by simp)

theorem E_nonneg (f : Score q) (m n : ℕ)
    (h : ∀ x y, x.length = m → y.length = n → 0 ≤ f x y) :
    0 ≤ E f m n :=
  Finset.expect_nonneg fun p _ => h _ _ (by simp) (by simp)

def join (q a b c d : ℕ) :
    Pair q a b × Pair q c d ≃ Pair q (a+c) (b+d) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (Fin.appendEquiv a c) (Fin.appendEquiv b d))

theorem E_split (f : Score q) (a b c d : ℕ) :
    E f (a+c) (b+d) =
      𝔼 u : Pair q a b, 𝔼 v : Pair q c d,
        f (List.ofFn u.1 ++ List.ofFn v.1) (List.ofFn u.2 ++ List.ofFn v.2) := by
  unfold E
  symm
  rw [← Finset.expect_product', univ_product_univ]
  refine Fintype.expect_equiv (join q a b c d) _ _ ?_
  rintro ⟨⟨x,y⟩,u,v⟩
  change f (List.ofFn x ++ List.ofFn u) (List.ofFn y ++ List.ofFn v) =
    f (List.ofFn (Fin.append x u)) (List.ofFn (Fin.append y v))
  rw [List.ofFn_fin_append, List.ofFn_fin_append]

variable [NeZero q]

theorem E_subadd (f : Score q) (a b c d : ℕ)
    (h : ∀ x y u v, f (x++u) (y++v) ≤ f x y + f u v) :
    E f (a+c) (b+d) ≤ E f a b + E f c d := by
  rw [E_split]
  apply le_trans (b := 𝔼 r : Pair q a b, 𝔼 t : Pair q c d,
    (f (List.ofFn r.1) (List.ofFn r.2) + f (List.ofFn t.1) (List.ofFn t.2)))
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _ _ _
  · simp only [Finset.expect_add_distrib, Fintype.expect_const, E, le_refl]

theorem E_antitone_left (f : Score q) {a b : ℕ} (ha : a ≤ b) (m : ℕ)
    (h : ∀ x y u, f (x++u) y ≤ f x y) : E f b m ≤ E f a m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  conv_lhs => rw [← Nat.add_zero m, E_split]
  unfold E
  refine Finset.expect_le_expect fun z _ => ?_
  have hh := Finset.expect_le (s := (univ : Finset (Pair q t 0))) (univ_nonempty)
    (f := fun w => f (List.ofFn z.1 ++ List.ofFn w.1) (List.ofFn z.2 ++ List.ofFn w.2))
    (a := f (List.ofFn z.1) (List.ofFn z.2))
  apply hh
  intro u _
  simpa using (h (List.ofFn z.1) (List.ofFn z.2) (List.ofFn u.1))

end
end Words
