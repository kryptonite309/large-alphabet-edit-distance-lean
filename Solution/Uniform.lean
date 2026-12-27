module
public import Solution.Draws

@[expose] public section

namespace Words
open Finset BigOperators Filter
noncomputable section
set_option autoImplicit false
variable {q : ℕ}

theorem draw_cons (f : List (Fin q) → ℝ) (m : ℕ) :
    (𝔼 x : Draw q (m+1), f (List.ofFn x)) =
      𝔼 x : Draw q m, 𝔼 a : Fin q, f (a :: List.ofFn x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  symm
  refine Fintype.expect_equiv (Fin.consEquiv (n:=m) (fun _ => Fin q)) _ _ ?_
  rintro ⟨a,x⟩
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem E_target (f : Score q) (m n : ℕ) :
    E f m n = 𝔼 y : Draw q n, 𝔼 x : Draw q m, f (List.ofFn x) (List.ofFn y) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  rfl

end
end Words
