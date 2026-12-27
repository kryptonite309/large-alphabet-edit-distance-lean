module
public import Solution.Statement

@[expose] public section

namespace LargeAlphabet
open Filter
noncomputable section
set_option autoImplicit false

def InRange (lower upper : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
    Tendsto (fun n : ℕ => expectedCost q n / n) atTop (nhds (a q))) ∧
    ∃ κ : ℝ, lower ≤ κ ∧ κ < upper ∧
      Tendsto (fun q : ℕ => q * (1 - a q)) atTop (nhds κ)

end
end LargeAlphabet
