module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Subadditive

/-!
# The large-alphabet limit for mean edit distance

Both words have the same length. First take the length limit at each fixed alphabet size $q \ge 2$, then let the alphabet grow. The interval concerns the scaled saving, not the unscaled edit distance.
-/

@[expose] public section

/- A stand-alone specification. No import of a solution or of an edit algorithm.
   One operation inserts, deletes or substitutes a single symbol at an arbitrary site. -/
namespace LargeAlphabet
open Filter
noncomputable section
set_option autoImplicit false
variable {A : Type}

/-- One deletion, insertion, or substitution of a single symbol at an arbitrary site, preserving the prefix and suffix. -/
def Operation (x y : List A) : Prop :=
  ∃ pre post : List A,
    (∃ a, x = pre ++ (a::post) ∧ y = pre ++ post) ∨
    (∃ b, x = pre ++ post ∧ y = pre ++ (b::post)) ∨
    (∃ a b, a ≠ b ∧ x = pre ++ (a::post) ∧ y = pre ++ (b::post))

/-- Reachability by exactly the given number of successive single-symbol operations. Zero operations means equality. -/
def Reaches (x : List A) : ℕ → List A → Prop
  | 0, y => x = y
  | k+1, y => ∃ z, Reaches x k z ∧ Operation z y

/-- Minimum number of operations taking one word to the other. All finite words are connected by deletions and insertions. -/
def distance (x y : List A) : ℕ := sInf {k | Reaches x k y}

/-- Uniform mean edit distance over all ordered pairs of independent length-n words on a q-symbol alphabet. -/
def expectedCost (q n : ℕ) : ℝ :=
  (∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    (distance (List.ofFn x) (List.ofFn y):ℝ)) / (q:ℝ)^(2*n)

/-- Bilardi and Schimd, Information 17(7), 685, Section 7.
    Natural q tends to infinity after the length limit for each fixed q. -/
def Conjecture : Prop :=
  ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
    Tendsto (fun n : ℕ => expectedCost q n / n) atTop (nhds (a q))) ∧
    ∃ κ : ℝ, 1 ≤ κ ∧ Tendsto (fun q : ℕ => q * (1 - a q)) atTop (nhds κ)

end
end LargeAlphabet

namespace LargeAlphabet
open Filter
noncomputable section
set_option autoImplicit false

/-- The limiting scaled saving exists, with inclusive lower endpoint and strict upper endpoint. The length limit is taken first. -/
def InRange (lower upper : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
    Tendsto (fun n : ℕ => expectedCost q n / n) atTop (nhds (a q))) ∧
    ∃ κ : ℝ, lower ≤ κ ∧ κ < upper ∧
      Tendsto (fun q : ℕ => q * (1 - a q)) atTop (nhds κ)

end
end LargeAlphabet

/-- The large-alphabet limit exists for independent words and unit-cost edits. -/
theorem Words.BS.explicit_edit_distance : LargeAlphabet.Conjecture := by
  sorry

/-- The same scaled limit lies in the stated half-open interval. Each endpoint is rational. -/
theorem Words.BS.Lift.explicit_interval : LargeAlphabet.InRange (3360893325/1000000000) (3962708/1000000) := by
  sorry

/-- The numerical theorem, including the intermediate logarithmic bound and the strict comparison with the upper rational endpoint. -/
theorem Words.BS.Lift.paper_interval :
    ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
      Filter.Tendsto (fun n : ℕ => LargeAlphabet.expectedCost q n / n) Filter.atTop (nhds (a q))) ∧
    ∃ κ : ℝ, 3360893325/1000000000 ≤ κ ∧
      κ ≤ 57/(50 * Real.log (4/3)) ∧
      57/(50 * Real.log (4/3)) < 3962708/1000000 ∧
      Filter.Tendsto (fun q : ℕ => q * (1 - a q)) Filter.atTop (nhds κ) := by
  sorry
