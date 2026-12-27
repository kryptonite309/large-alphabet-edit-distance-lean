module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Subadditive

@[expose] public section

/- A stand-alone specification. No import of a solution or of an edit algorithm.
   A single operation replaces a fragment at an arbitrary site. -/
namespace LargeAlphabet
open Filter
noncomputable section
set_option autoImplicit false
variable {A : Type}

def Operation (x y : List A) : Prop :=
  ∃ pre post : List A,
    (∃ a, x = pre ++ (a::post) ∧ y = pre ++ post) ∨
    (∃ b, x = pre ++ post ∧ y = pre ++ (b::post)) ∨
    (∃ a b, a ≠ b ∧ x = pre ++ (a::post) ∧ y = pre ++ (b::post))

def Reaches (x : List A) : ℕ → List A → Prop
  | 0, y => x = y
  | k+1, y => ∃ z, Reaches x k z ∧ Operation z y

def distance (x y : List A) : ℕ := sInf {k | Reaches x k y}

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
