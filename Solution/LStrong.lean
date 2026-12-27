module
public import Solution.LRate
public import Solution.LAll

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

theorem first_lane :
    ∀ i<24, lane (rowH (row 0)) ((12+i)%24)=12-arc i 0 := by
  have h : ∀ i : Fin 24, lane (rowH (row 0)) ((12+i.val)%24)=12-arc i.val 0 :=
    by decide +kernel
  intro i hi
  exact h ⟨i,hi⟩

def full : Book := by
  classical
  have h (i : ℕ) : ∃ e : ℕ, i<112720 → rowOK row (fun _ => e) i=true := by
    by_cases a : i<112720
    · obtain ⟨e,l⟩ := rows_ok i (Nat.zero_le _) a
      exact ⟨e,fun _ => l⟩
    exact ⟨0,fun hi => False.elim (a hi)⟩
  exact ⟨row,fun i => Classical.choose (h i),fun i hi => Classical.choose_spec (h i) hi,first_lane⟩

theorem circle_lower {κ : ℝ} (h : Tendsto beta atTop (nhds κ)) :
    3360893325/1000000000 ≤ κ := by
  linarith only [full.lower h]

end
end Words.BS.Lift
