module
public import Solution.Statement
public import Solution.AlphabetLimit

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open LargeAlphabet

theorem One.before (v : List α) (h : One x y) : One (v++x) (v++y) := by
  induction v with
  | nil => exact h
  | cons a v ih => exact .later a ih

theorem op_equiv (x y : List α) : Operation x y ↔ One x y := by
  constructor
  · rintro ⟨p,s,h⟩
    rcases h with ⟨a,rfl,rfl⟩|⟨b,rfl,rfl⟩|⟨a,b,d,rfl,rfl⟩
    · exact (One.delete a s).before p
    · exact (One.insert b s).before p
    · exact (One.subst a b s d).before p
  · intro h
    induction h with
    | delete a x => exact ⟨[],x,.inl ⟨a,rfl,rfl⟩⟩
    | insert b x => exact ⟨[],x,.inr (.inl ⟨b,rfl,rfl⟩)⟩
    | subst a b x d => exact ⟨[],x,.inr (.inr ⟨a,b,d,rfl,rfl⟩)⟩
    | later a h ih =>
      obtain ⟨p,s,e⟩ := ih
      refine ⟨a::p,s,?_⟩
      simpa only [List.cons_append, List.cons.injEq, true_and] using e

theorem steps_equiv (x y : List α) (k : ℕ) : Reaches x k y ↔ Script x y k := by
  induction k generalizing y with
  | zero =>
    rw [Reaches]
    constructor
    · rintro rfl
      exact .nil _
    · intro h
      cases h
      rfl
  | succ k ih =>
    rw [Reaches]
    constructor
    · rintro ⟨z,f,g⟩
      exact .step ((ih _).mp f) ((op_equiv _ _).mp g)
    · intro h
      cases h with
      | step p e => exact ⟨_,(ih _).mpr p,(op_equiv _ _).mpr e⟩

theorem distance_eq (x y : List α) : distance x y = ED x y := by
  simp only [distance, ED,steps_equiv]

theorem explicit_edit_distance : Conjecture := by
  unfold Conjecture expectedCost
  simp only [distance_eq, two_mul]
  exact bilardi_schimd

end
end Words.BS
