module
public import Solution.BandCount

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open scoped Classical
variable {q n R : ℕ} {X Y : List (Fin q)}

def seen (R : ℕ) (u : P) (x y : List (Fin q)) := lamp (place R u) x y

def collisions (n R : ℕ) (x y : List (Fin q)) :=
  ∑ u ∈ pool n R, ∑ v ∈ (pool n R).erase u, seen R u x y * seen R v x y

theorem seen_nn (R : ℕ) (u : P) (x y : List (Fin q)) : 0 ≤ seen R u x y := by
  unfold seen lamp yes
  split <;> norm_num

theorem collisions_nn (n R : ℕ) (x y : List (Fin q)) : 0 ≤ collisions n R x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (seen_nn _ _ _ _) (seen_nn _ _ _ _)

theorem collisions_mean (q : ℕ) [NeZero q] (n R : ℕ) :
    E (q:=q) (collisions n R) n n ≤ ((pool n R).card / (q:ℝ))^2 := by
  unfold E collisions
  rw [expect_sum_comm]
  apply le_trans (b := ∑ _u ∈ pool n R, (pool n R).card * (1/(q:ℝ)^2))
  · apply sum_le_sum
    intro u hu
    rw [expect_sum_comm]
    obtain ⟨a,b,_⟩ := band_mem.mp (place_band hu)
    apply le_trans (b := ∑ _v ∈ (pool n R).erase u, (1/(q:ℝ)^2))
    · apply sum_le_sum
      intro v hv
      obtain ⟨e,f⟩ := mem_erase.mp hv
      obtain ⟨c,d,_⟩ := band_mem.mp (place_band f)
      exact (two_matches q a b c d (fun k => e (place_inj R k.symm))).le
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset u _))) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

def flagged (n R : ℕ) (x y : List (Fin q)) :=
  ∃ u ∈ pool n R, hitAt x y (place R u)

/-- One selected mark per block, with any deterministic tie rule. -/
def chooseMark (n R : ℕ) (x y : List (Fin q)) : List P :=
  if h : flagged n R x y then [place R h.choose] else []

theorem choose_safe (n R : ℕ) (x y : List (Fin q)) : Safe x y R (chooseMark n R x y) := by
  unfold chooseMark
  split
  · rename_i h
    have u := h.choose_spec
    refine ⟨⟨by simp,?_⟩,?_⟩
    · simpa only [List.forall_mem_singleton] using u.2
    · simpa only [List.forall_mem_singleton] using (band_mem.mp (place_band u.1)).2.2
  · exact ⟨⟨.nil,by simp⟩,by simp⟩

theorem seen_other {u : P} (hu : u ∈ pool n R) (h : hitAt X Y (place R u)) :
    (∑ v ∈ (pool n R).erase u, seen R v X Y) ≤ collisions n R X Y := by
  have e : seen R u X Y = 1 := by simp [seen,lamp,yes,h]
  have w := single_le_sum (f:=fun z => ∑ v ∈ (pool n R).erase z, seen R z X Y * seen R v X Y)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (seen_nn _ _ _ _) (seen_nn _ _ _ _)) hu
  simpa only [e,one_mul,collisions] using w

end
end Words.BS
