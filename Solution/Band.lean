module
public import Solution.Extract
public import Solution.Realize
public import Solution.MassTail

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open scoped Classical
variable {s t : List P}

/-- The full set of matches in a fixed band. -/
def band (m n R : ℕ) : Finset P :=
  {p ∈ range m ×ˢ range n | (off p).natAbs ≤ R}

theorem band_mem {m n R : ℕ} {p : P} :
    p ∈ band m n R ↔ p.1 < m ∧ p.2 < n ∧ (off p).natAbs ≤ R := by
  simp [band,and_assoc]

def allHits (R : ℕ) (x y : List α) := (band x.length y.length R).filter (hitAt x y)

theorem allHits_mem {R : ℕ} {p : P} :
    p ∈ allHits R x y ↔ hitAt x y p ∧ (off p).natAbs ≤ R := by
  rw [allHits,mem_filter,band_mem]
  exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h => ⟨⟨h.1.inside.1,h.1.inside.2,h.2⟩,h.1⟩⟩

structure Safe (x y : List α) (R : ℕ) (s : List P)  : Prop extends Route x y s where
  inside : ∀ p ∈ s, (off p).natAbs ≤ R

variable {R : ℕ}

theorem Safe.subset (h : Safe x y R s) : s.toFinset ⊆ allHits R x y := by
  intro p hp
  exact allHits_mem.mpr ⟨h.valid p (List.mem_toFinset.mp hp),h.inside p (List.mem_toFinset.mp hp)⟩

theorem Safe.length (h : Safe x y R s) : s.length ≤ (allHits R x y).card := by
  simpa only [List.toFinset_card_of_nodup h.toRoute.distinct] using card_le_card h.subset

/-- At most two units of reward can be lost per omitted mark. -/
theorem Safe.cost (h : Safe x y R s) (v : Safe x y R t) :
    scoreSeq 0 0 (s.map off) ≤ value 0 0 (t.map off) +
      2*((allHits R x y).card - (t.length:ℝ)) := by
  let p : P → Bool := fun u => decide (u ∈ t)
  let l := s.filter p
  have hs : l.Sublist s := List.filter_sublist
  have ht : l.Sublist t := by
    apply (h.toRoute.sub hs).sub_of_subset v.toRoute
    intro a ha
    simpa [p] using (List.mem_filter.mp ha).2
  have hi : s.toFinset ∩ t.toFinset = l.toFinset := by
    ext a
    simp [l,p]
  have b := card_le_card (union_subset h.subset v.subset)
  have u := card_union_add_card_inter s.toFinset t.toFinset
  rw [hi,List.toFinset_card_of_nodup (h.toRoute.sub hs).distinct,
    List.toFinset_card_of_nodup h.toRoute.distinct, List.toFinset_card_of_nodup v.toRoute.distinct] at u
  have z : (s.length:ℝ) + (t.length:ℝ) ≤ (allHits R x y).card + (l.length:ℝ) := by
    exact_mod_cast (show s.length + t.length ≤ (allHits R x y).card + l.length by omega)
  have a := value_shrink 0 0 (hs.map off)
  rw [List.length_map,List.length_map] at a
  have w := value_max 0 0 (List.Sublist.refl (s.map off))
  have j := value_mono 0 0 (ht.map off)
  linarith only [a,w,j,z]

variable {q : ℕ} {X Y : List (Fin q)}

theorem Safe.sandwich (k : ℕ) (h : Safe X Y (96*k) t) (he : X.length=Y.length) :
    value 0 0 (t.map off) ≤ D X Y ∧
    D X Y ≤ value 0 0 (t.map off) +
      2*((allHits (96*k) X Y).card - (t.length:ℝ)) + W k X Y := by
  refine ⟨h.toRoute.lower he,?_⟩
  obtain ⟨r,g,p,e⟩ := winner X Y
  rcases p.cut_or_small k with small|cheap
  · obtain ⟨l,v,u,w⟩ := p.square_sites he
    have a : Safe X Y (96*k) l := ⟨v,fun z hz => (u z hz).trans small⟩
    rw [← e]
    exact (w.trans (a.cost h)).trans (le_add_of_nonneg_right (W_nn k X Y))
  have b : (t.length:ℝ) ≤ (allHits (96*k) X Y).card := by exact_mod_cast h.length
  linarith only [e,b,cheap,value_nn (t.map off)]

end
end Words.BS
