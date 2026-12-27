module
public import Solution.Sites

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {s t : List P}

theorem segment (x y : List α) {i j a b : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) (ha : a ≤ x.length) (hb : b ≤ y.length) :
    D (x.drop a) (y.drop b) - fee (off (i,j)) (off (a,b)) ≤ D (x.drop i) (y.drop j) := by
  let v := (x.drop i).take (a-i)
  let w := (y.drop j).take (b-j)
  have e : v ++ x.drop a = x.drop i := by
    simpa only [List.drop_drop,Nat.add_sub_of_le hi] using List.take_append_drop (a-i) (x.drop i)
  have f : w ++ y.drop b = y.drop j := by
    simpa only [List.drop_drop,Nat.add_sub_of_le hj] using List.take_append_drop (b-j) (y.drop j)
  have u := D_append v w (x.drop a) (y.drop b)
  rw [e,f] at u
  have z : skewSize v.length w.length = (off (i,j) - off (a,b)).natAbs := by
    simp only [v,w, List.length_take, List.length_drop,skewSize,off]
    omega
  have h := D_min v w
  rw [z] at h
  unfold fee
  linarith only [h,u]

theorem Route.realize (h : Route x y s) {i j : ℕ} (hi : i ≤ x.length) (hj : j ≤ y.length)
    (hb : ∀ p ∈ s, i ≤ p.1 ∧ j ≤ p.2) :
    scoreSeq (off (x.length,y.length)) (off (i,j)) (s.map off) ≤ D (x.drop i) (y.drop j) := by
  induction s generalizing i j with
  | nil =>
    have u := segment x y hi hj le_rfl le_rfl
    have a : D ([] : List α) [] = 0 := by simp [D,Nat.eq_zero_of_le_zero Path.nil.minimal]
    simpa [scoreSeq,a] using u
  | cons p s ih =>
    obtain ⟨u,v⟩ := hb p List.mem_cons_self
    have t := h.valid p List.mem_cons_self
    obtain ⟨l,r⟩ := t.inside
    obtain ⟨a,g,e⟩ := t
    have q := ih (h.sub (List.sublist_cons_self p s)) l r
      (fun z hz => (List.pairwise_cons.mp h.sorted).1 z hz)
    rw [show off (p.1+1,p.2+1) = off p by simp [off]] at q
    have b := segment x y u v l.le r.le
    have z : x[p.1] = a := (List.getElem?_eq_some_iff.mp g).choose_spec
    have w : y[p.2] = a := (List.getElem?_eq_some_iff.mp e).choose_spec
    rw [List.drop_eq_getElem_cons l,List.drop_eq_getElem_cons r,z,w] at b
    rw [List.map_cons,scoreSeq]
    change _ - fee (off (i,j)) (off p) ≤ _ at b
    linarith only [b,q,D_hit a (x.drop (p.1+1)) (y.drop (p.2+1))]

theorem Route.lower (h : Route x y s) (he : x.length=y.length) :
    value 0 0 (s.map off) ≤ D x y := by
  obtain ⟨l,b,q⟩ := value_best 0 0 (s.map off)
  obtain ⟨t,z,f⟩ := List.sublist_map_iff.mp b
  rw [← q,f]
  have u := (h.sub z).realize (Nat.zero_le _) (Nat.zero_le _) (fun _ _ =>
    ⟨Nat.zero_le _,Nat.zero_le _⟩)
  rw [show off (x.length,y.length) = 0 by simp [off,he]] at u
  exact u

end
end Words.BS
