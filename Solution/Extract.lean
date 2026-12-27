module
public import Solution.Sites

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

theorem front {a : α} {i : ℕ} (h : u.drop i = a::x) :
    i < u.length ∧ u[i]? = some a ∧ u.drop (i+1) = x := by
  have hl := congrArg List.length h
  rw [List.length_drop,List.length_cons] at hl
  have hi : i < u.length := by omega
  rw [List.drop_eq_getElem_cons hi] at h
  obtain ⟨h1,h2⟩ := List.cons.inj h
  exact ⟨hi,List.getElem?_eq_some_iff.mpr ⟨hi,h1⟩,h2⟩

def insideAfter (i j g : ℕ) (p : P) :=
  i ≤ p.1 ∧ j ≤ p.2 ∧ (off p - off (i,j)).natAbs ≤ g

theorem off_step (i j : ℕ) : off (i+1,j+1) = off (i,j) := by
  simp [off]

theorem Plan.extract (h : Plan x y r g) (u v : List α) (i j : ℕ)
    (hx : u.drop i=x) (hy : v.drop j=y) (hi : i ≤ u.length) (hj : j ≤ v.length) :
    ∃ l : List P, Route u v l ∧ (∀ p ∈ l, insideAfter i j g p) ∧
      val r g ≤ scoreSeq (off (u.length,v.length)) (off (i,j)) (l.map off) := by
  induction h generalizing i j with
  | nil =>
    have e : i = u.length := by
      have := congrArg List.length hx
      simp only [List.length_drop,List.length_nil] at this
      omega
    have f : j = v.length := by
      have := congrArg List.length hy
      simp only [List.length_drop,List.length_nil] at this
      omega
    refine ⟨[],⟨.nil,by simp⟩,by simp,?_⟩
    simp [val,e,f,scoreSeq,fee_self]
  | @left a x y r g _ ih =>
    obtain ⟨f,_,e⟩ := front hx
    obtain ⟨l,b,k,w⟩ := ih (i+1) j e hy f hj
    refine ⟨l,b,?_,?_⟩
    · intro p hp
      have s := k p hp
      unfold insideAfter off at s ⊢
      simp only at s ⊢
      omega
    have b' := score_move (off (u.length,v.length)) (off (i+1,j)) (off (i,j)) (l.map off)
    rw [show fee (off (i,j)) (off (i+1,j)) = 1 by
      unfold fee off; simp only; exact_mod_cast (show (((i:ℤ)-j) - (↑(i+1:ℕ) - j)).natAbs = 1 by omega)] at b'
    simp only [val,Nat.cast_succ] at w ⊢
    linarith only [w,b']
  | @right a x y r g _ ih =>
    obtain ⟨f,_,e⟩ := front hy
    obtain ⟨l,b,k,w⟩ := ih i (j+1) hx e hi f
    refine ⟨l,b,?_,?_⟩
    · intro p hp
      have s := k p hp
      unfold insideAfter off at s ⊢
      simp only at s ⊢
      omega
    have b' := score_move (off (u.length,v.length)) (off (i,j+1)) (off (i,j)) (l.map off)
    rw [show fee (off (i,j)) (off (i,j+1)) = 1 by
      unfold fee off; simp only; exact_mod_cast (show (((i:ℤ)-j) - (i - ↑(j+1:ℕ))).natAbs = 1 by omega)] at b'
    simp only [val,Nat.cast_succ] at w ⊢
    linarith only [w,b']
  | @cross a b x y r g _ ih =>
    obtain ⟨f,_,e⟩ := front hx
    obtain ⟨f',_,e'⟩ := front hy
    obtain ⟨l,b,k,w⟩ := ih (i+1) (j+1) e e' f f'
    rw [off_step] at w
    refine ⟨l,b,?_,w⟩
    intro p hp
    have s := k p hp
    unfold insideAfter at s ⊢
    rw [off_step] at s
    omega
  | @hit a x y r g _ ih =>
    obtain ⟨f,t,e⟩ := front hx
    obtain ⟨f',t',e'⟩ := front hy
    obtain ⟨l,b,k,w⟩ := ih (i+1) (j+1) e e' f f'
    rw [off_step] at w
    refine ⟨(i,j)::l, ⟨List.pairwise_cons.mpr ⟨?_,b.sorted⟩,?_⟩,?_,?_⟩
    · intro p hp
      exact ⟨(k p hp).1,(k p hp).2.1⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨a,t,t'⟩
      exact b.valid p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp [insideAfter]
      have s := k p hp
      unfold insideAfter at s ⊢
      rw [off_step] at s
      omega
    simp only [List.map_cons,scoreSeq,fee_self, val, Nat.cast_succ] at w ⊢
    linarith only [w]

theorem Plan.square_sites (h : Plan x y r g) (he : x.length=y.length) :
    ∃ l : List P, Route x y l ∧ (∀ p ∈ l, (off p).natAbs ≤ g) ∧
      val r g ≤ scoreSeq 0 0 (l.map off) := by
  obtain ⟨l,v,s,t⟩ := h.extract x y 0 0 rfl rfl (Nat.zero_le _) (Nat.zero_le _)
  have h0 : off (0,0) = 0 := rfl
  have h1 : off (x.length,y.length) = 0 := by simp [off,he]
  rw [h0,h1] at t
  refine ⟨l,v,?_,t⟩
  intro p hp
  simpa only [h0,sub_zero] using (s p hp).2.2

end
end Words.BS
