module
public import Solution.Alignment

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

def piece (x y : List α) (i j : ℕ) :=
  D (x.take i) (y.take j) + D (x.drop i) (y.drop j)

theorem D_empty : D ([] : List α) [] = 0 := by
  simp [D,Nat.eq_zero_of_le_zero Path.nil.minimal]

theorem Plan.cut (p : Plan x y r g) (t : ℕ) (ht : t ≤ x.length + y.length) :
    ∃ i j : ℕ, i ≤ x.length ∧ j ≤ y.length ∧ i+j = t ∧ skewSize i j ≤ g+1 ∧
      val r g ≤ piece x y i j + 4 := by
  induction p generalizing t with
  | nil =>
    have h : t=0 := by simpa using ht
    subst t
    exact ⟨0,0,le_rfl,le_rfl,rfl,by decide,by norm_num [piece, D_empty,val]⟩
  | @left a x y r g p ih =>
    cases t with
    | zero =>
      refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simpa [piece,D_empty] using (p.left a).bound.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
    | succ t =>
      obtain ⟨i,j,xi,yj,e,b,h⟩ := ih t (by simp only [List.length_cons] at ht; omega)
      refine ⟨i+1,j,Nat.succ_le_succ xi,yj,by omega,by unfold skewSize at *; omega,?_⟩
      simp only [val,piece,Nat.cast_succ,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      linarith only [h,D_left a (x.take i) (y.take j)]
  | @right b x y r g p ih =>
    cases t with
    | zero =>
      refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simpa [piece,D_empty] using (p.right b).bound.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
    | succ t =>
      obtain ⟨i,j,xi,yj,e,w,h⟩ := ih t (by simp only [List.length_cons] at ht; omega)
      refine ⟨i,j+1,xi,Nat.succ_le_succ yj,by omega,by unfold skewSize at *; omega,?_⟩
      simp only [val,piece,Nat.cast_succ,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      linarith only [h,D_right b (x.take i) (y.take j)]
  | @cross a b x y r g p ih =>
    match t with
    | 0 =>
      refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simpa [piece,D_empty] using (p.cross a b).bound.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
    | 1 =>
      refine ⟨1,0,by simp,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simp only [piece,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero]
      linarith only [D_empty (α:=α),D_left a [] [],D_right b x y,p.bound]
    | t+2 =>
      obtain ⟨i,j,xi,yj,e,w,h⟩ := ih t (by simp only [List.length_cons] at ht; omega)
      refine ⟨i+1,j+1,Nat.succ_le_succ xi,Nat.succ_le_succ yj,by omega,
        by unfold skewSize at *; omega,?_⟩
      simp only [piece,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      linarith only [h,D_cross a b (x.take i) (y.take j)]
  | @hit a x y r g p ih =>
    match t with
    | 0 =>
      refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simpa [piece,D_empty] using (p.hit a).bound.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
    | 1 =>
      refine ⟨1,0,by simp,Nat.zero_le _,rfl,by simp [skewSize],?_⟩
      simp only [piece,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero]
      have hs : val (r+1) g = val r g + 2 := by simp only [val,Nat.cast_succ];ring
      linarith only [D_empty (α:=α),D_left a [] [],D_right a x y,p.bound,hs]
    | t+2 =>
      obtain ⟨i,j,xi,yj,e,w,h⟩ := ih t (by simp only [List.length_cons] at ht; omega)
      refine ⟨i+1,j+1,Nat.succ_le_succ xi,Nat.succ_le_succ yj,by omega,
        by unfold skewSize at *; omega,?_⟩
      simp only [val,piece,Nat.cast_succ,List.take_succ_cons,List.drop_succ_cons] at h ⊢
      linarith only [h,D_hit a (x.take i) (y.take j)]

end
end Words.BS
