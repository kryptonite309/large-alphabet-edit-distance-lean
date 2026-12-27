module
public import Solution.Cut

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

theorem Script.follow (p : Script x y k) (s : Script y z l) : Script x z (k+l) := by
  induction s with
  | nil => exact p
  | step _ e ih => exact .step ih e

theorem ED_tri (x y z : List α) : ED x z ≤ ED x y + ED y z :=
  Nat.sInf_le (s:={k | Script x z k}) ((best x y).follow (best y z))

theorem subseq_cost (h : x.Sublist y) : ED x y + x.length ≤ y.length := by
  induction h with
  | slnil =>
    have h := (Path.nil (α:=α)).minimal
    simp only [List.length_nil]; omega
  | @cons x y a _ ih =>
    have h := (Path.ins a (optimal x y)).minimal
    simp only [List.length_cons]; omega
  | @cons_cons x y a _ ih =>
    have h := (Path.keep a (optimal x y)).minimal
    simp only [List.length_cons]; omega

theorem move_take (x : List α) {i j h : ℕ} (hi : i ≤ j+h) (hj : j ≤ i+h) :
    ED (x.take i) (x.take j) ≤ h := by
  rcases le_total i j with e|e
  · have u := subseq_cost (List.take_sublist_take_left (l:=x) e)
    simp only [List.length_take] at u
    omega
  · rw [ED_swap]
    have u := subseq_cost (List.take_sublist_take_left (l:=x) e)
    simp only [List.length_take] at u
    omega

theorem move_drop (x : List α) {i j h : ℕ} (hi : i ≤ j+h) (hj : j ≤ i+h) :
    ED (x.drop i) (x.drop j) ≤ h := by
  rcases le_total i j with e|e
  · rw [ED_swap]
    have u := subseq_cost (List.drop_sublist_drop_left x e)
    simp only [List.length_drop] at u
    omega
  · have u := subseq_cost (List.drop_sublist_drop_left x e)
    simp only [List.length_drop] at u
    omega

theorem ED_four {h : ℕ} (hu : ED u x ≤ h) (hv : ED y v ≤ h) :
    ED u v ≤ ED x y + 2*h := by
  have a := ED_tri u x v
  have b := ED_tri x y v
  omega

theorem piece_eq (x y : List α) (i j : ℕ) :
    piece x y i j = x.length + (y.length:ℝ) -
      2 * ((ED (x.take i) (y.take j) : ℝ) + ED (x.drop i) (y.drop j)) := by
  have h : ((x.take i).length : ℝ) + (x.drop i).length = x.length := by
    exact_mod_cast show (x.take i).length + (x.drop i).length = x.length by
      rw [← List.length_append, List.take_append_drop]
  have g : ((y.take j).length : ℝ) + (y.drop j).length = y.length := by
    exact_mod_cast show (y.take j).length + (y.drop j).length = y.length by
      rw [← List.length_append, List.take_append_drop]
  unfold piece D
  linarith

theorem move_cut (x y : List α) {i j a b h : ℕ} (hi : i ≤ a+h) (ha : a ≤ i+h)
    (hj : j ≤ b+h) (hb : b ≤ j+h) : piece x y i j ≤ piece x y a b + 8*(h:ℝ) := by
  have u : (ED (x.take a) (y.take b):ℝ) ≤ ED (x.take i) (y.take j) + 2*(h:ℝ) := by
    exact_mod_cast ED_four (move_take x ha hi) (move_take y hj hb)
  have v : (ED (x.drop a) (y.drop b):ℝ) ≤ ED (x.drop i) (y.drop j) + 2*(h:ℝ) := by
    exact_mod_cast ED_four (move_drop x ha hi) (move_drop y hj hb)
  rw [piece_eq,piece_eq]
  linarith only [u,v]

end
end Words.BS
