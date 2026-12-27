module
public import Solution.Alignment
public import Mathlib.Data.List.Sort

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

abbrev P := ℕ × ℕ
def off (p : P) : ℤ := (p.1:ℤ) - p.2
def before (p u : P) := p.1 < u.1 ∧ p.2 < u.2
def hitAt (x y : List α) (p : P) := ∃ a, x[p.1]? = some a ∧ y[p.2]? = some a

instance : Std.Antisymm before where
  antisymm _ _ h g := False.elim (Nat.lt_asymm h.1 g.1)

theorem hitAt.inside {p : P} (h : hitAt x y p) : p.1 < x.length ∧ p.2 < y.length := by
  obtain ⟨a,f,g⟩ := h
  exact ⟨(List.getElem?_eq_some_iff.mp f).choose,(List.getElem?_eq_some_iff.mp g).choose⟩

structure Route (x y : List α) (l : List P) : Prop where
  sorted : l.Pairwise before
  valid : ∀ p ∈ l, hitAt x y p

variable {s t : List P}

theorem Route.distinct (u : Route x y s) : s.Nodup := by
  apply u.sorted.imp
  intro a b h he
  subst b
  exact Nat.lt_irrefl _ h.1

theorem Route.sub {s' : List P} (u : Route x y s) (h : s'.Sublist s) : Route x y s' :=
  ⟨u.sorted.sublist h, fun _ hp => u.valid _ (h.subset hp)⟩

theorem Route.sub_of_subset (u : Route x y s) (v : Route x y t) (h : s ⊆ t) :
    s.Sublist t := List.sublist_of_subperm_of_pairwise (u.distinct.subperm h) u.sorted v.sorted

/-- Real distance between two integer offsets. -/
def fee (d e : ℤ) : ℝ := ((d-e).natAbs:ℝ)

theorem fee_triangle (a b c : ℤ) : fee a c ≤ fee a b + fee b c := by
  unfold fee
  exact_mod_cast (show (a-c).natAbs ≤ (a-b).natAbs + (b-c).natAbs by omega)

theorem fee_self (a : ℤ) : fee a a = 0 := by simp [fee]

def scoreSeq (e : ℤ) : ℤ → List ℤ → ℝ
  | d, [] => -fee d e
  | d, h::l => 2 - fee d h + scoreSeq e h l

theorem score_move (e d u : ℤ) (l : List ℤ) :
    scoreSeq e d l ≤ scoreSeq e u l + fee u d := by
  cases l with
  | nil => rw [scoreSeq,scoreSeq]; linarith only [fee_triangle u d e]
  | cons h l => rw [scoreSeq,scoreSeq]; linarith only [fee_triangle u d h]

/-- Choose a sublist of the offered offsets. -/
def value (e : ℤ) : ℤ → List ℤ → ℝ
  | d, [] => -fee d e
  | d, h::l => max (value e d l) (2 - fee d h + value e h l)

theorem value_best (e d : ℤ) (l : List ℤ) :
    ∃ z, z.Sublist l ∧ scoreSeq e d z = value e d l := by
  induction l generalizing d with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons h l ih =>
    rw [value]
    rcases le_total (value e d l) (2 - fee d h + value e h l) with u|u
    · obtain ⟨z,g,f⟩ := ih h
      exact ⟨h::z,g.cons_cons h,by rw [scoreSeq,f, max_eq_right u]⟩
    · obtain ⟨z,g,f⟩ := ih d
      exact ⟨z,g.cons h,by rw [f,max_eq_left u]⟩

theorem value_max (e d : ℤ) {z l : List ℤ} (s : z.Sublist l) :
    scoreSeq e d z ≤ value e d l := by
  induction s generalizing d with
  | slnil => exact le_rfl
  | cons h s ih => rw [value]; exact (ih d).trans (le_max_left _ _)
  | cons_cons h s ih =>
    rw [scoreSeq,value]
    exact (add_le_add_right (ih h) _).trans (le_max_right _ _)

theorem value_mono (e d : ℤ) {z l : List ℤ} (s : z.Sublist l) :
    value e d z ≤ value e d l := by
  obtain ⟨w,h,f⟩ := value_best e d z
  rw [← f]
  exact value_max e d (h.trans s)

theorem value_move (e d u : ℤ) (l : List ℤ) :
    value e d l ≤ value e u l + fee u d := by
  obtain ⟨w,h,f⟩ := value_best e d l
  rw [← f]
  exact (score_move e d u w).trans (add_le_add_left (value_max e u h) _)

theorem value_shrink (e d : ℤ) {z l : List ℤ} (s : z.Sublist l) :
    value e d l - 2*l.length ≤ value e d z - 2*z.length := by
  induction s generalizing d with
  | slnil => exact le_rfl
  | @cons z l h s ih =>
    rw [value, List.length_cons,Nat.cast_succ]
    have u := value_move e h d l
    rcases le_total (value e d l) (2 - fee d h + value e h l) with v|v
    · rw [max_eq_right v]
      linarith only [u, ih d]
    rw [max_eq_left v]
    linarith only [ih d]
  | @cons_cons z l h s ih =>
    rw [value,value,List.length_cons,List.length_cons,Nat.cast_succ,Nat.cast_succ]
    have u := le_max_left (value e d z) (2 - fee d h + value e h z)
    have v := le_max_right (value e d z) (2 - fee d h + value e h z)
    rcases le_total (value e d l) (2 - fee d h + value e h l) with w|w
    · rw [max_eq_right w]
      linarith only [v,ih h]
    rw [max_eq_left w]
    linarith only [u,ih d]

theorem value_nn (l : List ℤ) : 0 ≤ value 0 0 l := by
  simpa [scoreSeq,fee_self] using value_max 0 0 (List.nil_sublist l)

end
end Words.BS
