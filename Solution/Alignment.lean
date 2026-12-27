module
public import Solution.Edit

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

/-- Twice the reward, so a gap subtracts one and a selected match adds two.
    An unselected diagonal can use arbitrary letters. -/
def D (x y : List α) : ℝ := (x.length : ℝ) + y.length - 2 * ED x y

def val (r g : ℕ) : ℝ := 2 * (r:ℝ) - g

inductive Plan : List α → List α → ℕ → ℕ → Prop
  | nil : Plan [] [] 0 0
  | left (a : α) {x y r g} (h : Plan x y r g) : Plan (a::x) y r (g+1)
  | right (b : α) {x y r g} (h : Plan x y r g) : Plan x (b::y) r (g+1)
  | cross (a b : α) {x y r g} (h : Plan x y r g) : Plan (a::x) (b::y) r g
  | hit (a : α) {x y r g} (h : Plan x y r g) : Plan (a::x) (a::y) (r+1) g

theorem Path.flip (h : Path x y k) : Path y x k := by
  induction h with
  | nil => exact .nil
  | del a _ ih => exact .ins a ih
  | ins a _ ih => exact .del a ih
  | keep a _ ih => exact .keep a ih
  | change a b ne _ ih => exact .change b a ne.symm ih

theorem ED_swap (x y : List α) : ED x y = ED y x :=
  le_antisymm (optimal y x).flip.minimal (optimal x y).flip.minimal

theorem D_swap (x y : List α) : D x y = D y x := by
  unfold D
  rw [ED_swap, add_comm]

theorem D_append (x y u v : List α) :
    D x y + D u v ≤ D (x++u) (y++v) := by
  have h : (ED (x++u) (y++v) : ℝ) ≤ ED x y + (ED u v : ℝ) := by
    exact_mod_cast ED_append x y u v
  simp only [D, List.length_append, Nat.cast_add]
  linarith

theorem D_left (a : α) (x y : List α) : D x y - 1 ≤ D (a::x) y := by
  have h := (Path.del a (optimal x y)).minimal
  have u : (ED (a::x) y : ℝ) ≤ (ED x y : ℝ) + 1 := by exact_mod_cast h
  simp only [D, List.length_cons, Nat.cast_succ]
  linarith

theorem D_right (b : α) (x y : List α) : D x y - 1 ≤ D x (b::y) := by
  rw [D_swap x, D_swap x]
  exact D_left b y x

theorem D_cross (a b : α) (x y : List α) : D x y ≤ D (a::x) (b::y) := by
  have h : ED (a::x) (b::y) ≤ ED x y + 1 := by
    by_cases hab : a=b
    · subst b
      exact (Path.keep a (optimal x y)).minimal.trans (Nat.le_succ _)
    exact (Path.change a b hab (optimal x y)).minimal
  have u : (ED (a::x) (b::y) : ℝ) ≤ (ED x y : ℝ) + 1 := by exact_mod_cast h
  simp only [D, List.length_cons, Nat.cast_succ]
  linarith

theorem D_hit (a : α) (x y : List α) : D x y + 2 ≤ D (a::x) (a::y) := by
  have h : (ED (a::x) (a::y) : ℝ) ≤ ED x y :=
    Nat.cast_le.mpr (Path.keep a (optimal x y)).minimal
  simp only [D, List.length_cons, Nat.cast_succ]
  linarith

theorem Plan.flip (h : Plan x y r g) : Plan y x r g := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih
  | cross a b _ ih => exact .cross b a ih
  | hit a _ ih => exact .hit a ih

theorem Plan.skew (h : Plan x y r g) :
    x.length ≤ y.length + g ∧ y.length ≤ x.length + g := by
  induction h <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem Plan.bound (h : Plan x y r g) : val r g ≤ D x y := by
  induction h with
  | nil => simp [D, val, Nat.eq_zero_of_le_zero Path.nil.minimal]
  | @left a x y r g _ ih =>
    apply le_trans _ (D_left a x y)
    simp only [val, Nat.cast_succ] at *
    linarith
  | @right a x y r g _ ih =>
    apply le_trans _ (D_right a x y)
    simp only [val, Nat.cast_succ] at *
    linarith
  | cross a b _ ih => exact ih.trans (D_cross a b _ _)
  | @hit a x y r g _ ih =>
    apply le_trans _ (D_hit a x y)
    simp only [val, Nat.cast_succ] at *
    linarith

theorem Path.select (h : Path x y k) :
    ∃ r g, Plan x y r g ∧ val r g = (x.length : ℝ) + y.length - 2*k := by
  induction h with
  | nil => exact ⟨0,0,.nil,by simp [val]⟩
  | del a _ ih =>
    obtain ⟨r,g,b,e⟩ := ih
    refine ⟨_,_,.left a b,?_⟩
    simp only [val, List.length_cons, Nat.cast_succ] at *
    linarith
  | ins a _ ih =>
    obtain ⟨r,g,b,e⟩ := ih
    refine ⟨_,_,.right a b,?_⟩
    simp only [val, List.length_cons, Nat.cast_succ] at *
    linarith
  | keep a _ ih =>
    obtain ⟨r,g,b,e⟩ := ih
    refine ⟨_,_,.hit a b,?_⟩
    simp only [val, List.length_cons, Nat.cast_succ] at *
    linarith
  | change a b _ _ ih =>
    obtain ⟨r,g,u,e⟩ := ih
    refine ⟨_,_,.cross a b u,?_⟩
    simp only [val, List.length_cons, Nat.cast_succ] at *
    linarith

theorem winner (x y : List α) : ∃ r g, Plan x y r g ∧ val r g = D x y :=
  (optimal x y).select

def skewSize (a b : ℕ) : ℕ := (a-b)+(b-a)

theorem nohit (x y : List α) : Plan x y 0 (skewSize x.length y.length) := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => exact .nil
    | cons b y ih => simpa [skewSize] using Plan.right b ih
  | cons a x ih =>
    cases y with
    | nil => simpa [skewSize] using Plan.left a (ih [])
    | cons b y => simpa [skewSize] using Plan.cross a b (ih y)

theorem D_min (x y : List α) : -(skewSize x.length y.length : ℝ) ≤ D x y := by
  simpa only [val, Nat.cast_zero, mul_zero, zero_sub] using (nohit x y).bound

end
end Words.BS
