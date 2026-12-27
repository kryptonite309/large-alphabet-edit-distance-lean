module
public import Solution.Draws

@[expose] public section

namespace Words
namespace BS
noncomputable section
set_option autoImplicit false
variable {α : Type}

/-- One nontrivial edit after an arbitrary unchanged prefix. -/
inductive One : List α → List α → Prop
  | delete (a : α) (x) : One (a::x) x
  | insert (a : α) (x) : One x (a::x)
  | subst (a b : α) (x) (h : a ≠ b) : One (a::x) (b::x)
  | later (a : α) {x y} (h : One x y) : One (a::x) (a::y)

/-- Successive edits may act anywhere, including on an inserted symbol. -/
inductive Script : List α → List α → ℕ → Prop
  | nil (x) : Script x x 0
  | step {x y z k} (h : Script x y k) (e : One y z) : Script x z (k+1)

inductive Path : List α → List α → ℕ → Prop
  | nil : Path [] [] 0
  | del (a : α) {x y k} (h : Path x y k) : Path (a::x) y (k+1)
  | ins (b : α) {x y k} (h : Path x y k) : Path x (b::y) (k+1)
  | keep (a : α) {x y k} (h : Path x y k) : Path (a::x) (a::y) k
  | change (a b : α) {x y k} (d : a ≠ b) (h : Path x y k) : Path (a::x) (b::y) (k+1)

variable {x y z u v : List α} {k l : ℕ}

theorem Script.prefix (h : Script x y k) (a : α) : Script (a::x) (a::y) k := by
  induction h with
  | nil => exact .nil _
  | step _ e ih => exact .step ih (.later _ e)

theorem Path.toScript (h : Path x y k) : Script x y k := by
  induction h with
  | nil => exact .nil _
  | del a _ ih => exact .step (ih.prefix a) (.delete a _)
  | ins b _ ih => exact .step ih (.insert b _)
  | keep a _ ih => exact ih.prefix a
  | change a b d _ ih => exact .step (ih.prefix a) (.subst a b _ d)

theorem Path.ident (x : List α) : Path x x 0 := by
  induction x with
  | nil => exact .nil
  | cons a _ ih => exact .keep a ih

theorem Path.next (h : Path x y k) (e : One y z) :
    ∃ m ≤ k+1, Path x z m := by
  induction h generalizing z with
  | nil =>
    cases e with
    | insert a => exact ⟨1,le_rfl,.ins a .nil⟩
  | del a _ ih =>
    obtain ⟨m,b,g⟩ := ih e
    exact ⟨_,Nat.succ_le_succ b,.del a g⟩
  | ins b d ih =>
    cases e with
    | delete => exact ⟨_,by omega,d⟩
    | insert a => exact ⟨_,le_rfl,.ins a (.ins b d)⟩
    | subst _ c _ _ => exact ⟨_,Nat.le_succ _,.ins c d⟩
    | later _ e =>
      obtain ⟨m,f,g⟩ := ih e
      exact ⟨_,Nat.succ_le_succ f,.ins b g⟩
  | keep a d ih =>
    cases e with
    | delete => exact ⟨_,le_rfl,.del a d⟩
    | insert b => exact ⟨_,le_rfl,.ins b (.keep a d)⟩
    | subst _ b _ ne => exact ⟨_,le_rfl,.change a b ne d⟩
    | later _ e =>
      obtain ⟨m,f,g⟩ := ih e
      exact ⟨_,f,.keep a g⟩
  | change a b ne d ih =>
    cases e with
    | delete => exact ⟨_,Nat.le_succ _,.del a d⟩
    | insert c => exact ⟨_,le_rfl,.ins c (.change a b ne d)⟩
    | subst _ c _ _ =>
      by_cases h : a = c
      · subst c
        exact ⟨_,by omega,.keep a d⟩
      · exact ⟨_,Nat.le_succ _,.change a c h d⟩
    | later _ e =>
      obtain ⟨m,f,g⟩ := ih e
      exact ⟨_,Nat.succ_le_succ f,.change a b ne g⟩

theorem Script.toPath (h : Script x y k) : ∃ m ≤ k, Path x y m := by
  induction h with
  | nil => exact ⟨_,le_rfl,.ident _⟩
  | step _ e ih =>
    obtain ⟨m,b,p⟩ := ih
    obtain ⟨l,f,r⟩ := p.next e
    exact ⟨l,le_trans f (Nat.succ_le_succ b),r⟩

theorem Path.append (s : Path x y k) (p : Path u v l) :
    Path (x++u) (y++v) (k+l) := by
  induction s with
  | nil => simpa only [List.nil_append,Nat.zero_add] using p
  | del a _ ih => rw [Nat.succ_add]; exact .del a ih
  | ins a _ ih => rw [Nat.succ_add]; exact .ins a ih
  | keep a _ ih => exact .keep a ih
  | change a b d _ ih => rw [Nat.succ_add]; exact .change a b d ih

theorem exists_path (x y : List α) : ∃ k, Path x y k := by
  induction x with
  | nil =>
    induction y with
    | nil => exact ⟨_,.nil⟩
    | cons a _ ih => obtain ⟨k,b⟩ := ih; exact ⟨_,.ins a b⟩
  | cons a _ ih => obtain ⟨k,b⟩ := ih; exact ⟨_,.del a b⟩

def ED (x y : List α) := sInf {k | Script x y k}

theorem best (x y : List α) : Script x y (ED x y) := by
  obtain ⟨k,p⟩ := exists_path x y
  exact Nat.sInf_mem (s := {k | Script x y k}) ⟨k,p.toScript⟩

theorem Path.minimal (h : Path x y k) : ED x y ≤ k :=
  Nat.sInf_le (s := {k | Script x y k}) h.toScript

theorem optimal (x y : List α) : Path x y (ED x y) := by
  obtain ⟨m,g,h⟩ := (best x y).toPath
  rwa [le_antisymm h.minimal g]

theorem ED_append (x y u v : List α) :
    ED (x++u) (y++v) ≤ ED x y + ED u v :=
  ((optimal x y).append (optimal u v)).minimal

def mean (q n : ℕ) := E (q:=q) (fun x y => ↑(ED x y)) n n

def alpha (q : ℕ) : ℝ :=
  sInf ((fun n : ℕ => mean q n / (n : ℝ)) '' Set.Ici 1)

def beta (q : ℕ) : ℝ := q * (1-alpha q)

theorem subadd (q : ℕ) [NeZero q] : Subadditive (mean q) := by
  intro n m
  exact E_subadd (q:=q) (fun x y => ↑(ED x y)) n n m m
    (fun x y u v => by exact_mod_cast ED_append x y u v)

theorem lower (q : ℕ) : BddBelow (Set.range fun n => mean q n / (n:ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (E_nonneg _ _ _ fun _ _ _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg n)

theorem mean_limit (q : ℕ) [NeZero q] :
    Filter.Tendsto (fun n => mean q n / (n:ℝ)) Filter.atTop (nhds (alpha q)) := by
  have h := (subadd q).tendsto_lim (lower q)
  unfold Subadditive.lim at h
  exact h

end
end BS
end Words
