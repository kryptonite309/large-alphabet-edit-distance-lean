module
public import Solution.LRule

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

structure Machine where
  id : ℕ
  origin : ℕ
  shift : ℕ

namespace Book

variable (A : Book) (s : Machine)

def site (s : Machine) (i : ℕ) := (s.origin+i)%24
theorem site_lt (i : ℕ) : site s i<24 := Nat.mod_lt _ (by decide)

def levelAt (s : Machine) (i : ℕ) : ℝ :=
  (s.shift:ℝ) + (A.level s.id (site s i):ℝ) - 12

def advance (j : ℕ) (s : Machine) : Machine :=
  let u := site s j
  ⟨A.go s.id u, A.offset s.id u+s.origin, s.shift + A.gain s.id u⟩

def state : List ℕ → Machine
  | [] => ⟨0,12,0⟩
  | j::z => A.advance j (state z)

theorem legal_id (z : List ℕ) : (A.state z).id<112720 := by
  induction z with
  | nil => rw [state];decide
  | cons j z ih => exact (A.step ih (site_lt (A.state z) j)).1

theorem rise_eq (e : s.id<112720) (j i : ℕ) :
    A.levelAt (A.advance j s) i = A.levelAt s i +
      (added (A.shape s.id) (site s j) (site s i):ℝ) := by
  let u := site s j
  have h : site (A.advance j s) i=(A.offset s.id u + site s i)%24 := by
    dsimp only [site,advance,u]
    rw [add_assoc,Nat.add_mod_mod]
  have w := congrArg (fun a : ℕ => (a:ℝ))
    (A.local_update e (site_lt s j) (site_lt s i))
  simp only [Nat.cast_add] at w
  rw [levelAt,h,levelAt]
  dsimp only [advance,u]
  rw [Nat.cast_add]
  linarith only [w]

theorem no_drop (j : ℕ) (z : List ℕ) (i : ℕ) :
    A.levelAt (A.state z) i ≤ A.levelAt (A.state (j::z)) i := by
  rw [state,rise_eq _ _ (A.legal_id z)]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem level_ceiling (e : s.id<112720) (j i : ℕ) :
    A.levelAt (A.advance j s) i ≤ max (A.levelAt s i)
      (A.levelAt s j + 2 - (arc (site s i) (site s j):ℝ)) := by
  rw [A.rise_eq s e]
  unfold added
  split
  · rename_i h
    have l := (Nat.cast_le (α:=ℝ)).mpr h
    rw [Nat.cast_add] at l
    apply le_trans _ (le_max_right _ _)
    dsimp only [levelAt,level]
    rw [Nat.cast_ofNat]
    linarith only [l]
  rw [Nat.cast_zero,add_zero]
  exact le_max_left _ _

theorem init (hi : i<24) :
    A.levelAt (A.state []) i= -(arc i 0:ℝ) := by
  simp only [state, levelAt, site, level, shape, Nat.cast_zero]
  rw [A.first i hi,Nat.cast_sub (arc_le i 0),Nat.cast_ofNat]
  ring

theorem home (z : List ℕ) : 0≤A.levelAt (A.state z) 0 := by
  induction z with
  | nil => rw [A.init (by decide)];norm_num [arc]
  | cons j z ih => exact ih.trans (A.no_drop j z 0)

def track : Track 24 where
  H z i := A.levelAt (A.state z) i
  base i hi := by
    obtain ⟨a,p,g⟩ := arc_witness 0 i 0
    simp only [zero_add,Nat.mod_eq_of_lt hi,Nat.zero_mod,Nat.cast_zero,add_zero] at p g
    exact ⟨a,p,by rw [A.init hi,g]⟩
  low z _ i _ := by
    unfold levelAt
    rw [Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α:=ℝ) (A.state z).shift,
      Nat.cast_nonneg (α:=ℝ) (A.level (A.state z).id (site (A.state z) i))]
  home z _ := A.home z
  update z _ j i _ _ := by
    obtain ⟨a,p,g⟩ := arc_witness (A.state z).origin i j
    refine ⟨a,p,?_⟩
    rw [g,state]
    exact A.level_ceiling _ (A.legal_id z) j i

end Book

end
end Words.BS.Lift
