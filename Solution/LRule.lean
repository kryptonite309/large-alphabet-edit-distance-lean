module
public import Solution.LBitMark
public import Solution.LCollect

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

structure Book where
  M : ℕ → ℕ
  T : ℕ → ℕ
  verified : ∀ i<112720, rowOK M T i=true
  first : ∀ i<24, lane (rowH (M 0)) ((12+i)%24)=12-arc i 0

theorem events_ok (M : ℕ → ℕ) (x E : ℕ) (h : (events M x E n).1=true) (hj : j<n) :
    stepValid M x j (ticket E j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [events,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|e
    · exact h.2
    exact ih h.1 e

theorem events_paid (M : ℕ → ℕ) (x E n : ℕ) :
    ((events M x E n).2:ℝ) = ∑ i ∈ range n, (paid M (ticket E i):ℝ) := by
  induction n with
  | zero => simp [events]
  | succ n ih => simp only [events,sum_range_succ,Nat.cast_add,ih]

namespace Book
variable (A : Book)

def shape (i : ℕ) := rowH (A.M i)
def cash (i : ℕ) := rowVal (A.M i)
def event (i j : ℕ) := ticket (A.T i) j
def go (i j : ℕ) := nextState (A.event i j)
def offset (i j : ℕ) := spin (A.event i j)
def gain (i j : ℕ) := grant (A.event i j)
def level (i j : ℕ) := lane (A.shape i) j

theorem pass (hi : i<112720) :
    A.cash i < 4294967296 ∧ A.shape i &&& (48*unitRow) = 0 ∧
    (events A.M (A.shape i) (A.T i) 24).1=true ∧
    24*A.cash i +1613228796 ≤ (events A.M (A.shape i) (A.T i) 24).2 := by
  have h := A.verified i hi
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem step (hi : i<112720) (hj : j<24) :
    A.go i j<112720 ∧ A.offset i j<24 ∧ A.gain i j≤2 ∧
      spun (A.shape (A.go i j)) (A.offset i j) + A.gain i j*unitRow=riseCode (A.shape i) j := by
  have h := events_ok _ _ _ (A.pass hi).2.2.1 hj
  simp only [stepValid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem local_update (hi : i<112720) (hj : j<24) (hk : k<24) :
    A.level (A.go i j) ((A.offset i j + k)%24) + A.gain i j =
      A.level i k + added (A.shape i) j k := by
  obtain ⟨a,b,c,d⟩ := A.step hi hj
  unfold level
  rw [←spun_add (x:=A.shape (A.go i j)) (row_limit _) (A.pass a).2.1 b c hk,
    d,added_correct (x:=A.shape i) (row_limit _) (A.pass hi).2.1 hj hk]

theorem local_drift (hi : i<112720) :
    1613228796 ≤ ∑ j ∈ range 24,
      (240000000*(A.gain i j:ℝ) + A.cash (A.go i j) - A.cash i) := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (A.pass hi).2.2.2
  simp only [events_paid,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,paid] at h
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  rw [le_sub_iff_add_le,add_comm]
  exact h

end Book

end
end Words.BS.Lift
