module
public import Solution.Ideal

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

/-- Edges are read from one end of the interval to the other.
    The score is doubled, so every difference has modulus one. -/
def grad (b : Bool) : ℝ := if b then 1 else -1

def alt : List Bool → ℕ → ℝ
  | _, 0 => 0
  | [], _+1 => 0
  | b::w, i+1 => grad b + alt w i

/-- Whether the left endpoint gains two. -/
def shine : List Bool → ℕ → Bool
  | _, 0 => true
  | [], _+1 => true
  | b::w, j+1 => b && shine w j

/-- Score change after marking vertex j, expressed as the new slope word. -/
def flash : List Bool → ℕ → List Bool
  | [], _ => []
  | false::w, 0 => false::flash w 0
  | true::w, 0 => false::w
  | b::w, j+1 => (b || shine w j)::flash w j

def rise (w : List Bool) (j : ℕ) : ℝ := if shine w j then 2 else 0

@[simp] theorem len_flash (w : List Bool) (j : ℕ) : (flash w j).length=w.length := by
  induction w generalizing j with
  | nil => simp [flash]
  | cons b w ih => cases j <;> cases b <;> simp [flash,ih]

theorem alt_le (w : List Bool) (i : ℕ) : alt w i ≤ i := by
  induction w generalizing i with
  | nil => cases i <;> simp [alt]; positivity
  | cons b w ih =>
    cases i with
    | zero => simp [alt]
    | succ i => cases b <;> simp [alt,grad] <;> linarith [ih i]

theorem alt_ge (hi : i≤w.length) : -(i:ℝ) ≤ alt w i := by
  induction w generalizing i with
  | nil => have : i=0 := by simpa using hi
           simp [this,alt]
  | cons b w ih =>
    cases i with
    | zero => simp [alt]
    | succ i =>
      specialize ih (Nat.le_of_succ_le_succ hi)
      cases b <;>simp [alt,grad] <;>linarith

theorem alt_test (hi : i≤w.length) :
    if shine w i then alt w i = (i:ℝ) else alt w i ≤ (i:ℝ)-2 := by
  induction w generalizing i with
  | nil => have : i=0 := by simpa using hi
           simp [this,alt,shine]
  | cons b w ih =>
    cases i with
    | zero => simp [alt,shine]
    | succ i =>
      specialize ih (Nat.le_of_succ_le_succ hi)
      cases b <;> cases e : shine w i <;> simp [alt,grad,shine,e] at * <;> linarith

theorem first_rise (hj : j≤w.length) :
    rise w j = max 0 (2-(j:ℝ)+alt w j) := by
  have e := alt_test hj
  cases a : shine w j <;> simp [rise,a] at *
  · linarith only [e]
  · rw [e];simp


def span (i j : ℕ) : ℝ := (((i:ℤ)-j).natAbs:ℝ)

theorem flash_rec (hi : i≤w.length) (hj : j≤w.length) :
    rise w j + alt (flash w j) i = max (alt w i) (2-span i j+alt w j) := by
  induction w generalizing i j with
  | nil =>
    have a : i=0 := by simpa using hi
    have b : j=0 := by simpa using hj
    norm_num [a,b,alt,shine,rise,span]
  | cons b w ih =>
    cases i with
    | zero => simpa [alt,span] using first_rise hj
    | succ i =>
      have i0 := Nat.le_of_succ_le_succ hi
      cases j with
      | zero =>
        cases b with
        | false =>
          have e := ih i0 (Nat.zero_le _)
          simp [flash,alt,rise,shine,grad,span] at *
          rw [abs_of_nonneg (by positivity : 0≤(i:ℝ)+1)]
          rw [max_def] at e ⊢
          split_ifs at * <;>linarith
        | true =>
          simp [flash,alt,rise,shine,grad,span]
          rw [abs_of_nonneg (by positivity : 0≤(i:ℝ)+1),max_eq_left] <;> linarith only [alt_ge i0]
      | succ j =>
        have e := ih i0 (Nat.le_of_succ_le_succ hj)
        have a : span (i+1) (j+1)=span i j := by simp [span]
        have c : rise (b::w) (j+1)+grad (b||shine w j) = grad b+rise w j := by
          cases b <;> cases he : shine w j <;> norm_num [grad,rise,shine,he]
        simp only [alt,flash,a]
        rw [←add_assoc,c,add_assoc,e,←max_add_add_left]
        congr 1;ring

end
end Words.BS.Interval
