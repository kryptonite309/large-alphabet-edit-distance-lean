module
public import Solution.Contour

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

abbrev State := ℝ × List Bool

def shiftBy (h : ℝ) (w : List Bool) (j : ℕ) : State :=
  (h+rise w j, flash w j)

def inside (a e : ℤ) (w : List Bool) := a-e≥0 ∧ a-e≤(w.length:ℤ)

instance (a e : ℤ) (w : List Bool) : Decidable (inside a e w) := by
  unfold inside;infer_instance

def putAt (a e : ℤ) (s : State) : State :=
  if inside a e s.2 then shiftBy s.1 s.2 (a-e).toNat else s

def run (a : ℤ) (w : List Bool) : List ℤ → State
  | [] => (-fee a 0, w)
  | e::z => putAt a e (run a w z)

@[simp] theorem put_length (a e : ℤ) (s : State) :
    (putAt a e s).2.length=s.2.length := by unfold putAt;split <;>simp [shiftBy]

@[simp] theorem run_length (a : ℤ) (w : List Bool) (z : List ℤ) :
    (run a w z).2.length=w.length := by induction z <;>simp [run, *]

def height (s : State) (i : ℕ) := s.1+alt s.2 i

theorem height_mark {s : State} (hi : i≤s.2.length) (hj : j≤s.2.length) :
    height (shiftBy s.1 s.2 j) i =
    max (height s i) (2-span i j+height s j) := by
  simp only [height,shiftBy,add_assoc,flash_rec hi hj,←max_add_add_left]
  congr 1;ring

theorem put_score {a e : ℤ} {s : State} (hi : i≤s.2.length) (he : inside a e s.2) :
    height (putAt a e s) i =
    max (height s i) (2-fee (a-i) e + height s (a-e).toNat) := by
  unfold putAt
  have g : (a-e).toNat ≤ s.2.length := by unfold inside at he;omega
  have u : span i (a-e).toNat=fee (a-i) e := by
    unfold span fee
    congr 1
    unfold inside at he
    omega
  rw [ite_eq_left he,height_mark hi g,u]

def cone (a : ℤ) (w : List Bool) : Prop :=
  ∀ i, i≤w.length → -fee a 0+alt w i= -fee (a-i) 0

def restrictTo (a : ℤ) (w : List Bool) (z : List ℤ) :=
  z.filter (fun e => decide (inside a e w))

theorem run_value {a : ℤ} (c : cone a w) (z : List ℤ) (hi : i≤w.length) :
    height (run a w z) i=value 0 (a-i) (restrictTo a w z) := by
  induction z generalizing i with
  | nil => exact c i hi
  | cons e z ih =>
    by_cases g : inside a e w
    · have t : inside a e (run a w z).2 := by simp only [inside,run_length];exact g
      have u : (a-e).toNat ≤ w.length := by unfold inside at g;omega
      have y : a-((a-e).toNat:ℤ)=e := by unfold inside at g;omega
      rw [run,put_score (by simpa using hi) t,ih hi,ih u,y]
      simp [restrictTo,g,value]
    · have t : ¬inside a e (run a w z).2 := by simp only [inside,run_length];exact g
      rw [run,putAt,ite_eq_right t,ih hi]
      simp [restrictTo,g]

def peak (R : ℕ) := List.replicate R true ++ List.replicate R false

theorem alt_flat (b : Bool) (m i : ℕ) (hi : i≤m) :
    alt (List.replicate m b) i=i*grad b := by
  induction i generalizing m with
  | zero => simp [alt]
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ,alt,ih m (by omega)]
      push_cast;ring


theorem prefix_alt (b : Bool) (w : List Bool) (m i : ℕ) :
    alt (List.replicate m b ++ w) i =
      (min i m:ℕ)*grad b + alt w (i-m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    cases i with
    | zero => simp [alt]
    | succ i =>
      rw [List.replicate_succ,List.cons_append,alt,ih,Nat.succ_min_succ,Nat.succ_sub_succ_eq_sub]
      push_cast;ring

theorem slim_cone (k : ℕ) : cone 0 (List.replicate k false) := by
  intro i hi
  rw [alt_flat _ _ _ (by simpa using hi)]
  simp [fee,grad]

theorem peak_cone (R : ℕ) : cone R (peak R) := by
  intro i hi
  simp only [peak,List.length_append,List.length_replicate] at hi
  rw [peak,prefix_alt,alt_flat _ _ _ (by omega)]
  simp only [grad,ite_true,Bool.false_eq_true,ite_false,fee,sub_zero,Int.natAbs_natCast]
  have e : (R:ℝ) + ↑(i-R) = ↑(min i R) + ↑((R:ℤ)-i).natAbs := by
    exact_mod_cast (show R + (i-R)=min i R+((R:ℤ)-i).natAbs by omega)
  linarith only [e]

@[simp] theorem peak_length (R : ℕ) : (peak R).length=2*R := by simp [peak,two_mul]

theorem peak_value (R : ℕ) (z : List ℤ) (hz : ∀ e ∈ z,inside R e (peak R)) :
    height (run R (peak R) z) R=value 0 0 z := by
  have e := run_value (peak_cone R) z (i:=R) (by rw [peak_length];omega)
  rwa [sub_self,show restrictTo R (peak R) z=z from
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (hz x hx))] at e

theorem slim_value (k : ℕ) (z : List ℤ) :
    (run 0 (List.replicate k false) z).1 ≤ value 0 0 z := by
  have e := run_value (slim_cone k) z (Nat.zero_le _)
  simp only [height,alt,add_zero,Nat.cast_zero,sub_zero] at e
  rw [e]
  exact value_mono _ _ (List.filter_sublist)

end
end Words.BS.Interval
