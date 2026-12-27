module
public import Solution.Signal

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

variable {t : ℕ}

@[simp] theorem shine_nil (t : ℕ) : shine [] t=true := by cases t <;>rfl

theorem shine_initial (w : List Bool) (h : j≤k) :
    shine (w.take k) j = shine w j := by
  induction k generalizing w j with
  | zero => rw [Nat.eq_zero_of_le_zero h];cases w <;>rfl
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b w =>
      cases j with
      | zero => rfl
      | succ j => simp only [List.take_succ_cons,shine,ih _ (Nat.le_of_succ_le_succ h)]

theorem flash_initial (w : List Bool) (h : j≤k) :
    (flash w j).take k=flash (w.take k) j := by
  induction k generalizing w j with
  | zero => simp [flash]
  | succ k ih =>
    cases w with
    | nil => simp [flash]
    | cons b w =>
      cases j with
      | zero =>
        cases b <;>simp [flash,ih _ (Nat.zero_le k)]
      | succ j =>
        have y := Nat.le_of_succ_le_succ h
        simp only [List.take_succ_cons,flash,ih _ y,shine_initial _ y]

theorem shine_strip (w : List Bool) (k t : ℕ) :
    shine w (k+t)=(shine (w.take k) k && shine (w.drop k) t) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b w => simp [Nat.succ_add,shine,ih,Bool.and_assoc]

theorem flash_strip (w : List Bool) (k t : ℕ) :
    (flash w (k+t)).take k =
    if shine (w.drop k) t then flash (w.take k) k else w.take k := by
  induction k generalizing w with
  | zero => simp [flash]
  | succ k ih =>
    cases w with
    | nil => simp [flash]
    | cons b w =>
      cases e : shine (w.drop k) t <;>
        simp [Nat.succ_add,flash,ih,e,shine_strip w k t]

def trail (w : List Bool) : ℝ :=
  ∑ i ∈ range w.length, if shine w (i+1) then (1:ℝ) else 0

theorem trail_nn (w : List Bool) : 0≤trail w := by
  unfold trail; apply sum_nonneg;intros;split <;>norm_num

def contact (k : ℕ) (w : List Bool) : ℝ := if w[k]?.getD false then 1 else 0

theorem trail_step (w : List Bool) (k : ℕ) :
    trail (w.drop k)=contact k w*(1+trail (w.drop (k+1))) := by
  rw [List.drop_add_one_eq_tail_drop]
  have a : contact k w = if (w.drop k).head?.getD false then 1 else 0 := by
    simp [contact]
  rw [a]
  cases w.drop k with
  | nil => simp [trail]
  | cons b v =>
    cases b
    · simp [trail,shine]
    · simp only [trail,List.length_cons,List.tail_cons,List.head?_cons,Option.getD_some,ite_true,one_mul]
      rw [sum_range_succ']
      simp only [shine,Bool.true_and,ite_true,add_comm]
      rfl

def multiplier (w : List Bool) (j : ℕ) : ℝ :=
  if shine w j then 16/9 else 1
def impact (F : List Bool → ℝ) (w : List Bool) (j : ℕ) :=
  multiplier w j * F (flash w j) - F w
def drift (F : List Bool → ℝ) (w : List Bool) :=
  ∑ j ∈ range (w.length+1), impact F w j
def localF (F : List Bool → ℝ) (k : ℕ) (w : List Bool) := F (w.take k)

theorem impact_in (F : List Bool → ℝ) (w : List Bool) (h : j≤k) :
    impact (localF F k) w j=impact F (w.take k) j := by
  simp only [impact,localF,multiplier,flash_initial _ h,shine_initial _ h]

theorem impact_out (F : List Bool → ℝ) (w : List Bool) (k i : ℕ) :
    impact (localF F k) w (k+(i+1)) =
      (if shine (w.drop k) (i+1) then (1:ℝ) else 0) * impact F (w.take k) k := by
  cases e : shine (w.drop k) (i+1) <;>
    simp [impact,localF,multiplier,flash_strip w k (i+1),shine_strip w k (i+1),e]


theorem drift_strip (f : List Bool → ℝ) (w : List Bool) (m : ℕ) :
    drift (localF f m) w = drift f (w.take m) + trail (w.drop m) * impact f (w.take m) m := by
  unfold drift trail
  rw [List.length_take,List.length_drop,Finset.sum_mul]
  by_cases h : m ≤ w.length
  · rw [min_eq_left h]
    conv_lhs => rw [show w.length + 1 = m+1+(w.length-m) by omega, sum_range_add]
    congr 1
    · apply sum_congr rfl;intro j hj;exact impact_in f w (Nat.lt_succ_iff.mp (mem_range.mp hj))
    · apply sum_congr rfl;intro j _
      rw [show m+1+j=m+(j+1) by omega,impact_out]
  · rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le (by omega : w.length ≤ m),range_zero,
        sum_empty,add_zero]
    apply sum_congr rfl;intro j hj
    exact impact_in f w (le_trans (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by omega))

theorem contact_initial (w : List Bool) (k : ℕ) :
    contact k (w.take (k+1)) = contact k w := by
  simp [contact]

end
end Words.BS.Interval
