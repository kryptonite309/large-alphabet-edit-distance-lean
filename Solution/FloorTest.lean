module
public import Solution.Signal

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

abbrev Bits := List Bool

/-- Structural recursion enables reduction by the kernel for the finite tests. -/
def nfold (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => nfold f n + f n

theorem nfold_real (f : ℕ → ℕ) (n : ℕ) :
    (nfold f n : ℝ)= ∑ i ∈ range n,(f i:ℝ) := by
  induction n with
  | zero => simp [nfold]
  | succ n ih => rw [nfold,Nat.cast_add,ih,sum_range_succ]

def testLower (V : Bits → ℕ) (D B C : ℕ) (w : Bits) : Bool :=
  decide (V w≤B) && decide (C+(w.length+1)*V w ≤
      nfold (fun i => (if shine w i then 2*D else 0)+V (flash w i)) (w.length+1))

def adjust (V : Bits → ℕ) (D : ℕ) (s : State) : ℝ := D*s.1+V s.2

theorem local_lower {V : Bits → ℕ} {D B C : ℕ} {s : State}
    (u : testLower V D B C s.2=true) :
    (C:ℝ) ≤ ∑ i ∈ range (s.2.length+1),
      (adjust V D (shiftBy s.1 s.2 i) - adjust V D s) := by
  simp only [testLower,Bool.and_eq_true,decide_eq_true_eq] at u
  have p := Nat.cast_le (α:=ℝ) |>.mpr u.2
  rw [Nat.cast_add,Nat.cast_mul,nfold_real] at p
  have l (i : ℕ) :
      adjust V D (shiftBy s.1 s.2 i) - adjust V D s =
      ((((if shine s.2 i then 2*D else 0)+V (flash s.2 i):ℕ)):ℝ) - V s.2 := by
    cases a : shine s.2 i <;>simp [adjust,shiftBy,rise,a];ring
  simp_rw [l]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  exact le_sub_iff_add_le.mpr p

theorem put_slim (s : State) (R i : ℕ) :
    putAt 0 (label R i) s =
    if i<R then s else if i<R+(s.2.length+1) then shiftBy s.1 s.2 (i-R) else s := by
  unfold putAt inside label
  split_ifs <;> try omega
  all_goals try rfl
  rw [show ((0:ℤ)-(↑R-↑i)).toNat=i-R by omega]

theorem sum_interval (F : State → ℝ) (s : State) (hu : s.2.length≤R) :
    ∑ i ∈ range (width R), (F (putAt 0 (label R i) s)-F s) =
      ∑ i ∈ range (s.2.length+1),(F (shiftBy s.1 s.2 i)-F s) := by
  rw [show width R = R+(s.2.length+1)+(R-s.2.length) by unfold width;omega]
  rw [sum_range_add,sum_range_add]
  have l : ∑ i ∈ range R, (F (putAt 0 (label R i) s)-F s)=0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [put_slim,ite_eq_left (mem_range.mp hi),sub_self]
  rw [l,zero_add]
  have r : ∑ i ∈ range (R-s.2.length), (F (putAt 0 (label R (R+(s.2.length+1)+i)) s)-F s)=0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [put_slim,ite_eq_right (by omega),ite_eq_right (by omega),sub_self]
  rw [r,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have e := mem_range.mp hi
  rw [put_slim,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]


def LowerCert (V : Bits → ℕ) (k D B C : ℕ) : Prop :=
  ∀ w, w.length=k → testLower V D B C w=true

theorem from_lower {V : Bits → ℕ} {D B C : ℕ} (l : LowerCert V k D B C)
    (hk : k≤R) {p : ℝ} (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (t : ℕ) :
    (t:ℝ)*p*C ≤ D*ideal R p t (value 0 0) + B := by
  let w := List.replicate k false
  let f : Test := fun z => adjust V D (run 0 w z)
  have sz (z : List ℤ) : (run 0 w z).2.length=k := by simp [w]
  have u : ∀ z,legal R z → (C:ℝ) ≤ ∑ i ∈ range (width R), (f (label R i::z)-f z) := by
    intro z _
    simp only [f,run]
    rw [sum_interval _ _ ((sz z).le.trans hk)]
    exact local_lower (l _ (sz z))
  have g : ∀ z,legal R z → f z≤(D:ℝ)*value 0 0 z + B := by
    intro z _
    have e := l _ (sz z)
    simp only [testLower,Bool.and_eq_true,decide_eq_true_eq] at e
    exact add_le_add (mul_le_mul_of_nonneg_left (slim_value _ z) (Nat.cast_nonneg _))
        (Nat.cast_le.mpr e.1)
  have y := (drift_low hp hw u t).trans (ideal_mono hp hw t g)
  rw [ideal_add,ideal_const,ideal_mul] at y
  have f0 : 0≤f [] := by simp [f,adjust,run,fee]
  exact le_trans (le_add_of_nonneg_left f0) y

end
end Words.BS.Interval
