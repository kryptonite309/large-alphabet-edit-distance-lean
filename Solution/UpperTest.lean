module
public import Solution.WordTest
public import Solution.UpperDrift

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

def zfold (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => zfold f n + f n

theorem zfold_real (f : ℕ → ℤ) (n : ℕ) :
    (zfold f n : ℝ)= ∑ i ∈ range n,(f i:ℝ) := by
  induction n with
  | zero => simp [zfold]
  | succ n ih => rw [zfold,Int.cast_add,ih,sum_range_succ]

structure Table where
  span : ℕ
  f : Bits → ℤ
  left : Bits → ℤ
  right : Bits → ℤ
  gauge : Bits → ℤ

def wt : Bits → ℤ
  | [] => 0
  | true::_ => 48
  | false::_ => 27

def ledge : Bits → ℤ
  | false::_ => 27
  | _ => 0

def redge (k : ℕ) (x : Bits) : ℤ :=
  if x[k]?.getD false then 36 else 0

theorem wt_real (x : Bits) : (wt x:ℝ)=36*tau x := by
  cases x with
  | nil => simp [wt,tau]
  | cons b v => cases b <;> norm_num [wt,tau]

theorem ledge_real (x : Bits) : (ledge x:ℝ)=36*back x := by
  cases x with
  | nil => simp [ledge,back]
  | cons b v => cases b <;> norm_num [ledge,back]

theorem redge_real (k : ℕ) (x : Bits) : (redge k x:ℝ)=36*contact k x := by
  unfold contact redge;split <;>norm_num

namespace Table
variable (T : Table)

def coeff : Profile where
  span := T.span
  f x := T.f x
  left x := T.left x
  right x := T.right x
  gauge x := T.gauge x

def event (x : Bits) (j : ℕ) : ℤ :=
  (if shine x j then 64 else 36)*T.f (flash x j)-36*T.f x

def test (x : Bits) : Bool :=
  let u := x.take T.span
  let v := x.tail
  let a := ledge x*T.left v
  let b := redge T.span x*T.right u
  let t := wt x
  decide (1≤T.f x) && decide (T.f x≤1000000) &&
  decide (T.gauge u≤0) && decide (0≤T.right u) &&
  decide (T.event x 0+a≤36*T.left u) &&
  (if x.length=T.span+1 then decide (T.event x (T.span+1)+b ≤ t*T.right v) else true) &&
  decide (25*(zfold (T.event x) (x.length+1)+a+b+t*T.gauge v-36*T.gauge u)≤36*57*T.f x)

theorem event_real (x : Bits) (j : ℕ) :
    (T.event x j:ℝ)=36*impact T.coeff.f x j := by
  cases h : shine x j <;>simp [event,impact,multiplier,coeff,h] <;>ring

theorem total_real (x : Bits) :
    (zfold (T.event x) (x.length+1) : ℝ)=36*drift T.coeff.f x := by
  rw [zfold_real,drift,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => T.event_real x i)
end Table


theorem Table.test_sound (T : Table) (x : Bits) (h : T.test x=true) :
    T.coeff.Row x := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨m,M⟩,g⟩,r⟩,a⟩,b⟩,d⟩ := h
  constructor
  · simp only [coeff];exact_mod_cast m
  · simp only [coeff];exact_mod_cast M
  · simp only [coeff];exact_mod_cast g
  · simp only [coeff];exact_mod_cast r
  · have p := Int.cast_le (R:=ℝ) |>.mpr a
    simp only [Int.cast_add,Int.cast_mul,event_real,ledge_real,Int.cast_ofNat] at p
    simp only [coeff] at p ⊢
    linarith only [p]
  · intro he
    change x.length=T.span+1 at he
    rw [ite_eq_left he,decide_eq_true_eq] at b
    have p := Int.cast_le (R:=ℝ) |>.mpr b
    simp only [Int.cast_add,Int.cast_mul,event_real,redge_real,wt_real] at p
    simp only [coeff] at p ⊢
    linarith only [p]
  · have p := Int.cast_le (R:=ℝ) |>.mpr d
    simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,total_real,ledge_real,redge_real,wt_real,
      Int.cast_ofNat] at p
    simp only [coeff,rate] at p ⊢
    linarith only [p]

end
end Words.BS.Interval
