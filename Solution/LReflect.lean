module
public import Solution.LTrack

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

def future (R : ℕ) (p : ℝ) (m : ℕ) (x : ℤ) := ideal R p m (value 0 x)

theorem stay (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (x : ℤ) (m : ℕ) :
    -(x.natAbs:ℝ) ≤ future R p m x := by
  rw [← ideal_const R p m (-(x.natAbs:ℝ))]
  refine ideal_mono hp hw _ fun _ _ => ?_
  simpa only [value,fee,sub_zero] using value_mono 0 x (List.nil_sublist _)

theorem Track.ceiling (T : Track n) (hn : 0<n) {z : List ℕ} (hz : plays n z) :
    T.H z 0 ≤ 2*(z.length:ℝ) := by
  obtain ⟨d,_,h,_⟩ := T.path hz hn (x:=0) (R:=2*z.length+n) (by simp)
  linarith [Nat.cast_nonneg (α:=ℝ) d.natAbs]

def projected (R n : ℕ) (p : ℝ) (m : ℕ) (x : ℤ) (b : Bool) (z : List ℕ) :=
  ideal R p m (policy R n x b z)

theorem may_ignore (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (n m : ℕ) (x : ℤ)
    (b : Bool) (z : List ℕ) : future R p m x ≤ projected R n p m x b z :=
  ideal_mono hp hw _ fun u _ => expand_ignore _ _ _ _ u

theorem point_pair (T : Track n) (hn : 0<n) (hp : 0≤p) (hw : (width R:ℝ)*p≤1)
    (hr : 0<r) (big : 8≤r*R) (wide : 4*n≤R) (hx : 2*x.natAbs≤R)
    {A : ℝ} (bound : ∀ d : ℤ, A-r*(d:ℝ)^2 ≤ future R p m d)
    {z : List ℕ} (hz : plays n z) :
    2*(A-r*(x:ℝ)^2 + T.H z 0 + (-4*r)*(z.length:ℝ)^2) ≤
      projected R n p m x true z + projected R n p m x false z := by
  by_cases room : x.natAbs+2*z.length+n≤R
  · obtain ⟨d,_,e,u⟩ := T.path hz hn room
    have v (b : Bool) : T.H z 0 + (A-r*((x+turn b d:ℤ):ℝ)^2) ≤
        projected R n p m x b z := by
      refine (add_le_add_right (bound _) _).trans ?_
      unfold future projected
      rw [← ideal_const R p m (T.H z 0),← ideal_add]
      exact ideal_mono hp hw _ fun l _ => u b l
    have a : |(d:ℝ)| ≤ 2*z.length := by
      rw [←Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      linarith [T.home z hz]
    have sq : (d:ℝ)^2 ≤ 4*(z.length:ℝ)^2 := by
      nlinarith only [sq_le_sq.mpr (a.trans (le_abs_self _))]
    have w := add_le_add (v true) (v false)
    simp only [turn,↓reduceIte,Bool.false_eq_true,Int.cast_add,Int.cast_neg] at w
    linarith only [w,mul_le_mul_of_nonneg_left sq hr.le]
  have a : (R:ℝ)≤8*z.length := by exact_mod_cast (show R≤8*z.length by omega)
  have b : 1≤r*z.length := by linarith [mul_le_mul_of_nonneg_left a hr.le]
  have h := T.ceiling hn hz
  have q (b : Bool) := (bound x).trans (may_ignore hp hw n m x b z)
  linarith only [q true,q false,h,mul_le_mul_of_nonneg_right b
    (Nat.cast_nonneg (α:=ℝ) z.length),Nat.cast_nonneg (α:=ℝ) z.length]

end
end Words.BS.Lift
