module
public import Solution.LCount
public import Solution.IntervalLimit

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

def Drift (T : Track n) (c B : ℝ) :=
  ∀ k : ℕ, ∀ p : ℝ, 0≤p → (n:ℝ)*p≤1 →
    2*((k:ℝ)*p)*c-B ≤ sim n p k (fun z => T.H z 0)

theorem far_enough (R : ℕ) (hr : 0<r) (big : 8≤r*R) (far : R<2*x.natAbs) :
    (R:ℝ)-r*(x:ℝ)^2 ≤ -(x.natAbs:ℝ) := by
  have a : (R:ℝ) < 2*x.natAbs := by exact_mod_cast far
  have b : 4<r*x.natAbs := by linarith [mul_lt_mul_of_pos_left a hr]
  have z : (x:ℝ)^2=(x.natAbs:ℝ)^2 := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,sq_abs]
  rw [z]
  linarith only [a,mul_le_mul_of_nonneg_right b.le
    (Nat.cast_nonneg (α:=ℝ) x.natAbs),Nat.cast_nonneg (α:=ℝ) x.natAbs]

theorem iterate_blocks (T : Track n) (hn : 0<n) (hp : 0≤p)
    (hw : (width R:ℝ)*p≤1) (hsmall : (n:ℝ)*p≤1)
    (hr : 0<r) (big : 8≤r*R) (wide : 4*n≤R)
    (k h : ℕ) (gain : ℝ)
    (one : gain ≤ sim n p k (fun z => T.H z 0) - 4*r*(k*n*p+((k:ℝ)*n*p)^2))
    (cap : ∀ l : ℕ, l≤h → (l:ℝ)*gain≤R) (x : ℤ) :
    (h:ℝ)*gain - 1/r - r*(x:ℝ)^2 ≤ future R p (h*k) x := by
  induction h generalizing x with
  | zero =>
    refine le_trans ?_ (stay hp hw x _)
    have z : (x:ℝ)^2=(x.natAbs:ℝ)^2 := by
      rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,sq_abs]
    rw [Nat.cast_zero,zero_mul,z]
    apply le_of_mul_le_mul_left _ hr
    rw [mul_sub,mul_sub,mul_one_div_cancel hr.ne']
    nlinarith only [sq_nonneg (r*(x.natAbs:ℝ) - 1/2)]
  | succ h ih =>
    by_cases hx : 2*x.natAbs≤R
    · have e := block_estimate T hn hp hw hsmall hr big wide hx
        (ih fun l a => cap l (by omega)) k
      rw [Nat.succ_mul,Nat.cast_succ]
      linarith only [e,one]
    exact le_trans (by linarith only [cap (h+1) le_rfl,one_div_pos.mpr hr])
      ((far_enough R hr big (lt_of_not_ge hx)).trans (stay hp hw x _))


theorem variance_loss (nt : n≤24) (ht : 0<t) (hp : 0≤p)
    (eq : (k:ℝ)*p=2*(t:ℝ)^2) :
    4*(1/(t:ℝ)^3)*(k*n*p+((k:ℝ)*n*p)^2) ≤ 10000*t := by
  have e : (k:ℝ)*n*p≤48*(t:ℝ)^2 := by
    rw [mul_right_comm,eq]
    linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ)≤24 by exact_mod_cast nt)
      (sq_nonneg (t:ℝ))]
  have f : ((k:ℝ)*n*p)^2≤(48*(t:ℝ)^2)^2 := by gcongr
  have u : 1≤(t:ℝ) := by exact_mod_cast ht
  have y : (t:ℝ)^2≤(t:ℝ)^4 := pow_le_pow_right₀ u (by decide)
  field_simp
  linarith only [e,f,y,show 0≤(t:ℝ)^4 by positivity]

theorem gain_cap {c B : ℝ} (hc : c≤8) (hb : 0≤B)
    (s : ℕ) (hs : s=2*t^4) (h : m≤t^2) :
    (m:ℝ)*(4*(t:ℝ)^2*c-B-10000*t)≤↑(96*s) := by
  have l : (m:ℝ)≤(t:ℝ)^2 := by exact_mod_cast h
  subst s
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0≤(m:ℝ)*t^2),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right l (sq_nonneg (t:ℝ)),show 0≤(m:ℝ)*t by positivity,
    show 0≤(t:ℝ)^4 by positivity]


theorem track_benchmark (T : Track n) (hn : 0<n) (nt : n≤24)
    {c B : ℝ} (hc : c≤8) (hb : 0≤B) (hd : Drift T c B)
    (ht : 0<t) :
    4*(t:ℝ)^4*c-(B+10001)*(t:ℝ)^3 ≤ benchmark (2*t^4) := by
  let s := 2*t^4
  let R := 96*s
  let k := (2*t^3*width R)^2
  let p : ℝ := (s:ℝ)/blocks s R
  have hs : 0<s := by dsimp [s];positivity
  have u : (1:ℝ)≤t := by exact_mod_cast ht
  have wide : 4*n≤R := by unfold R;omega
  obtain ⟨_,hp,hw,eq,_⟩ := parameter_error hs (R:=R) rfl rfl (le_refl (threshold s R))
  have hs' : (n:ℝ)*p≤1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp) hw
    exact_mod_cast (show n≤width R by unfold width;omega)
  have K : blocks s R=t^2*k := by unfold blocks k s;ring
  have kp : (k:ℝ)*p=2*(t:ℝ)^2 := by
    apply mul_left_cancel₀ (show (t:ℝ)^2≠0 by positivity)
    dsimp only [p]
    rw [←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,← K,eq]
    dsimp only [s]
    push_cast;ring
  have big : (8:ℝ)≤1/(t:ℝ)^3*R := by
    dsimp only [R,s]
    push_cast;field_simp;linarith
  let g := 4*(t:ℝ)^2*c-B-10000*t
  have step : g≤sim n p k (fun z => T.H z 0) -
        4*(1/(t:ℝ)^3)*(k*n*p+((k:ℝ)*n*p)^2) := by
    have e := hd k p hp hs'
    rw [kp] at e
    dsimp only [g]
    linarith only [e,variance_loss nt ht hp kp]
  have w := iterate_blocks T hn hp hw hs' (by positivity) big wide k (t^2) g step
    (fun _ => gain_cap hc hb s rfl) 0
  rw [← K,Nat.cast_pow,Int.cast_zero,one_div_one_div] at w
  refine le_trans ?_ w
  dsimp only [g]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (by decide : 2≤3)) hb]

theorem track_limit (T : Track n) (hn : 0<n) (nt : n≤24)
    {c B κ : ℝ} (hc : c≤8) (hb : 0≤B) (hd : Drift T c B)
    (limit : Tendsto beta atTop (nhds κ)) : c≤κ := by
  have e : Tendsto (fun t : ℕ => (B+10001)/(4*(t:ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have l := (benchmark_limit limit).add e
  rw [add_zero] at l
  apply ge_of_tendsto l
  filter_upwards [eventually_gt_atTop 0] with t ht
  dsimp only [refValue]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp
  linarith only [track_benchmark T hn nt hc hb hd ht]

end
end Words.BS.Lift
