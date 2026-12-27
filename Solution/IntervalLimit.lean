module
public import Solution.EnergyBound
public import Solution.FloorTest
public import Solution.AlphabetLimit

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

open Real
variable {κ : ℝ} {s t : ℕ}

theorem accuracy (h : Tendsto beta atTop (nhds κ)) (ht : 0<t) :
    |κ - benchmark (2*t^4) / (2*((2*t^4:ℕ):ℝ))| ≤ 32000003/(t:ℝ) := by
  apply le_of_tendsto (h.sub tendsto_const_nhds |>.abs)
  filter_upwards [eventually_ge_atTop (largeEnough t)] with q hq
  exact near ht hq

def refValue (t : ℕ) := benchmark (2*t^4) / (2*((2*t^4:ℕ):ℝ))

theorem benchmark_limit (h : Tendsto beta atTop (nhds κ)) :
    Tendsto refValue atTop (nhds κ) := by
  have e : Tendsto (fun t : ℕ => 32000003/(t:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x:=κ)).sub e)
    (by simpa using (tendsto_const_nhds (x:=κ)).add e)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have y := (abs_le.mp (accuracy h ht)).2
    exact sub_le_comm.mp y
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have y := (abs_le.mp (accuracy h ht)).1
    unfold refValue; linarith only [y]

theorem scale_lower {V : Bits → ℕ} {D B C : ℕ} (l : LowerCert V k D B C)
    (hs : 0<s) (hk : k≤96*s) : (s:ℝ)*C ≤ D*benchmark s+B := by
  obtain ⟨_,a,b,c,_⟩ := parameter_error hs (R:=96*s) rfl rfl
    (le_refl (threshold s (96*s)))
  have h := from_lower l hk a b (blocks s (96*s))
  rw [c] at h
  exact h

theorem scale_upper {T : Profile} (h : T.Good) (hs : 0<s) :
    temperature*benchmark s ≤ (s:ℝ)*rate + log ((width (96*s):ℝ)*1000000) := by
  obtain ⟨_,a,b,c,_⟩ := parameter_error hs (R:=96*s) rfl rfl
    (le_refl (threshold s (96*s)))
  have u := from_upper h a b (blocks s (96*s))
  rw [c] at u
  exact u


theorem lower_rate {V : Bits → ℕ} {D B C : ℕ} (l : LowerCert V k D B C)
    (h : Tendsto beta atTop (nhds κ)) : (C:ℝ) ≤ 2*D*κ := by
  have e : Tendsto (fun t : ℕ => B / ((2*t^4:ℕ):ℝ)) atTop (nhds 0) := by
    have y : Tendsto (fun t : ℕ => ((2*t^4:ℕ):ℝ)) atTop atTop := by
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      exact Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by decide : 4≠0)).comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop y
  have f := ((benchmark_limit h).const_mul (2*(D:ℝ))).add e
  rw [add_zero] at f
  apply ge_of_tendsto f
  filter_upwards [eventually_gt_atTop k] with t ht
  let s := 2*t^4
  have u : 0<t := by omega
  have hs : 0<s := by unfold s;positivity
  have ht4 : t≤t^4 := Nat.le_self_pow (by decide) _
  have hk : k≤96*s := by unfold s;omega
  have y := scale_lower l hs hk
  have z : 0<(s:ℝ) := by exact_mod_cast hs
  change (C:ℝ) ≤ 2*D*(benchmark s/(2*s)) + B/(s:ℝ)
  calc
    _ ≤ (D*benchmark s+B)/(s:ℝ) := by rw [le_div_iff₀ z,mul_comm];exact y
    _ = _ := by rw [add_div];field_simp

theorem short_log (ht : 0<t) :
    log ((width (96*(2*t^4)):ℝ)*1000000) ≤ 386000004*(t:ℝ) := by
  have y : (1:ℝ) ≤ t := by exact_mod_cast ht
  have z : (0:ℝ)<t := by positivity
  have l : (1:ℝ)≤(t:ℝ)^4 := one_le_pow₀ y
  have e : (width (96*(2*t^4)):ℝ)*1000000 ≤ 386000000*(t:ℝ)^4 := by
    simp only [width,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith only [l]
  have a := log_le_log (by unfold width;positivity) e
  rw [log_mul (by norm_num : (386000000:ℝ)≠0) (by positivity),log_pow,Nat.cast_ofNat] at a
  linarith only [a,y,log_le_sub_one_of_pos z,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<386000000)]


theorem upper_rate {T : Profile} (u : T.Good)
    (h : Tendsto beta atTop (nhds κ)) : 2*temperature*κ≤rate := by
  have e : Tendsto (fun t : ℕ => 193000002/(t:ℝ)^3) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 3≠0)).comp tendsto_natCast_atTop_atTop)
  have a := (tendsto_const_nhds (x:=rate)).add e
  rw [add_zero] at a
  apply le_of_tendsto_of_tendsto ((benchmark_limit h).const_mul (2*temperature)) a
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs : 0<2*t^4 := by positivity
  have y := (scale_upper u hs).trans (add_le_add le_rfl (short_log ht))
  have b : 0<(t:ℝ) := by positivity
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at y
  simp only [refValue,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  calc
    _ = temperature*benchmark (2*t^4)/(2*(t:ℝ)^4) := by field_simp
    _ ≤ (2*(t:ℝ)^4*rate + 386000004*t)/(2*(t:ℝ)^4) :=
      div_le_div_of_nonneg_right y (by positivity)
    _ = _ := by field_simp;ring

theorem temperature_lb : 1140000/3962708 < temperature := by
  have a := Real.exp_bound (by norm_num : |(1140000:ℝ)/3962708|≤1) (by decide : 0<9)
  rw [← exp_lt_exp,temperature,exp_log (by norm_num : (0:ℝ)<4/3)]
  have e := (abs_le.mp a).2
  norm_num [sum_range_succ,Nat.factorial] at e
  linarith only [e]

end
end Words.BS.Interval
