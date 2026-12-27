module
public import Solution.LStrong
public import Solution.RangeStatement
public import Solution.StatementBridge
public import Solution.UpperCheck

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

open LargeAlphabet

theorem beta_range {κ : ℝ} (h : Tendsto beta atTop (nhds κ)) :
    3360893325/1000000000 ≤ κ ∧
    κ ≤ 57/(50*Real.log (4/3)) ∧ κ < 3962708/1000000 := by
  have a := circle_lower h
  have b := upper_rate upper_verified h
  unfold rate at b
  have d : 0 < κ := lt_of_lt_of_le (by norm_num) a
  have e := mul_lt_mul_of_pos_right temperature_lb d
  refine ⟨a,?_,by linarith only [b,e]⟩
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
  unfold temperature at b
  linarith only [b]

theorem explicit_interval : InRange (3360893325/1000000000) (3962708/1000000) := by
  obtain ⟨κ,_,h⟩ := beta_limit
  obtain ⟨a,_,b⟩ := beta_range h
  refine ⟨alpha,?_,κ,a,b,h⟩
  intro q hq
  have : NeZero q := ⟨by omega⟩
  have y := mean_limit q
  simp only [mean,E_eq] at y
  simpa only [expectedCost,distance_eq,two_mul] using y

theorem original_range : InRange 3 4 := by
  obtain ⟨a,h,κ,b,c,d⟩ := explicit_interval
  exact ⟨a,h,κ,by linarith only [b],by linarith only [c],d⟩

end
end Words.BS.Lift
