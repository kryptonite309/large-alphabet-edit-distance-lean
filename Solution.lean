module
public import Solution.LFinal

@[expose] public section
open Words Words.BS Words.BS.Interval LargeAlphabet

/-- The numerical theorem, including the intermediate logarithmic bound and the strict comparison with the upper rational endpoint. -/
theorem Words.BS.Lift.paper_interval :
    ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
      Filter.Tendsto (fun n : ℕ => LargeAlphabet.expectedCost q n / n) Filter.atTop (nhds (a q))) ∧
    ∃ κ : ℝ, 3360893325/1000000000 ≤ κ ∧
      κ ≤ 57/(50 * Real.log (4/3)) ∧
      57/(50 * Real.log (4/3)) < 3962708/1000000 ∧
      Filter.Tendsto (fun q : ℕ => q * (1 - a q)) Filter.atTop (nhds κ) := by
  obtain ⟨κ,_,h⟩ := beta_limit
  obtain ⟨a,b,_⟩ := Lift.beta_range h
  have cmp : (57:ℝ)/(50 * Real.log (4/3)) < 3962708/1000000 := by
    have t := temperature_lb
    unfold temperature at t
    rw [div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    linarith only [t]
  refine ⟨alpha,?_,κ,a,b,cmp,h⟩
  intro q hq
  have : NeZero q := ⟨by omega⟩
  have y := mean_limit q
  simp only [mean,E_eq] at y
  simpa only [expectedCost,distance_eq,two_mul] using y
