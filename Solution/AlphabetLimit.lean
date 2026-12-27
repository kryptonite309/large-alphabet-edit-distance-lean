module
public import Solution.Diagonal
public import Solution.ManyBlocks
public import Solution.Parameters

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open Filter
variable {q s t : ℕ}

/-- A single reference value, depending only on the scale s.
    This is not computed by sampling a word or an infinite point process. -/
def benchmark (s : ℕ) :=
  let k := blocks s (96*s)
  ideal (96*s) ((s:ℝ)/k) k (value 0 0)

theorem fixed_comparison (hs : 0 < s) (hq : threshold s (96*s) ≤ q) :
    |G q (q*s) (q*s) - benchmark s| ≤ 5 := by
  have : NeZero q := ⟨(lt_of_lt_of_le (threshold_pos hs _) hq).ne'⟩
  let k := blocks s (96*s)
  let n := q*s/k
  obtain ⟨a,b,c,d,e⟩ := parameter_error hs (k:=k) rfl (n:=n) rfl hq
  have w := word_ideal q n k s (Nat.mul_div_le _ _) rfl a b c d
  exact w.trans (by linarith only [e])

def largeEnough (t : ℕ) := max 10000 (threshold (2*t^4) (96*(2*t^4)))

theorem near (ht : 0 < t) (hq : largeEnough t ≤ q) :
    |beta q - benchmark (2*t^4) / (2*((2*t^4:ℕ):ℝ))| ≤ 32000003/(t:ℝ) := by
  let s := 2*t^4
  have a : 10000 ≤ q := (le_max_left _ _).trans hq
  have b : threshold s (96*s) ≤ q := (le_max_right _ _).trans hq
  have hs : 0 < s := by unfold s; positivity
  have h : (0:ℝ)<t := by exact_mod_cast ht
  have u : (0:ℝ)<s := by exact_mod_cast hs
  have v : (t:ℝ) ≤ s := by
    exact_mod_cast (show t ≤ s by
      have := Nat.le_self_pow (by decide : 4≠0) t
      unfold s
      omega)
  have d : |finite q s - benchmark s / (2*(s:ℝ))| ≤ 3/(t:ℝ) := by
    rw [finite,← sub_div,abs_div,abs_of_pos (show (0:ℝ)<2*s by positivity)]
    apply (div_le_div_of_nonneg_right (fixed_comparison hs b) (by positivity : (0:ℝ) ≤ 2*s)).trans
    rw [div_le_div_iff₀ (by positivity) h]
    linarith only [v,u]
  obtain ⟨f,g⟩ := uniform_length a ht
  change finite q s ≤ beta q at f
  change beta q ≤ finite q s + 32000000/(t:ℝ) at g
  change |beta q - benchmark s / (2*(s:ℝ))| ≤ _
  have e := abs_sub_le (beta q) (finite q s) (benchmark s / (2*(s:ℝ)))
  rw [abs_of_nonneg (sub_nonneg.mpr f)] at e
  have z : (32000003:ℝ)/t = 32000000/t + 3/t := by ring
  linarith only [e,d,g,z]

theorem beta_cauchy : CauchySeq beta := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨t,ht⟩ := exists_nat_gt (64000006/ε)
  have ht' : (0:ℝ)<t := lt_trans (by positivity) ht
  have t0 : 0<t := by exact_mod_cast ht'
  have small : (64000006:ℝ)/t < ε := by
    rw [div_lt_iff₀ ht',mul_comm]
    exact (div_lt_iff₀ he).mp ht
  refine ⟨largeEnough t,?_⟩
  intro q hq r hr
  let z := benchmark (2*t^4) / (2*((2*t^4:ℕ):ℝ))
  have tri := abs_sub_le (beta q) z (beta r)
  rw [abs_sub_comm z (beta r)] at tri
  rw [Real.dist_eq]
  have eq : (64000006:ℝ)/t = 32000003/t + 32000003/t := by ring
  have d : |beta q-z| ≤ 32000003/(t:ℝ) := near t0 hq
  have f : |beta r-z| ≤ 32000003/(t:ℝ) := near t0 hr
  linarith only [tri,d,f,small,eq]

theorem beta_limit : ∃ κ : ℝ, 1 ≤ κ ∧ Tendsto beta atTop (nhds κ) := by
  obtain ⟨κ,c⟩ := cauchySeq_tendsto_of_complete beta_cauchy
  refine ⟨κ,ge_of_tendsto c ?_,c⟩
  filter_upwards [eventually_gt_atTop 0] with q hq
  have : NeZero q := ⟨hq.ne'⟩
  exact beta_ge q

/-- Unit-cost Levenshtein distance. Both words run independently over
    every word of length n on Fin q. Length tends to infinity first. -/
theorem bilardi_schimd :
    ∃ a : ℕ → ℝ, (∀ q : ℕ, 2 ≤ q →
      Tendsto (fun n : ℕ =>
        ((∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
          (ED (List.ofFn x) (List.ofFn y):ℝ)) / (q:ℝ)^(n+n)) / n)
        atTop (nhds (a q))) ∧
    ∃ κ : ℝ, 1 ≤ κ ∧ Tendsto (fun q : ℕ => q * (1 - a q)) atTop (nhds κ) := by
  refine ⟨alpha,?_,beta_limit⟩
  intro q hq
  have : NeZero q := ⟨by omega⟩
  have h := mean_limit q
  simp only [mean,E_eq] at h
  exact h

end
end Words.BS
