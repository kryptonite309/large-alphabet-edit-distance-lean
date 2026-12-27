module
public import Solution.MassMean

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q : ℕ} {X Y : List (Fin q)}

theorem nat_exp (n : ℕ) : (n:ℝ) ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

theorem Plan.charge (p : Plan X Y r g) (s : ℕ) :
    3 * (r:ℝ) ≤ g + 48 * (s:ℝ) + W s X Y := by
  have e : ((g+48*s : ℕ):ℝ) = g + 48 * (s:ℝ) := by push_cast; rfl
  have f : ((3*r : ℕ):ℝ) = 3 * (r:ℝ) := by push_cast; rfl
  rw [← f, ← e]
  by_cases h : 3*r ≤ g+48*s
  · exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (W_nn s X Y))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  have u := p.mass_zero
  rw [hd, pow_add, pow_add, mul_assoc] at u
  have v := le_of_mul_le_mul_left u (pow_pos (by norm_num) g)
  have b : (2:ℝ)^d ≤ W s X Y :=
    (le_div_iff₀ (pow_pos (by norm_num) _)).mpr (by rw [mul_comm]; exact v)
  rw [hd,Nat.cast_add]
  exact add_le_add_right ((nat_exp d).trans b) _

theorem Plan.winner_size (p : Plan X Y r g) (e : val r g = D X Y) (s : ℕ) :
    (r:ℝ) ≤ 48 * (s:ℝ) + skewSize X.length Y.length + W s X Y := by
  have u := D_min X Y
  unfold val at e
  linarith only [u,e,p.charge s]

theorem Plan.cut_or_small (p : Plan X Y r g) (s : ℕ) :
    g ≤ 96*s ∨ val r g ≤ W s X Y := by
  by_cases h : g ≤ 96*s
  · exact Or.inl h
  right
  have hn : 96 * (s:ℝ) < g := by exact_mod_cast Nat.lt_of_not_ge h
  unfold val
  linarith only [p.charge s,hn,W_nn s X Y]

theorem D_charge (s : ℕ) (X Y : List (Fin q)) :
    3 * D X Y + skewSize X.length Y.length ≤ 96 * (s:ℝ) + 2 * W s X Y := by
  obtain ⟨r,g,p,e⟩ := winner X Y
  have v : skewSize X.length Y.length ≤ g := by
    have := p.skew
    unfold skewSize
    omega
  have h : (skewSize X.length Y.length:ℝ) ≤ g := by exact_mod_cast v
  unfold val at e
  linarith only [p.charge s,e,h]

end
end Words.BS
