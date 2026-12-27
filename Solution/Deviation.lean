module
public import Solution.Concentration
public import Solution.Grid
public import Solution.Move

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q m n N s t : ℕ}

def delta (q i j : ℕ) (X Y : List (Fin q)) := |D X Y - G q i j|

theorem dev_mean [NeZero q] (hm : m ≤ q*(4*s)) (hd : skewSize m n ≤ 9000*s)
    (ht : s ≤ 16*t^4) : E (delta q m n) m n ≤ 2000*(t:ℝ)^2 := by
  have h := concentration q hm n
  have e : (E (delta q m n) m n)^2 ≤ E (q:=q) (fun x y => (D x y - G q m n)^2) m n := by
    simpa only [delta, sq_abs, E] using mean_sq (fun p : Pair q m n =>
      delta q m n (List.ofFn p.1) (List.ofFn p.2))
  by_cases h0 : t = 0
  · subst t
    have u : s=0 := by simpa using ht
    subst s
    have v : m=0 := by simpa using hm
    subst m
    have w : n=0 := by simpa [skewSize] using hd
    subst n
    simp [E,delta,D_empty,G]
  have h1 : (1:ℝ) ≤ (t:ℝ)^4 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  have a : (skewSize m n:ℝ) ≤ 9000*(s:ℝ) := by exact_mod_cast hd
  have b : (s:ℝ) ≤ 16*(t:ℝ)^4 := by exact_mod_cast ht
  push_cast at h
  have c : (E (delta q m n) m n)^2 ≤ (2000*(t:ℝ)^2)^2 := by
    linarith only [h1,e,h,a,b]
  exact le_of_sq_le_sq c (by positivity)

def fluct (q m n i j : ℕ) (x y : List (Fin q)) :=
  delta q i j (x.take i) (y.take j) +
  delta q (m-i) (n-j) (x.drop i) (y.drop j)

theorem block_fluct (q i j a b : ℕ) [NeZero q] :
    E (fluct q (i+a) (j+b) i j) (i+a) (j+b) =
      E (delta q i j) i j + E (delta q a b) a b := by
  rw [E_split]
  have ht : ∀ {d : ℕ} (x : Draw q d) (y : List (Fin q)),
      (List.ofFn x ++ y).take d = List.ofFn x := by
    intro d x y
    simp
  have hu : ∀ {d : ℕ} (x : Draw q d) (y : List (Fin q)),
      (List.ofFn x ++ y).drop d = y := by
    intro d x y
    simp
  simp only [fluct,ht,hu,Nat.add_sub_cancel_left,expect_add_distrib,Fintype.expect_const,E]

theorem fluct_mean [NeZero q] (h : GridOK m n N s t) (hn : N=q*s) {a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ n) (u : skewSize a b ≤ 9000*s)
    (v : skewSize (m-a) (n-b) ≤ 9000*s) :
    E (fluct q m n a b) m n ≤ 4000*(t:ℝ)^2 := by
  have h0 : m ≤ q*(4*s) := by
    rw [show q*(4*s) = 4*N by rw [hn];ring]
    have := h.total
    omega
  have e := block_fluct q a b (m-a) (n-b)
  rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] at e
  rw [e]
  linarith only [dev_mean (q:=q) (ha.trans h0) u h.large,
    dev_mean (q:=q) ((Nat.sub_le m a).trans h0) v h.large]

def budget (q m n N t : ℕ) (x y : List (Fin q)) :=
  ∑ k ∈ range (8192*t+1), fluct q m n (slotX N t k) (slotY N t k) x y

theorem budget_nn (q m n N t : ℕ) (x y : List (Fin q)) : 0 ≤ budget q m n N t x y :=
  sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem budget_mean [NeZero q] (h : GridOK m n N s t) (hn : N=q*s) :
    E (budget q m n N t) m n ≤ 33000000*(t:ℝ)^3 := by
  unfold E budget
  rw [expect_sum_comm]
  apply le_trans (b:=∑ _k ∈ range (8192*t+1), 4000*(t:ℝ)^2)
  · apply sum_le_sum
    intro k hk
    obtain ⟨a,b,_,u,v⟩ := h.valid (mem_range.mp hk)
    exact fluct_mean h hn a b u v
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  have ht : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast h.pos
  have := mul_le_mul_of_nonneg_right ht (sq_nonneg (t:ℝ))
  linarith only [this,pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 3]

end
end Words.BS
