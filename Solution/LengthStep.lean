module
public import Solution.Deviation

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q m n N s t : ℕ} {B : ℝ}

/-- Simultaneous bound for all deterministic rectangles of fixed total length. -/
def Cover (q N : ℕ) (B : ℝ) := ∀ a b : ℕ, a+b = 2*N → G q a b ≤ B

theorem Cover.nonnegative [NeZero q] (c : Cover q N B) : 0 ≤ B :=
  (G_balance q N).trans (c N N (by omega))

theorem Cover.start (q N : ℕ) [NeZero q] : Cover q N (G q (2*N) (2*N) / 2) := by
  intro a b e
  have u := G_add q a b b a
  rw [show b+a = 2*N by omega,e,G_sym q b a] at u
  linarith

theorem Cover.site (c : Cover q N B) (h : GridOK m n N s t)
    (x y : List (Fin q)) {k : ℕ} (hk : k < 8192*t+1) :
    piece x y (slotX N t k) (slotY N t k) ≤ 2*B + budget q m n N t x y := by
  have u := single_le_sum (f:=fun j => fluct q m n (slotX N t j) (slotY N t j) x y)
    (s:=range (8192*t+1)) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mem_range.mpr hk)
  obtain ⟨a,b,e,_,_⟩ := h.valid hk
  have e' : m - slotX N t k + (n - slotY N t k) = 2*N := by
    have := h.total
    omega
  have l := c _ _ e
  have r := c _ _ e'
  let i := slotX N t k
  let j := slotY N t k
  have v := le_abs_self (D (x.take i) (y.take j) - G q i j)
  have w := le_abs_self (D (x.drop i) (y.drop j) - G q (m-i) (n-j))
  unfold piece budget
  unfold fluct delta at u ⊢
  unfold i j at v w
  linarith only [u,l,r,v,w]

theorem Cover.sample [NeZero q] (c : Cover q N B) (h : GridOK m n N s t)
    (x y : List (Fin q)) (hx : x.length = m) (hy : y.length = n) :
    D x y ≤ 2*B + budget q m n N t x y + W (4*s) x y + 8*(t:ℝ)^3 + 4 := by
  obtain ⟨r,g,p,e⟩ := winner x y
  rcases p.cut_or_small (4*s) with hg|hg
  · have tot := h.total
    obtain ⟨i,j,_,_,he,hb,v⟩ := p.cut (2*N) (by omega)
    obtain ⟨k,hk,a,b,u,w⟩ := h.snap he (by omega)
    have r' := move_cut x y a b u w
    rw [Nat.cast_pow] at r'
    linarith only [r', v, c.site h x y hk, e, W_nn (4*s) x y]
  · linarith only [c.nonnegative, budget_nn q m n N t x y, e,hg,
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 3]

theorem Cover.step [NeZero q] (hq : 10000 ≤ q) (ht : 0 < t) (hl : t^4 ≤ s)
    (hu : s ≤ 16*t^4) (c : Cover q (q*s) B) :
    Cover q (q*(2*s)) (2*B + 34000000*(t:ℝ)^3) := by
  intro a b hab
  have h1 : 1 ≤ s := lt_of_lt_of_le (Nat.pow_pos ht) hl
  have hn : a+b=4*(q*s) := hab.trans (by ring)
  have hm : a ≤ q*(4*s) := by rw [show q*(4*s) = 4*(q*s) by ring];omega
  have h3 : (1:ℝ) ≤ (t:ℝ)^3 := one_le_pow₀ (by exact_mod_cast ht)
  by_cases hg : 0 ≤ G q a b
  · have h := G_cost q hm b
    push_cast at h
    have hc : skewSize a b ≤ 386*s := by
      have hs : (1:ℝ) ≤ s := by exact_mod_cast h1
      have v : (skewSize a b:ℝ) ≤ 386*(s:ℝ) := by linarith
      exact_mod_cast v
    have ok : GridOK a b (q*s) s t := ⟨hn,hc,hl,hu,Nat.mul_le_mul_right s hq,ht⟩
    have ub := budget_mean (q:=q) ok rfl
    have w := W_mean q hm b
    have u := E_le (q:=q) D (fun x y => 2*B + budget q a b (q*s) t x y +
      W (4*s) x y + 8*(t:ℝ)^3 + 4) a b (c.sample ok)
    unfold E at u ub w
    simp only [expect_add_distrib,Fintype.expect_const] at u
    unfold G E
    linarith only [h3,ub,w,u]
  · linarith only [c.nonnegative,h3,hg]

end
end Words.BS
