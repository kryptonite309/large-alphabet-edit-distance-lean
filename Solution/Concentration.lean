module
public import Solution.MassTail
public import Solution.Replacement

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q : ℕ} {X Y : List (Fin q)}

def G (q m n : ℕ) : ℝ := E (q:=q) D m n

theorem G_sym (q m n : ℕ) : G q m n = G q n m := by
  rw [G,G,E_target,E_target,expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => D_swap _ _

theorem G_add (q : ℕ) [NeZero q] (a b c d : ℕ) :
    G q a b + G q c d ≤ G q (a+c) (b+d) := by
  unfold G
  rw [E_split]
  apply le_trans (b := 𝔼 u : Pair q a b, 𝔼 v : Pair q c d,
    (D (List.ofFn u.1) (List.ofFn u.2) + D (List.ofFn v.1) (List.ofFn v.2)))
  · simp only [expect_add_distrib, Fintype.expect_const, E, le_refl]
  exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => D_append _ _ _ _

theorem G_balance (q : ℕ) [NeZero q] (n : ℕ) : 0 ≤ G q n n := by
  apply E_nonneg
  intro x y hx hy
  simpa [hx,hy,skewSize] using D_min x y

theorem G_cost (q : ℕ) [NeZero q] {m s : ℕ} (h : m ≤ q*s) (n : ℕ) :
    3 * G q m n + skewSize m n ≤ 96 * (s:ℝ) + 2 := by
  have u := E_le (q:=q) (fun x y => 3 * D x y + skewSize m n)
    (fun x y => 96 * (s:ℝ) + 2 * W s x y) m n (fun x y hx hy => by
      simpa only [hx,hy] using D_charge s x y)
  unfold E at u
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at u
  have v := W_mean q h n
  unfold G E
  unfold E at v
  linarith only [u,v]

theorem variation_total [NeZero q] (s : ℕ) (X Y : List (Fin q)) :
    variation X (fun x => D x Y) + variation Y (fun y => D X y) ≤
      8 * (48 * (s:ℝ) + skewSize X.length Y.length + W s X Y) := by
  obtain ⟨r,g,p,e⟩ := winner X Y
  have a : variation X (fun x => D x Y) ≤ 4 * (r:ℝ) := by
    apply expect_le univ_nonempty
    intro b _
    simpa only [e] using p.stable b
  have b : variation Y (fun y => D X y) ≤ 4 * (r:ℝ) := by
    rw [show (fun y => D X y) = fun y => D y X from funext (D_swap X)]
    apply expect_le univ_nonempty
    intro c _
    have h := p.flip.stable c
    rw [e,D_swap X] at h
    exact h
  linarith only [a,b,p.winner_size e s]

theorem rectangle_variance (q : ℕ) [NeZero q] (m n : ℕ) :
    spread (fun p : Pair q m n => D (List.ofFn p.1) (List.ofFn p.2)) ≤
    E (q:=q) (fun x y => variation x (fun u => D u y) + variation y (fun v => D x v)) m n := by
  change E (q:=q) (fun x y => (D x y)^2) m n - (E (q:=q) D m n)^2 ≤ _
  rw [E_target, E_target,E_target]
  apply (tensor (fun y : Draw q n => fun x : Draw q m => D (List.ofFn x) (List.ofFn y))).trans
  simp only [expect_add_distrib]
  apply add_le_add
  · exact expect_le_expect fun y _ => word_variance m (fun x => D x (List.ofFn y))
  rw [expect_comm]
  exact expect_le_expect fun x _ => word_variance n (fun y => D (List.ofFn x) y)

theorem concentration (q : ℕ) [NeZero q] {m s : ℕ} (h : m ≤ q*s) (n : ℕ) :
    E (q:=q) (fun x y => (D x y - G q m n)^2) m n ≤
      8 * (48 * (s:ℝ) + skewSize m n + 1) := by
  have t := rectangle_variance q m n
  rw [spread_eq] at t
  apply t.trans
  apply le_trans (b := E (q:=q) (fun x y => 8 * (48 * (s:ℝ) + skewSize m n + W s x y)) m n)
  · apply E_le
    intro x y hx hy
    simpa only [hx,hy] using variation_total s x y
  have w := W_mean q h n
  unfold E at w ⊢
  simp only [← mul_expect, expect_add_distrib,Fintype.expect_const]
  linarith only [w]

end
end Words.BS
