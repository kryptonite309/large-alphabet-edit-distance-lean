module
public import Solution.Alignment
public import Solution.Spread

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

/-- Sum, over positions, of the squared one-sided losses upon replacing
    the letter at that position by b. The threshold is kept fixed. -/
def drops (b : α) : List α → (List α → ℝ) → ℝ → ℝ
  | [],_,_ => 0
  | a::x,f,t => downside (t - f (b::x)) + drops b x (fun z => f (a::z)) t

theorem drops_le (b : α) (x : List α) {f h : List α → ℝ} {c d : ℝ}
    (u : ∀ z, c - f z ≤ d - h z) : drops b x f c ≤ drops b x h d := by
  induction x generalizing f h with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [drops,drops]
    exact add_le_add (downside_le (u _)) (ih (fun z => u (a::z)))

theorem Plan.stable (p : Plan x y r g) (b : α) :
    drops b x (fun z => D z y) (val r g) ≤ 4*(r:ℝ) := by
  induction p with
  | nil => simp [drops]
  | @left a x y r g p ih =>
    have u : ∀ z, val r (g+1) - D (a::z) y ≤ val r g - D z y := by
      intro z
      simp only [val,Nat.cast_succ]
      linarith only [D_left a z y]
    rw [drops, downside_zero (sub_nonpos.mpr (p.left b).bound), zero_add]
    exact (drops_le b x (h:=fun z => D z y) u).trans ih
  | @right c x y r g _ ih =>
    apply le_trans _ ih
    apply drops_le
    intro z
    simp only [val,Nat.cast_succ]
    linarith only [D_right c z y]
  | @cross a c x y r g p ih =>
    rw [drops, downside_zero (sub_nonpos.mpr (p.cross b c).bound), zero_add]
    apply le_trans _ ih
    exact drops_le b x fun z => sub_le_sub_left (D_cross a c z y) _
  | @hit a x y r g p ih =>
    have u : downside (val (r+1) g - D (b::x) (a::y)) ≤ 4 := by
      have h := (p.cross b a).bound
      have e : val (r+1) g - D (b::x) (a::y) ≤ 2 := by
        simp only [val, Nat.cast_succ] at h ⊢
        linarith
      exact (downside_le e).trans_eq (by norm_num [downside])
    rw [drops,Nat.cast_succ,show 4*((r:ℝ)+1) = 4+4*r by ring]
    apply add_le_add u
    apply le_trans _ ih
    apply drops_le
    intro z
    simp only [val,Nat.cast_succ]
    linarith only [D_hit a z y]

variable {q : ℕ}

def variation (x : List (Fin q)) (f : List (Fin q) → ℝ) :=
  𝔼 b : Fin q, drops b x f (f x)

theorem variation_cons [NeZero q] (x : List (Fin q)) (f : List (Fin q) → ℝ) :
    (𝔼 a : Fin q, variation (a::x) f) =
      spread (fun a => f (a::x)) + (𝔼 a : Fin q, variation x (fun z => f (a::z))) := by
  simp only [variation,drops,expect_add_distrib,spread_pair]

theorem word_variance [NeZero q] (n : ℕ) (f : List (Fin q) → ℝ) :
    spread (fun x : Draw q n => f (List.ofFn x)) ≤ 𝔼 x : Draw q n, variation (List.ofFn x) f := by
  induction n generalizing f with
  | zero => simp [spread,variation,drops]
  | succ n ih =>
    unfold spread
    rw [draw_cons (fun u => (f u)^2),draw_cons f,draw_cons (fun u => variation u f)]
    simp only [variation_cons, expect_add_distrib]
    apply (tensor (fun x : Draw q n => fun a => f (a::List.ofFn x))).trans
    apply add_le_add le_rfl
    rw [expect_comm]
    exact expect_le_expect fun a _ => ih (fun z => f (a::z))

end
end Words.BS
