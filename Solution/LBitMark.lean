module
public import Solution.LDigits

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

def arc (i j : ℕ) := min ((i+24-j)%24) ((j+24-i)%24)

theorem pole_field (hj : j<24) (hi : i<24) :
    lane (pole j) i = arc i j := by
  have t : ∀ u v : Fin 24, lane (pole u.val) v.val=arc v.val u.val := by decide +kernel
  exact t ⟨j,hj⟩ ⟨i,hi⟩

theorem pole_cap (hj : j<24) : pole j<radix := by
  have t : ∀ u : Fin 24, pole u.val<radix := by decide +kernel
  exact t ⟨j,hj⟩

theorem arc_le (i j : ℕ) : arc i j≤12 := by
  unfold arc
  omega

def added (x j i : ℕ) : ℕ := if lane x i + arc i j ≤ lane x j then 2 else 0

theorem added_le (x j i : ℕ) : added x j i≤2 := by unfold added; split <;>omega

theorem mask_code {x : ℕ} (hx : x<radix) (fit : x &&& (48*unitRow)=0) (hj : j<24) :
    (((lane x j + 32)*unitRow - pole j - x) &&& (32*unitRow)) =
      16 * pack 24 (added x j) := by
  let v : Digits := fun i => lane x j+32-lane (pole j) i-lane x i
  have bound (i : ℕ) (hi : i<24) : v i<64 := by
    dsimp [v]
    have := narrow fit hj
    omega
  have e : pack 24 v + pole j + x = (lane x j+32)*unitRow := by
    rw [← const_pack,← pack_back (show pole j<64^24 by rw [←radix_pow];exact pole_cap hj)]
    conv_lhs =>
      arg 2
      rw [← pack_back (show x<64^24 by rwa [←radix_pow])]
    rw [← pack_add,← pack_add]
    apply pack_eq
    intro i hi
    dsimp [v];rw [pole_field hj hi]
    have := narrow fit hi
    have := arc_le i j
    omega
  have a := show (lane x j+32)*unitRow-pole j-x=pack 24 v by omega
  rw [a]
  have low : (pack 24 v &&& (32*unitRow))<64^24 :=
    lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  rw [←pack_back low,←pack_mul]
  apply pack_eq
  intro i hi
  rw [lane_and,lane_pack bound hi,lane_const (by decide) hi,(tiny_mask _ (bound _ hi)).1]
  unfold added v
  rw [pole_field hj hi]
  split_ifs <;>omega

theorem added_correct {x : ℕ} (hx : x<radix) (fit : x &&& (48*unitRow)=0)
    (hj : j<24) (hi : i<24) :
    lane (riseCode x j) i=lane x i+added x j i := by
  rw [riseCode,mask_code hx fit hj,Nat.mul_div_cancel_left _ (by decide)]
  conv_lhs =>
    arg 1
    arg 1
    rw [← pack_back (show x<64^24 by rwa [←radix_pow])]
  rw [←pack_add]
  exact lane_pack (fun i h => by have := narrow fit h;have := added_le x j i;omega) hi


theorem spun_add {x b u : ℕ} (hx : x<radix) (fit : x &&& (48*unitRow)=0)
    (hu : u<24) (hb : b≤2) (hi : i<24) :
    lane (spun x u + b*unitRow) i=lane x ((u+i)%24) + b := by
  rw [←const_pack,←pack_back (show spun x u<64^24 by rw [←radix_pow];exact spun_limit _ _),
    ←pack_add]
  have a (j : ℕ) (hj : j<24) : lane (spun x u) j+b<64 := by
    rw [lane_spun hx hu hj]
    have := narrow (i:=(u+j)%24) fit (by omega)
    omega
  rw [lane_pack a hi,lane_spun hx hu hi]

theorem arc_witness (o i j : ℕ) :
    ∃ a : ℤ, a+(j:ℤ) ≡ ↑i [ZMOD (24:ℤ)] ∧
      a.natAbs = arc ((o+i)%24) ((o+j)%24) := by
  let u := (o+i)%24
  let v := (o+j)%24
  have hu : u<24 := by dsimp [u];omega
  have hv : v<24 := by dsimp [v];omega
  by_cases h : (u+24-v)%24≤(v+24-u)%24
  · refine ⟨↑((u+24-v)%24),?_,?_⟩
    · unfold Int.ModEq u v
      omega
    exact (Int.natAbs_natCast _).trans (min_eq_left h).symm
  refine ⟨-↑((v+24-u)%24),?_,?_⟩
  · unfold Int.ModEq u v
    omega
  rw [Int.natAbs_neg,Int.natAbs_natCast]
  exact (min_eq_right (le_of_not_ge h)).symm

end
end Words.BS.Lift
