module
public import Solution.Cells

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open scoped Classical
variable {q n m R : ℕ}

def width (R : ℕ) := 2*R+1

theorem band_count (m n R : ℕ) : (band m n R).card ≤ m * width R := by
  let f : P → P := fun p => (p.1, p.2+R-p.1)
  have h : (band m n R).card ≤ (range m ×ˢ range (width R)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a,_,b⟩ := band_mem.mp hp
      simp only [mem_coe,mem_product,mem_range,f,width]
      unfold off at b
      omega
    · intro p hp u hu he
      have b := (band_mem.mp hp).2.2
      have c := (band_mem.mp hu).2.2
      unfold off at b c
      simp only [f,Prod.mk.injEq] at he
      exact Prod.ext he.1 (by omega)
  simpa only [card_product,card_range] using h

theorem allHits_mean (q : ℕ) [NeZero q] (s R : ℕ) :
    E (q:=q) (fun x y => ((allHits R x y).card:ℝ)) (q*s) (q*s) ≤ s*(width R:ℝ) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let p := band (q*s) (q*s) R
  have h : E (q:=q) (fun x y => ((allHits R x y).card:ℝ)) (q*s) (q*s) =
      ∑ u ∈ p, E (q:=q) (lamp u) (q*s) (q*s) := by
    unfold E
    simp only [allHits,List.length_ofFn,lamp,yes,← sum_boole,expect_sum_comm]
    rfl
  rw [h]
  have g : (∑ u ∈ p, E (q:=q) (lamp u) (q*s) (q*s)) = ∑ _u ∈ p, 1/(q:ℝ) := by
    apply sum_congr rfl
    intro u hu
    exact one_match q (band_mem.mp hu).1 (band_mem.mp hu).2.1
  rw [g,sum_const,nsmul_eq_mul]
  have j : (p.card:ℝ) ≤ q*(s:ℝ)*(width R:ℝ) := by exact_mod_cast band_count (q*s) (q*s) R
  apply (mul_le_mul_of_nonneg_right j (div_nonneg zero_le_one hq.le)).trans_eq
  field_simp
 

/-- Block coordinates are i from the left interior and w from the offset alphabet. -/
def pool (L R : ℕ) := range (L-2*R) ×ˢ range (width R)

def place (R : ℕ) (u : P) : P := (u.1+R,u.1+u.2)
def label (R w : ℕ) : ℤ := (R:ℤ) - w

theorem place_inj (R : ℕ) : Function.Injective (place R) := by
  intro a b h
  simp only [place, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem place_off (R : ℕ) (u : P) : off (place R u) = label R u.2 := by
  simp [off,place,label]

theorem place_band {u : P} (hu : u ∈ pool n R) : place R u ∈ band n n R := by
  simp only [pool,mem_product,mem_range,width] at hu
  simp only [band_mem,place,off]
  omega

theorem pool_card (n R : ℕ) : (pool n R).card = (n-2*R)*width R := by
  simp [pool]

end
end Words.BS
