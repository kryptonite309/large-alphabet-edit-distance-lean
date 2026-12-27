module
public import Solution.BandCount

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

abbrev Test := List ℤ → ℝ

/-- A test changes by at most two per inserted mark. -/
def Mild (f : Test) := ∀ {x y : List ℤ}, x.Sublist y →
    f x ≤ f y ∧ f y - 2*y.length ≤ f x - 2*x.length

def costTest (z : List ℤ) := 2*(z.length:ℝ) - value 0 0 z

theorem value_mild : Mild (value 0 0) :=
  fun h => ⟨value_mono _ _ h,value_shrink _ _ h⟩

theorem cost_mild : Mild costTest := by
  intro a b h
  unfold costTest
  obtain ⟨u,v⟩ := value_mild h
  constructor <;> linarith

variable {f g : Test} {R : ℕ} {p : ℝ}

theorem Mild.bump (h : Mild f) (a : ℤ) (l : List ℤ) :
    0 ≤ f (a::l) - f l ∧ f (a::l) - f l ≤ 2 := by
  obtain ⟨u,v⟩ := h (List.sublist_cons_self a l)
  simp only [List.length_cons,Nat.cast_succ] at v
  constructor <;> linarith

def tick (R : ℕ) (p : ℝ) (f : Test) (z : List ℤ) :=
  (1-(width R:ℝ)*p)*f z + p*(∑ w ∈ range (width R), f (label R w :: z))

def ideal (R : ℕ) (p : ℝ) : ℕ → Test → ℝ
  | 0, f => f []
  | k+1, f => ideal R p k (tick R p f)

theorem tick_inc (R : ℕ) (p : ℝ) (f : Test) (z : List ℤ) :
    tick R p f z = f z + p*(∑ w ∈ range (width R), (f (label R w::z) - f z)) := by
  simp only [tick,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

theorem Mild.tick (h : Mild f) (hp : 0 ≤ p) (hu : (width R:ℝ)*p ≤ 1) :
    Mild (Words.BS.tick R p f) := by
  intro x y e
  have a := h e
  have b := fun i => h (e.cons_cons (label R i))
  unfold Words.BS.tick
  have u : 0 ≤ 1 - (width R:ℝ)*p := sub_nonneg.mpr hu
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left a.1 u)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (b i).1) hp)
  have v : (∑ i ∈ range (width R), f (label R i::y)) ≤
      ∑ i ∈ range (width R), (f (label R i::x) + (2*(y.length:ℝ) - 2*(x.length:ℝ))) := by
    apply sum_le_sum
    intro i _
    have q := (b i).2
    simp only [List.length_cons,Nat.cast_succ] at q
    linarith only [q]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at v
  linarith only [mul_le_mul_of_nonneg_left v hp,mul_le_mul_of_nonneg_left a.2 u]

theorem paired_tick {b : ℝ} (h : ∀ z, f z + g z = 2*z.length + b) (R : ℕ) (p : ℝ)
    (z : List ℤ) :
    tick R p f z + tick R p g z = 2*z.length + (b + 2 * width R * p) := by
  unfold tick
  rw [add_add_add_comm,← mul_add,← mul_add,← sum_add_distrib]
  simp only [h,List.length_cons,Nat.cast_succ,sum_const,card_range,nsmul_eq_mul]
  ring

theorem paired_ideal {b : ℝ} (h : ∀ z, f z + g z = 2*z.length + b) (R : ℕ) (p : ℝ)
    (k : ℕ) :
    ideal R p k f + ideal R p k g = b + 2 * k * width R * p := by
  induction k generalizing f g b with
  | zero => simpa [ideal] using h []
  | succ k ih =>
    rw [ideal,ideal,ih (paired_tick h R p), Nat.cast_succ]
    ring

theorem pair_value (R : ℕ) (p : ℝ) (k : ℕ) :
    ideal R p k (value 0 0) + ideal R p k costTest = 2 * k * width R * p := by
  have h : ∀ z, value 0 0 z + costTest z = 2*z.length + (0:ℝ) := by
    intro z;unfold costTest;ring
  simpa only [zero_add] using paired_ideal h R p k

end
end Words.BS
