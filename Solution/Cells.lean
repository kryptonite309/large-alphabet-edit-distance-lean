module
public import Solution.Band
public import Solution.Uniform

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

open scoped Classical
variable {q n m : ℕ}

def exchange (i : Fin m) (p : Draw q m × Fin q) : Draw q m × Fin q :=
  (Function.update p.1 i p.2,p.1 i)

theorem twice (i : Fin m) : Function.Involutive (exchange (q:=q) i) := by
  intro p
  simp [exchange]

def swapCoord (i : Fin m) : Draw q m × Fin q ≃ Draw q m × Fin q :=
  ⟨exchange i,exchange i,twice i,twice i⟩

theorem refresh [NeZero q] (i : Fin m) (f : Draw q m → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 a, f (Function.update x i a) := by
  have h := Fintype.expect_equiv (swapCoord (q:=q) i)
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product,expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

def yes (p : Prop) : ℝ := if p then 1 else 0

theorem yes_and (p r : Prop) : yes (p ∧ r) = yes p * yes r := by
  by_cases hp : p <;> simp [yes,hp]

theorem fix_one [NeZero q] (i : Fin m) (a : Fin q) :
    (𝔼 x : Draw q m, yes (x i = a)) = 1/(q:ℝ) := by
  rw [refresh i]
  simp [yes,Fintype.expect_eq_sum_div_card (ι:=Fin q)]

theorem fix_two [NeZero q] {i j : Fin m} (h : i ≠ j) (a b : Fin q) :
    (𝔼 x : Draw q m, yes (x i = a) * yes (x j = b)) = 1/(q:ℝ)^2 := by
  rw [refresh i]
  simp only [Function.update_self, Function.update_of_ne h.symm, ← expect_mul]
  have u : (𝔼 c : Fin q, yes (c = a)) = 1/(q:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    congr 1
    refine Eq.trans ?_ (Fintype.sum_ite_eq' a (fun _ => (1:ℝ)))
    apply sum_congr rfl
    intro i _
    by_cases h : i=a <;> simp [yes,h]
  rw [u,← mul_expect,fix_one]
  ring

def lamp (p : P) (x y : List (Fin q)) := yes (hitAt x y p)

theorem lamp_coord (x : Draw q m) (y : Draw q n) {p : P} (hi : p.1 < m) (hj : p.2 < n) :
    lamp p (List.ofFn x) (List.ofFn y) = yes (x ⟨p.1,hi⟩ = y ⟨p.2,hj⟩) := by
  unfold lamp hitAt
  simp [hi,hj,eq_comm]

theorem one_match (q : ℕ) [NeZero q] {p : P} (hi : p.1 < m) (hj : p.2 < n) :
    E (q:=q) (lamp p) m n = 1/(q:ℝ) := by
  rw [E_target]
  simp only [lamp_coord _ _ hi hj,fix_one,Fintype.expect_const]

theorem yes_flip (i j : Fin q) : yes (i = j) = yes (j = i) := congrArg yes (propext eq_comm)

theorem two_matches (q : ℕ) [NeZero q] {p u : P} (hi : p.1 < m) (hj : p.2 < n)
    (ha : u.1 < m) (hb : u.2 < n) (hn : p ≠ u) :
    E (q:=q) (fun x y => lamp p x y * lamp u x y) m n = 1/(q:ℝ)^2 := by
  rw [E_target]
  simp only [lamp_coord _ _ hi hj,lamp_coord _ _ ha hb]
  by_cases h : p.1 = u.1
  · have b : (⟨p.2,hj⟩:Fin n) ≠ ⟨u.2,hb⟩ := by
      intro e
      exact hn (Prod.ext h (congrArg Fin.val e))
    rw [expect_comm]
    conv_lhs =>
      arg 2
      ext x
      arg 2
      ext y
      rw [yes_flip (x _) _, yes_flip (x _) _]
    simp only [fix_two b,Fintype.expect_const]
  have b : (⟨p.1,hi⟩:Fin m) ≠ ⟨u.1,ha⟩ := fun e => h (congrArg Fin.val e)
  simp only [fix_two b,Fintype.expect_const]

end
end Words.BS
