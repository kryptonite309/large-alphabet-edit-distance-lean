module
public import Solution.Alignment

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

/-- A deterministic list of cut sites. Each site splits total length
    4N into two parts of total length 2N. -/
def slotX (N t k : ℕ) := N - 4096 * t^4 + k*t^3
def slotY (N t k : ℕ) := N + 4096 * t^4 - k*t^3

structure GridOK (m n N s t : ℕ) : Prop where
  total : m+n = 4*N
  centered : skewSize m n ≤ 386*s
  small : t^4 ≤ s
  large : s ≤ 16*t^4
  wide : 10000*s ≤ N
  pos : 0<t

variable {m n N s t : ℕ}

theorem GridOK.valid (h : GridOK m n N s t) {k : ℕ} (hk : k < 8192*t + 1) :
    slotX N t k ≤ m ∧ slotY N t k ≤ n ∧ slotX N t k + slotY N t k = 2*N ∧
      skewSize (slotX N t k) (slotY N t k) ≤ 9000*s ∧
      skewSize (m-slotX N t k) (n-slotY N t k) ≤ 9000*s := by
  have u : k*t^3 ≤ 8192*t^4 := by
    apply (Nat.mul_le_mul_right (t^3) (show k ≤ 8192*t by omega)).trans_eq
    ring
  obtain ⟨a,b,c,d,e,_⟩ := h
  unfold slotX slotY skewSize at *
  omega

theorem GridOK.snap (h : GridOK m n N s t) {i j : ℕ}
    (he : i+j = 2*N) (hb : skewSize i j ≤ 384*s+1) :
    ∃ k < 8192*t+1, i ≤ slotX N t k + t^3 ∧ slotX N t k ≤ i + t^3 ∧
      j ≤ slotY N t k + t^3 ∧ slotY N t k ≤ j + t^3 := by
  have h3 := Nat.pow_pos h.pos (n:=3)
  have h4 := Nat.pow_pos h.pos (n:=4)
  let j0 := i - (N-4096*t^4)
  let k := j0 / t^3
  have u := Nat.div_mul_le_self j0 (t^3)
  have v : j0 < k*t^3+t^3 := by
    have l := Nat.mod_lt j0 h3
    have p := Nat.mod_add_div j0 (t^3)
    rw [Nat.mul_comm (t^3) _] at p
    exact lt_of_eq_of_lt p.symm (by unfold k;omega)
  change k*t^3 ≤ j0 at u
  have l := h.large
  have a := h.small
  have w := h.wide
  unfold skewSize at hb
  have hj : j0 ≤ 8192*t^4 := by unfold j0; omega
  have e : (8192*t)*t^3 = 8192*t^4 := by ring
  have r : k ≤ 8192*t := Nat.le_of_mul_le_mul_right ((u.trans hj).trans_eq e.symm) h3
  refine ⟨k,by omega,?_⟩
  have hj' : j0 = i - (N-4096*t^4) := rfl
  unfold slotX slotY
  omega

end
end Words.BS
