module
public import Solution.LCoin

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

/-- The circle supplies an endpoint height for each available site. Only
    one direction of comparison to the lifted path maximum is needed. -/
structure Track (n : ℕ) where
  H : List ℕ → ℕ → ℝ
  base : ∀ i, i<n → ∃ d : ℤ, d ≡ ↑i [ZMOD (n:ℤ)] ∧ H [] i≤-(d.natAbs:ℝ)
  low : ∀ z, plays n z → ∀ i, i<n → -(n:ℝ)≤H z i
  home : ∀ z, plays n z → 0≤H z 0
  update : ∀ z, plays n z → ∀ j i, j<n → i<n →
    ∃ a : ℤ, a + (j:ℤ) ≡ ↑i [ZMOD (n:ℤ)] ∧
      H (j::z) i ≤ max (H z i) (H z j + 2 - (a.natAbs:ℝ))

def turn (b : Bool) (d : ℤ) := if b then d else -d

@[simp] theorem turn_twice (b : Bool) (d : ℤ) : turn b (turn b d)=d := by cases b <;>simp [turn]
@[simp] theorem turn_len (b : Bool) (d : ℤ) : (turn b d).natAbs=d.natAbs := by
  cases b <;>simp [turn]

theorem turn_add (b : Bool) (a d : ℤ) : turn b (a+d)=turn b a+turn b d := by
  cases b <;>simp [turn,add_comm]

def residue (n : ℕ) (x : ℤ) (b : Bool) (y : ℤ) := (turn b (y-x) % (n:ℤ)).toNat

theorem residue_lt (hn : 0<n) (x : ℤ) (b : Bool) (y : ℤ) : residue n x b y<n := by
  have u := Int.emod_lt_of_pos (turn b (y-x)) (by omega : (0:ℤ)<n)
  unfold residue
  omega

theorem residue_good (hi : i<n) (hd : d ≡ ↑i [ZMOD (n:ℤ)]) (b : Bool) (x : ℤ) :
    residue n x b (x+turn b d)=i := by
  unfold residue
  rw [add_sub_cancel_left,turn_twice]
  change d%(n:ℤ)=(i:ℤ)%n at hd
  rw [hd,Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem turn_fee (x : ℤ) (b : Bool) (d a : ℤ) :
    fee (x+turn b d) (x+turn b (d+a))=(a.natAbs:ℝ) := by
  unfold fee
  rw [turn_add,show x+turn b d-(x+(turn b d+turn b a))= -(turn b a) by omega,
    Int.natAbs_neg,turn_len]

def policy (R n : ℕ) (x : ℤ) (b : Bool) (z : List ℕ) :=
  expand R (residue n x b) z (value 0 x)


/-- A single displacement works for both orientations, and is chosen
    before observing the continuation u. -/
theorem Track.path (T : Track n) {z : List ℕ} (hz : plays n z) (hi : i<n)
    (room : x.natAbs+2*z.length+n≤R) :
    ∃ d : ℤ, d ≡ ↑i [ZMOD (n:ℤ)] ∧
      T.H z i + d.natAbs ≤ 2*(z.length:ℝ) ∧
      ∀ b u, T.H z i + value 0 (x+turn b d) u ≤ policy R n x b z u := by
  induction z generalizing i with
  | nil =>
    obtain ⟨d,hd,h⟩ := T.base i hi
    refine ⟨d,hd,by simp only [List.length_nil,Nat.cast_zero];linarith,?_⟩
    intro b u
    have a := value_move 0 (x+turn b d) x u
    rw [show fee x (x+turn b d)=(d.natAbs:ℝ) by
      simp [fee]] at a
    change _ ≤ value 0 x u
    linarith
  | cons j z ih =>
    rw [List.length_cons] at room
    have hj := hz j (List.mem_cons_self ..)
    have g : plays n z := fun _ l => hz _ (List.mem_cons_of_mem j l)
    obtain ⟨a,ha,e⟩ := T.update z g j i hj hi
    rw [List.length_cons,Nat.cast_succ]
    rcases le_max_iff.mp e with e|e
    · obtain ⟨d,hd,le,u⟩ := ih g hi (by omega)
      refine ⟨d,hd,by linarith,?_⟩
      intro b y
      exact ((add_le_add_left e _).trans (u b y)).trans (pick_skip _ _ _ _ _)
    obtain ⟨d,hd,le,u⟩ := ih g hj (by omega)
    have dist : d.natAbs≤2*z.length+n := by
      have b : (d.natAbs:ℝ) ≤ 2*z.length+(n:ℝ) := by linarith [T.low z g j hj]
      exact_mod_cast b
    refine ⟨d+a,?_,?_,?_⟩
    · rw [add_comm];exact ((Int.ModEq.refl a).add hd).trans ha
    · have b : ((d+a).natAbs:ℝ) ≤ (d.natAbs:ℝ)+a.natAbs := by
        exact_mod_cast Int.natAbs_add_le d a
      linarith
    intro b y
    have v := value_move 0 (x+turn b (d+a)) (x+turn b d) y
    rw [turn_fee] at v
    have w := u b ((x+turn b d)::y)
    rw [value,fee_self,sub_zero] at w
    have c : (x+turn b d).natAbs≤R := (Int.natAbs_add_le _ _).trans (by rw [turn_len];omega)
    refine le_trans ?_ (pick_at (policy R n x b z) y c (residue_good hj hd b x))
    exact le_trans (by linarith only [e,v]) ((add_le_add_right (le_max_right _ _) _).trans w)

end
end Words.BS.Lift
