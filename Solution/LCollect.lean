module
public import Solution.LCalc

@[expose] public section

namespace Words.BS.Lift
set_option autoImplicit false

theorem scan_pass {f : Nat → Bool} {a l : Nat} (p : scan f a l = true)
    (i : Nat) (lo : a≤i) (hi : i<a+l) : f i = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [scan,Bool.and_eq_true] at p
    rcases p with ⟨r,s⟩
    by_cases e : a+l=i
    · rwa [← e]
    exact ih s (by omega)

def Rows (M : Nat → Nat) (a b : Nat) :=
  ∀ i, a≤i → i<b → ∃ e : Nat, rowOK M (fun _ => e) i = true

theorem byTest {M T : Nat → Nat} {a n : Nat}
    (p : scan (rowOK M T) a n = true) : Rows M a (a+n) :=
  fun i x y => ⟨T i,scan_pass p i x y⟩

theorem Rows.join {M : Nat → Nat} {a b c : Nat} (l : Rows M a b) (r : Rows M b c) :
    Rows M a c := by
  intro i x y
  exact if h : i<b then l i x h else r i (by omega) y

end Words.BS.Lift
