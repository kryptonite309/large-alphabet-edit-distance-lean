module
public import Solution.FloorTest

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {w v : List Bool} {i j k m n R : ℕ}

def indexLo : Bits → ℕ
  | [] => 0
  | b::v => (if b then 1 else 0) + 2*indexLo v

def keyHi (x : Bits) : ℕ :=
  x.foldl (fun a b => 2*a+(if b then 1 else 0)) 1

def fieldAt (x i : ℕ) := (x >>> (32 * (i%64))) % 4294967296

def visit (f : Bits → Bool) : ℕ → Bits → Bool
  | 0,w => f w
  | h+1,w => visit f h (false::w) && visit f h (true::w)

theorem visit_sound {f : Bits → Bool} {r : ℕ} {u : Bits}
    (p : visit f r u=true) (w : Bits) (h : w.length=r) : f (w++u)=true := by
  induction r generalizing w u with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero h
    rw [e,List.nil_append]
    exact p
  | succ r ih =>
    rw [visit,Bool.and_eq_true] at p
    obtain ⟨v,b,rfl⟩ : ∃ v : Bits, ∃ b : Bool, w=v++[b] := by
      cases e : w.reverse with
      | nil => simp at e; simp [e] at h
      | cons a v =>
        exact ⟨v.reverse,a,by simpa using congrArg List.reverse e⟩
    have e : v.length=r := by simpa using h
    rw [List.append_assoc]
    cases b
    · exact ih p.1 _ e
    · exact ih p.2 _ e

theorem visit_all {f : Bits → Bool} {r : ℕ} (p : visit f r []=true) :
    ∀ w : Bits, w.length=r → f w=true := by
  intro w e;simpa using visit_sound p _ e

end
end Words.BS.Interval
