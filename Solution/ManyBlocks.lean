module
public import Solution.OneBlock
public import Solution.Stream
public import Solution.Concentration

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

variable {q n R : ℕ} {f : Test} {p : ℝ}

def evaluate (q n R k L : ℕ) (f : Test) :=
  E (q:=q) (fun x y => f (record n R k x y)) L L

theorem first_block (q : ℕ) [NeZero q] (n R k L : ℕ)
    (he : ((n-2*R:ℕ):ℝ)/q ≤ p) (h : Mild f) :
    evaluate q n R k L (tick R p f) - stepErr q n R p ≤
      evaluate q n R (k+1) (n+L) f := by
  unfold evaluate
  rw [E_split (a:=n) (b:=n) (c:=L) (d:=L),expect_comm]
  unfold E
  conv_lhs =>
    rhs
    rw [← Fintype.expect_const (ι:=Pair q L L) (stepErr q n R p)]
  rw [← expect_sub_distrib]
  apply expect_le_expect
  intro b _
  let z := record n R k (List.ofFn b.1) (List.ofFn b.2)
  apply (one_block q n R he h z).trans_eq
  unfold E
  apply expect_congr rfl
  intro a _
  rw [record_cons _ _ _ _ _ _ _ (by simp) (by simp)]

theorem lower_blocks (q : ℕ) [NeZero q] (n R k L : ℕ)
    (he : ((n-2*R:ℕ):ℝ)/q ≤ p) (hp : 0 ≤ p) (hu : (width R:ℝ)*p ≤ 1)
    (h : Mild f) :
    ideal R p k f - k*(stepErr q n R p) ≤ evaluate q n R k (k*n+L) f := by
  induction k generalizing f with
  | zero => simp [evaluate,E,record,stream,ideal]
  | succ k ih =>
    have v := ih (h.tick hp hu)
    have b := first_block q n R k (k*n+L) he h
    rw [ideal, Nat.cast_succ,show (k+1)*n+L = n+(k*n+L) by ring]
    linarith only [v,b]

theorem lower_at (q : ℕ) [NeZero q] (n R k L : ℕ) (hl : k*n ≤ L)
    (he : ((n-2*R:ℕ):ℝ)/q ≤ p) (hp : 0 ≤ p) (hu : (width R:ℝ)*p ≤ 1)
    (h : Mild f) :
    ideal R p k f - k*(stepErr q n R p) ≤ evaluate q n R k L f := by
  simpa only [Nat.add_sub_of_le hl] using lower_blocks q n R k (L-k*n) he hp hu h

theorem word_sandwich (q : ℕ) [NeZero q] (n k s : ℕ) (hl : k*n ≤ q*s) (hR : R = 96*s) :
    evaluate q n R k (q*s) (value 0 0) ≤ G q (q*s) (q*s) ∧
    G q (q*s) (q*s) ≤ 2*(s:ℝ)*width R - evaluate q n R k (q*s) costTest + 1 := by
  subst R
  have h := fun (x y : List (Fin q)) (hx : x.length = q*s) (hy : y.length = q*s) =>
    (stream_safe n (96*s) k x y (hl.trans_eq hx.symm) (hl.trans_eq hy.symm)).sandwich
      s (hx.trans hy.symm)
  constructor
  · exact E_le _ _ _ _ fun x y a b => (h x y a b).1
  have b := E_le (q:=q) D (fun x y => 2*((allHits (96*s) x y).card:ℝ) -
      costTest (record n (96*s) k x y) + W s x y) (q*s) (q*s) (by
    intro x y a b
    have t := (h x y a b).2
    simp only [costTest,record,List.length_map]
    linarith only [t])
  have w := W_mean q (le_refl (q*s)) (q*s)
  have a := allHits_mean q s (96*s)
  unfold evaluate G
  unfold E at b w a ⊢
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect] at b
  linarith only [b,w,a]

theorem word_ideal (q : ℕ) [NeZero q] (n k s : ℕ) (hl : k*n ≤ q*s) (hR : R=96*s)
    (he : ((n-2*R:ℕ):ℝ)/q ≤ p) (hp : 0 ≤ p) (hu : (width R:ℝ)*p ≤ 1)
    (hs : (k:ℝ)*p = s) :
    |G q (q*s) (q*s) - ideal R p k (value 0 0)| ≤ k*stepErr q n R p + 1 := by
  obtain ⟨a,b⟩ := word_sandwich q n k s hl hR
  have u := lower_at q n R k (q*s) hl he hp hu value_mild
  have v := lower_at q n R k (q*s) hl he hp hu cost_mild
  have w := pair_value R p k
  have e := congrArg (fun z => 2*z*(width R:ℝ)) hs
  exact abs_le.mpr ⟨by linarith only [a,u],by linarith only [v,w,b,e]⟩

end
end Words.BS
