module
public import Solution.LStates

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

theorem total_gain {g : Reward} {c : ℝ}
    (hp : 0≤p) (hn : (n:ℝ)*p≤1)
    (one : ∀ z, plays n z → c≤∑ j ∈ range n, (g (j::z)-g z)) (k : ℕ) :
    g [] + k*p*c ≤ sim n p k g := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    have h : ∀ z, plays n z → g z+p*c≤play n p g z := by
      intro z hz
      have l := one z hz
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at l
      rw [play]
      linarith only [mul_le_mul_of_nonneg_left l hp]
    rw [sim,Nat.cast_succ]
    have q := sim_mono hp hn k h
    rw [sim_add,sim_const] at q
    linarith only [ih,q]

namespace Book
variable (A : Book)

theorem shifted (s : Machine) (f : ℕ → ℝ) :
    ∑ j ∈ range 24, f (site s j)=∑ i ∈ range 24,f i := by
  refine sum_nbij' (site s) (fun j => (j+24-s.origin%24)%24)
    (fun _ _ => mem_range.mpr (site_lt _ _))
    (fun _ _ => mem_range.mpr (by omega)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    unfold site
    omega
  intro i hi
  rw [mem_range] at hi
  unfold site
  omega

def credit (z : List ℕ) : ℝ :=
  240000000*((A.state z).shift:ℝ)+A.cash (A.state z).id

theorem one_credit (z : List ℕ) :
    1613228796 ≤ ∑ j ∈ range 24,(A.credit (j::z)-A.credit z) := by
  let s := A.state z
  let f := fun j => (240000000*(A.gain s.id j:ℝ) + A.cash (A.go s.id j) - A.cash s.id)
  refine (A.local_drift (A.legal_id z)).trans_eq ?_
  change (∑ j ∈ range 24,f j)=_
  rw [← shifted s]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,s,credit,state,advance,Nat.cast_add]
  ring

theorem paid_cap (z : List ℕ) :
    A.credit z ≤ 240000000 * (A.track.H z 0 + 32) := by
  have h := (Nat.cast_lt (α:=ℝ)).mpr (A.pass (A.legal_id z)).1
  rw [Nat.cast_ofNat] at h
  unfold credit
  change _ ≤ 240000000 * (A.levelAt (A.state z) 0 + 32)
  unfold levelAt
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (A.level (A.state z).id (site (A.state z) 0))]

theorem paid_rate : Drift A.track (806614398/240000000) 32 := by
  intro k p hp hw
  have q := total_gain hp hw (fun z _ => A.one_credit z) k
  have s := sim_mono hp hw k (fun z _ => A.paid_cap z)
  rw [sim_mul,sim_add,sim_const] at s
  have g : 0≤A.credit [] := by unfold credit;positivity
  linarith only [q,g,s]

include A in
theorem lower {κ : ℝ} (h : Tendsto beta atTop (nhds κ)) :
    806614398/240000000 ≤ κ :=
  track_limit A.track (by norm_num) (by decide) (by norm_num) (by norm_num) A.paid_rate h

end Book

end
end Words.BS.Lift
