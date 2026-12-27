module
public import Solution.LChoose

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

abbrev Reward := List ℕ → ℝ

def play (n : ℕ) (p : ℝ) (a : Reward) (z : List ℕ) :=
  (1-(n:ℝ)*p)*a z + p*∑ j ∈ range n,a (j::z)

def sim (n : ℕ) (p : ℝ) : ℕ → Reward → ℝ
  | 0,a => a []
  | t+1,a => sim n p t (play n p a)

def plays (n : ℕ) (z : List ℕ) := ∀ j ∈ z, j<n

theorem sim_add (n : ℕ) (p : ℝ) (t : ℕ) (a b : Reward) :
    sim n p t (fun z => a z + b z) = sim n p t a + sim n p t b := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    rw [sim,sim,sim,← ih]
    congr 1;funext z
    simp only [play,sum_add_distrib];ring

theorem sim_mul (n : ℕ) (p : ℝ) (t : ℕ) (c : ℝ) (a : Reward) :
    sim n p t (fun z => c*a z) = c*sim n p t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [sim,sim,← ih]
    congr 1;funext z
    simp only [play,← mul_sum];ring

theorem sim_const (n : ℕ) (p : ℝ) (t : ℕ) (c : ℝ) : sim n p t (fun _ => c)=c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : play n p (fun _ => c) = fun _ => c := by funext z;simp [play];ring
    rw [sim,h,ih]

theorem sim_mono (hp : 0≤p) (hn : (n:ℝ)*p≤1) (t : ℕ)
    {a b : Reward} (h : ∀ z, plays n z → a z ≤ b z) :
    sim n p t a ≤ sim n p t b := by
  induction t generalizing a b with
  | zero => exact h _ (by simp [plays])
  | succ t ih =>
    rw [sim,sim]
    refine ih fun z hz => ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (h _ hz) (sub_nonneg.mpr hn))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => h _ ?_) hp)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|w
    · exact mem_range.mp hj
    exact hz x w

theorem sim_last (n : ℕ) (p : ℝ) (t : ℕ) (a : Reward) :
    sim n p (t+1) a=(1-(n:ℝ)*p)*sim n p t a+
      p*∑ j ∈ range n, sim n p t (fun z => a (z++[j])) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [sim,ih]
    rfl


theorem ideal_sum (R : ℕ) (p : ℝ) (t n : ℕ) (F : ℕ → Test) :
    ideal R p t (fun z => ∑ j ∈ range n, F j z)=∑ j ∈ range n, ideal R p t (F j) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ,ideal_add,ih]

theorem comparison (hp : 0≤p) (hw : (width R:ℝ)*p≤1) (hn : (n:ℝ)*p≤1)
    {c : ℤ → ℕ} (hc : ∀ y, c y<n) (m k : ℕ) (hf : increasing f) :
    sim n p k (fun z => ideal R p m (expand R c z f)) ≤ ideal R p (m+k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [sim_last,Nat.add_succ,ideal]
    simp_rw [expand_append]
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hn))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ih (inc_pick hf R c j)) hp)) ?_
    rw [← ideal_sum,← ideal_mul,← ideal_mul,← ideal_add]
    exact ideal_mono hp hw _ fun z _ => pick_step hf z R hp hc

end
end Words.BS.Lift
