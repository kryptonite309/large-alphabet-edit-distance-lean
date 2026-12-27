module
public import Solution.LReflect

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

theorem plays_more {z : List ℕ} (hz : plays n z) (hj : j<n) :
    plays n (j::z) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|g
  · exact hj
  exact hz i g

theorem sim_linear (n : ℕ) (p : ℝ) (k : ℕ) :
    sim n p k (fun z => (z.length:ℝ))=k*n*p := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    have a : play n p (fun z => (z.length:ℝ)) =
        fun z => (z.length:ℝ)+n*p := by
      funext z
      simp [play];ring
    rw [sim,a,sim_add,ih,sim_const,Nat.cast_succ];ring

theorem sim_square (n k : ℕ) (p : ℝ) :
    sim n p k (fun z => (z.length:ℝ)^2)≤k*n*p+((k:ℝ)*n*p)^2 := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    have a : play n p (fun z => (z.length:ℝ)^2) =
        fun z => (z.length:ℝ)^2+((2*(n:ℝ)*p)*z.length+n*p) := by
      funext z
      simp [play];ring
    rw [sim,a,sim_add,sim_add,sim_mul,sim_linear,sim_const,Nat.cast_succ]
    linarith only [ih,sq_nonneg ((n:ℝ)*p)]

theorem block_estimate (T : Track n) (hn : 0<n) (hp : 0≤p)
    (hw : (width R:ℝ)*p≤1) (hsmall : (n:ℝ)*p≤1)
    (hr : 0<r) (big : 8≤r*R) (wide : 4*n≤R) (hx : 2*x.natAbs≤R)
    {A : ℝ} (bound : ∀ d : ℤ, A-r*(d:ℝ)^2 ≤ future R p m d) (k : ℕ) :
    A-r*(x:ℝ)^2 + sim n p k (fun z => T.H z 0) -
      4*r*(k*n*p+((k:ℝ)*n*p)^2) ≤ future R p (m+k) x := by
  have s := sim_mono hp hsmall k
    (fun z hz => point_pair T hn hp hw hr big wide hx bound hz)
  rw [sim_mul,sim_add,sim_add,sim_const,sim_mul,sim_add] at s
  have d (b : Bool) : sim n p k (projected R n p m x b) ≤ future R p (m+k) x :=
    comparison hp hw hsmall (residue_lt hn x b) m k (f:=value 0 x) (fun h => value_mono _ _ h)
  linarith only [s,d true,d false,mul_le_mul_of_nonneg_left (sim_square n k p) hr.le]

end
end Words.BS.Lift
