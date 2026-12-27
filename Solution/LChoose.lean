module
public import Solution.Signal

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

def increasing (f : Test) := ∀ {u v : List ℤ}, u.Sublist v → f u≤f v

def pick (R : ℕ) (c : ℤ → ℕ) (j : ℕ) (f : Test) : Test := fun z =>
  (range (width R)).sup' ⟨0,mem_range.mpr (by unfold width;omega)⟩
    fun i => if c (label R i)=j then max (f z) (f (label R i::z)) else f z

variable {c : ℤ → ℕ}

theorem pick_skip (f : Test) (z : List ℤ) (R : ℕ) (c : ℤ → ℕ) (j : ℕ) :
    f z≤pick R c j f z := by
  unfold pick
  refine le_trans ?_ (le_sup' _ (mem_range.mpr (by unfold width;omega : 0<width R)))
  split
  · exact le_max_left _ _
  exact le_rfl

theorem pick_take (f : Test) (z : List ℤ) (hi : i<width R) (e : c (label R i)=j) :
    f (label R i::z) ≤ pick R c j f z := by
  unfold pick
  exact le_trans (by rw [ite_eq_left e];exact le_max_right _ _) (le_sup' _ (mem_range.mpr hi))

theorem pick_at (f : Test) (z : List ℤ) (h : x.natAbs≤R) (e : c x=j) :
    f (x::z) ≤ pick R c j f z := by
  have a : (R-x).toNat<width R := by unfold width;omega
  have b : label R (R-x).toNat=x := by unfold label;omega
  simpa only [b] using pick_take f z a (c:=c) (j:=j) (by rwa [b])

theorem inc_pick (hf : increasing f) (R : ℕ) (c : ℤ → ℕ) (j : ℕ) :
    increasing (pick R c j f) := by
  intro u v h
  unfold pick
  apply sup'_le
  intro i hi
  refine le_trans ?_ (le_sup' _ hi)
  split
  · exact max_le_max (hf h) (hf (h.cons_cons _))
  exact hf h

theorem pick_budget (hf : increasing f) (z : List ℤ) (R : ℕ) (c : ℤ → ℕ) (j : ℕ) :
    pick R c j f z - f z ≤
    ∑ i ∈ range (width R) with c (label R i)=j, (f (label R i::z)-f z) := by
  rw [sub_le_iff_le_add,pick]
  have nonneg (i : ℕ) : 0≤f (label R i::z)-f z :=
    sub_nonneg.mpr (hf (List.sublist_cons_self _ _))
  have a : f z≤(∑ i ∈ range (width R) with c (label R i)=j, (f (label R i::z)-f z)) + f z :=
    le_add_of_nonneg_left (sum_nonneg fun i _ => nonneg i)
  apply sup'_le
  intro i hi
  split
  · rename_i h
    exact max_le a (sub_le_iff_le_add.mp (single_le_sum
      (f:=fun i => f (label R i::z)-f z) (fun k _ => nonneg k)
      (mem_filter.mpr ⟨hi,h⟩)))
  exact a


theorem pick_step (hf : increasing f) (z : List ℤ) (R : ℕ) (hp : 0≤p)
    (hc : ∀ y, c y<n) :
    (1-(n:ℝ)*p)*f z + p*(∑ j ∈ range n, pick R c j f z) ≤ tick R p f z := by
  have e := sum_le_sum (s:=range n) fun j _ => pick_budget hf z R c j
  rw [sum_fiberwise_of_maps_to (g:=fun i => c (label R i))
    (fun i _ => mem_range.mpr (hc _)),sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at e
  rw [tick_inc]
  linarith only [mul_le_mul_of_nonneg_left e hp]

def expand (R : ℕ) (c : ℤ → ℕ) : List ℕ → Test → Test
  | [],f => f
  | j::z,f => pick R c j (expand R c z f)

theorem expand_append (R : ℕ) (c : ℤ → ℕ) (z : List ℕ) (j : ℕ) (f : Test) :
    expand R c (z++[j]) f = expand R c z (pick R c j f) := by
  induction z <;>simp [expand, *]

theorem expand_ignore (R : ℕ) (c : ℤ → ℕ) (z : List ℕ) (f : Test) (u : List ℤ) :
    f u ≤ expand R c z f u := by
  induction z with
  | nil => exact le_rfl
  | cons j z ih => exact ih.trans (pick_skip _ _ _ _ _)

end
end Words.BS.Lift
