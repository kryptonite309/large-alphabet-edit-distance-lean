module
public import Solution.LCalc
public import Solution.LReturn

@[expose] public section

open Finset BigOperators Filter
namespace Words.BS.Lift
open Words.BS.Interval
noncomputable section
set_option autoImplicit false
variable {R n m k i j t h : ℕ} {p r : ℝ} {f g : Test} {x y d : ℤ}

abbrev Digits := ℕ → ℕ

def pack : ℕ → Digits → ℕ
  | 0, _ => 0
  | n+1, a => a 0 + 64*pack n (fun i => a (i+1))

theorem pack_eq {a b : Digits} (e : ∀ i<n, a i=b i) : pack n a=pack n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,e _ (by omega)]
    exact congrArg (fun x => b 0+64*x) (ih fun i l => e (i+1) (by omega))

theorem pack_add (n : ℕ) (a b : Digits) :
    pack n (fun i => a i+b i)=pack n a+pack n b := by
  induction n generalizing a b with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,pack,ih];ring

theorem pack_mul (n : ℕ) (p : ℕ) (a : Digits) :
    pack n (fun i => p*a i)=p*pack n a := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,ih];ring

theorem lane_zero (x : ℕ) : lane x 0=x%64 := by simp [lane]

theorem lane_succ (x i : ℕ) : lane x (i+1)=lane (x/64) i := by
  rw [lane,lane,pow_succ',Nat.div_div_eq_div_mul]

theorem lane_limit (x i : ℕ) : lane x i < 64 := Nat.mod_lt _ (by decide)

theorem lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  rw [lane,lane,lane,show (64:ℕ)=2^6 by decide,← pow_mul,Nat.and_div_two_pow,
    Nat.and_mod_two_pow]

theorem pack_back {x : ℕ} (h : x<64^n) : pack n (lane x)=x := by
  induction n generalizing x with
  | zero => rw [pow_zero] at h;rw [pack];omega
  | succ n ih =>
    have u : x/64<64^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h)
    rw [pack,lane_zero]
    simp_rw [lane_succ]
    rw [ih u,Nat.mod_add_div]

theorem lane_pack {v : Digits} (h : ∀ j<n, v j<64) (hi : i<n) :
    lane (pack n v) i=v i := by
  induction n generalizing i v with
  | zero => omega
  | succ n ih =>
    have l := h 0 (by omega)
    cases i with
    | zero =>
      rw [pack,lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
    | succ i =>
      rw [pack,lane_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l,zero_add]
      exact ih (fun j hj => h (j+1) (by omega)) (by omega)

theorem radix_pow : radix=64^24 := by decide
theorem unitRow_pack : unitRow=pack 24 (fun _ => 1) := by decide +kernel
theorem const_pack (x : ℕ) : pack 24 (fun _ => x) = x*unitRow := by
  rw [unitRow_pack,← pack_mul]
  simp


theorem lane_const {x : ℕ} (h : x<64) (hi : i<24) : lane (x*unitRow) i=x := by
  rw [← const_pack]
  exact lane_pack (fun _ _ => h) hi

theorem window_lane (x : ℕ) (hi : i<n) :
    lane (x % 64^n) i=lane x i := by
  rw [lane,lane,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,←pow_succ]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hi)]

theorem lane_div (x r i : ℕ) : lane (x/64^r) i=lane x (r+i) := by
  rw [lane,lane,Nat.div_div_eq_div_mul,pow_add]

theorem repeat_lane {x : ℕ} (hx : x<radix) (hi : i<48) :
    lane (x*(radix+1)) i = lane x (i%24) := by
  rw [radix_pow] at *
  by_cases e : i<24
  · rw [Nat.mod_eq_of_lt e,←window_lane _ e,mul_add,mul_one,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hx]
  rw [show i=24+(i-24) by omega,←lane_div,add_comm 24,
    show (i-24+24)%24=i-24 by omega]
  rw [mul_add,mul_one,add_comm,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hx,zero_add]

theorem spun_limit (x r : ℕ) : spun x r<radix := Nat.mod_lt _ (by decide)

theorem lane_spun {x u : ℕ} (hx : x<radix) (hu : u<24) (hi : i<24) :
    lane (spun x u) i = lane x ((u+i)%24) := by
  rw [spun,radix_pow,window_lane _ hi,lane_div,←radix_pow,repeat_lane hx (by omega)]

theorem row_limit (x : ℕ) : rowH x<radix := Nat.mod_lt _ (by decide)

theorem tiny_mask (x : ℕ) (h : x<64) :
    (x &&& 32=if 32≤x then 32 else 0) ∧ (x &&& 48=0 → x<16) := by
  have k : ∀ u : Fin 64, ((u.val &&& 32)=if 32≤u.val then 32 else 0) ∧
      (u.val &&& 48=0 → u.val<16) := by decide +kernel
  exact k ⟨x,h⟩

theorem narrow {x : ℕ} (h : (x &&& (48*unitRow))=0) (hi : i<24) :
    lane x i<16 := by
  have e := congrArg (fun n => lane n i) h
  simp only [lane_and,lane_const (by decide : 48<64) hi] at e
  exact (tiny_mask _ (lane_limit _ _)).2 (e.trans (by simp [lane]))

end
end Words.BS.Lift
