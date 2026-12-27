module
public import Solution.Collisions

@[expose] public section

open Finset BigOperators
namespace Words.BS
noncomputable section
set_option autoImplicit false
variable {α : Type} {x y z u v : List α} {r g k l : ℕ}

def shift (n : ℕ) (p : P) : P := (n+p.1,n+p.2)

theorem shift_off (n : ℕ) (p : P) : off (shift n p) = off p := by simp [off,shift]

variable {R n m : ℕ} {s t : List P}

theorem Safe.cat (a : Safe x y R s) (b : Safe u v R t)
    (hx : x.length=n) (hy : y.length=n) :
    Safe (x++u) (y++v) R (s ++ t.map (shift n)) := by
  refine ⟨⟨List.pairwise_append.mpr ⟨a.sorted,?_,?_⟩,?_⟩,?_⟩
  · rw [List.pairwise_map]
    simp only [before,shift, Nat.add_lt_add_iff_left]
    exact b.sorted
  · intro p hp z hz
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hz
    have w := (a.valid p hp).inside
    simp only [before,shift]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · have w := a.valid p hp
      obtain ⟨c,d⟩ := w.inside
      unfold hitAt
      simp only [List.getElem?_append_left c,List.getElem?_append_left d]
      exact w
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      unfold hitAt
      rw [List.getElem?_append_right (by simp [hx,shift]),List.getElem?_append_right (by simp [hy,shift])]
      simpa only [hx,hy,shift, Nat.add_sub_cancel_left,hitAt] using b.valid z hz
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact a.inside p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  rw [shift_off]
  exact b.inside z hz

variable {q : ℕ}

def stream (n R : ℕ) : ℕ → List (Fin q) → List (Fin q) → List P
  | 0,_,_ => []
  | k+1,x,y => chooseMark n R (x.take n) (y.take n) ++
    (stream n R k (x.drop n) (y.drop n)).map (shift n)

theorem stream_safe (n R k : ℕ) (X Y : List (Fin q))
    (a : k*n ≤ X.length) (b : k*n ≤ Y.length) : Safe X Y R (stream n R k X Y) := by
  induction k generalizing X Y with
  | zero => exact ⟨⟨.nil,by simp [stream]⟩,by simp [stream]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at a b
    have v := ih (X.drop n) (Y.drop n) (by rw [List.length_drop];omega)
      (by rw [List.length_drop];omega)
    have c := (choose_safe n R (X.take n) (Y.take n)).cat v (n:=n)
      (by rw [List.length_take];omega) (by rw [List.length_take];omega)
    rw [List.take_append_drop,List.take_append_drop] at c
    exact c

def record (n R k : ℕ) (X Y : List (Fin q)) := (stream n R k X Y).map off

theorem record_cons (n R k : ℕ) (x y u v : List (Fin q)) (hx : x.length=n) (hy : y.length=n) :
    record n R (k+1) (x++u) (y++v) = (chooseMark n R x y).map off ++ record n R k u v := by
  have x1 : (x++u).take n = x := hx ▸ List.take_left
  have y1 : (y++v).take n = y := hy ▸ List.take_left
  have x2 : (x++u).drop n = u := hx ▸ List.drop_left
  have y2 : (y++v).drop n = v := hy ▸ List.drop_left
  unfold record
  rw [stream,x1,x2,y1,y2,List.map_append,List.map_map]
  simp only [Function.comp_def,shift_off]

end
end Words.BS
