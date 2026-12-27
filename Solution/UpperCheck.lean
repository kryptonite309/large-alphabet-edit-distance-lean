module
public import Solution.UpperData

@[expose] public section

namespace Words.BS.Interval
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem upperScan0_all : visit longTable.test 0 [] = true := by
  decide +kernel

theorem upperScan1_all : visit longTable.test 1 [] = true := by
  decide +kernel

theorem upperScan2_all : visit longTable.test 2 [] = true := by
  decide +kernel

theorem upperScan3_all : visit longTable.test 3 [] = true := by
  decide +kernel

theorem upperScan4_all : visit longTable.test 4 [] = true := by
  decide +kernel

theorem upperScan5_all : visit longTable.test 5 [] = true := by
  decide +kernel

theorem upperScan6_all : visit longTable.test 6 [] = true := by
  decide +kernel

private theorem upperScan7_0 : visit longTable.test 6 [false] = true := by
  decide +kernel

private theorem upperScan7_1 : visit longTable.test 6 [true] = true := by
  decide +kernel

theorem upperScan7_all : visit longTable.test 7 [] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan7_0,upperScan7_1⟩

private theorem upperScan8_00 : visit longTable.test 6 [false,false] = true := by
  decide +kernel

private theorem upperScan8_01 : visit longTable.test 6 [true,false] = true := by
  decide +kernel

private theorem upperScan8_0 : visit longTable.test 7 [false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan8_00,upperScan8_01⟩

private theorem upperScan8_10 : visit longTable.test 6 [false,true] = true := by
  decide +kernel

private theorem upperScan8_11 : visit longTable.test 6 [true,true] = true := by
  decide +kernel

private theorem upperScan8_1 : visit longTable.test 7 [true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan8_10,upperScan8_11⟩

theorem upperScan8_all : visit longTable.test 8 [] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan8_0,upperScan8_1⟩

private theorem upperScan9_000 : visit longTable.test 6 [false,false,false] = true := by
  decide +kernel

private theorem upperScan9_001 : visit longTable.test 6 [true,false,false] = true := by
  decide +kernel

private theorem upperScan9_00 : visit longTable.test 7 [false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_000,upperScan9_001⟩

private theorem upperScan9_010 : visit longTable.test 6 [false,true,false] = true := by
  decide +kernel

private theorem upperScan9_011 : visit longTable.test 6 [true,true,false] = true := by
  decide +kernel

private theorem upperScan9_01 : visit longTable.test 7 [true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_010,upperScan9_011⟩

private theorem upperScan9_0 : visit longTable.test 8 [false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_00,upperScan9_01⟩

private theorem upperScan9_100 : visit longTable.test 6 [false,false,true] = true := by
  decide +kernel

private theorem upperScan9_101 : visit longTable.test 6 [true,false,true] = true := by
  decide +kernel

private theorem upperScan9_10 : visit longTable.test 7 [false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_100,upperScan9_101⟩

private theorem upperScan9_110 : visit longTable.test 6 [false,true,true] = true := by
  decide +kernel

private theorem upperScan9_111 : visit longTable.test 6 [true,true,true] = true := by
  decide +kernel

private theorem upperScan9_11 : visit longTable.test 7 [true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_110,upperScan9_111⟩

private theorem upperScan9_1 : visit longTable.test 8 [true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_10,upperScan9_11⟩

theorem upperScan9_all : visit longTable.test 9 [] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan9_0,upperScan9_1⟩

private theorem upperScan10_0000 : visit longTable.test 6 [false,false,false,false] = true := by
  decide +kernel

private theorem upperScan10_0001 : visit longTable.test 6 [true,false,false,false] = true := by
  decide +kernel

private theorem upperScan10_000 : visit longTable.test 7 [false,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_0000,upperScan10_0001⟩

private theorem upperScan10_0010 : visit longTable.test 6 [false,true,false,false] = true := by
  decide +kernel

private theorem upperScan10_0011 : visit longTable.test 6 [true,true,false,false] = true := by
  decide +kernel

private theorem upperScan10_001 : visit longTable.test 7 [true,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_0010,upperScan10_0011⟩

private theorem upperScan10_00 : visit longTable.test 8 [false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_000,upperScan10_001⟩

private theorem upperScan10_0100 : visit longTable.test 6 [false,false,true,false] = true := by
  decide +kernel

private theorem upperScan10_0101 : visit longTable.test 6 [true,false,true,false] = true := by
  decide +kernel

private theorem upperScan10_010 : visit longTable.test 7 [false,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_0100,upperScan10_0101⟩

private theorem upperScan10_0110 : visit longTable.test 6 [false,true,true,false] = true := by
  decide +kernel

private theorem upperScan10_0111 : visit longTable.test 6 [true,true,true,false] = true := by
  decide +kernel

private theorem upperScan10_011 : visit longTable.test 7 [true,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_0110,upperScan10_0111⟩

private theorem upperScan10_01 : visit longTable.test 8 [true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_010,upperScan10_011⟩

private theorem upperScan10_0 : visit longTable.test 9 [false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_00,upperScan10_01⟩

private theorem upperScan10_1000 : visit longTable.test 6 [false,false,false,true] = true := by
  decide +kernel

private theorem upperScan10_1001 : visit longTable.test 6 [true,false,false,true] = true := by
  decide +kernel

private theorem upperScan10_100 : visit longTable.test 7 [false,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_1000,upperScan10_1001⟩

private theorem upperScan10_1010 : visit longTable.test 6 [false,true,false,true] = true := by
  decide +kernel

private theorem upperScan10_1011 : visit longTable.test 6 [true,true,false,true] = true := by
  decide +kernel

private theorem upperScan10_101 : visit longTable.test 7 [true,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_1010,upperScan10_1011⟩

private theorem upperScan10_10 : visit longTable.test 8 [false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_100,upperScan10_101⟩

private theorem upperScan10_1100 : visit longTable.test 6 [false,false,true,true] = true := by
  decide +kernel

private theorem upperScan10_1101 : visit longTable.test 6 [true,false,true,true] = true := by
  decide +kernel

private theorem upperScan10_110 : visit longTable.test 7 [false,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_1100,upperScan10_1101⟩

private theorem upperScan10_1110 : visit longTable.test 6 [false,true,true,true] = true := by
  decide +kernel

private theorem upperScan10_1111 : visit longTable.test 6 [true,true,true,true] = true := by
  decide +kernel

private theorem upperScan10_111 : visit longTable.test 7 [true,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_1110,upperScan10_1111⟩

private theorem upperScan10_11 : visit longTable.test 8 [true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_110,upperScan10_111⟩

private theorem upperScan10_1 : visit longTable.test 9 [true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_10,upperScan10_11⟩

theorem upperScan10_all : visit longTable.test 10 [] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan10_0,upperScan10_1⟩

private theorem upperScan11_00000 : visit longTable.test 6 [false,false,false,false,false] = true := by
  decide +kernel

private theorem upperScan11_00001 : visit longTable.test 6 [true,false,false,false,false] = true := by
  decide +kernel

private theorem upperScan11_0000 : visit longTable.test 7 [false,false,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_00000,upperScan11_00001⟩

private theorem upperScan11_00010 : visit longTable.test 6 [false,true,false,false,false] = true := by
  decide +kernel

private theorem upperScan11_00011 : visit longTable.test 6 [true,true,false,false,false] = true := by
  decide +kernel

private theorem upperScan11_0001 : visit longTable.test 7 [true,false,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_00010,upperScan11_00011⟩

private theorem upperScan11_000 : visit longTable.test 8 [false,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_0000,upperScan11_0001⟩

private theorem upperScan11_00100 : visit longTable.test 6 [false,false,true,false,false] = true := by
  decide +kernel

private theorem upperScan11_00101 : visit longTable.test 6 [true,false,true,false,false] = true := by
  decide +kernel

private theorem upperScan11_0010 : visit longTable.test 7 [false,true,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_00100,upperScan11_00101⟩

private theorem upperScan11_00110 : visit longTable.test 6 [false,true,true,false,false] = true := by
  decide +kernel

private theorem upperScan11_00111 : visit longTable.test 6 [true,true,true,false,false] = true := by
  decide +kernel

private theorem upperScan11_0011 : visit longTable.test 7 [true,true,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_00110,upperScan11_00111⟩

private theorem upperScan11_001 : visit longTable.test 8 [true,false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_0010,upperScan11_0011⟩

private theorem upperScan11_00 : visit longTable.test 9 [false,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_000,upperScan11_001⟩

private theorem upperScan11_01000 : visit longTable.test 6 [false,false,false,true,false] = true := by
  decide +kernel

private theorem upperScan11_01001 : visit longTable.test 6 [true,false,false,true,false] = true := by
  decide +kernel

private theorem upperScan11_0100 : visit longTable.test 7 [false,false,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_01000,upperScan11_01001⟩

private theorem upperScan11_01010 : visit longTable.test 6 [false,true,false,true,false] = true := by
  decide +kernel

private theorem upperScan11_01011 : visit longTable.test 6 [true,true,false,true,false] = true := by
  decide +kernel

private theorem upperScan11_0101 : visit longTable.test 7 [true,false,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_01010,upperScan11_01011⟩

private theorem upperScan11_010 : visit longTable.test 8 [false,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_0100,upperScan11_0101⟩

private theorem upperScan11_01100 : visit longTable.test 6 [false,false,true,true,false] = true := by
  decide +kernel

private theorem upperScan11_01101 : visit longTable.test 6 [true,false,true,true,false] = true := by
  decide +kernel

private theorem upperScan11_0110 : visit longTable.test 7 [false,true,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_01100,upperScan11_01101⟩

private theorem upperScan11_01110 : visit longTable.test 6 [false,true,true,true,false] = true := by
  decide +kernel

private theorem upperScan11_01111 : visit longTable.test 6 [true,true,true,true,false] = true := by
  decide +kernel

private theorem upperScan11_0111 : visit longTable.test 7 [true,true,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_01110,upperScan11_01111⟩

private theorem upperScan11_011 : visit longTable.test 8 [true,true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_0110,upperScan11_0111⟩

private theorem upperScan11_01 : visit longTable.test 9 [true,false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_010,upperScan11_011⟩

private theorem upperScan11_0 : visit longTable.test 10 [false] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_00,upperScan11_01⟩

private theorem upperScan11_10000 : visit longTable.test 6 [false,false,false,false,true] = true := by
  decide +kernel

private theorem upperScan11_10001 : visit longTable.test 6 [true,false,false,false,true] = true := by
  decide +kernel

private theorem upperScan11_1000 : visit longTable.test 7 [false,false,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_10000,upperScan11_10001⟩

private theorem upperScan11_10010 : visit longTable.test 6 [false,true,false,false,true] = true := by
  decide +kernel

private theorem upperScan11_10011 : visit longTable.test 6 [true,true,false,false,true] = true := by
  decide +kernel

private theorem upperScan11_1001 : visit longTable.test 7 [true,false,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_10010,upperScan11_10011⟩

private theorem upperScan11_100 : visit longTable.test 8 [false,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_1000,upperScan11_1001⟩

private theorem upperScan11_10100 : visit longTable.test 6 [false,false,true,false,true] = true := by
  decide +kernel

private theorem upperScan11_10101 : visit longTable.test 6 [true,false,true,false,true] = true := by
  decide +kernel

private theorem upperScan11_1010 : visit longTable.test 7 [false,true,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_10100,upperScan11_10101⟩

private theorem upperScan11_10110 : visit longTable.test 6 [false,true,true,false,true] = true := by
  decide +kernel

private theorem upperScan11_10111 : visit longTable.test 6 [true,true,true,false,true] = true := by
  decide +kernel

private theorem upperScan11_1011 : visit longTable.test 7 [true,true,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_10110,upperScan11_10111⟩

private theorem upperScan11_101 : visit longTable.test 8 [true,false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_1010,upperScan11_1011⟩

private theorem upperScan11_10 : visit longTable.test 9 [false,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_100,upperScan11_101⟩

private theorem upperScan11_11000 : visit longTable.test 6 [false,false,false,true,true] = true := by
  decide +kernel

private theorem upperScan11_11001 : visit longTable.test 6 [true,false,false,true,true] = true := by
  decide +kernel

private theorem upperScan11_1100 : visit longTable.test 7 [false,false,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_11000,upperScan11_11001⟩

private theorem upperScan11_11010 : visit longTable.test 6 [false,true,false,true,true] = true := by
  decide +kernel

private theorem upperScan11_11011 : visit longTable.test 6 [true,true,false,true,true] = true := by
  decide +kernel

private theorem upperScan11_1101 : visit longTable.test 7 [true,false,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_11010,upperScan11_11011⟩

private theorem upperScan11_110 : visit longTable.test 8 [false,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_1100,upperScan11_1101⟩

private theorem upperScan11_11100 : visit longTable.test 6 [false,false,true,true,true] = true := by
  decide +kernel

private theorem upperScan11_11101 : visit longTable.test 6 [true,false,true,true,true] = true := by
  decide +kernel

private theorem upperScan11_1110 : visit longTable.test 7 [false,true,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_11100,upperScan11_11101⟩

private theorem upperScan11_11110 : visit longTable.test 6 [false,true,true,true,true] = true := by
  decide +kernel

private theorem upperScan11_11111 : visit longTable.test 6 [true,true,true,true,true] = true := by
  decide +kernel

private theorem upperScan11_1111 : visit longTable.test 7 [true,true,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_11110,upperScan11_11111⟩

private theorem upperScan11_111 : visit longTable.test 8 [true,true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_1110,upperScan11_1111⟩

private theorem upperScan11_11 : visit longTable.test 9 [true,true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_110,upperScan11_111⟩

private theorem upperScan11_1 : visit longTable.test 10 [true] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_10,upperScan11_11⟩

theorem upperScan11_all : visit longTable.test 11 [] = true := by
  rw [visit,Bool.and_eq_true]
  exact ⟨upperScan11_0,upperScan11_1⟩

theorem upper_verified : longTable.coeff.Good := by
  intro x hx
  apply Table.test_sound
  change x.length ≤ 11 at hx
  have v : x.length=0 ∨ x.length=1 ∨ x.length=2 ∨ x.length=3 ∨ x.length=4 ∨ x.length=5 ∨ x.length=6 ∨ x.length=7 ∨ x.length=8 ∨ x.length=9 ∨ x.length=10 ∨ x.length=11 := by omega
  rcases v with h|h|h|h|h|h|h|h|h|h|h|h
  · exact visit_all upperScan0_all x h
  · exact visit_all upperScan1_all x h
  · exact visit_all upperScan2_all x h
  · exact visit_all upperScan3_all x h
  · exact visit_all upperScan4_all x h
  · exact visit_all upperScan5_all x h
  · exact visit_all upperScan6_all x h
  · exact visit_all upperScan7_all x h
  · exact visit_all upperScan8_all x h
  · exact visit_all upperScan9_all x h
  · exact visit_all upperScan10_all x h
  · exact visit_all upperScan11_all x h

end
end Words.BS.Interval
