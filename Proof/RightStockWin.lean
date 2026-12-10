import RightSmallWest
import RightStockPorts

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper98 SolUpper100 SolUpper102 SolUpper104 SolUpper109
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def rightStockPositive (h c j : ℤ) : Prop :=
  (h=1 ∧ c=4 ∧ j=-2) ∨
  (h=1 ∧ c=4 ∧ j=-1) ∨
  (h=1 ∧ c=5 ∧ j=-1) ∨
  (h=1 ∧ c=5 ∧ j=1) ∨
  (h=1 ∧ c=6 ∧ j=-1) ∨
  (h=1 ∧ c=6 ∧ j=1) ∨
  (h=1 ∧ c=7 ∧ j=-2) ∨
  (h=1 ∧ c=7 ∧ j=-1) ∨
  (h=1 ∧ c=7 ∧ j=1) ∨
  (h=1 ∧ c=8 ∧ j=-2) ∨
  (h=1 ∧ c=8 ∧ j=-1) ∨
  (h=1 ∧ c=8 ∧ j=1) ∨
  (h=1 ∧ c=9 ∧ j=-2) ∨
  (h=1 ∧ c=9 ∧ j=-1) ∨
  (h=1 ∧ c=9 ∧ j=1) ∨
  (h=2 ∧ c=4 ∧ j=-2) ∨
  (h=2 ∧ c=4 ∧ j=-1) ∨
  (h=2 ∧ c=5 ∧ j=-2) ∨
  (h=2 ∧ c=5 ∧ j=-1) ∨
  (h=2 ∧ c=5 ∧ j=1) ∨
  (h=2 ∧ c=6 ∧ j=-2) ∨
  (h=2 ∧ c=6 ∧ j=-1) ∨
  (h=2 ∧ c=6 ∧ j=1) ∨
  (h=2 ∧ c=7 ∧ j=-2) ∨
  (h=2 ∧ c=7 ∧ j=-1) ∨
  (h=2 ∧ c=7 ∧ j=1) ∨
  (h=2 ∧ c=8 ∧ j=-2) ∨
  (h=2 ∧ c=8 ∧ j=-1) ∨
  (h=2 ∧ c=8 ∧ j=1) ∨
  (h=2 ∧ c=9 ∧ j=-2) ∨
  (h=2 ∧ c=9 ∧ j=-1) ∨
  (h=2 ∧ c=9 ∧ j=1)

theorem rightStockBoard75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (good : rightStockPositive ((t:ℤ)-2-y) ((t:ℤ)+2-x) (i-x)) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have board : (board98 t:ℤ)=2*s+3 := by simp [board98,s];omega
  have size : 36≤s := by dsimp [s];omega
  unfold rightStockPositive at good
  rcases good with ⟨H0,C0,J0⟩|⟨H1,C1,J1⟩|⟨H2,C2,J2⟩|⟨H3,C3,J3⟩|⟨H4,C4,J4⟩|⟨H5,C5,J5⟩|⟨H6,C6,J6⟩|⟨H7,C7,J7⟩|⟨H8,C8,J8⟩|⟨H9,C9,J9⟩|⟨H10,C10,J10⟩|⟨H11,C11,J11⟩|⟨H12,C12,J12⟩|⟨H13,C13,J13⟩|⟨H14,C14,J14⟩|⟨H15,C15,J15⟩|⟨H16,C16,J16⟩|⟨H17,C17,J17⟩|⟨H18,C18,J18⟩|⟨H19,C19,J19⟩|⟨H20,C20,J20⟩|⟨H21,C21,J21⟩|⟨H22,C22,J22⟩|⟨H23,C23,J23⟩|⟨H24,C24,J24⟩|⟨H25,C25,J25⟩|⟨H26,C26,J26⟩|⟨H27,C27,J27⟩|⟨H28,C28,J28⟩|⟨H29,C29,J29⟩|⟨H30,C30,J30⟩|⟨H31,C31,J31⟩
  · have z := rightStockHub_0 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_1 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_2 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_3 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_4 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_5 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_6 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_7 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_8 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_9 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_10 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_11 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_12 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_13 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_14 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_15 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_16 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_17 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_18 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_19 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_20 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_21 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_22 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_23 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_24 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_25 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_26 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_27 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_28 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_29 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_30 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
  · have z := rightStockHub_31 size board
    convert z using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega
#print axioms rightStockBoard75
end OMA.S_oeis_a225551.NearWestRecovery
