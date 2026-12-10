import L68Stock

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
open private fitLarge68 from L68Moves
set_option linter.unnecessarySeqFocus false

/-- At a two-square axial check with White across the black king,
the first step can be perpendicular. Its legality does not depend
on the perpendicular coordinate of White. -/
def Across68 (w q b : P45) : Prop :=
  (sub45 b q=(2,0) ∧ w.1+2≤b.1) ∨
  (sub45 b q=(-2,0) ∧ b.1+2≤w.1) ∨
  (sub45 b q=(0,2) ∧ w.2+2≤b.2) ∨
  (sub45 b q=(0,-2) ∧ b.2+2≤w.2)

theorem acrossMount68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (room : width45 n F) (front : floors45 n F b)
    (opposite : Across68 w q b) : Mount68 n k (dec68 F none) w q b := by
  have play (a : Seat68) (v : SeatGood68 (sub45 b q) 3 a)
      (away : ¬close57 (add45 b a.lead) w)
      (extra : F a.dir+2≤sideDist42 n a.dir b) : Mount68 n k (dec68 F none) w q b := by
    have nn (s : Side42) : 0≤dec68 F none s := by have h := deep s; simp [dec68]; omega
    obtain ⟨r,_,hold⟩ := playSeatAt68 (k:=k) away nn v (fun _ h => fitLarge68 front extra h)
    exact ⟨_,r,Or.inr hold⟩
  have vertRoom : F .south+2≤sideDist42 n .south b ∨ F .north+2≤sideDist42 n .north b := by
    have h := room.2
    simp [sideDist42]
    omega
  have horizRoom : F .west+2≤sideDist42 n .west b ∨ F .east+2≤sideDist42 n .east b := by
    have h := room.1
    simp [sideDist42]
    omega
  rcases opposite with ⟨eq,apart⟩|⟨eq,apart⟩|⟨eq,apart⟩|⟨eq,apart⟩
  · rcases vertRoom with south|north
    · let a : Seat68 := { axhr.a with lead := (0,-1) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ south
      simp [a,close57,add45,abs_le]
      omega
    · let a : Seat68 := { axhr.b with lead := (0,1) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ north
      simp [a,close57,add45,abs_le]
      omega
  · rcases vertRoom with south|north
    · let a : Seat68 := { axhl.a with lead := (0,-1) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ south
      simp [a,close57,add45,abs_le]
      omega
    · let a : Seat68 := { axhl.b with lead := (0,1) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ north
      simp [a,close57,add45,abs_le]
      omega
  · rcases horizRoom with west|east
    · let a : Seat68 := { axvu.a with lead := (-1,0) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ west
      simp [a,close57,add45,abs_le]
      omega
    · let a : Seat68 := { axvu.b with lead := (1,0) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ east
      simp [a,close57,add45,abs_le]
      omega
  · rcases horizRoom with west|east
    · let a : Seat68 := { axvd.a with lead := (-1,0) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ west
      simp [a,close57,add45,abs_le]
      omega
    · let a : Seat68 := { axvd.b with lead := (1,0) }
      refine play a (by rw [eq]; exact seatSound68 (by decide)) ?_ east
      simp [a,close57,add45,abs_le]
      omega

#print axioms acrossMount68
end OMA.S_oeis_a225551.SolLower68