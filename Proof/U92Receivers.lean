import U92Plan10

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem bay2T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,8,4⟩) :
    After n 6 (tr a (0,4)) (tr a (7,2)) (tr a (5,1)) :=
  checkedAfter91 (children:=[(4,0),(4,1),(6,0)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_0 fit),
    link91 (d:=4) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_1 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_2 fit),
    True.intro⟩

theorem bay3F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,7,4⟩) :
    After n 7 (tr a (0,4)) (tr a (7,3)) (tr a (6,1)) :=
  checkedAfter91 (children:=[(5,0),(5,2),(6,0)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_3 fit),
    link91 (d:=5) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_4 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_5 fit),
    True.intro⟩

theorem bay3T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,8⟩) :
    After n 7 (tr a (0,4)) (tr a (7,3)) (tr a (5,2)) :=
  checkedAfter91 (children:=[(4,1),(4,2),(6,1)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_11 fit),
    link91 (d:=4) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_19 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_20 fit),
    True.intro⟩

theorem bay4F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨0,8,4⟩) :
    After n 8 (tr a (0,4)) (tr a (7,4)) (tr a (6,2)) :=
  checkedAfter91 (children:=[(5,1),(5,3),(6,1)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_21 fit),
    link91 (d:=5) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_22 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_25 fit),
    True.intro⟩

theorem bay4T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,10,5⟩) :
    After n 9 (tr a (0,4)) (tr a (7,4)) (tr a (5,3)) :=
  checkedAfter91 (children:=[(4,2),(4,3),(6,2)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_26 fit),
    link91 (d:=4) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_40 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_42 fit),
    True.intro⟩

theorem bay5F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,9,5⟩) :
    After n 9 (tr a (0,4)) (tr a (7,5)) (tr a (6,3)) :=
  checkedAfter91 (children:=[(5,2),(5,4),(6,2)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2457 fit),
    link91 (d:=5) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2458 fit),
    link91 (d:=6) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2474 fit),
    True.intro⟩

theorem bay5T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,8,5⟩) :
    After n 9 (tr a (0,4)) (tr a (7,5)) (tr a (5,4)) :=
  checkedAfter91 (children:=[(4,3),(4,4),(6,3)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1486 fit),
    link91 (d:=4) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_43 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_44 fit),
    True.intro⟩

theorem bay6F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,9,6⟩) :
    After n 11 (tr a (0,4)) (tr a (7,6)) (tr a (6,4)) :=
  checkedAfter91 (children:=[(5,3),(5,5),(6,3)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_45 fit),
    link91 (d:=5) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_51 fit),
    link91 (d:=6) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2475 fit),
    True.intro⟩

theorem bay6T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,6⟩) :
    After n 11 (tr a (0,4)) (tr a (7,6)) (tr a (5,5)) :=
  checkedAfter91 (children:=[(4,4),(4,5),(6,4)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2434 fit),
    link91 (d:=4) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_67 fit),
    link91 (d:=6) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_69 fit),
    True.intro⟩

theorem bay7F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,10,9⟩) :
    After n 13 (tr a (0,4)) (tr a (7,7)) (tr a (6,5)) :=
  checkedAfter91 (children:=[(5,4),(5,6),(6,4)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2444 fit),
    link91 (d:=5) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1490 fit),
    link91 (d:=6) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_70 fit),
    True.intro⟩

theorem bay7T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,11,7⟩) :
    After n 13 (tr a (0,4)) (tr a (7,7)) (tr a (5,6)) :=
  checkedAfter91 (children:=[(4,5),(4,6),(6,5)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_73 fit),
    link91 (d:=4) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_96 fit),
    link91 (d:=6) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem bay8F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,10,9⟩) :
    After n 15 (tr a (0,4)) (tr a (7,8)) (tr a (6,6)) :=
  checkedAfter91 (children:=[(5,5),(5,7),(6,5)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_97 fit),
    link91 (d:=5) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_125 fit),
    link91 (d:=6) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1543 fit),
    True.intro⟩

theorem bay8T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,8⟩) :
    After n 18 (tr a (0,4)) (tr a (7,8)) (tr a (5,7)) :=
  checkedAfter91 (children:=[(4,6),(4,7),(6,6)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_133 fit),
    link91 (d:=4) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_172 fit),
    link91 (d:=6) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_188 fit),
    True.intro⟩

theorem bay9F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,13,9⟩) :
    After n 19 (tr a (0,4)) (tr a (7,9)) (tr a (6,7)) :=
  checkedAfter91 (children:=[(5,6),(5,8),(6,6)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_945 fit),
    link91 (d:=5) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_367 fit),
    link91 (d:=6) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_961 fit),
    True.intro⟩

theorem bay9T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,11,9⟩) :
    After n 20 (tr a (0,4)) (tr a (7,9)) (tr a (5,8)) :=
  checkedAfter91 (children:=[(4,7),(4,8),(6,7)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_372 fit),
    link91 (d:=4) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_450 fit),
    link91 (d:=6) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_456 fit),
    True.intro⟩

theorem bay10F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,14,10⟩) :
    After n 22 (tr a (0,4)) (tr a (7,10)) (tr a (6,8)) :=
  checkedAfter91 (children:=[(5,7),(5,9),(6,7)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_458 fit),
    link91 (d:=5) (m:=false) (c:=⟨-13,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_569 fit),
    link91 (d:=6) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_613 fit),
    True.intro⟩

theorem bay10T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,12,10⟩) :
    After n 25 (tr a (0,4)) (tr a (7,10)) (tr a (5,9)) :=
  checkedAfter91 (children:=[(4,8),(4,9),(6,8)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_614 fit),
    link91 (d:=4) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_705 fit),
    link91 (d:=6) (m:=false) (c:=⟨-14,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_717 fit),
    True.intro⟩

theorem bay11F92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,15,12⟩) :
    After n 26 (tr a (0,4)) (tr a (7,11)) (tr a (6,9)) :=
  checkedAfter91 (children:=[(5,8),(5,10),(6,8)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_718 fit),
    link91 (d:=5) (m:=false) (c:=⟨-16,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_926 fit),
    link91 (d:=6) (m:=false) (c:=⟨-14,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_927 fit),
    True.intro⟩

theorem bay11T92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,15,12⟩) :
    After n 28 (tr a (0,4)) (tr a (7,11)) (tr a (5,10)) :=
  checkedAfter91 (children:=[(4,9),(4,10),(6,9)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-14,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_956 fit),
    link91 (d:=4) (m:=false) (c:=⟨-17,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1002 fit),
    link91 (d:=6) (m:=false) (c:=⟨-17,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1006 fit),
    True.intro⟩

/-- The previously missing (4,9) reply at height eleven. -/
theorem tightReply92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,14,11⟩) :
    Win n 24 (tr a (0,4)) (tr a (7,11)) (tr a (4,9)) := by
  simpa [place91] using (link91 (d:=4) (m:=false)
    (c:=⟨-14,10,11⟩) g (by decide) (by decide : 24≤24) (fun _ fit=>seat92_956 fit))

def cutPoint92 (v : ℤ) (s : Bool) : Point := if s then (5,v-1) else (6,v-2)

def house1192 : Hull91 := ⟨-13,15,12⟩

theorem bayTable1192 {n : ℕ} {a v : ℤ} {s : Bool}
    (g : Room91 n a house1192) (row : 2≤v ∧ v≤11) (touch : s=false → 3≤v) :
    After n (v.toNat+17) (tr a (0,4)) (tr a (7,v)) (tr a (cutPoint92 v s)) := by
  have vcases : v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 := by omega
  rcases vcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases s
    · have bad : (3:ℤ)≤2 := touch rfl
      omega
    · have fit : Room91 n a ⟨-1,8,4⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay2T92 fit) (by decide : 6≤19)
  · cases s
    · have fit : Room91 n a ⟨-1,7,4⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay3F92 fit) (by decide : 7≤20)
    · have fit : Room91 n a ⟨-2,8,8⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay3T92 fit) (by decide : 7≤20)
  · cases s
    · have fit : Room91 n a ⟨0,8,4⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay4F92 fit) (by decide : 8≤21)
    · have fit : Room91 n a ⟨-2,10,5⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay4T92 fit) (by decide : 9≤21)
  · cases s
    · have fit : Room91 n a ⟨-1,9,5⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay5F92 fit) (by decide : 9≤22)
    · have fit : Room91 n a ⟨-1,8,5⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay5T92 fit) (by decide : 9≤22)
  · cases s
    · have fit : Room91 n a ⟨-1,9,6⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay6F92 fit) (by decide : 11≤23)
    · have fit : Room91 n a ⟨-4,8,6⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay6T92 fit) (by decide : 11≤23)
  · cases s
    · have fit : Room91 n a ⟨-2,10,9⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay7F92 fit) (by decide : 13≤24)
    · have fit : Room91 n a ⟨-4,11,7⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay7T92 fit) (by decide : 13≤24)
  · cases s
    · have fit : Room91 n a ⟨-4,10,9⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay8F92 fit) (by decide : 15≤25)
    · have fit : Room91 n a ⟨-6,9,8⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay8T92 fit) (by decide : 18≤25)
  · cases s
    · have fit : Room91 n a ⟨-6,13,9⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay9F92 fit) (by decide : 19≤26)
    · have fit : Room91 n a ⟨-8,11,9⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay9T92 fit) (by decide : 20≤26)
  · cases s
    · have fit : Room91 n a ⟨-8,14,10⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay10F92 fit) (by decide : 22≤27)
    · have fit : Room91 n a ⟨-9,12,10⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay10T92 fit) (by decide : 25≤27)
  · cases s
    · have fit : Room91 n a ⟨-11,15,12⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay11F92 fit) (by decide : 26≤28)
    · have fit : Room91 n a ⟨-13,15,12⟩ := by simp [Room91,house1192] at *;omega
      simpa [cutPoint92] using moreAfter91 (bay11T92 fit) (by decide : 28≤28)

#print axioms tightReply92
#print axioms bay2T92
#print axioms bay3F92
#print axioms bay3T92
#print axioms bay4F92
#print axioms bay4T92
#print axioms bay5F92
#print axioms bay5T92
#print axioms bay6F92
#print axioms bay6T92
#print axioms bay7F92
#print axioms bay7T92
#print axioms bay8F92
#print axioms bay8T92
#print axioms bay9F92
#print axioms bay9T92
#print axioms bay10F92
#print axioms bay10T92
#print axioms bay11F92
#print axioms bay11T92
#print axioms bayTable1192

end OMA.S_oeis_a225551.SolUpper92
