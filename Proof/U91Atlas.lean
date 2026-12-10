import U91Graph23

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem gate91_0 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,15,13⟩) :
    After n 22 (tr a (0,4)) (tr a (7,10)) (tr a (6,8)) :=
  checkedAfter91 (children:=[(5,7),(5,9),(6,7)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_440 fit),
    link91 (d:=5) (m:=false) (c:=⟨-16,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_964 fit),
    link91 (d:=6) (m:=false) (c:=⟨-17,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1576 fit),
    True.intro⟩

theorem gate91_1 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,11,8⟩) :
    After n 17 (tr a (0,3)) (tr a (6,8)) (tr a (5,6)) :=
  checkedAfter91 (children:=[(4,5),(4,7),(5,5)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_326 fit),
    link91 (d:=4) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_332 fit),
    link91 (d:=5) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_438 fit),
    True.intro⟩

theorem gate91_2 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,8⟩) :
    After n 21 (tr a (0,3)) (tr a (6,8)) (tr a (4,7)) :=
  checkedAfter91 (children:=[(3,6),(3,7),(5,6)]) g (by decide) ⟨
    link91 (d:=3) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1723 fit),
    link91 (d:=3) (m:=false) (c:=⟨-13,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1994 fit),
    link91 (d:=5) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2117 fit),
    True.intro⟩

theorem gate91_3 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,12,8⟩) :
    After n 18 (tr a (0,3)) (tr a (7,8)) (tr a (5,7)) :=
  checkedAfter91 (children:=[(4,6),(4,7),(6,6)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2118 fit),
    link91 (d:=4) (m:=false) (c:=⟨-12,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2121 fit),
    link91 (d:=6) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2122 fit),
    True.intro⟩

theorem gate91_4 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,13,13⟩) :
    After n 18 (tr a (0,3)) (tr a (8,8)) (tr a (6,7)) :=
  checkedAfter91 (children:=[(5,6),(5,7),(7,6)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1554 fit),
    link91 (d:=5) (m:=false) (c:=⟨-12,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2123 fit),
    link91 (d:=7) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1574 fit),
    True.intro⟩

theorem gate91_5 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,11,9⟩) :
    After n 20 (tr a (0,4)) (tr a (6,9)) (tr a (5,7)) :=
  checkedAfter91 (children:=[(4,6),(4,8),(5,6)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2129 fit),
    link91 (d:=4) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2300 fit),
    link91 (d:=5) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2301 fit),
    True.intro⟩

theorem gate91_6 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,12,9⟩) :
    After n 22 (tr a (0,3)) (tr a (7,9)) (tr a (5,8)) :=
  checkedAfter91 (children:=[(4,7),(4,8),(6,7)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-14,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2338 fit),
    link91 (d:=4) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2373 fit),
    link91 (d:=6) (m:=false) (c:=⟨-14,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2389 fit),
    True.intro⟩

theorem gate91_7 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,13,9⟩) :
    After n 19 (tr a (0,4)) (tr a (7,9)) (tr a (6,7)) :=
  checkedAfter91 (children:=[(5,6),(5,8),(6,6)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_945 fit),
    link91 (d:=5) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_943 fit),
    link91 (d:=6) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_961 fit),
    True.intro⟩

theorem gate91_8 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,15,10⟩) :
    After n 21 (tr a (0,5)) (tr a (7,10)) (tr a (5,9)) :=
  checkedAfter91 (children:=[(4,8),(4,9),(6,8)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_707 fit),
    link91 (d:=4) (m:=false) (c:=⟨-15,11,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_783 fit),
    link91 (d:=6) (m:=false) (c:=⟨-15,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_963 fit),
    True.intro⟩

#print axioms gate91_0
#print axioms gate91_1
#print axioms gate91_2
#print axioms gate91_3
#print axioms gate91_4
#print axioms gate91_5
#print axioms gate91_6
#print axioms gate91_7
#print axioms gate91_8

end OMA.S_oeis_a225551.SolUpper91
