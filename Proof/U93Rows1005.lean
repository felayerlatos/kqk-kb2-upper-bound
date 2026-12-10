import U92Receivers
import U93Rows0702
import U93Rows0703
import U93Rows0802
import U93Rows0803
import U93Rows0804
import U93Rows0900
import U93Rows0903
import U93Rows0904

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 10 (tr a (-6,3)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,3)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3811 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1713 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1721 fit),
    True.intro⟩

theorem seat93_6970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,1)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2572 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6968 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6969 fit),
    True.intro⟩

theorem seat93_6972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 10 (tr a (-8,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4454 fit),
    True.intro⟩

theorem seat93_6988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 10 (tr a (-8,0)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_7017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 10 (tr a (-8,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7016 fit),
    True.intro⟩

theorem seat93_7018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 10 (tr a (-10,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_7025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6395 fit),
    True.intro⟩

theorem seat93_7064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 10 (tr a (-7,0)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4466 fit),
    True.intro⟩

theorem seat93_7066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 10 (tr a (-9,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_7069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 10 (tr a (-10,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6515 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_7074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 10 (tr a (-10,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_7081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 10 (tr a (-8,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6511 fit),
    True.intro⟩

theorem seat93_7084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,2⟩) :
    Win n 10 (tr a (-10,1)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_7085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 10 (tr a (-10,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6564 fit),
    True.intro⟩

theorem seat93_7100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 10 (tr a (-10,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6536 fit),
    True.intro⟩

theorem seat93_7108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 10 (tr a (-10,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6564 fit),
    True.intro⟩

theorem seat93_7148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 10 (tr a (-10,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6564 fit),
    True.intro⟩

theorem seat93_7156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,2⟩) :
    Win n 10 (tr a (-10,0)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-10,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6564 fit),
    True.intro⟩

theorem seat93_7184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 10 (tr a (-4,5)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1383 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_359 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1391 fit),
    True.intro⟩

theorem seat93_7361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7360 fit),
    True.intro⟩

theorem seat93_7362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_28 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_326 fit),
    True.intro⟩

theorem seat93_7411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_81 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_88 fit),
    True.intro⟩

#print axioms seat93_7411

end OMA.S_oeis_a225551.SolUpper93
