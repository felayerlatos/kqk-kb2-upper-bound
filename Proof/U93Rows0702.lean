import U92Receivers
import U93Rows0300
import U93Rows0400
import U93Rows0401
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2547 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2549 fit),
    True.intro⟩

theorem seat93_2551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem seat93_2559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2552 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2558 fit),
    True.intro⟩

theorem seat93_2565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 7 (tr a (-5,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_373 fit),
    True.intro⟩

theorem seat93_2566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,2⟩) :
    Win n 7 (tr a (-7,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_2568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_2572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2495 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2499 fit),
    True.intro⟩

theorem seat93_2581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_938 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_947 fit),
    True.intro⟩

theorem seat93_2582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 7 (tr a (-7,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_2584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 7 (tr a (-7,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2350 fit),
    True.intro⟩

theorem seat93_2629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-6,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2173 fit),
    True.intro⟩

theorem seat93_2644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 7 (tr a (-6,7)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2073 fit),
    True.intro⟩

theorem seat93_2650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1894 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1895 fit),
    True.intro⟩

theorem seat93_2657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1538 fit),
    True.intro⟩

theorem seat93_2661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-7,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_963 fit),
    True.intro⟩

theorem seat93_2700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_2729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1091 fit),
    True.intro⟩

theorem seat93_2733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-4,7)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_2735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1372 fit),
    True.intro⟩

theorem seat93_2737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_2738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_2752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1066 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1068 fit),
    True.intro⟩

theorem seat93_2753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat93_2761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_603 fit),
    True.intro⟩

theorem seat93_2764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_589 fit),
    True.intro⟩

theorem seat93_2765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_2766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_2813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_2870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2849 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2850 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2869 fit),
    True.intro⟩

theorem seat93_2877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2872 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2876 fit),
    True.intro⟩

theorem seat93_2879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,10)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2874 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2878 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2875 fit),
    True.intro⟩

theorem seat93_2893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-4,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2883 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2884 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2892 fit),
    True.intro⟩

theorem seat93_2895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,10⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2868 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2869 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2850 fit),
    True.intro⟩

theorem seat93_2896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2872 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2876 fit),
    True.intro⟩

theorem seat93_2897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_2906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2875 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2876 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2873 fit),
    True.intro⟩

theorem seat93_2908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,10⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,10)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2874 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2878 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2875 fit),
    True.intro⟩

theorem seat93_2922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_2923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat93_2924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(4,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2892 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2884 fit),
    True.intro⟩

theorem seat93_2925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2868 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2869 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2850 fit),
    True.intro⟩

theorem seat93_2940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (5,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(5,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2935 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2936 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2937 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2939 fit),
    True.intro⟩

theorem seat93_2942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,10⟩) :
    Win n 7 (tr a (0,5)) (tr a (6,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat93_2954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-7,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-7,10)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2943 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2944 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2953 fit),
    True.intro⟩

theorem seat93_3003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_3053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    True.intro⟩

theorem seat93_3068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_3207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1230 fit),
    True.intro⟩

theorem seat93_3209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1018 fit),
    True.intro⟩

theorem seat93_3210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1626 fit),
    True.intro⟩

theorem seat93_3214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3213 fit),
    True.intro⟩

theorem seat93_3215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_3216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_3221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-5,7)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_3232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 7 (tr a (-3,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_3233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-5,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_3271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1071 fit),
    True.intro⟩

theorem seat93_3274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3273 fit),
    True.intro⟩

theorem seat93_3290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2023 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2024 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3289 fit),
    True.intro⟩

theorem seat93_3296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    True.intro⟩

theorem seat93_3297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (0,7)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1091 fit),
    True.intro⟩

theorem seat93_3301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1719 fit),
    True.intro⟩

theorem seat93_3303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1000 fit),
    True.intro⟩

theorem seat93_3304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

theorem seat93_3315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3314 fit),
    True.intro⟩

theorem seat93_3317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_589 fit),
    True.intro⟩

theorem seat93_3318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_585 fit),
    True.intro⟩

theorem seat93_3369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-3,7)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1133 fit),
    True.intro⟩

theorem seat93_3396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-4,7)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1244 fit),
    True.intro⟩

theorem seat93_3399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3398 fit),
    True.intro⟩

theorem seat93_3401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1247 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1248 fit),
    True.intro⟩

theorem seat93_3402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_592 fit),
    True.intro⟩

theorem seat93_3452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    True.intro⟩

theorem seat93_3569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 7 (tr a (-1,7)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    True.intro⟩

theorem seat93_3572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3571 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1395 fit),
    True.intro⟩

theorem seat93_3573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 7 (tr a (0,6)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3289 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2024 fit),
    True.intro⟩

theorem seat93_3628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_3746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,5)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_848 fit),
    True.intro⟩

theorem seat93_3808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 7 (tr a (-4,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1678 fit),
    True.intro⟩

theorem seat93_3810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_132 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1678 fit),
    True.intro⟩

theorem seat93_3816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2426 fit),
    True.intro⟩

theorem seat93_3831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 7 (tr a (-5,2)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2334 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2346 fit),
    True.intro⟩

theorem seat93_3833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2426 fit),
    True.intro⟩

theorem seat93_3839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3838 fit),
    True.intro⟩

theorem seat93_3844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3841 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    True.intro⟩

theorem seat93_3847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,3⟩) :
    Win n 7 (tr a (-7,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3846 fit),
    True.intro⟩

theorem seat93_3850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 7 (tr a (-7,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_3859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2498 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2516 fit),
    True.intro⟩

theorem seat93_3863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 7 (tr a (-8,1)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_3867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 7 (tr a (-4,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem seat93_3875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-4,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_935 fit),
    True.intro⟩

theorem seat93_3877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-4,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_935 fit),
    True.intro⟩

theorem seat93_3924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 7 (tr a (-5,1)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2444 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_408 fit),
    True.intro⟩

theorem seat93_3926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2495 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2499 fit),
    True.intro⟩

theorem seat93_3927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2547 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2549 fit),
    True.intro⟩

theorem seat93_3928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 7 (tr a (-5,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3841 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    True.intro⟩

theorem seat93_3929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,3⟩) :
    Win n 7 (tr a (-7,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3846 fit),
    True.intro⟩

theorem seat93_3932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 7 (tr a (-7,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_3942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 7 (tr a (-8,0)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_3946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 7 (tr a (-4,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1701 fit),
    True.intro⟩

theorem seat93_3950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3949 fit),
    True.intro⟩

theorem seat93_3955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 7 (tr a (-2,1)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,1)) (t:=(2,4)) (children:=[(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3954 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_933 fit),
    True.intro⟩

theorem seat93_3956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 7 (tr a (-4,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1701 fit),
    True.intro⟩

theorem seat93_3968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 7 (tr a (-5,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2547 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2549 fit),
    True.intro⟩

theorem seat93_3969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,2⟩) :
    Win n 7 (tr a (-7,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_3971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_3975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3846 fit),
    True.intro⟩

theorem seat93_3983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 7 (tr a (-5,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3838 fit),
    True.intro⟩

theorem seat93_3984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,2⟩) :
    Win n 7 (tr a (-7,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_3986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 7 (tr a (-7,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_3998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3997 fit),
    True.intro⟩

theorem seat93_4011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2449 fit),
    True.intro⟩

theorem seat93_4053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_13 fit),
    True.intro⟩

theorem seat93_4054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 7 (tr a (-4,4)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_87 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1245 fit),
    True.intro⟩

theorem seat93_4055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-4,4)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1018 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1029 fit),
    True.intro⟩

theorem seat93_4353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-5,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3949 fit),
    True.intro⟩

theorem seat93_4447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 7 (tr a (-5,0)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2498 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2516 fit),
    True.intro⟩

theorem seat93_4449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 7 (tr a (-6,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3846 fit),
    True.intro⟩

theorem seat93_4452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 7 (tr a (-7,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3862 fit),
    True.intro⟩

theorem seat93_4458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,5⟩) :
    Win n 7 (tr a (-2,2)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,2)) (t:=(4,4)) (children:=[(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_925 fit),
    True.intro⟩

theorem seat93_4482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,2)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_4481 fit),
    True.intro⟩

theorem seat93_4495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 7 (tr a (-7,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2521 fit),
    True.intro⟩

theorem seat93_4545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-5,2)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_373 fit),
    True.intro⟩

theorem seat93_4546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-6,2)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-6,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2426 fit),
    True.intro⟩

theorem seat93_4600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-5,7)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_4601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 7 (tr a (-5,7)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1197 fit),
    True.intro⟩

theorem seat93_4613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 7 (tr a (-7,6)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-7,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat93_4732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1066 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1067 fit),
    True.intro⟩

theorem seat93_4750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 7 (tr a (-1,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    True.intro⟩

theorem seat93_4848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_477 fit),
    True.intro⟩

#print axioms seat93_4848

end OMA.S_oeis_a225551.SolUpper93
