import U92Receivers
import U93Rows0903
import U93Rows0904
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1004
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1103
import U93Rows1104

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-1,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5585 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5586 fit),
    True.intro⟩

theorem seat93_5588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5284 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5285 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    True.intro⟩

theorem seat93_5589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3188 fit),
    True.intro⟩

theorem seat93_5591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5284 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5285 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    True.intro⟩

theorem seat93_5592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5306 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    True.intro⟩

theorem seat93_5602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-4,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-4,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5513 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5520 fit),
    True.intro⟩

theorem seat93_5603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3481 fit),
    True.intro⟩

theorem seat93_5612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-6,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-6,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5604 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5611 fit),
    True.intro⟩

theorem seat93_5622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5619 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1159 fit),
    True.intro⟩

theorem seat93_5636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5553 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5556 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4591 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5557 fit),
    True.intro⟩

theorem seat93_5641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5637 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5640 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1998 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2019 fit),
    True.intro⟩

theorem seat93_5642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-7,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2032 fit),
    True.intro⟩

theorem seat93_5655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-4,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-4,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5442 fit),
    True.intro⟩

theorem seat93_5663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-4,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2050 fit),
    True.intro⟩

theorem seat93_5667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-5,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5666 fit),
    True.intro⟩

theorem seat93_5668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-6,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2057 fit),
    True.intro⟩

theorem seat93_5679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-7,11)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-6,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5676 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5678 fit),
    True.intro⟩

theorem seat93_5692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5662 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3422 fit),
    True.intro⟩

theorem seat93_5699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-7,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5698 fit),
    True.intro⟩

theorem seat93_5703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-3,9)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2050 fit),
    True.intro⟩

theorem seat93_5706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,15⟩) :
    Win n 12 (tr a (-3,9)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5704 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1796 fit),
    True.intro⟩

theorem seat93_5707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5662 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3422 fit),
    True.intro⟩

theorem seat93_5718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,15⟩) :
    Win n 12 (tr a (-2,8)) (tr a (6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5704 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1796 fit),
    True.intro⟩

theorem seat93_5719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_5724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-7,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5698 fit),
    True.intro⟩

theorem seat93_5725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4755 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4757 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_5739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-9,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-9,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5726 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5738 fit),
    True.intro⟩

theorem seat93_5755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-6,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-6,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5676 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5678 fit),
    True.intro⟩

theorem seat93_5762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-6,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5756 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5761 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2149 fit),
    True.intro⟩

theorem seat93_5763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-8,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-7,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2159 fit),
    True.intro⟩

theorem seat93_5775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-9,11)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-8,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5774 fit),
    True.intro⟩

theorem seat93_5783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,11⟩) :
    Win n 12 (tr a (-11,11)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,11)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5782 fit),
    True.intro⟩

theorem seat93_5798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-5,9)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5756 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5761 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2149 fit),
    True.intro⟩

theorem seat93_5804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 12 (tr a (-5,9)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5799 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2164 fit),
    True.intro⟩

theorem seat93_5805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4755 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4757 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_5811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,15⟩) :
    Win n 12 (tr a (-8,10)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-8,10)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5774 fit),
    True.intro⟩

theorem seat93_5823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-8,10)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-7,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2169 fit),
    True.intro⟩

theorem seat93_5824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-9,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-9,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5726 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5738 fit),
    True.intro⟩

theorem seat93_5825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-10,10)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2178 fit),
    True.intro⟩

theorem seat93_5832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 12 (tr a (-11,10)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,10)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5831 fit),
    True.intro⟩

theorem seat93_5851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3463 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    True.intro⟩

theorem seat93_5860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 12 (tr a (-4,8)) (tr a (6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5799 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2164 fit),
    True.intro⟩

theorem seat93_5861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_5862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-5,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3463 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    True.intro⟩

theorem seat93_5871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-7,9)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-7,9)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5821 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2169 fit),
    True.intro⟩

theorem seat93_5884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,15⟩) :
    Win n 12 (tr a (-7,9)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5872 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5878 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5881 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5883 fit),
    True.intro⟩

theorem seat93_5886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-8,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3618 fit),
    True.intro⟩

theorem seat93_5887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-9,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5881 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5883 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4660 fit),
    True.intro⟩

theorem seat93_5889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-9,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3618 fit),
    True.intro⟩

theorem seat93_5894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-11,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,9)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5893 fit),
    True.intro⟩

theorem seat93_5896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,12⟩) :
    Win n 12 (tr a (-11,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4659 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4663 fit),
    True.intro⟩

theorem seat93_5923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,13⟩) :
    Win n 12 (tr a (-10,10)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5906 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5922 fit),
    True.intro⟩

theorem seat93_5925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,10⟩) :
    Win n 12 (tr a (-12,10)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,10)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5924 fit),
    True.intro⟩

theorem seat93_5936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-10,9)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5934 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5935 fit),
    True.intro⟩

theorem seat93_5938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,12⟩) :
    Win n 12 (tr a (-11,9)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,8)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5937 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4663 fit),
    True.intro⟩

theorem seat93_6005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6000 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6004 fit),
    True.intro⟩

theorem seat93_6014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3002 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3011 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6009 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6013 fit),
    True.intro⟩

theorem seat93_6015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6013 fit),
    True.intro⟩

theorem seat93_6020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6013 fit),
    True.intro⟩

theorem seat93_6021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_6120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-10,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6119 fit),
    True.intro⟩

theorem seat93_6130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-9,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6113 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6129 fit),
    True.intro⟩

theorem seat93_6146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-10,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6145 fit),
    True.intro⟩

theorem seat93_6170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-9,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6169 fit),
    True.intro⟩

theorem seat93_6174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 12 (tr a (-9,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6140 fit),
    True.intro⟩

theorem seat93_6175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-11,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6145 fit),
    True.intro⟩

theorem seat93_6181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 12 (tr a (-10,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6119 fit),
    True.intro⟩

theorem seat93_6192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-10,6)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6191 fit),
    True.intro⟩

theorem seat93_6197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,6⟩) :
    Win n 12 (tr a (-11,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6196 fit),
    True.intro⟩

theorem seat93_6206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-9,6)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6205 fit),
    True.intro⟩

theorem seat93_6216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-10,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6208 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6215 fit),
    True.intro⟩

theorem seat93_6218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 12 (tr a (-10,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6208 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6215 fit),
    True.intro⟩

theorem seat93_6219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6191 fit),
    True.intro⟩

theorem seat93_6220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,4)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4003 fit),
    True.intro⟩

theorem seat93_6232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,8⟩) :
    Win n 12 (tr a (-11,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6228 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4003 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6231 fit),
    True.intro⟩

theorem seat93_6240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 12 (tr a (-10,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6239 fit),
    True.intro⟩

theorem seat93_6242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,6⟩) :
    Win n 12 (tr a (-12,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6241 fit),
    True.intro⟩

theorem seat93_6247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,8⟩) :
    Win n 12 (tr a (-11,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6231 fit),
    True.intro⟩

theorem seat93_6314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 12 (tr a (-10,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6308 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6313 fit),
    True.intro⟩

theorem seat93_6326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-9,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6317 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6325 fit),
    True.intro⟩

theorem seat93_6328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,8⟩) :
    Win n 12 (tr a (-10,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6228 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4003 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6231 fit),
    True.intro⟩

theorem seat93_6350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-10,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6342 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6349 fit),
    True.intro⟩

theorem seat93_6361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,4⟩) :
    Win n 12 (tr a (-10,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6360 fit),
    True.intro⟩

theorem seat93_6366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 12 (tr a (-11,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6365 fit),
    True.intro⟩

theorem seat93_6369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6308 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6313 fit),
    True.intro⟩

theorem seat93_6379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 12 (tr a (-10,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6371 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6378 fit),
    True.intro⟩

theorem seat93_6380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6360 fit),
    True.intro⟩

theorem seat93_6389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,2)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6387 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6388 fit),
    True.intro⟩

theorem seat93_6403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6388 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6402 fit),
    True.intro⟩

theorem seat93_6411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 12 (tr a (-10,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6410 fit),
    True.intro⟩

theorem seat93_6413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 12 (tr a (-12,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6412 fit),
    True.intro⟩

theorem seat93_6418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6397 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6402 fit),
    True.intro⟩

theorem seat93_6424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-10,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6342 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6349 fit),
    True.intro⟩

theorem seat93_6430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,7⟩) :
    Win n 12 (tr a (-10,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6428 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6429 fit),
    True.intro⟩

theorem seat93_6432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 12 (tr a (-12,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6431 fit),
    True.intro⟩

theorem seat93_6435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-9,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6317 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6325 fit),
    True.intro⟩

theorem seat93_6453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6448 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6452 fit),
    True.intro⟩

theorem seat93_6457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,4⟩) :
    Win n 12 (tr a (-12,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6452 fit),
    True.intro⟩

theorem seat93_6462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 12 (tr a (-10,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6371 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6378 fit),
    True.intro⟩

theorem seat93_6470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,3⟩) :
    Win n 12 (tr a (-10,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6469 fit),
    True.intro⟩

theorem seat93_6474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 12 (tr a (-11,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6473 fit),
    True.intro⟩

theorem seat93_6478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-9,2)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6469 fit),
    True.intro⟩

theorem seat93_6480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 12 (tr a (-10,2)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6388 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6402 fit),
    True.intro⟩

theorem seat93_6503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 12 (tr a (-9,3)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6360 fit),
    True.intro⟩

theorem seat93_6518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 12 (tr a (-11,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6505 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6517 fit),
    True.intro⟩

theorem seat93_6522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,3⟩) :
    Win n 12 (tr a (-12,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6521 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6517 fit),
    True.intro⟩

theorem seat93_6527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 12 (tr a (-10,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6448 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6452 fit),
    True.intro⟩

theorem seat93_6534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,3⟩) :
    Win n 12 (tr a (-10,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6533 fit),
    True.intro⟩

theorem seat93_6539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 12 (tr a (-11,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6535 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6538 fit),
    True.intro⟩

theorem seat93_6542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,2)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4498 fit),
    True.intro⟩

theorem seat93_6544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 12 (tr a (-10,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6505 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6517 fit),
    True.intro⟩

theorem seat93_6546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 12 (tr a (-10,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6505 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6517 fit),
    True.intro⟩

theorem seat93_6547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6533 fit),
    True.intro⟩

theorem seat93_6558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6552 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6556 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6557 fit),
    True.intro⟩

theorem seat93_6571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6570 fit),
    True.intro⟩

theorem seat93_6578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 12 (tr a (-10,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6575 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6577 fit),
    True.intro⟩

theorem seat93_6580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,2⟩) :
    Win n 12 (tr a (-12,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6579 fit),
    True.intro⟩

theorem seat93_6585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6566 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6570 fit),
    True.intro⟩

theorem seat93_6594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 12 (tr a (-10,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6591 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6593 fit),
    True.intro⟩

theorem seat93_6596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,3⟩) :
    Win n 12 (tr a (-12,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6595 fit),
    True.intro⟩

theorem seat93_6616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-4,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_95 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_136 fit),
    True.intro⟩

theorem seat93_6656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 12 (tr a (-3,6)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_670 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_78 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6655 fit),
    True.intro⟩

theorem seat93_6657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-4,6)) (tr a (-5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_357 fit),
    True.intro⟩

theorem seat93_6787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-9,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6169 fit),
    True.intro⟩

theorem seat93_6794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-10,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6793 fit),
    True.intro⟩

theorem seat93_6830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-8,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6827 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6828 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6829 fit),
    True.intro⟩

theorem seat93_6847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6191 fit),
    True.intro⟩

theorem seat93_6853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,8⟩) :
    Win n 12 (tr a (-10,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6849 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6852 fit),
    True.intro⟩

theorem seat93_6858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-9,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6113 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6129 fit),
    True.intro⟩

theorem seat93_6859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-9,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6827 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6828 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6829 fit),
    True.intro⟩

#print axioms seat93_6859

end OMA.S_oeis_a225551.SolUpper93
