import U92Receivers
import U93Rows1101
import U93Rows1102
import U93Rows1104
import U93Rows1105
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1203
import U93Rows1204
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U93Rows1303

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3103 fit),
    True.intro⟩

theorem seat93_5425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-3,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-3,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5409 fit),
    True.intro⟩

theorem seat93_5426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 14 (tr a (-3,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5311 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5312 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5313 fit),
    True.intro⟩

theorem seat93_5451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,15⟩) :
    Win n 14 (tr a (-5,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-5,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5450 fit),
    True.intro⟩

theorem seat93_5474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5470 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5473 fit),
    True.intro⟩

theorem seat93_5475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_5477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_5479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5312 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3393 fit),
    True.intro⟩

theorem seat93_5485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-4,10)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5483 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5484 fit),
    True.intro⟩

theorem seat93_5493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-4,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5483 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5484 fit),
    True.intro⟩

theorem seat93_5503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,15⟩) :
    Win n 14 (tr a (-4,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5494 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1888 fit),
    True.intro⟩

theorem seat93_5504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-6,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1900 fit),
    True.intro⟩

theorem seat93_5523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5522 fit),
    True.intro⟩

theorem seat93_5526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5421 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5524 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5525 fit),
    True.intro⟩

theorem seat93_5532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5421 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5524 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5525 fit),
    True.intro⟩

theorem seat93_5533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_5539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5536 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5534 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5538 fit),
    True.intro⟩

theorem seat93_5543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3138 fit),
    True.intro⟩

theorem seat93_5544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_5570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5569 fit),
    True.intro⟩

theorem seat93_5576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3201 fit),
    True.intro⟩

theorem seat93_5577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4766 fit),
    True.intro⟩

theorem seat93_5596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-3,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5595 fit),
    True.intro⟩

theorem seat93_5600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5598 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3198 fit),
    True.intro⟩

theorem seat93_5614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-4,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5601 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5613 fit),
    True.intro⟩

theorem seat93_5615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3201 fit),
    True.intro⟩

theorem seat93_5617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5598 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3198 fit),
    True.intro⟩

theorem seat93_5618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_5624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5623 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5547 fit),
    True.intro⟩

theorem seat93_5626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-4,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5623 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5547 fit),
    True.intro⟩

theorem seat93_5629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-6,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_5632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_5644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-7,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5635 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5633 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5643 fit),
    True.intro⟩

theorem seat93_5652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,15⟩) :
    Win n 14 (tr a (-5,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-5,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5450 fit),
    True.intro⟩

theorem seat93_5653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-5,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5483 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5484 fit),
    True.intro⟩

theorem seat93_5688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-7,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-7,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5669 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5687 fit),
    True.intro⟩

theorem seat93_5701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-5,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5700 fit),
    True.intro⟩

theorem seat93_5711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-6,10)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-6,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5702 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5708 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5710 fit),
    True.intro⟩

theorem seat93_5716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-6,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-6,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5702 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5708 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5710 fit),
    True.intro⟩

theorem seat93_5722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-6,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5717 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5720 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2068 fit),
    True.intro⟩

theorem seat93_5741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-7,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-7,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5740 fit),
    True.intro⟩

theorem seat93_5742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-8,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-7,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2088 fit),
    True.intro⟩

theorem seat93_5752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-7,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-7,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5669 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5687 fit),
    True.intro⟩

theorem seat93_5753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-7,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-6,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5702 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5708 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5710 fit),
    True.intro⟩

theorem seat93_5785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-9,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-9,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5784 fit),
    True.intro⟩

theorem seat93_5789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,15⟩) :
    Win n 14 (tr a (-3,9)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5494 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1888 fit),
    True.intro⟩

theorem seat93_5790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_5796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-9,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-9,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5784 fit),
    True.intro⟩

theorem seat93_5809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-9,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-8,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5797 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5806 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5808 fit),
    True.intro⟩

theorem seat93_5834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-11,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5810 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5833 fit),
    True.intro⟩

theorem seat93_5846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-5,9)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5717 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5720 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2068 fit),
    True.intro⟩

theorem seat93_5847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_5848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5721 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3590 fit),
    True.intro⟩

theorem seat93_5850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-7,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5721 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3590 fit),
    True.intro⟩

theorem seat93_5853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-9,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-9,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3600 fit),
    True.intro⟩

theorem seat93_5858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-8,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-8,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5797 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5806 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5808 fit),
    True.intro⟩

theorem seat93_5865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-8,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-7,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5859 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5863 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2195 fit),
    True.intro⟩

theorem seat93_5866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-9,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-9,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3600 fit),
    True.intro⟩

theorem seat93_5867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-10,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2209 fit),
    True.intro⟩

theorem seat93_5869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-11,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5810 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5833 fit),
    True.intro⟩

theorem seat93_5898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,15⟩) :
    Win n 14 (tr a (-11,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5870 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5888 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5897 fit),
    True.intro⟩

theorem seat93_5940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,13⟩) :
    Win n 14 (tr a (-13,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,10)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5926 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5897 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5939 fit),
    True.intro⟩

theorem seat93_5997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (0,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_5998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,10,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3044 fit),
    True.intro⟩

theorem seat93_6018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,10)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6017 fit),
    True.intro⟩

theorem seat93_6023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6022 fit),
    True.intro⟩

theorem seat93_6025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6022 fit),
    True.intro⟩

theorem seat93_6026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_6100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 14 (tr a (-7,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3754 fit),
    True.intro⟩

theorem seat93_6122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,11⟩) :
    Win n 14 (tr a (-9,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3762 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3769 fit),
    True.intro⟩

theorem seat93_6147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,10⟩) :
    Win n 14 (tr a (-11,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6146 fit),
    True.intro⟩

theorem seat93_6160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,11⟩) :
    Win n 14 (tr a (-9,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3762 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3769 fit),
    True.intro⟩

theorem seat93_6199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-11,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6198 fit),
    True.intro⟩

theorem seat93_6234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-11,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6206 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6217 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6233 fit),
    True.intro⟩

theorem seat93_6249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,10⟩) :
    Win n 14 (tr a (-13,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6243 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6248 fit),
    True.intro⟩

theorem seat93_6316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-9,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2478 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2590 fit),
    True.intro⟩

theorem seat93_6329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 14 (tr a (-11,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6326 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6327 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6328 fit),
    True.intro⟩

theorem seat93_6331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-9,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2478 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2590 fit),
    True.intro⟩

theorem seat93_6368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 14 (tr a (-11,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6367 fit),
    True.intro⟩

theorem seat93_6405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 14 (tr a (-11,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,4)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6369 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6370 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6404 fit),
    True.intro⟩

theorem seat93_6420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,2,8⟩) :
    Win n 14 (tr a (-13,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6404 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6419 fit),
    True.intro⟩

theorem seat93_6459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,8⟩) :
    Win n 14 (tr a (-12,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6433 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6454 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6458 fit),
    True.intro⟩

theorem seat93_6476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,8⟩) :
    Win n 14 (tr a (-11,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6475 fit),
    True.intro⟩

theorem seat93_6477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 14 (tr a (-9,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3922 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3992 fit),
    True.intro⟩

theorem seat93_6481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 14 (tr a (-11,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6478 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6480 fit),
    True.intro⟩

theorem seat93_6483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,2,8⟩) :
    Win n 14 (tr a (-12,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6404 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6419 fit),
    True.intro⟩

theorem seat93_6524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,2,8⟩) :
    Win n 14 (tr a (-12,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6523 fit),
    True.intro⟩

theorem seat93_6541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,4⟩) :
    Win n 14 (tr a (-11,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6504 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6527 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6540 fit),
    True.intro⟩

theorem seat93_6573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,4⟩) :
    Win n 14 (tr a (-11,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,2)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6542 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6545 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6546 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6572 fit),
    True.intro⟩

theorem seat93_6587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,4⟩) :
    Win n 14 (tr a (-13,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6581 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6572 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6586 fit),
    True.intro⟩

theorem seat93_6598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 14 (tr a (-11,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6504 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6527 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6540 fit),
    True.intro⟩

theorem seat93_6617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-3,7)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1153 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6615 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6616 fit),
    True.intro⟩

theorem seat93_6652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 14 (tr a (0,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4050 fit),
    True.intro⟩

theorem seat93_6659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(-4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6654 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6656 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6658 fit),
    True.intro⟩

theorem seat93_6677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-3,7)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1451 fit),
    True.intro⟩

theorem seat93_6678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-3,7)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1451 fit),
    True.intro⟩

theorem seat93_6781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,12⟩) :
    Win n 14 (tr a (-7,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2667 fit),
    True.intro⟩

theorem seat93_6786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,12⟩) :
    Win n 14 (tr a (-9,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2709 fit),
    True.intro⟩

theorem seat93_6795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,11⟩) :
    Win n 14 (tr a (-11,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6787 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6788 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6794 fit),
    True.intro⟩

theorem seat93_6832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 14 (tr a (-10,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4367 fit),
    True.intro⟩

theorem seat93_6846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-9,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4273 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4280 fit),
    True.intro⟩

theorem seat93_6854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 14 (tr a (-11,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6853 fit),
    True.intro⟩

theorem seat93_6856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-9,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4273 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4280 fit),
    True.intro⟩

theorem seat93_6871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-11,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6870 fit),
    True.intro⟩

theorem seat93_6886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 14 (tr a (-11,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6876 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6424 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6885 fit),
    True.intro⟩

theorem seat93_6893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,8⟩) :
    Win n 14 (tr a (-13,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6892 fit),
    True.intro⟩

theorem seat93_6906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,10⟩) :
    Win n 14 (tr a (-12,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6905 fit),
    True.intro⟩

theorem seat93_6909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 14 (tr a (-11,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6367 fit),
    True.intro⟩

theorem seat93_6910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 14 (tr a (-9,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4367 fit),
    True.intro⟩

theorem seat93_6913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 14 (tr a (-11,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6912 fit),
    True.intro⟩

theorem seat93_6915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,8⟩) :
    Win n 14 (tr a (-12,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6892 fit),
    True.intro⟩

theorem seat93_6956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 14 (tr a (-7,3)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3886 fit),
    True.intro⟩

theorem seat93_6962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 14 (tr a (-7,2)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4377 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4384 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4390 fit),
    True.intro⟩

theorem seat93_6992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 14 (tr a (-10,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6983 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6991 fit),
    True.intro⟩

theorem seat93_7003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 14 (tr a (-9,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4367 fit),
    True.intro⟩

theorem seat93_7007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,8⟩) :
    Win n 14 (tr a (-11,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6475 fit),
    True.intro⟩

theorem seat93_7023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,4⟩) :
    Win n 14 (tr a (-11,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,3)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7008 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7009 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7022 fit),
    True.intro⟩

theorem seat93_7030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,4⟩) :
    Win n 14 (tr a (-13,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7022 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7029 fit),
    True.intro⟩

theorem seat93_7039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,2,8⟩) :
    Win n 14 (tr a (-12,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6523 fit),
    True.intro⟩

theorem seat93_7043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 14 (tr a (-9,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4476 fit),
    True.intro⟩

theorem seat93_7047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 14 (tr a (-11,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,1)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7046 fit),
    True.intro⟩

theorem seat93_7049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 14 (tr a (-12,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7022 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7029 fit),
    True.intro⟩

theorem seat93_7077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 14 (tr a (-12,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7076 fit),
    True.intro⟩

theorem seat93_7089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,4⟩) :
    Win n 14 (tr a (-11,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7061 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7088 fit),
    True.intro⟩

theorem seat93_7099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,4⟩) :
    Win n 14 (tr a (-11,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7092 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7093 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7094 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7098 fit),
    True.intro⟩

theorem seat93_7112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,2,4⟩) :
    Win n 14 (tr a (-13,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7107 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7111 fit),
    True.intro⟩

theorem seat93_7116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 14 (tr a (-11,2)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7061 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7088 fit),
    True.intro⟩

theorem seat93_7133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 14 (tr a (-9,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4476 fit),
    True.intro⟩

theorem seat93_7151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 14 (tr a (-12,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7138 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7150 fit),
    True.intro⟩

theorem seat93_7160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 14 (tr a (-11,1)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-11,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7141 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7159 fit),
    True.intro⟩

#print axioms seat93_7160

end OMA.S_oeis_a225551.SolUpper93
