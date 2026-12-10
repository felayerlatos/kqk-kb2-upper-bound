import U93Rows1300
import U94Finish
import U95Root
import U96Foot1201
import U96Foot1300
import U96Foot1400

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1752 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1753 fit),
    True.intro⟩

theorem seat96_1420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,8)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1421 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1424 fit),
    True.intro⟩

theorem seat96_1589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,4),(0,6),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1405 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1590 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1394 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1591 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1593 fit),
    True.intro⟩

theorem seat96_1673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,8)) (t:=(-1,3)) (children:=[(0,6),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1674 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1679 fit),
    True.intro⟩

theorem seat96_1680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1688 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1694 fit),
    True.intro⟩

theorem seat96_1730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-3,3)) (children:=[(-1,4),(-1,6),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1681 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1688 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1739 fit),
    True.intro⟩

theorem seat96_1748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-1,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-1,3)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1731 fit),
    True.intro⟩

theorem seat96_1750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1752 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1753 fit),
    True.intro⟩

theorem seat96_1756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1757 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1828 fit),
    True.intro⟩

theorem seat96_1601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-3,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1602 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1054 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,10,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1631 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1654 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1655 fit),
    True.intro⟩

theorem seat96_1661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-3,3)) (children:=[(-1,4),(-1,6),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1419 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1444 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1662 fit),
    True.intro⟩

theorem seat96_1665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1444 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1449 fit),
    True.intro⟩

theorem seat96_1443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1444 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1449 fit),
    True.intro⟩

theorem seat96_1527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,8)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1528 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1418 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1529 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1566 fit),
    True.intro⟩

#print axioms seat96_1527

end OMA.S_oeis_a225551.SolUpper96
