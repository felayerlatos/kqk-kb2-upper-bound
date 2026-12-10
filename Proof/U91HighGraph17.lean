import U91HighGraph16

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_1700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 6 (tr a (-2,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1477 fit),
    True.intro⟩

theorem highSeat91_1701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 6 (tr a (-4,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1477 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1484 fit),
    True.intro⟩

theorem highSeat91_1702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 7 (tr a (-3,1)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1701 fit),
    True.intro⟩

theorem highSeat91_1703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 6 (tr a (-3,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1687 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1688 fit),
    True.intro⟩

theorem highSeat91_1704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 4 (tr a (-3,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1537 fit),
    True.intro⟩

theorem highSeat91_1705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-4,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_792 fit),
    True.intro⟩

theorem highSeat91_1706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,3⟩) :
    Win n 5 (tr a (-5,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1704 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1705 fit),
    True.intro⟩

theorem highSeat91_1707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 7 (tr a (-4,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1690 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1703 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1706 fit),
    True.intro⟩

theorem highSeat91_1708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 6 (tr a (-3,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(3,4)) (children:=[(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1483 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1477 fit),
    True.intro⟩

theorem highSeat91_1709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 6 (tr a (-3,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1477 fit),
    True.intro⟩

theorem highSeat91_1710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1477 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1484 fit),
    True.intro⟩

theorem highSeat91_1711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem highSeat91_1712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 8 (tr a (-5,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1702 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    True.intro⟩

theorem highSeat91_1713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 9 (tr a (-5,3)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,2)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1712 fit),
    True.intro⟩

theorem highSeat91_1714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-6,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1669 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1673 fit),
    True.intro⟩

theorem highSeat91_1715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1693 fit),
    True.intro⟩

theorem highSeat91_1716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1704 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1705 fit),
    True.intro⟩

theorem highSeat91_1717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-5,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,1)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1539 fit),
    True.intro⟩

theorem highSeat91_1718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1715 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem highSeat91_1719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 7 (tr a (-6,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1715 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1710 fit),
    True.intro⟩

theorem highSeat91_1720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1719 fit),
    True.intro⟩

theorem highSeat91_1721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1697 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1720 fit),
    True.intro⟩

theorem highSeat91_1722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 10 (tr a (-6,3)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,3)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1713 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1721 fit),
    True.intro⟩

theorem highSeat91_1723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 12 (tr a (-7,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-6,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1675 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1654 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1722 fit),
    True.intro⟩

theorem highSeat91_1724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 13 (tr a (-6,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1723 fit),
    True.intro⟩

theorem highSeat91_1725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 14 (tr a (-5,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1724 fit),
    True.intro⟩

theorem highSeat91_1726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 15 (tr a (-4,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-4,4)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1570 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1627 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1725 fit),
    True.intro⟩

theorem highSeat91_1727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1620 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1726 fit),
    True.intro⟩

theorem highSeat91_1728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (6,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_947 fit),
    True.intro⟩

theorem highSeat91_1729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1203 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1207 fit),
    True.intro⟩

theorem highSeat91_1730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1207 fit),
    True.intro⟩

theorem highSeat91_1731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 15 (tr a (-1,5)) (tr a (6,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(6,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1730 fit),
    True.intro⟩

theorem highSeat91_1732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(0,8)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1614 fit),
    True.intro⟩

theorem highSeat91_1733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1610 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1613 fit),
    True.intro⟩

theorem highSeat91_1734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 15 (tr a (-3,5)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_857 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1015 fit),
    True.intro⟩

theorem highSeat91_1735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(5,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1733 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1734 fit),
    True.intro⟩

theorem highSeat91_1736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,8⟩) :
    Win n 17 (tr a (-2,4)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,4)) (t:=(6,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1619 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1735 fit),
    True.intro⟩

theorem highSeat91_1737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1620 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1726 fit),
    True.intro⟩

theorem highSeat91_1738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1499 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1500 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1558 fit),
    True.intro⟩

theorem highSeat91_1739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 16 (tr a (-4,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1208 fit),
    True.intro⟩

theorem highSeat91_1740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,9⟩) :
    Win n 18 (tr a (-3,4)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,4)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1562 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1736 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1737 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1738 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1739 fit),
    True.intro⟩

theorem highSeat91_1741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1448 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1449 fit),
    True.intro⟩

theorem highSeat91_1742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1188 fit),
    True.intro⟩

theorem highSeat91_1743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1742 fit),
    True.intro⟩

theorem highSeat91_1744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 17 (tr a (0,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,5)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1743 fit),
    True.intro⟩

theorem highSeat91_1745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 15 (tr a (-2,5)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(0,8)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1614 fit),
    True.intro⟩

theorem highSeat91_1746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 15 (tr a (-1,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1148 fit),
    True.intro⟩

theorem highSeat91_1747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 12 (tr a (-2,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_947 fit),
    True.intro⟩

theorem highSeat91_1748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1746 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1747 fit),
    True.intro⟩

theorem highSeat91_1749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-2,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_856 fit),
    True.intro⟩

theorem highSeat91_1750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_986 fit),
    True.intro⟩

theorem highSeat91_1751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_956 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_958 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_978 fit),
    True.intro⟩

theorem highSeat91_1752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (-4,5)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1012 fit),
    True.intro⟩

theorem highSeat91_1753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-4,5)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1750 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1752 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1015 fit),
    True.intro⟩

theorem highSeat91_1754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-3,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_949 fit),
    True.intro⟩

theorem highSeat91_1755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-4,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1013 fit),
    True.intro⟩

theorem highSeat91_1756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-4,5)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1755 fit),
    True.intro⟩

theorem highSeat91_1757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 15 (tr a (-3,5)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1756 fit),
    True.intro⟩

theorem highSeat91_1758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(0,8)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1614 fit),
    True.intro⟩

theorem highSeat91_1759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-4,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1755 fit),
    True.intro⟩

theorem highSeat91_1760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_950 fit),
    True.intro⟩

theorem highSeat91_1761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 14 (tr a (-5,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1181 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_950 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1189 fit),
    True.intro⟩

theorem highSeat91_1762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 15 (tr a (-4,5)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1202 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1761 fit),
    True.intro⟩

theorem highSeat91_1763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 16 (tr a (-3,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(-2,8)) (children:=[(-1,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1758 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1762 fit),
    True.intro⟩

theorem highSeat91_1764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,9⟩) :
    Win n 17 (tr a (-2,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1763 fit),
    True.intro⟩

theorem highSeat91_1765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1764 fit),
    True.intro⟩

theorem highSeat91_1766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1144 fit),
    True.intro⟩

theorem highSeat91_1767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1191 fit),
    True.intro⟩

theorem highSeat91_1768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1191 fit),
    True.intro⟩

theorem highSeat91_1769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1768 fit),
    True.intro⟩

theorem highSeat91_1770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 15 (tr a (-2,6)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(6,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1730 fit),
    True.intro⟩

theorem highSeat91_1771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (-3,6)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1169 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1438 fit),
    True.intro⟩

theorem highSeat91_1772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-3,6)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1195 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1439 fit),
    True.intro⟩

theorem highSeat91_1773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(5,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1770 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1772 fit),
    True.intro⟩

theorem highSeat91_1774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 16 (tr a (-2,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(5,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1733 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1734 fit),
    True.intro⟩

theorem highSeat91_1775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,9⟩) :
    Win n 19 (tr a (-3,4)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1197 fit),
    True.intro⟩

theorem highSeat91_1776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-3,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1458 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1489 fit),
    True.intro⟩

theorem highSeat91_1777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1208 fit),
    True.intro⟩

theorem highSeat91_1778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-5,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1755 fit),
    True.intro⟩

theorem highSeat91_1779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 17 (tr a (-4,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1776 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1777 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1778 fit),
    True.intro⟩

theorem highSeat91_1780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,9⟩) :
    Win n 19 (tr a (-5,4)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1251 fit),
    True.intro⟩

theorem highSeat91_1781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,9⟩) :
    Win n 20 (tr a (-5,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1775 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1780 fit),
    True.intro⟩

theorem highSeat91_1782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-5,4)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1724 fit),
    True.intro⟩

theorem highSeat91_1783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1557 fit),
    True.intro⟩

theorem highSeat91_1784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 14 (tr a (-5,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1724 fit),
    True.intro⟩

theorem highSeat91_1785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 13 (tr a (-6,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1723 fit),
    True.intro⟩

theorem highSeat91_1786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-5,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1557 fit),
    True.intro⟩

theorem highSeat91_1787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 14 (tr a (-5,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1631 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1724 fit),
    True.intro⟩

theorem highSeat91_1788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 10 (tr a (-5,3)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1547 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1555 fit),
    True.intro⟩

theorem highSeat91_1789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-3,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1644 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1646 fit),
    True.intro⟩

theorem highSeat91_1790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,7⟩) :
    Win n 10 (tr a (-2,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_990 fit),
    True.intro⟩

theorem highSeat91_1791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,7⟩) :
    Win n 13 (tr a (-2,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(4,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_979 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_996 fit),
    True.intro⟩

theorem highSeat91_1792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,7⟩) :
    Win n 14 (tr a (-3,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1790 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1502 fit),
    True.intro⟩

theorem highSeat91_1793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 13 (tr a (-5,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1501 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1557 fit),
    True.intro⟩

theorem highSeat91_1794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,7⟩) :
    Win n 15 (tr a (-5,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-4,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1793 fit),
    True.intro⟩

theorem highSeat91_1795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 13 (tr a (-6,3)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1622 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1623 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1558 fit),
    True.intro⟩

theorem highSeat91_1796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 16 (tr a (-7,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-6,3)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1794 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1795 fit),
    True.intro⟩

theorem highSeat91_1797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,7⟩) :
    Win n 17 (tr a (-7,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-6,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1786 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1796 fit),
    True.intro⟩

theorem highSeat91_1798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 18 (tr a (-6,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-6,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1783 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1797 fit),
    True.intro⟩

theorem highSeat91_1799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,9⟩) :
    Win n 20 (tr a (-7,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-6,4)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1782 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1798 fit),
    True.intro⟩

#print axioms highSeat91_1799

end OMA.S_oeis_a225551.SolUpper91
