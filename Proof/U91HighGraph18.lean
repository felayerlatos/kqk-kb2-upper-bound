import U91HighGraph17

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_1800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,9,10⟩) :
    Win n 21 (tr a (-6,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-6,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1447 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,9,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1799 fit),
    True.intro⟩

theorem highSeat91_1801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 22 (tr a (-5,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1252 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1800 fit),
    True.intro⟩

theorem highSeat91_1802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,14,12⟩) :
    Win n 21 (tr a (-3,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1253 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1445 fit),
    True.intro⟩

theorem highSeat91_1803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-1,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1422 fit),
    True.intro⟩

theorem highSeat91_1804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 14 (tr a (-2,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1144 fit),
    True.intro⟩

theorem highSeat91_1805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 18 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1804 fit),
    True.intro⟩

theorem highSeat91_1806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,12⟩) :
    Win n 18 (tr a (-1,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1431 fit),
    True.intro⟩

theorem highSeat91_1807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 16 (tr a (-3,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1413 fit),
    True.intro⟩

theorem highSeat91_1808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 19 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1807 fit),
    True.intro⟩

theorem highSeat91_1809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,12⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1808 fit),
    True.intro⟩

theorem highSeat91_1810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,12⟩) :
    Win n 21 (tr a (0,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1806 fit),
    True.intro⟩

theorem highSeat91_1811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,15,12⟩) :
    Win n 22 (tr a (-1,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,7)) (t:=(4,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1810 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1442 fit),
    True.intro⟩

theorem highSeat91_1812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,8)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1385 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1387 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1388 fit),
    True.intro⟩

theorem highSeat91_1813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    True.intro⟩

theorem highSeat91_1814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1813 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1387 fit),
    True.intro⟩

theorem highSeat91_1815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1812 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1814 fit),
    True.intro⟩

theorem highSeat91_1816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (0,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_777 fit),
    True.intro⟩

theorem highSeat91_1817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1816 fit),
    True.intro⟩

theorem highSeat91_1818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1057 fit),
    True.intro⟩

theorem highSeat91_1819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(0,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1818 fit),
    True.intro⟩

theorem highSeat91_1820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_914 fit),
    True.intro⟩

theorem highSeat91_1821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1354 fit),
    True.intro⟩

theorem highSeat91_1822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1517 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1821 fit),
    True.intro⟩

theorem highSeat91_1823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1099 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1103 fit),
    True.intro⟩

theorem highSeat91_1824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1822 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1823 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1657 fit),
    True.intro⟩

theorem highSeat91_1825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1220 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1087 fit),
    True.intro⟩

theorem highSeat91_1826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1658 fit),
    True.intro⟩

theorem highSeat91_1827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1826 fit),
    True.intro⟩

theorem highSeat91_1828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1132 fit),
    True.intro⟩

theorem highSeat91_1829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_883 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_884 fit),
    True.intro⟩

theorem highSeat91_1830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem highSeat91_1831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1529 fit),
    True.intro⟩

theorem highSeat91_1832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1819 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1827 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1831 fit),
    True.intro⟩

theorem highSeat91_1833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1217 fit),
    True.intro⟩

theorem highSeat91_1834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1819 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1827 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1831 fit),
    True.intro⟩

theorem highSeat91_1835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    True.intro⟩

theorem highSeat91_1836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-3,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1217 fit),
    True.intro⟩

theorem highSeat91_1837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1836 fit),
    True.intro⟩

theorem highSeat91_1838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1529 fit),
    True.intro⟩

theorem highSeat91_1839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1838 fit),
    True.intro⟩

theorem highSeat91_1840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (-2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1832 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1839 fit),
    True.intro⟩

theorem highSeat91_1841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-1,5)) (tr a (-5,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,5)) (t:=(-1,2)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1840 fit),
    True.intro⟩

theorem highSeat91_1842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,5)) (tr a (-5,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(2,6)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1400 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1403 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_854 fit),
    True.intro⟩

theorem highSeat91_1843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(1,4)) (t:=(4,6)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1396 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_906 fit),
    True.intro⟩

theorem highSeat91_1844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (0,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_913 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_914 fit),
    True.intro⟩

theorem highSeat91_1845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-2,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem highSeat91_1846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-1,5)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1845 fit),
    True.intro⟩

theorem highSeat91_1847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1346 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1345 fit),
    True.intro⟩

theorem highSeat91_1848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1346 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1347 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1344 fit),
    True.intro⟩

theorem highSeat91_1849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-1,3)) (children:=[(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1271 fit),
    True.intro⟩

theorem highSeat91_1850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_807 fit),
    True.intro⟩

theorem highSeat91_1851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1850 fit),
    True.intro⟩

theorem highSeat91_1852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1851 fit),
    True.intro⟩

theorem highSeat91_1853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,6)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_905 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_911 fit),
    True.intro⟩

theorem highSeat91_1854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 11 (tr a (0,6)) (tr a (4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(0,5)) (t:=(4,6)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1853 fit),
    True.intro⟩

theorem highSeat91_1855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1851 fit),
    True.intro⟩

theorem highSeat91_1856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1855 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1848 fit),
    True.intro⟩

theorem highSeat91_1857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_917 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_919 fit),
    True.intro⟩

theorem highSeat91_1858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1855 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1857 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1847 fit),
    True.intro⟩

theorem highSeat91_1859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1836 fit),
    True.intro⟩

theorem highSeat91_1860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_916 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_918 fit),
    True.intro⟩

theorem highSeat91_1861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1860 fit),
    True.intro⟩

theorem highSeat91_1862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-1,3)) (children:=[(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1861 fit),
    True.intro⟩

theorem highSeat91_1863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1311 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1312 fit),
    True.intro⟩

theorem highSeat91_1864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    True.intro⟩

theorem highSeat91_1865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-4,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_916 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_918 fit),
    True.intro⟩

theorem highSeat91_1866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 8 (tr a (-3,5)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1865 fit),
    True.intro⟩

theorem highSeat91_1867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1866 fit),
    True.intro⟩

theorem highSeat91_1868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1867 fit),
    True.intro⟩

theorem highSeat91_1869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 6 (tr a (-2,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1826 fit),
    True.intro⟩

theorem highSeat91_1870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1832 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1839 fit),
    True.intro⟩

theorem highSeat91_1871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1832 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1839 fit),
    True.intro⟩

theorem highSeat91_1872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1839 fit),
    True.intro⟩

theorem highSeat91_1873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1870 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1872 fit),
    True.intro⟩

theorem highSeat91_1874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 12 (tr a (-1,6)) (tr a (5,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,6)) (t:=(3,6)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1854 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    True.intro⟩

theorem highSeat91_1875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (-1,6)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1178 fit),
    True.intro⟩

theorem highSeat91_1876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1217 fit),
    True.intro⟩

theorem highSeat91_1877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-2,5)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem highSeat91_1878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1824 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1826 fit),
    True.intro⟩

theorem highSeat91_1879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 7 (tr a (0,4)) (tr a (4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1878 fit),
    True.intro⟩

theorem highSeat91_1880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,4)) (t:=(3,5)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_972 fit),
    True.intro⟩

theorem highSeat91_1881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,5⟩) :
    Win n 7 (tr a (0,4)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_818 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    True.intro⟩

theorem highSeat91_1882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,4)) (t:=(3,5)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1881 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1133 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_973 fit),
    True.intro⟩

theorem highSeat91_1883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem highSeat91_1884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_974 fit),
    True.intro⟩

theorem highSeat91_1885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1022 fit),
    True.intro⟩

theorem highSeat91_1886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (-3,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1392 fit),
    True.intro⟩

theorem highSeat91_1887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1886 fit),
    True.intro⟩

theorem highSeat91_1888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1373 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_888 fit),
    True.intro⟩

theorem highSeat91_1889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1313 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1888 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_889 fit),
    True.intro⟩

theorem highSeat91_1890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1880 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1882 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1883 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1005 fit),
    True.intro⟩

theorem highSeat91_1891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    True.intro⟩

theorem highSeat91_1892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    True.intro⟩

theorem highSeat91_1893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1891 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1860 fit),
    True.intro⟩

theorem highSeat91_1894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-3,5)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1860 fit),
    True.intro⟩

theorem highSeat91_1895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1375 fit),
    True.intro⟩

theorem highSeat91_1896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1893 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1894 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1895 fit),
    True.intro⟩

theorem highSeat91_1897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1868 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1402 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1873 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1896 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1179 fit),
    True.intro⟩

theorem highSeat91_1898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 11 (tr a (-3,6)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1179 fit),
    True.intro⟩

theorem highSeat91_1899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1405 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1166 fit),
    True.intro⟩

#print axioms highSeat91_1899

end OMA.S_oeis_a225551.SolUpper91
