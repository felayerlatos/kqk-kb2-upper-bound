import U91Graph17

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1799 fit),
    True.intro⟩

theorem seat91_1801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1778 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1800 fit),
    True.intro⟩

theorem seat91_1802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1738 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1738 fit),
    True.intro⟩

theorem seat91_1803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1785 fit),
    True.intro⟩

theorem seat91_1804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 8 (tr a (-2,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1801 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1803 fit),
    True.intro⟩

theorem seat91_1805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1804 fit),
    True.intro⟩

theorem seat91_1806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-1,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1806 fit),
    True.intro⟩

theorem seat91_1808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1799 fit),
    True.intro⟩

theorem seat91_1809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1785 fit),
    True.intro⟩

theorem seat91_1810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1809 fit),
    True.intro⟩

theorem seat91_1811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 8 (tr a (-2,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1810 fit),
    True.intro⟩

theorem seat91_1812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,4)) (t:=(1,7)) (children:=[(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1807 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1811 fit),
    True.intro⟩

theorem seat91_1813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-2,5)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1804 fit),
    True.intro⟩

theorem seat91_1815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1815 fit),
    True.intro⟩

theorem seat91_1817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1809 fit),
    True.intro⟩

theorem seat91_1818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 8 (tr a (-3,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1810 fit),
    True.intro⟩

theorem seat91_1819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 9 (tr a (-2,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1818 fit),
    True.intro⟩

theorem seat91_1820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(1,7)) (children:=[(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1817 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1819 fit),
    True.intro⟩

theorem seat91_1821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1820 fit),
    True.intro⟩

theorem seat91_1822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-2,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-2,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1806 fit),
    True.intro⟩

theorem seat91_1824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1801 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1803 fit),
    True.intro⟩

theorem seat91_1825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1778 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1800 fit),
    True.intro⟩

theorem seat91_1826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1785 fit),
    True.intro⟩

theorem seat91_1827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1826 fit),
    True.intro⟩

theorem seat91_1828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1809 fit),
    True.intro⟩

theorem seat91_1829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1828 fit),
    True.intro⟩

theorem seat91_1830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1767 fit),
    True.intro⟩

theorem seat91_1831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 8 (tr a (-2,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1810 fit),
    True.intro⟩

theorem seat91_1832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1762 fit),
    True.intro⟩

theorem seat91_1833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1796 fit),
    True.intro⟩

theorem seat91_1834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1833 fit),
    True.intro⟩

theorem seat91_1835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(-1,1),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1834 fit),
    True.intro⟩

theorem seat91_1836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-4,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1835 fit),
    True.intro⟩

theorem seat91_1837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1824 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1836 fit),
    True.intro⟩

theorem seat91_1838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 8 (tr a (-2,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1810 fit),
    True.intro⟩

theorem seat91_1839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 9 (tr a (-3,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1818 fit),
    True.intro⟩

theorem seat91_1840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 10 (tr a (-3,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1839 fit),
    True.intro⟩

theorem seat91_1841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1767 fit),
    True.intro⟩

theorem seat91_1842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1809 fit),
    True.intro⟩

theorem seat91_1843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,4⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1786 fit),
    True.intro⟩

theorem seat91_1844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1762 fit),
    True.intro⟩

theorem seat91_1845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1798 fit),
    True.intro⟩

theorem seat91_1846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1833 fit),
    True.intro⟩

theorem seat91_1847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1797 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1798 fit),
    True.intro⟩

theorem seat91_1848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1846 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1847 fit),
    True.intro⟩

theorem seat91_1849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-3,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1818 fit),
    True.intro⟩

theorem seat91_1850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1818 fit),
    True.intro⟩

theorem seat91_1851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-5,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1849 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1839 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1850 fit),
    True.intro⟩

theorem seat91_1852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-4,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1851 fit),
    True.intro⟩

theorem seat91_1853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1852 fit),
    True.intro⟩

theorem seat91_1854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (-1,4)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(-4,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1853 fit),
    True.intro⟩

theorem seat91_1855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,8⟩) :
    Win n 14 (tr a (0,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,4)) (t:=(-3,7)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1854 fit),
    True.intro⟩

theorem seat91_1856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-2,4)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,4)) (t:=(1,7)) (children:=[(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1807 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1811 fit),
    True.intro⟩

theorem seat91_1857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 10 (tr a (-2,5)) (tr a (6,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1820 fit),
    True.intro⟩

theorem seat91_1859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1852 fit),
    True.intro⟩

theorem seat91_1860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (-1,4)) (tr a (6,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(6,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1859 fit),
    True.intro⟩

theorem seat91_1861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-2,4)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,4)) (t:=(1,7)) (children:=[(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1807 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1811 fit),
    True.intro⟩

theorem seat91_1862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 8 (tr a (-2,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1810 fit),
    True.intro⟩

theorem seat91_1863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-2,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1806 fit),
    True.intro⟩

theorem seat91_1864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 10 (tr a (-3,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(1,7)) (children:=[(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1817 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1819 fit),
    True.intro⟩

theorem seat91_1865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1862 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1863 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1864 fit),
    True.intro⟩

theorem seat91_1866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-2,5)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1805 fit),
    True.intro⟩

theorem seat91_1867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1820 fit),
    True.intro⟩

theorem seat91_1868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1852 fit),
    True.intro⟩

theorem seat91_1869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 13 (tr a (-3,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(4,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1868 fit),
    True.intro⟩

theorem seat91_1870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 14 (tr a (-1,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,4)) (t:=(5,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1869 fit),
    True.intro⟩

theorem seat91_1871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 10 (tr a (-2,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1839 fit),
    True.intro⟩

theorem seat91_1872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1862 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1863 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1864 fit),
    True.intro⟩

theorem seat91_1873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-3,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1806 fit),
    True.intro⟩

theorem seat91_1874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1873 fit),
    True.intro⟩

theorem seat91_1875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(4,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1870 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1874 fit),
    True.intro⟩

theorem seat91_1876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 16 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(-3,7)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1875 fit),
    True.intro⟩

theorem seat91_1877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,8⟩) :
    Win n 17 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,4)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1876 fit),
    True.intro⟩

theorem seat91_1878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 18 (tr a (0,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1877 fit),
    True.intro⟩

theorem seat91_1879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 19 (tr a (-1,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-1,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1819 fit),
    True.intro⟩

theorem seat91_1880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 9 (tr a (-2,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1818 fit),
    True.intro⟩

theorem seat91_1881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (-3,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1806 fit),
    True.intro⟩

theorem seat91_1882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,8⟩) :
    Win n 20 (tr a (-2,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(-2,4)) (t:=(3,7)) (children:=[(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1881 fit),
    True.intro⟩

theorem seat91_1883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (0,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,4)) (t:=(3,7)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1807 fit),
    True.intro⟩

theorem seat91_1884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1873 fit),
    True.intro⟩

theorem seat91_1885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 15 (tr a (-1,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-1,4)) (t:=(4,7)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1884 fit),
    True.intro⟩

theorem seat91_1886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (0,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1734 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1737 fit),
    True.intro⟩

theorem seat91_1887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1790 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1792 fit),
    True.intro⟩

theorem seat91_1888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1738 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1738 fit),
    True.intro⟩

theorem seat91_1889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1791 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1792 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1787 fit),
    True.intro⟩

theorem seat91_1890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1791 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1792 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1790 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1787 fit),
    True.intro⟩

theorem seat91_1891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1887 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1890 fit),
    True.intro⟩

theorem seat91_1892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1790 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1791 fit),
    True.intro⟩

theorem seat91_1893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1890 fit),
    True.intro⟩

theorem seat91_1894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat91_1895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat91_1896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 6 (tr a (0,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1889 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1887 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1888 fit),
    True.intro⟩

theorem seat91_1897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 6 (tr a (0,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1892 fit),
    True.intro⟩

theorem seat91_1898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1896 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1846 fit),
    True.intro⟩

theorem seat91_1899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1799 fit),
    True.intro⟩

#print axioms seat91_1899

end OMA.S_oeis_a225551.SolUpper91
