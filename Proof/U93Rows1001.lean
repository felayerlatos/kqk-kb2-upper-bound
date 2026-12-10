import U92Receivers
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0900
import U93Rows0901
import U93Rows0902

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-5,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_1811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_1813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1393 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1408 fit),
    True.intro⟩

theorem seat93_1815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_1816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-4,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_769 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_771 fit),
    True.intro⟩

theorem seat93_1824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-6,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1817 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1823 fit),
    True.intro⟩

theorem seat93_1843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 10 (tr a (-1,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1840 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1841 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1842 fit),
    True.intro⟩

theorem seat93_1847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 10 (tr a (0,8)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1840 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1841 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1842 fit),
    True.intro⟩

theorem seat93_1853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 10 (tr a (0,8)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1851 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1074 fit),
    True.intro⟩

theorem seat93_1854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-2,8)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1086 fit),
    True.intro⟩

theorem seat93_1857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-3,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1778 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1779 fit),
    True.intro⟩

theorem seat93_1873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1872 fit),
    True.intro⟩

theorem seat93_1874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-3,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_1878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1699 fit),
    True.intro⟩

theorem seat93_1882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-4,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1881 fit),
    True.intro⟩

theorem seat93_1890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-4,8)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1881 fit),
    True.intro⟩

theorem seat93_1891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-4,8)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1753 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    True.intro⟩

theorem seat93_1892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1801 fit),
    True.intro⟩

theorem seat93_1898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-6,8)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1897 fit),
    True.intro⟩

theorem seat93_1903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1597 fit),
    True.intro⟩

theorem seat93_1904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1220 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1222 fit),
    True.intro⟩

theorem seat93_1909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1908 fit),
    True.intro⟩

theorem seat93_1911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1220 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1222 fit),
    True.intro⟩

theorem seat93_1912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1916 fit),
    True.intro⟩

theorem seat93_1921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1168 fit),
    True.intro⟩

theorem seat93_1922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_1935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1934 fit),
    True.intro⟩

theorem seat93_1941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1280 fit),
    True.intro⟩

theorem seat93_1942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_1978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-5,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    True.intro⟩

theorem seat93_1992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-3,8)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1987 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1990 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1991 fit),
    True.intro⟩

theorem seat93_1995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-3,8)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1275 fit),
    True.intro⟩

theorem seat93_1996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1908 fit),
    True.intro⟩

theorem seat93_1997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-5,8)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1280 fit),
    True.intro⟩

theorem seat93_1999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-2,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1993 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1275 fit),
    True.intro⟩

theorem seat93_2000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_2001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1242 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1250 fit),
    True.intro⟩

theorem seat93_2003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1242 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1250 fit),
    True.intro⟩

theorem seat93_2012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2004 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2011 fit),
    True.intro⟩

theorem seat93_2014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-6,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_2017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_2032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-7,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2020 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2018 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2031 fit),
    True.intro⟩

theorem seat93_2034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_2035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_352 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_356 fit),
    True.intro⟩

theorem seat93_2044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-7,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_356 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2043 fit),
    True.intro⟩

theorem seat93_2052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-5,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1881 fit),
    True.intro⟩

theorem seat93_2060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1801 fit),
    True.intro⟩

theorem seat93_2065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-6,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2064 fit),
    True.intro⟩

theorem seat93_2069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1203 fit),
    True.intro⟩

theorem seat93_2076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-7,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2075 fit),
    True.intro⟩

theorem seat93_2078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-6,8)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2064 fit),
    True.intro⟩

theorem seat93_2079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-6,8)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1950 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    True.intro⟩

theorem seat93_2080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-7,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2075 fit),
    True.intro⟩

theorem seat93_2086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-8,8)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2085 fit),
    True.intro⟩

theorem seat93_2093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1203 fit),
    True.intro⟩

theorem seat93_2094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_2095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1897 fit),
    True.intro⟩

theorem seat93_2101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-5,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1897 fit),
    True.intro⟩

theorem seat93_2102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat93_2107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-6,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2105 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2106 fit),
    True.intro⟩

theorem seat93_2112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_2122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2085 fit),
    True.intro⟩

theorem seat93_2132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2123 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2124 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2131 fit),
    True.intro⟩

theorem seat93_2143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 10 (tr a (-9,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2142 fit),
    True.intro⟩

theorem seat93_2151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-7,9)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2061 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2064 fit),
    True.intro⟩

theorem seat93_2158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,9⟩) :
    Win n 10 (tr a (-9,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2157 fit),
    True.intro⟩

theorem seat93_2162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1753 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    True.intro⟩

theorem seat93_2163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_2177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 10 (tr a (-9,8)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-9,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2176 fit),
    True.intro⟩

theorem seat93_2192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-8,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2187 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2191 fit),
    True.intro⟩

theorem seat93_2196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-7,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1973 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2105 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2106 fit),
    True.intro⟩

theorem seat93_2201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-9,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,7)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2197 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2200 fit),
    True.intro⟩

theorem seat93_2205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2204 fit),
    True.intro⟩

theorem seat93_2206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2085 fit),
    True.intro⟩

theorem seat93_2207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,7)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,7)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2197 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2200 fit),
    True.intro⟩

theorem seat93_2235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (0,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_2236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,10⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1056 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    True.intro⟩

theorem seat93_2248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1575 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2247 fit),
    True.intro⟩

theorem seat93_2249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2247 fit),
    True.intro⟩

theorem seat93_2251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2247 fit),
    True.intro⟩

theorem seat93_2252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_2319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-5,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_63 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_394 fit),
    True.intro⟩

theorem seat93_2323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 10 (tr a (-5,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_63 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_394 fit),
    True.intro⟩

theorem seat93_2324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 10 (tr a (-7,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2457 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2458 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_617 fit),
    True.intro⟩

theorem seat93_2354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-7,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2353 fit),
    True.intro⟩

theorem seat93_2386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-7,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,4)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2355 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2367 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2385 fit),
    True.intro⟩

theorem seat93_2400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-9,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2385 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2399 fit),
    True.intro⟩

theorem seat93_2434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 10 (tr a (-8,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2433 fit),
    True.intro⟩

theorem seat93_2453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 10 (tr a (-7,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2452 fit),
    True.intro⟩

theorem seat93_2459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 10 (tr a (-5,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_397 fit),
    True.intro⟩

theorem seat93_2469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 10 (tr a (-7,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2468 fit),
    True.intro⟩

theorem seat93_2471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-8,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2385 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2399 fit),
    True.intro⟩

theorem seat93_2507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,8⟩) :
    Win n 10 (tr a (-8,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2506 fit),
    True.intro⟩

theorem seat93_2525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2524 fit),
    True.intro⟩

theorem seat93_2562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 10 (tr a (-7,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,2)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2530 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2533 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2534 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2561 fit),
    True.intro⟩

theorem seat93_2576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 10 (tr a (-9,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2570 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2561 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2575 fit),
    True.intro⟩

theorem seat93_2587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 10 (tr a (-7,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2524 fit),
    True.intro⟩

theorem seat93_2625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_2626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-5,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1317 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1322 fit),
    True.intro⟩

theorem seat93_2627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_2631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-6,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1934 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2630 fit),
    True.intro⟩

theorem seat93_2632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-7,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_835 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_837 fit),
    True.intro⟩

theorem seat93_2648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2644 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2647 fit),
    True.intro⟩

theorem seat93_2649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1976 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2085 fit),
    True.intro⟩

theorem seat93_2655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-8,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2654 fit),
    True.intro⟩

theorem seat93_2664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 10 (tr a (-9,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2656 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2663 fit),
    True.intro⟩

theorem seat93_2677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-6,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2004 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2011 fit),
    True.intro⟩

theorem seat93_2678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-6,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1317 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1322 fit),
    True.intro⟩

theorem seat93_2683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-8,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-8,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2682 fit),
    True.intro⟩

theorem seat93_2686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2204 fit),
    True.intro⟩

theorem seat93_2698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 10 (tr a (-7,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-7,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2204 fit),
    True.intro⟩

theorem seat93_2706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 10 (tr a (-7,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_885 fit),
    True.intro⟩

theorem seat93_2728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 10 (tr a (0,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1582 fit),
    True.intro⟩

theorem seat93_2732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2731 fit),
    True.intro⟩

theorem seat93_2742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2730 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2741 fit),
    True.intro⟩

theorem seat93_2743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 10 (tr a (-3,8)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2741 fit),
    True.intro⟩

theorem seat93_2745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1363 fit),
    True.intro⟩

theorem seat93_2746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2741 fit),
    True.intro⟩

theorem seat93_2747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_2770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2768 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2769 fit),
    True.intro⟩

theorem seat93_2771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1916 fit),
    True.intro⟩

theorem seat93_2772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1807 fit),
    True.intro⟩

theorem seat93_2808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1597 fit),
    True.intro⟩

theorem seat93_2809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-2,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_2810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-3,8)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1987 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1990 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1905 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1991 fit),
    True.intro⟩

theorem seat93_2816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2815 fit),
    True.intro⟩

theorem seat93_2817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1634 fit),
    True.intro⟩

theorem seat93_2818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

#print axioms seat93_2818

end OMA.S_oeis_a225551.SolUpper93
