import U104Foot1000
import U104Foot1001
import U104Foot1002
import U104Foot1003
import U104Foot1100
import U104Foot1101
import U104Foot1102
import U92Plan04
import U93Rows1000
import U93Rows1100
import U94Finish
import U95Root
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1364 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    True.intro⟩

theorem seat104_1418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1442 fit),
    True.intro⟩

theorem seat104_1445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1446 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1470 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1481 fit),
    True.intro⟩

theorem seat104_1739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1007 fit),
    True.intro⟩

theorem seat104_1740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1106 fit),
    True.intro⟩

theorem seat104_1741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1742 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1744 fit),
    True.intro⟩

theorem seat104_1745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1173 fit),
    True.intro⟩

theorem seat104_1746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1139 fit),
    True.intro⟩

theorem seat104_1748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1755 fit),
    True.intro⟩

theorem seat104_1759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1789 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1793 fit),
    True.intro⟩

theorem seat104_1794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1793 fit),
    True.intro⟩

theorem seat104_1827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1828 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1833 fit),
    True.intro⟩

theorem seat104_1841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1755 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1852 fit),
    True.intro⟩

theorem seat104_1853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_467 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1855 fit),
    True.intro⟩

theorem seat104_1919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1755 fit),
    True.intro⟩

theorem seat104_1920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-4,5)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1603 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1921 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    True.intro⟩

theorem seat104_1923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,0)) (children:=[(-1,1),(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2000 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1941 fit),
    True.intro⟩

theorem seat104_1942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_957 fit),
    True.intro⟩

theorem seat104_1943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-1,0)) (children:=[(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1949 fit),
    True.intro⟩

theorem seat104_1950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2027 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2036 fit),
    True.intro⟩

theorem seat104_2037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1789 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1793 fit),
    True.intro⟩

theorem seat104_2038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1793 fit),
    True.intro⟩

theorem seat104_2040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-1,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_2043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2070 fit),
    True.intro⟩

theorem seat104_2071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_2073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2074 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2082 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2097 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1703 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2107 fit),
    True.intro⟩

theorem seat104_2126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2082 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2097 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2107 fit),
    True.intro⟩

theorem seat104_2129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2134 fit),
    True.intro⟩

theorem seat104_2135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2027 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2036 fit),
    True.intro⟩

theorem seat104_2137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1702 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1703 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1720 fit),
    True.intro⟩

theorem seat104_2142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1828 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1833 fit),
    True.intro⟩

theorem seat104_2166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1800 fit),
    True.intro⟩

theorem seat104_2168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2070 fit),
    True.intro⟩

theorem seat104_2170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2076 fit),
    True.intro⟩

theorem seat104_2175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_467 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2176 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    True.intro⟩

theorem seat104_3381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,9,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2466 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2465 fit),
    True.intro⟩

theorem seat104_3382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,1)) (children:=[(-1,2),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2217 fit),
    True.intro⟩

theorem seat104_3383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_957 fit),
    True.intro⟩

theorem seat104_3611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1731 fit),
    True.intro⟩

theorem seat104_3386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(5,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3395 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2529 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2237 fit),
    True.intro⟩

theorem seat104_2528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2529 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2530 fit),
    True.intro⟩

theorem seat104_2531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2134 fit),
    True.intro⟩

theorem seat104_3397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3398 fit),
    True.intro⟩

theorem seat104_2670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1106 fit),
    True.intro⟩

theorem seat104_2844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-4,5)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1160 fit),
    True.intro⟩

theorem seat104_2852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,0)) (children:=[(-1,1),(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2819 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2854 fit),
    True.intro⟩

theorem seat104_2855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1742 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1744 fit),
    True.intro⟩

theorem seat104_2856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-1,0)) (children:=[(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1949 fit),
    True.intro⟩

theorem seat104_2857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2858 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2876 fit),
    True.intro⟩

theorem seat104_2690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2519 fit),
    True.intro⟩

theorem seat104_2691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1722 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1723 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1725 fit),
    True.intro⟩

theorem seat104_2692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1232 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1255 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1256 fit),
    True.intro⟩

theorem seat104_3163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1194 fit),
    True.intro⟩

theorem seat104_2687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1223 fit),
    True.intro⟩

theorem seat104_2688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1232 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1255 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1256 fit),
    True.intro⟩

theorem seat104_3434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3458 fit),
    True.intro⟩

theorem seat104_3459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1628 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1617 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1618 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1641 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1642 fit),
    True.intro⟩

theorem seat104_3460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1542 fit),
    True.intro⟩

theorem seat104_2909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(2,6)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2906 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2910 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2907 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2912 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1716 fit),
    True.intro⟩

theorem seat104_2913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-6,8)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2911 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1716 fit),
    True.intro⟩

theorem seat104_2917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2885 fit),
    True.intro⟩

theorem seat104_2830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2593 fit),
    True.intro⟩

theorem seat104_2831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2565 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_2832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_3005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat104_3120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3121 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3131 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3132 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3133 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    True.intro⟩

theorem seat104_3135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3131 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3132 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3136 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat104_3137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-2,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3136 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3121 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3143 fit),
    True.intro⟩

theorem seat104_3144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3131 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3132 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3148 fit),
    True.intro⟩

theorem seat104_2516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_969 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1054 fit),
    True.intro⟩

theorem seat104_2517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2519 fit),
    True.intro⟩

theorem seat104_2676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2555 fit),
    True.intro⟩

#print axioms seat104_2676

end OMA.S_oeis_a225551.SolUpper104
