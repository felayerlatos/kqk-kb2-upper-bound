import U92Receivers
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0801
import U93Rows0802

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,8⟩) :
    Win n 9 (tr a (-9,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2700 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2701 fit),
    True.intro⟩

theorem seat93_2705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,6)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2136 fit),
    True.intro⟩

theorem seat93_2707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,8⟩) :
    Win n 9 (tr a (-8,6)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2700 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2701 fit),
    True.intro⟩

theorem seat93_2731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1004 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1003 fit),
    True.intro⟩

theorem seat93_2740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_996 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1003 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2739 fit),
    True.intro⟩

theorem seat93_2741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_996 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1003 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2739 fit),
    True.intro⟩

theorem seat93_2768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2767 fit),
    True.intro⟩

theorem seat93_2769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_97 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_126 fit),
    True.intro⟩

theorem seat93_2814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1633 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1625 fit),
    True.intro⟩

theorem seat93_2815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_2881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2870 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2871 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2880 fit),
    True.intro⟩

theorem seat93_2882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    True.intro⟩

theorem seat93_2898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,10⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(3,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2893 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2894 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2896 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2897 fit),
    True.intro⟩

theorem seat93_2899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-4,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_2900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-4,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    True.intro⟩

theorem seat93_2903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-3,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2896 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2897 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2894 fit),
    True.intro⟩

theorem seat93_2905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2870 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2871 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2880 fit),
    True.intro⟩

theorem seat93_2909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(1,10)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2906 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2907 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2908 fit),
    True.intro⟩

theorem seat93_2912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2879 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2880 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2871 fit),
    True.intro⟩

theorem seat93_2914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,10⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(1,10)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2906 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2907 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2908 fit),
    True.intro⟩

theorem seat93_2927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (4,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(4,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2922 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2923 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2926 fit),
    True.intro⟩

theorem seat93_2929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,10⟩) :
    Win n 9 (tr a (0,6)) (tr a (5,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    True.intro⟩

theorem seat93_2955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,10⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-6,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-6,10)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2940 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2941 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2942 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2954 fit),
    True.intro⟩

theorem seat93_2984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 9 (tr a (0,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1776 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1777 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    True.intro⟩

theorem seat93_2985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-2,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1059 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1070 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1072 fit),
    True.intro⟩

theorem seat93_2989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1567 fit),
    True.intro⟩

theorem seat93_2992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2991 fit),
    True.intro⟩

theorem seat93_2999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1567 fit),
    True.intro⟩

theorem seat93_3000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-3,8)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2991 fit),
    True.intro⟩

theorem seat93_3005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1113 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1134 fit),
    True.intro⟩

theorem seat93_3009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-4,8)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3008 fit),
    True.intro⟩

theorem seat93_3025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (-1,7)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_727 fit),
    True.intro⟩

theorem seat93_3052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1567 fit),
    True.intro⟩

theorem seat93_3060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_3063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_3088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_3091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_3095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3094 fit),
    True.intro⟩

theorem seat93_3184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_3187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-4,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3186 fit),
    True.intro⟩

theorem seat93_3218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3209 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3217 fit),
    True.intro⟩

theorem seat93_3223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-4,7)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1198 fit),
    True.intro⟩

theorem seat93_3225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1633 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1625 fit),
    True.intro⟩

theorem seat93_3226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_688 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_692 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_746 fit),
    True.intro⟩

theorem seat93_3227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_306 fit),
    True.intro⟩

theorem seat93_3235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 9 (tr a (-4,8)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1927 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1318 fit),
    True.intro⟩

theorem seat93_3236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 9 (tr a (-6,8)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1320 fit),
    True.intro⟩

theorem seat93_3266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_3270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3269 fit),
    True.intro⟩

theorem seat93_3292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,13⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3291 fit),
    True.intro⟩

theorem seat93_3306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3299 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1187 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1188 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3300 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3302 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3305 fit),
    True.intro⟩

theorem seat93_3307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1187 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1188 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3302 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3305 fit),
    True.intro⟩

theorem seat93_3320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,12⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1849 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1850 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3319 fit),
    True.intro⟩

theorem seat93_3321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3319 fit),
    True.intro⟩

theorem seat93_3346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-2,9)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3062 fit),
    True.intro⟩

theorem seat93_3355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-1,8)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1839 fit),
    True.intro⟩

theorem seat93_3362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-1,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-1,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1836 fit),
    True.intro⟩

theorem seat93_3383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 9 (tr a (0,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3382 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_3384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (0,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3272 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3291 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1232 fit),
    True.intro⟩

theorem seat93_3388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-3,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1844 fit),
    True.intro⟩

theorem seat93_3404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1589 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1866 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3403 fit),
    True.intro⟩

theorem seat93_3405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3403 fit),
    True.intro⟩

theorem seat93_3434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_727 fit),
    True.intro⟩

theorem seat93_3435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_3436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,12⟩) :
    Win n 9 (tr a (0,6)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1273 fit),
    True.intro⟩

theorem seat93_3437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,12⟩) :
    Win n 9 (tr a (-1,6)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1241 fit),
    True.intro⟩

theorem seat93_3438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_3451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 9 (tr a (-2,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-2,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_3455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (-2,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3453 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3454 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1182 fit),
    True.intro⟩

theorem seat93_3457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3453 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3454 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1182 fit),
    True.intro⟩

theorem seat93_3458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 9 (tr a (-1,7)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3302 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3305 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1188 fit),
    True.intro⟩

theorem seat93_3471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (0,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3059 fit),
    True.intro⟩

theorem seat93_3488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-4,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3186 fit),
    True.intro⟩

theorem seat93_3491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-6,9)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3490 fit),
    True.intro⟩

theorem seat93_3498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1161 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1870 fit),
    True.intro⟩

theorem seat93_3499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat93_3500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,11⟩) :
    Win n 9 (tr a (0,6)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1118 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1127 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1130 fit),
    True.intro⟩

theorem seat93_3534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-5,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1860 fit),
    True.intro⟩

theorem seat93_3568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 9 (tr a (-4,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-4,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_3575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 9 (tr a (-4,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3570 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    True.intro⟩

theorem seat93_3579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 9 (tr a (-7,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2055 fit),
    True.intro⟩

theorem seat93_3597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 9 (tr a (-9,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2681 fit),
    True.intro⟩

theorem seat93_3612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 9 (tr a (-3,7)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3570 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1405 fit),
    True.intro⟩

theorem seat93_3615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 9 (tr a (-3,7)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1971 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2104 fit),
    True.intro⟩

theorem seat93_3629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 9 (tr a (-8,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,6)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2652 fit),
    True.intro⟩

theorem seat93_3708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_26 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2366 fit),
    True.intro⟩

theorem seat93_3709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-4,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat93_3712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 9 (tr a (-5,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2461 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2466 fit),
    True.intro⟩

theorem seat93_3742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 9 (tr a (-4,6)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1931 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1933 fit),
    True.intro⟩

theorem seat93_3743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 9 (tr a (-4,6)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat93_3744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 9 (tr a (-6,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_888 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_906 fit),
    True.intro⟩

theorem seat93_3747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 9 (tr a (-7,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2689 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3746 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_906 fit),
    True.intro⟩

theorem seat93_3766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-7,5)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_957 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_967 fit),
    True.intro⟩

theorem seat93_3767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,8⟩) :
    Win n 9 (tr a (-8,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2662 fit),
    True.intro⟩

theorem seat93_3814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2585 fit),
    True.intro⟩

theorem seat93_3819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3818 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_433 fit),
    True.intro⟩

theorem seat93_3829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-6,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2369 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2384 fit),
    True.intro⟩

theorem seat93_3830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2585 fit),
    True.intro⟩

theorem seat93_3849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3831 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3848 fit),
    True.intro⟩

theorem seat93_3853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,3⟩) :
    Win n 9 (tr a (-9,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3852 fit),
    True.intro⟩

theorem seat93_3865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3851 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3864 fit),
    True.intro⟩

theorem seat93_3869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 9 (tr a (-5,1)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3868 fit),
    True.intro⟩

theorem seat93_3876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 9 (tr a (-3,2)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-3,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3873 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3875 fit),
    True.intro⟩

theorem seat93_3880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 9 (tr a (-5,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2461 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2466 fit),
    True.intro⟩

theorem seat93_3898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 9 (tr a (-6,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_909 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_937 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_954 fit),
    True.intro⟩

theorem seat93_3901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 9 (tr a (-6,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_909 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_937 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_954 fit),
    True.intro⟩

theorem seat93_3905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-5,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2532 fit),
    True.intro⟩

theorem seat93_3906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 9 (tr a (-4,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2461 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2462 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2466 fit),
    True.intro⟩

theorem seat93_3907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-6,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1697 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_433 fit),
    True.intro⟩

theorem seat93_3923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2569 fit),
    True.intro⟩

theorem seat93_3931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,1)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3924 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3925 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3926 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3930 fit),
    True.intro⟩

theorem seat93_3935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,3⟩) :
    Win n 9 (tr a (-9,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3934 fit),
    True.intro⟩

theorem seat93_3937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 9 (tr a (-6,1)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2535 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2560 fit),
    True.intro⟩

theorem seat93_3944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3933 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3943 fit),
    True.intro⟩

theorem seat93_3959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 9 (tr a (-5,0)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3952 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3957 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3958 fit),
    True.intro⟩

theorem seat93_3964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3961 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_3973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 9 (tr a (-7,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3972 fit),
    True.intro⟩

theorem seat93_3977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3974 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3975 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3976 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_3988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 9 (tr a (-7,1)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3987 fit),
    True.intro⟩

theorem seat93_3990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 9 (tr a (-8,1)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3934 fit),
    True.intro⟩

theorem seat93_3996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2454 fit),
    True.intro⟩

theorem seat93_3999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 9 (tr a (-7,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2454 fit),
    True.intro⟩

theorem seat93_4007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2505 fit),
    True.intro⟩

theorem seat93_4008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1697 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_433 fit),
    True.intro⟩

theorem seat93_4013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,2)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_4012 fit),
    True.intro⟩

theorem seat93_4041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (-2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_16 fit),
    True.intro⟩

theorem seat93_4044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 9 (tr a (-4,5)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_85 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_87 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat93_4058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 9 (tr a (-4,4)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat93_4065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_2006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat93_4277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-7,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2393 fit),
    True.intro⟩

#print axioms seat93_4277

end OMA.S_oeis_a225551.SolUpper93
