import U92Receivers
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0803
import U93Rows0804

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,13⟩) :
    Win n 9 (tr a (-5,8)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,7)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5909 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5914 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2028 fit),
    True.intro⟩

theorem seat93_5918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 9 (tr a (-8,9)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2156 fit),
    True.intro⟩

theorem seat93_5931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 9 (tr a (-7,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-7,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5930 fit),
    True.intro⟩

theorem seat93_5937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 9 (tr a (-9,8)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2681 fit),
    True.intro⟩

theorem seat93_6001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 9 (tr a (-4,9)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-3,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2991 fit),
    True.intro⟩

theorem seat93_6002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 9 (tr a (-6,9)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,9)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3490 fit),
    True.intro⟩

theorem seat93_6007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-5,8)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-5,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6006 fit),
    True.intro⟩

theorem seat93_6108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 9 (tr a (-9,7)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2175 fit),
    True.intro⟩

theorem seat93_6111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 9 (tr a (-7,6)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2081 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1822 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2084 fit),
    True.intro⟩

theorem seat93_6113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 9 (tr a (-8,6)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2700 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2701 fit),
    True.intro⟩

theorem seat93_6116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,6⟩) :
    Win n 9 (tr a (-9,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4649 fit),
    True.intro⟩

theorem seat93_6127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 9 (tr a (-10,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 9 (tr a (-7,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2136 fit),
    True.intro⟩

theorem seat93_6135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,6⟩) :
    Win n 9 (tr a (-9,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4649 fit),
    True.intro⟩

theorem seat93_6137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 9 (tr a (-9,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4649 fit),
    True.intro⟩

theorem seat93_6142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 9 (tr a (-8,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2662 fit),
    True.intro⟩

theorem seat93_6167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,6⟩) :
    Win n 9 (tr a (-10,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6166 fit),
    True.intro⟩

theorem seat93_6178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 9 (tr a (-9,7)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2175 fit),
    True.intro⟩

theorem seat93_6183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-8,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2662 fit),
    True.intro⟩

theorem seat93_6189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 9 (tr a (-10,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 9 (tr a (-9,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6166 fit),
    True.intro⟩

theorem seat93_6200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 9 (tr a (-8,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2700 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2042 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2701 fit),
    True.intro⟩

theorem seat93_6204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 9 (tr a (-8,5)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,5)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6203 fit),
    True.intro⟩

theorem seat93_6209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 9 (tr a (-7,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_876 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_879 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_884 fit),
    True.intro⟩

theorem seat93_6213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 9 (tr a (-9,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6166 fit),
    True.intro⟩

theorem seat93_6223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 9 (tr a (-7,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2393 fit),
    True.intro⟩

theorem seat93_6224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 9 (tr a (-9,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4649 fit),
    True.intro⟩

theorem seat93_6246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2432 fit),
    True.intro⟩

theorem seat93_6312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6311 fit),
    True.intro⟩

theorem seat93_6317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 9 (tr a (-8,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2432 fit),
    True.intro⟩

theorem seat93_6323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 9 (tr a (-10,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-7,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_957 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_967 fit),
    True.intro⟩

theorem seat93_6339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 9 (tr a (-9,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6166 fit),
    True.intro⟩

theorem seat93_6343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 9 (tr a (-7,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2352 fit),
    True.intro⟩

theorem seat93_6347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2505 fit),
    True.intro⟩

theorem seat93_6358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 9 (tr a (-10,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_6363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 9 (tr a (-9,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 9 (tr a (-7,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2446 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2451 fit),
    True.intro⟩

theorem seat93_6376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 9 (tr a (-9,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3868 fit),
    True.intro⟩

theorem seat93_6384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 9 (tr a (-7,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3817 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6383 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3868 fit),
    True.intro⟩

theorem seat93_6392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 9 (tr a (-7,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2569 fit),
    True.intro⟩

theorem seat93_6393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,2⟩) :
    Win n 9 (tr a (-9,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 9 (tr a (-9,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3934 fit),
    True.intro⟩

theorem seat93_6407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 9 (tr a (-9,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6126 fit),
    True.intro⟩

theorem seat93_6417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 9 (tr a (-9,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6166 fit),
    True.intro⟩

theorem seat93_6439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2579 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2585 fit),
    True.intro⟩

theorem seat93_6440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 9 (tr a (-9,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 9 (tr a (-7,2)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2504 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2523 fit),
    True.intro⟩

theorem seat93_6446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3852 fit),
    True.intro⟩

theorem seat93_6449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 9 (tr a (-9,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 9 (tr a (-10,1)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_6506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 9 (tr a (-7,1)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3851 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3864 fit),
    True.intro⟩

theorem seat93_6508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3934 fit),
    True.intro⟩

theorem seat93_6509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3972 fit),
    True.intro⟩

theorem seat93_6510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 9 (tr a (-7,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4447 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4448 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    True.intro⟩

theorem seat93_6511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,3⟩) :
    Win n 9 (tr a (-9,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4453 fit),
    True.intro⟩

theorem seat93_6514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 9 (tr a (-9,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_6531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,2⟩) :
    Win n 9 (tr a (-10,0)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_6536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 9 (tr a (-9,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_6548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,0)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3952 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3957 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3958 fit),
    True.intro⟩

theorem seat93_6551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 9 (tr a (-7,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3958 fit),
    True.intro⟩

theorem seat93_6553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3961 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3963 fit),
    True.intro⟩

theorem seat93_6561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 9 (tr a (-7,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3972 fit),
    True.intro⟩

theorem seat93_6562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,2⟩) :
    Win n 9 (tr a (-9,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_6564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 9 (tr a (-9,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_6568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4453 fit),
    True.intro⟩

theorem seat93_6575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 9 (tr a (-9,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6322 fit),
    True.intro⟩

theorem seat93_6584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_6591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 9 (tr a (-9,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-6,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_26 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2366 fit),
    True.intro⟩

theorem seat93_6826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 9 (tr a (-7,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_21 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2366 fit),
    True.intro⟩

theorem seat93_6874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6873 fit),
    True.intro⟩

theorem seat93_6890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6188 fit),
    True.intro⟩

theorem seat93_6968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 9 (tr a (-6,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3952 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3957 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3958 fit),
    True.intro⟩

theorem seat93_6969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 9 (tr a (-7,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3958 fit),
    True.intro⟩

theorem seat93_6979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 9 (tr a (-8,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6978 fit),
    True.intro⟩

theorem seat93_7015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 9 (tr a (-7,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3987 fit),
    True.intro⟩

theorem seat93_7016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,2⟩) :
    Win n 9 (tr a (-9,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_7027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 9 (tr a (-9,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_7063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,3⟩) :
    Win n 9 (tr a (-7,0)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-7,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3933 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3943 fit),
    True.intro⟩

theorem seat93_7065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 9 (tr a (-8,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-8,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_4453 fit),
    True.intro⟩

theorem seat93_7068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 9 (tr a (-9,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6466 fit),
    True.intro⟩

theorem seat93_7101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 9 (tr a (-9,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-9,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6357 fit),
    True.intro⟩

theorem seat93_7183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1671 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_74 fit),
    True.intro⟩

theorem seat93_7360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 9 (tr a (-4,4)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat93_7410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_16 fit),
    True.intro⟩

#print axioms seat93_7410

end OMA.S_oeis_a225551.SolUpper93
