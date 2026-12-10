import U92Receivers
import U93Rows0200
import U93Rows0300

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (7,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_3211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_98 fit),
    True.intro⟩

theorem seat93_3280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1713 fit),
    True.intro⟩

theorem seat93_3283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_3286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3285 fit),
    True.intro⟩

theorem seat93_3287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,13⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-10,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,13)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1961 fit),
    True.intro⟩

theorem seat93_3834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 4 (tr a (-4,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_918 fit),
    True.intro⟩

theorem seat93_3870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (-2,2)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat93_4747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4746 fit),
    True.intro⟩

theorem seat93_4853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_4858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_131 fit),
    True.intro⟩

theorem seat93_4864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_4872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_4873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_4881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_4886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_4898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,11⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,11)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1105 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1107 fit),
    True.intro⟩

theorem seat93_4943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_4946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_4977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_4984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (8,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_5228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,5⟩) :
    Win n 4 (tr a (0,5)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1713 fit),
    True.intro⟩

theorem seat93_5237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,9,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4746 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2268 fit),
    True.intro⟩

theorem seat93_5240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,9,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (9,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    True.intro⟩

theorem seat93_5250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,14⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-11,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,14)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,14⟩) g (by decide) (by decide) (fun _ fit=>seat93_5246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,14⟩) g (by decide) (by decide) (fun _ fit=>seat93_5247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,14⟩) g (by decide) (by decide) (fun _ fit=>seat93_5249 fit),
    True.intro⟩

theorem seat93_5353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1713 fit),
    True.intro⟩

theorem seat93_5359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_5358 fit),
    True.intro⟩

#print axioms seat93_5359

end OMA.S_oeis_a225551.SolUpper93
