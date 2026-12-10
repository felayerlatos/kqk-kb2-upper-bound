import U91Base

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_0 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_2 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_0 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1 fit),
    True.intro⟩

theorem seat91_3 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_4 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat91_5 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_6 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_7 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat91_8 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_7 fit),
    True.intro⟩

theorem seat91_9 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,3⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_10 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-2,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_11 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_10 fit),
    True.intro⟩

theorem seat91_12 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_13 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_12 fit),
    True.intro⟩

theorem seat91_14 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_13 fit),
    True.intro⟩

theorem seat91_15 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_16 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_15 fit),
    True.intro⟩

theorem seat91_17 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_18 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-2,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_7 fit),
    True.intro⟩

theorem seat91_19 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-1,3)) (children:=[(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_17 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_18 fit),
    True.intro⟩

theorem seat91_20 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_21 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-1,3)) (children:=[(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_20 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_18 fit),
    True.intro⟩

theorem seat91_22 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_23 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_24 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_25 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_26 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 3 (tr a (-1,2)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_24 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_25 fit),
    True.intro⟩

theorem seat91_27 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,2)) (t:=(-4,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_26 fit),
    True.intro⟩

theorem seat91_28 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_0 fit),
    True.intro⟩

theorem seat91_29 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat91_30 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,2⟩) :
    Win n 1 (tr a (0,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_31 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_30 fit),
    True.intro⟩

theorem seat91_32 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat91_33 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-6,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_34 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_33 fit),
    True.intro⟩

theorem seat91_35 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_34 fit),
    True.intro⟩

theorem seat91_36 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_27 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_35 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    True.intro⟩

theorem seat91_37 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_7 fit),
    True.intro⟩

theorem seat91_38 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_39 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat91_40 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,3⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_41 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-2,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_42 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 3 (tr a (-3,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat91_43 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_39 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_42 fit),
    True.intro⟩

theorem seat91_44 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_23 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_36 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    True.intro⟩

theorem seat91_45 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat91_46 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_10 fit),
    True.intro⟩

theorem seat91_47 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 3 (tr a (-3,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat91_48 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat91_49 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,3)) (children:=[(-1,1),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_46 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_48 fit),
    True.intro⟩

theorem seat91_50 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_10 fit),
    True.intro⟩

theorem seat91_51 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 6 (tr a (-1,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_36 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat91_52 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_44 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_51 fit),
    True.intro⟩

theorem seat91_53 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat91_54 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat91_55 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (0,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_18 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_20 fit),
    True.intro⟩

theorem seat91_56 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_57 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_56 fit),
    True.intro⟩

theorem seat91_58 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_54 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_55 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_57 fit),
    True.intro⟩

theorem seat91_59 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat91_60 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_54 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_59 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_57 fit),
    True.intro⟩

theorem seat91_61 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_62 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_63 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (0,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_58 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_60 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_61 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_62 fit),
    True.intro⟩

theorem seat91_64 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_65 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (0,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_60 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_64 fit),
    True.intro⟩

theorem seat91_66 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,4⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_56 fit),
    True.intro⟩

theorem seat91_67 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat91_68 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_67 fit),
    True.intro⟩

theorem seat91_69 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_70 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,4,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_71 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_69 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_70 fit),
    True.intro⟩

theorem seat91_72 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 2 (tr a (-3,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat91_73 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-3,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_70 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_72 fit),
    True.intro⟩

theorem seat91_74 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_71 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat91_75 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-2,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat91_76 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat91_77 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_66 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_68 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_74 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_76 fit),
    True.intro⟩

theorem seat91_78 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat91_79 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_78 fit),
    True.intro⟩

theorem seat91_80 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_63 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_65 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_77 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_79 fit),
    True.intro⟩

theorem seat91_81 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_57 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_59 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_54 fit),
    True.intro⟩

theorem seat91_82 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_59 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_55 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat91_83 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_81 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_82 fit),
    True.intro⟩

theorem seat91_84 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_57 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_59 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_54 fit),
    True.intro⟩

theorem seat91_85 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_74 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_76 fit),
    True.intro⟩

theorem seat91_86 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_85 fit),
    True.intro⟩

theorem seat91_87 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_78 fit),
    True.intro⟩

theorem seat91_88 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(3,4)) (children:=[(-1,2),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_86 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_87 fit),
    True.intro⟩

theorem seat91_89 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_85 fit),
    True.intro⟩

theorem seat91_90 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_80 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_89 fit),
    True.intro⟩

theorem seat91_91 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_13 fit),
    True.intro⟩

theorem seat91_92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_52 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_91 fit),
    True.intro⟩

theorem seat91_93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_92 fit),
    True.intro⟩

theorem seat91_94 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-2,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_93 fit),
    True.intro⟩

theorem seat91_95 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_81 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_82 fit),
    True.intro⟩

theorem seat91_96 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_85 fit),
    True.intro⟩

theorem seat91_97 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_95 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_96 fit),
    True.intro⟩

theorem seat91_98 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_13 fit),
    True.intro⟩

theorem seat91_99 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_81 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_82 fit),
    True.intro⟩

#print axioms seat91_99

end OMA.S_oeis_a225551.SolUpper91
