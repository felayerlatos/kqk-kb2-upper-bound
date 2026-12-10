import U91Graph09

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_990 fit),
    True.intro⟩

theorem seat91_1001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,3⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-2,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-2,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

theorem seat91_1004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1003 fit),
    True.intro⟩

theorem seat91_1005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_998 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1004 fit),
    True.intro⟩

theorem seat91_1006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    True.intro⟩

theorem seat91_1007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1004 fit),
    True.intro⟩

theorem seat91_1009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1008 fit),
    True.intro⟩

theorem seat91_1010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1009 fit),
    True.intro⟩

theorem seat91_1011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    True.intro⟩

theorem seat91_1012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1011 fit),
    True.intro⟩

theorem seat91_1013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_998 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1004 fit),
    True.intro⟩

theorem seat91_1015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1003 fit),
    True.intro⟩

theorem seat91_1016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1004 fit),
    True.intro⟩

theorem seat91_1018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1017 fit),
    True.intro⟩

theorem seat91_1019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    True.intro⟩

theorem seat91_1020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1003 fit),
    True.intro⟩

theorem seat91_1021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1020 fit),
    True.intro⟩

theorem seat91_1022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    True.intro⟩

theorem seat91_1023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_996 fit),
    True.intro⟩

theorem seat91_1024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-2,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1023 fit),
    True.intro⟩

theorem seat91_1025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_990 fit),
    True.intro⟩

theorem seat91_1026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_993 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1003 fit),
    True.intro⟩

theorem seat91_1027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1028 fit),
    True.intro⟩

theorem seat91_1030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1018 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1029 fit),
    True.intro⟩

theorem seat91_1031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-3,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1032 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1033 fit),
    True.intro⟩

theorem seat91_1035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_975 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_976 fit),
    True.intro⟩

theorem seat91_1036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,6,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1036 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1037 fit),
    True.intro⟩

theorem seat91_1039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1038 fit),
    True.intro⟩

theorem seat91_1040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_971 fit),
    True.intro⟩

theorem seat91_1041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-6,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1035 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1038 fit),
    True.intro⟩

theorem seat91_1042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-7,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,9⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1042 fit),
    True.intro⟩

theorem seat91_1044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1039 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1043 fit),
    True.intro⟩

theorem seat91_1045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_966 fit),
    True.intro⟩

theorem seat91_1046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat91_1047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

theorem seat91_1048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,3)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1047 fit),
    True.intro⟩

theorem seat91_1049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1034 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1048 fit),
    True.intro⟩

theorem seat91_1050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_988 fit),
    True.intro⟩

theorem seat91_1051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (0,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_987 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_986 fit),
    True.intro⟩

theorem seat91_1052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1023 fit),
    True.intro⟩

theorem seat91_1053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 3 (tr a (-3,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

theorem seat91_1054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1053 fit),
    True.intro⟩

theorem seat91_1055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1045 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1054 fit),
    True.intro⟩

theorem seat91_1056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 3 (tr a (-3,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

theorem seat91_1057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1056 fit),
    True.intro⟩

theorem seat91_1058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1050 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1057 fit),
    True.intro⟩

theorem seat91_1059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-1,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_985 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat91_1060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1059 fit),
    True.intro⟩

theorem seat91_1061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_985 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat91_1062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1008 fit),
    True.intro⟩

theorem seat91_1063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-2,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,2),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1063 fit),
    True.intro⟩

theorem seat91_1065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1060 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1064 fit),
    True.intro⟩

theorem seat91_1066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat91_1067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-3,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat91_1068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1008 fit),
    True.intro⟩

theorem seat91_1069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1011 fit),
    True.intro⟩

theorem seat91_1070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1069 fit),
    True.intro⟩

theorem seat91_1071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1017 fit),
    True.intro⟩

theorem seat91_1072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 8 (tr a (-3,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    True.intro⟩

theorem seat91_1073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1009 fit),
    True.intro⟩

theorem seat91_1074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1073 fit),
    True.intro⟩

theorem seat91_1075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-3,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1074 fit),
    True.intro⟩

theorem seat91_1076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1017 fit),
    True.intro⟩

theorem seat91_1077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-3,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_968 fit),
    True.intro⟩

theorem seat91_1079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1078 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    True.intro⟩

theorem seat91_1082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1082 fit),
    True.intro⟩

theorem seat91_1084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_990 fit),
    True.intro⟩

theorem seat91_1085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,3)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1079 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1080 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1083 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1011 fit),
    True.intro⟩

theorem seat91_1086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1081 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1086 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1011 fit),
    True.intro⟩

theorem seat91_1088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1085 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1087 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 8 (tr a (-4,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1077 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    True.intro⟩

theorem seat91_1090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-4,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1089 fit),
    True.intro⟩

theorem seat91_1091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 12 (tr a (-4,4)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1090 fit),
    True.intro⟩

theorem seat91_1092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_982 fit),
    True.intro⟩

theorem seat91_1093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_982 fit),
    True.intro⟩

theorem seat91_1094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1093 fit),
    True.intro⟩

theorem seat91_1095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat91_1096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat91_1097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_982 fit),
    True.intro⟩

theorem seat91_1098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1097 fit),
    True.intro⟩

theorem seat91_1099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_982 fit),
    True.intro⟩

#print axioms seat91_1099

end OMA.S_oeis_a225551.SolUpper91
