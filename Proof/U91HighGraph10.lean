import U91HighGraph09

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_1000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_819 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_820 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_825 fit),
    True.intro⟩

theorem highSeat91_1001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_824 fit),
    True.intro⟩

theorem highSeat91_1002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_967 fit),
    True.intro⟩

theorem highSeat91_1003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1000 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1002 fit),
    True.intro⟩

theorem highSeat91_1004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_975 fit),
    True.intro⟩

theorem highSeat91_1005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1002 fit),
    True.intro⟩

theorem highSeat91_1006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 8 (tr a (-3,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1003 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1004 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1005 fit),
    True.intro⟩

theorem highSeat91_1007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-3,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_989 fit),
    True.intro⟩

theorem highSeat91_1008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,5)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_817 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_810 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_811 fit),
    True.intro⟩

theorem highSeat91_1009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1008 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_974 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_975 fit),
    True.intro⟩

theorem highSeat91_1010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_975 fit),
    True.intro⟩

theorem highSeat91_1011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-4,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_972 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_974 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_975 fit),
    True.intro⟩

theorem highSeat91_1012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 8 (tr a (-4,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1009 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1011 fit),
    True.intro⟩

theorem highSeat91_1013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 10 (tr a (-4,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1012 fit),
    True.intro⟩

theorem highSeat91_1014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-5,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1013 fit),
    True.intro⟩

theorem highSeat91_1015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-4,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_979 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1014 fit),
    True.intro⟩

theorem highSeat91_1016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 15 (tr a (-3,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_857 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1015 fit),
    True.intro⟩

theorem highSeat91_1017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_831 fit),
    True.intro⟩

theorem highSeat91_1018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,7,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_1019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_1020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1019 fit),
    True.intro⟩

theorem highSeat91_1021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1020 fit),
    True.intro⟩

theorem highSeat91_1022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_860 fit),
    True.intro⟩

theorem highSeat91_1023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,5⟩) :
    Win n 4 (tr a (0,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1022 fit),
    True.intro⟩

theorem highSeat91_1024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_825 fit),
    True.intro⟩

theorem highSeat91_1025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    True.intro⟩

theorem highSeat91_1026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,5)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_810 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_811 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_817 fit),
    True.intro⟩

theorem highSeat91_1029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1024 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1023 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_818 fit),
    True.intro⟩

theorem highSeat91_1030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_818 fit),
    True.intro⟩

theorem highSeat91_1031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1025 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1026 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1030 fit),
    True.intro⟩

theorem highSeat91_1032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    True.intro⟩

theorem highSeat91_1033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1032 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1030 fit),
    True.intro⟩

theorem highSeat91_1034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1031 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    True.intro⟩

theorem highSeat91_1035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    True.intro⟩

theorem highSeat91_1036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1029 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1026 fit),
    True.intro⟩

theorem highSeat91_1037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1032 fit),
    True.intro⟩

theorem highSeat91_1038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1004 fit),
    True.intro⟩

theorem highSeat91_1039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_954 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_955 fit),
    True.intro⟩

theorem highSeat91_1040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1039 fit),
    True.intro⟩

theorem highSeat91_1041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    True.intro⟩

theorem highSeat91_1042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_982 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1010 fit),
    True.intro⟩

theorem highSeat91_1043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_853 fit),
    True.intro⟩

theorem highSeat91_1044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1043 fit),
    True.intro⟩

theorem highSeat91_1045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1040 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1044 fit),
    True.intro⟩

theorem highSeat91_1046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_1047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_1048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1047 fit),
    True.intro⟩

theorem highSeat91_1049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    True.intro⟩

theorem highSeat91_1051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_812 fit),
    True.intro⟩

theorem highSeat91_1052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_1053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1052 fit),
    True.intro⟩

theorem highSeat91_1054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1048 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1049 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1054 fit),
    True.intro⟩

theorem highSeat91_1056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_927 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_922 fit),
    True.intro⟩

theorem highSeat91_1057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_934 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_935 fit),
    True.intro⟩

theorem highSeat91_1058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1057 fit),
    True.intro⟩

theorem highSeat91_1059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-2,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_764 fit),
    True.intro⟩

theorem highSeat91_1060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1059 fit),
    True.intro⟩

theorem highSeat91_1061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1048 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1049 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1054 fit),
    True.intro⟩

theorem highSeat91_1062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_824 fit),
    True.intro⟩

theorem highSeat91_1063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1060 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_931 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1062 fit),
    True.intro⟩

theorem highSeat91_1064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_929 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_931 fit),
    True.intro⟩

theorem highSeat91_1065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_849 fit),
    True.intro⟩

theorem highSeat91_1066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1055 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1063 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1064 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1065 fit),
    True.intro⟩

theorem highSeat91_1067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    True.intro⟩

theorem highSeat91_1068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1053 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1049 fit),
    True.intro⟩

theorem highSeat91_1070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    True.intro⟩

theorem highSeat91_1071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_775 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    True.intro⟩

theorem highSeat91_1072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1051 fit),
    True.intro⟩

theorem highSeat91_1073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_929 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_931 fit),
    True.intro⟩

theorem highSeat91_1074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_930 fit),
    True.intro⟩

theorem highSeat91_1075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_772 fit),
    True.intro⟩

theorem highSeat91_1076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1074 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1075 fit),
    True.intro⟩

theorem highSeat91_1077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_1078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1077 fit),
    True.intro⟩

theorem highSeat91_1079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1072 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1073 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1078 fit),
    True.intro⟩

theorem highSeat91_1080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-4,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1069 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1070 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1079 fit),
    True.intro⟩

theorem highSeat91_1081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-3,7)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1066 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1067 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1080 fit),
    True.intro⟩

theorem highSeat91_1082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    True.intro⟩

theorem highSeat91_1083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    True.intro⟩

theorem highSeat91_1084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_922 fit),
    True.intro⟩

theorem highSeat91_1085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_764 fit),
    True.intro⟩

theorem highSeat91_1086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1085 fit),
    True.intro⟩

theorem highSeat91_1087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1086 fit),
    True.intro⟩

theorem highSeat91_1088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1087 fit),
    True.intro⟩

theorem highSeat91_1089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-2,3)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(0,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1088 fit),
    True.intro⟩

theorem highSeat91_1090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1018 fit),
    True.intro⟩

theorem highSeat91_1091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1085 fit),
    True.intro⟩

theorem highSeat91_1092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1091 fit),
    True.intro⟩

theorem highSeat91_1093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,7⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1092 fit),
    True.intro⟩

theorem highSeat91_1094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 5 (tr a (-2,3)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_878 fit),
    True.intro⟩

theorem highSeat91_1095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 6 (tr a (-2,3)) (tr a (-5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1093 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1094 fit),
    True.intro⟩

theorem highSeat91_1096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,3)) (t:=(-4,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1050 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1089 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1095 fit),
    True.intro⟩

theorem highSeat91_1097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_781 fit),
    True.intro⟩

theorem highSeat91_1098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_768 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_767 fit),
    True.intro⟩

theorem highSeat91_1099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1098 fit),
    True.intro⟩

#print axioms highSeat91_1099

end OMA.S_oeis_a225551.SolUpper91
