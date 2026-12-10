import U91Graph00

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_100 fit),
    True.intro⟩

theorem seat91_102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_74 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_76 fit),
    True.intro⟩

theorem seat91_103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (-4,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_77 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_79 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_102 fit),
    True.intro⟩

theorem seat91_104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 8 (tr a (-3,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_86 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_103 fit),
    True.intro⟩

theorem seat91_105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_78 fit),
    True.intro⟩

theorem seat91_106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_12 fit),
    True.intro⟩

theorem seat91_107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 7 (tr a (-2,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_106 fit),
    True.intro⟩

theorem seat91_108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_39 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_42 fit),
    True.intro⟩

theorem seat91_109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-2,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat91_110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat91_111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat91_112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_111 fit),
    True.intro⟩

theorem seat91_113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_110 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_112 fit),
    True.intro⟩

theorem seat91_114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_46 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_113 fit),
    True.intro⟩

theorem seat91_115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 4 (tr a (-2,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat91_116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_78 fit),
    True.intro⟩

theorem seat91_117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 6 (tr a (-3,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_116 fit),
    True.intro⟩

theorem seat91_118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 3 (tr a (-2,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_70 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_72 fit),
    True.intro⟩

theorem seat91_119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_30 fit),
    True.intro⟩

theorem seat91_120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat91_121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_120 fit),
    True.intro⟩

theorem seat91_122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 4 (tr a (-2,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_121 fit),
    True.intro⟩

theorem seat91_123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_120 fit),
    True.intro⟩

theorem seat91_124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,2⟩) :
    Win n 4 (tr a (-4,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_123 fit),
    True.intro⟩

theorem seat91_125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_118 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_124 fit),
    True.intro⟩

theorem seat91_126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_111 fit),
    True.intro⟩

theorem seat91_127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_10 fit),
    True.intro⟩

theorem seat91_128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_56 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat91_129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_126 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_127 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_128 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_78 fit),
    True.intro⟩

theorem seat91_130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-5,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_129 fit),
    True.intro⟩

theorem seat91_131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-4,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_114 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_130 fit),
    True.intro⟩

theorem seat91_132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 8 (tr a (-4,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_105 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_131 fit),
    True.intro⟩

theorem seat91_133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_97 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_98 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_132 fit),
    True.intro⟩

theorem seat91_134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_94 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_133 fit),
    True.intro⟩

theorem seat91_135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(3,4)) (children:=[(-1,2),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_86 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_87 fit),
    True.intro⟩

theorem seat91_136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_135 fit),
    True.intro⟩

theorem seat91_137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_136 fit),
    True.intro⟩

theorem seat91_138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-3,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_93 fit),
    True.intro⟩

theorem seat91_139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_137 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_138 fit),
    True.intro⟩

theorem seat91_140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat91_141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-3,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_142 fit),
    True.intro⟩

theorem seat91_144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,5⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_144 fit),
    True.intro⟩

theorem seat91_146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat91_147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_146 fit),
    True.intro⟩

theorem seat91_148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_140 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_141 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_147 fit),
    True.intro⟩

theorem seat91_149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_111 fit),
    True.intro⟩

theorem seat91_151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_150 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_12 fit),
    True.intro⟩

theorem seat91_152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_81 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_82 fit),
    True.intro⟩

theorem seat91_153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_152 fit),
    True.intro⟩

theorem seat91_154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_149 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_154 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_151 fit),
    True.intro⟩

theorem seat91_156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_153 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_155 fit),
    True.intro⟩

theorem seat91_157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_95 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_96 fit),
    True.intro⟩

theorem seat91_158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_157 fit),
    True.intro⟩

theorem seat91_159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_85 fit),
    True.intro⟩

theorem seat91_160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_106 fit),
    True.intro⟩

theorem seat91_161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_77 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_79 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_102 fit),
    True.intro⟩

theorem seat91_162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_161 fit),
    True.intro⟩

theorem seat91_163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-3,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_90 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_162 fit),
    True.intro⟩

theorem seat91_164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat91_165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat91_167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_36 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    True.intro⟩

theorem seat91_168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,6,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_169 fit),
    True.intro⟩

theorem seat91_171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_120 fit),
    True.intro⟩

theorem seat91_172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_171 fit),
    True.intro⟩

theorem seat91_173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_172 fit),
    True.intro⟩

theorem seat91_174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_71 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat91_175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_174 fit),
    True.intro⟩

theorem seat91_176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_167 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_99 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_100 fit),
    True.intro⟩

theorem seat91_178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_100 fit),
    True.intro⟩

theorem seat91_179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_66 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_74 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat91_182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_179 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_180 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_181 fit),
    True.intro⟩

theorem seat91_183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 8 (tr a (-2,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_80 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_88 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_177 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_178 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_182 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_89 fit),
    True.intro⟩

theorem seat91_184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_80 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_89 fit),
    True.intro⟩

theorem seat91_185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat91_188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_121 fit),
    True.intro⟩

theorem seat91_189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_188 fit),
    True.intro⟩

theorem seat91_190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat91_191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_188 fit),
    True.intro⟩

theorem seat91_192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_188 fit),
    True.intro⟩

theorem seat91_193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_192 fit),
    True.intro⟩

theorem seat91_194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_111 fit),
    True.intro⟩

theorem seat91_195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_194 fit),
    True.intro⟩

theorem seat91_196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 8 (tr a (-3,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_87 fit),
    True.intro⟩

theorem seat91_197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_86 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_103 fit),
    True.intro⟩

theorem seat91_198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 9 (tr a (-3,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_197 fit),
    True.intro⟩

theorem seat91_199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,5⟩) :
    Win n 10 (tr a (-3,5)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_90 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_162 fit),
    True.intro⟩

#print axioms seat91_199

end OMA.S_oeis_a225551.SolUpper91
