import U91Graph07

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 11 (tr a (-5,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_793 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_794 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_799 fit),
    True.intro⟩

theorem seat91_801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_790 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_134 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_234 fit),
    True.intro⟩

theorem seat91_802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-4,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_104 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_231 fit),
    True.intro⟩

theorem seat91_803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-4,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_299 fit),
    True.intro⟩

theorem seat91_804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_234 fit),
    True.intro⟩

theorem seat91_805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_804 fit),
    True.intro⟩

theorem seat91_806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_327 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_94 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_133 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_328 fit),
    True.intro⟩

theorem seat91_807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_234 fit),
    True.intro⟩

theorem seat91_808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_234 fit),
    True.intro⟩

theorem seat91_809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_808 fit),
    True.intro⟩

theorem seat91_810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_809 fit),
    True.intro⟩

theorem seat91_811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_327 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_94 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_133 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_328 fit),
    True.intro⟩

theorem seat91_812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_328 fit),
    True.intro⟩

theorem seat91_813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 14 (tr a (-1,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,4)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_812 fit),
    True.intro⟩

theorem seat91_814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 15 (tr a (0,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,4)) (t:=(0,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_813 fit),
    True.intro⟩

theorem seat91_815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_100 fit),
    True.intro⟩

theorem seat91_816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 8 (tr a (-3,4)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_161 fit),
    True.intro⟩

theorem seat91_817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 11 (tr a (-3,4)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_816 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_328 fit),
    True.intro⟩

theorem seat91_818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-3,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_94 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_133 fit),
    True.intro⟩

theorem seat91_819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-2,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(0,7)) (children:=[(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_818 fit),
    True.intro⟩

theorem seat91_820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_809 fit),
    True.intro⟩

theorem seat91_821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 16 (tr a (-1,4)) (tr a (7,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_820 fit),
    True.intro⟩

theorem seat91_822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (8,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_267 fit),
    True.intro⟩

theorem seat91_823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (7,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_301 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_670 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_315 fit),
    True.intro⟩

theorem seat91_824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (7,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_315 fit),
    True.intro⟩

theorem seat91_825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 15 (tr a (-1,5)) (tr a (8,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(8,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_824 fit),
    True.intro⟩

theorem seat91_826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_136 fit),
    True.intro⟩

theorem seat91_827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat91_828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat91_829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_194 fit),
    True.intro⟩

theorem seat91_830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_560 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_829 fit),
    True.intro⟩

theorem seat91_831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 6 (tr a (-2,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_36 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat91_832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,3)) (children:=[(-1,1),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_46 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_48 fit),
    True.intro⟩

theorem seat91_833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 6 (tr a (-4,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_46 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_113 fit),
    True.intro⟩

theorem seat91_834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-4,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_827 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_832 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    True.intro⟩

theorem seat91_835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_194 fit),
    True.intro⟩

theorem seat91_836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-4,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    True.intro⟩

theorem seat91_837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_226 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_113 fit),
    True.intro⟩

theorem seat91_838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_379 fit),
    True.intro⟩

theorem seat91_839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_832 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_379 fit),
    True.intro⟩

theorem seat91_840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_378 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_379 fit),
    True.intro⟩

theorem seat91_841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_837 fit),
    True.intro⟩

theorem seat91_842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,5)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_836 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_838 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat91_843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat91_844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,5⟩) :
    Win n 8 (tr a (-6,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_839 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_840 fit),
    True.intro⟩

theorem seat91_845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 10 (tr a (-6,5)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_297 fit),
    True.intro⟩

theorem seat91_846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_378 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_379 fit),
    True.intro⟩

theorem seat91_847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 7 (tr a (-5,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_833 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_837 fit),
    True.intro⟩

theorem seat91_848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 10 (tr a (-6,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_231 fit),
    True.intro⟩

theorem seat91_849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 11 (tr a (-6,5)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_843 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_848 fit),
    True.intro⟩

theorem seat91_850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-5,5)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,5)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_682 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_849 fit),
    True.intro⟩

theorem seat91_851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-4,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_202 fit),
    True.intro⟩

theorem seat91_852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 10 (tr a (-4,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_290 fit),
    True.intro⟩

theorem seat91_853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 8 (tr a (-1,4)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,4)) (t:=(3,5)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_286 fit),
    True.intro⟩

theorem seat91_854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_22 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_23 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    True.intro⟩

theorem seat91_855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 7 (tr a (-1,4)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-1,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_564 fit),
    True.intro⟩

theorem seat91_856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 9 (tr a (-3,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_853 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_854 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_855 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_827 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_832 fit),
    True.intro⟩

theorem seat91_857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 8 (tr a (-3,5)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_854 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_855 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_832 fit),
    True.intro⟩

theorem seat91_858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 10 (tr a (-4,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_857 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_839 fit),
    True.intro⟩

theorem seat91_859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,5⟩) :
    Win n 9 (tr a (-4,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_202 fit),
    True.intro⟩

theorem seat91_860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat91_861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 10 (tr a (-6,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_795 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_796 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_797 fit),
    True.intro⟩

theorem seat91_862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 11 (tr a (-5,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_858 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_861 fit),
    True.intro⟩

theorem seat91_863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 12 (tr a (-5,5)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_851 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_862 fit),
    True.intro⟩

theorem seat91_864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 13 (tr a (-4,5)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_863 fit),
    True.intro⟩

theorem seat91_865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-4,5)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_233 fit),
    True.intro⟩

theorem seat91_866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 14 (tr a (-3,5)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_92 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_865 fit),
    True.intro⟩

theorem seat91_867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_136 fit),
    True.intro⟩

theorem seat91_868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 13 (tr a (-2,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_269 fit),
    True.intro⟩

theorem seat91_869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_52 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_91 fit),
    True.intro⟩

theorem seat91_870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_136 fit),
    True.intro⟩

theorem seat91_871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-3,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_870 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_852 fit),
    True.intro⟩

theorem seat91_872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_867 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_868 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_871 fit),
    True.intro⟩

theorem seat91_873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,9⟩) :
    Win n 15 (tr a (-2,5)) (tr a (7,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(0,8)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_872 fit),
    True.intro⟩

theorem seat91_874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (6,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_867 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_868 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_871 fit),
    True.intro⟩

theorem seat91_875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 15 (tr a (-3,5)) (tr a (6,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_446 fit),
    True.intro⟩

theorem seat91_876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 16 (tr a (-1,4)) (tr a (7,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(7,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_875 fit),
    True.intro⟩

theorem seat91_877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (6,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_809 fit),
    True.intro⟩

theorem seat91_878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,8⟩) :
    Win n 10 (tr a (-2,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_320 fit),
    True.intro⟩

theorem seat91_879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-2,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_867 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_868 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_871 fit),
    True.intro⟩

theorem seat91_880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-5,4)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_792 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_234 fit),
    True.intro⟩

theorem seat91_881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-5,4)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_802 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_800 fit),
    True.intro⟩

theorem seat91_882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 14 (tr a (-4,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_881 fit),
    True.intro⟩

theorem seat91_883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-5,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_802 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_803 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_800 fit),
    True.intro⟩

theorem seat91_884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-3,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_97 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_98 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_132 fit),
    True.intro⟩

theorem seat91_885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_320 fit),
    True.intro⟩

theorem seat91_886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 11 (tr a (-5,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_342 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_347 fit),
    True.intro⟩

theorem seat91_887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-4,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_886 fit),
    True.intro⟩

theorem seat91_888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-2,5)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_92 fit),
    True.intro⟩

theorem seat91_889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-2,5)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_93 fit),
    True.intro⟩

theorem seat91_890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-4,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_299 fit),
    True.intro⟩

theorem seat91_891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,5)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_888 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_889 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_890 fit),
    True.intro⟩

theorem seat91_892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 13 (tr a (-6,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_348 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_436 fit),
    True.intro⟩

theorem seat91_893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 14 (tr a (-5,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat91_894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 15 (tr a (-4,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-4,4)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_893 fit),
    True.intro⟩

theorem seat91_895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_894 fit),
    True.intro⟩

theorem seat91_896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (6,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_267 fit),
    True.intro⟩

theorem seat91_897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_301 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_670 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_315 fit),
    True.intro⟩

theorem seat91_898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_315 fit),
    True.intro⟩

theorem seat91_899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 15 (tr a (-1,5)) (tr a (6,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(6,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_896 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_898 fit),
    True.intro⟩

#print axioms seat91_899

end OMA.S_oeis_a225551.SolUpper91
