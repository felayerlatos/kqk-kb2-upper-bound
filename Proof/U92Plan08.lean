import U92Plan07

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat92_800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat92_801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1034 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_39 fit),
    True.intro⟩

theorem seat92_802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,10⟩) :
    Win n 6 (tr a (-1,4)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_799 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_801 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_2243 fit),
    True.intro⟩

theorem seat92_803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,6,4⟩) :
    Win n 1 (tr a (-1,2)) (tr a (6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat92_804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-8,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat92_805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-7,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_804 fit),
    True.intro⟩

theorem seat92_806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat92_807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1092 fit),
    True.intro⟩

theorem seat92_808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1099 fit),
    True.intro⟩

theorem seat92_809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat92_810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(6,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_805 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_806 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_809 fit),
    True.intro⟩

theorem seat92_811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1092 fit),
    True.intro⟩

theorem seat92_812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat92_813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (7,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat92_814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat92_815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-9,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat92_816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_815 fit),
    True.intro⟩

theorem seat92_817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-8,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat92_818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-7,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_811 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_812 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,7,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_816 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_817 fit),
    True.intro⟩

theorem seat92_819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_25 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_24 fit),
    True.intro⟩

theorem seat92_820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat92_821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_796 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_795 fit),
    True.intro⟩

theorem seat92_822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat92_823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat92_824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-7,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_823 fit),
    True.intro⟩

theorem seat92_825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,11)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1136 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1139 fit),
    True.intro⟩

theorem seat92_826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_819 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_820 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_825 fit),
    True.intro⟩

theorem seat92_827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat92_828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat92_829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 7 (tr a (-1,4)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-6,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_799 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_828 fit),
    True.intro⟩

theorem seat92_830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,4)) (t:=(-6,4)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_794 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_802 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_810 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_818 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_829 fit),
    True.intro⟩

theorem seat92_831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (-7,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_88 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_178 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1193 fit),
    True.intro⟩

theorem seat92_832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (-7,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1193 fit),
    True.intro⟩

theorem seat92_833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 9 (tr a (-1,5)) (tr a (-6,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(-6,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_792 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_832 fit),
    True.intro⟩

theorem seat92_834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,5)) (t:=(-5,7)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_833 fit),
    True.intro⟩

theorem seat92_835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_771 fit),
    True.intro⟩

theorem seat92_836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(3,7)) (children:=[(-1,2),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    True.intro⟩

theorem seat92_837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(4,7)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_834 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_836 fit),
    True.intro⟩

theorem seat92_838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_631 fit),
    True.intro⟩

theorem seat92_839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-3,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_376 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_839 fit),
    True.intro⟩

theorem seat92_841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,5)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_147 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_141 fit),
    True.intro⟩

theorem seat92_842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1084 fit),
    True.intro⟩

theorem seat92_843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    True.intro⟩

theorem seat92_844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 7 (tr a (-4,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1085 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    True.intro⟩

theorem seat92_845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_843 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1388 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_63 fit),
    True.intro⟩

theorem seat92_846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_629 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_538 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_630 fit),
    True.intro⟩

theorem seat92_847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_760 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat92_848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_98 fit),
    True.intro⟩

theorem seat92_849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,3),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_848 fit),
    True.intro⟩

theorem seat92_850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(-1,3),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_836 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_847 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(3,7)) (children:=[(-1,4),(-1,5),(0,6),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_838 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_851 fit),
    True.intro⟩

theorem seat92_853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat92_854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_782 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_853 fit),
    True.intro⟩

theorem seat92_855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat92_856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_697 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_698 fit),
    True.intro⟩

theorem seat92_857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_852 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_856 fit),
    True.intro⟩

theorem seat92_858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_854 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_857 fit),
    True.intro⟩

theorem seat92_859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat92_860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1411 fit),
    True.intro⟩

theorem seat92_861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-2,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_663 fit),
    True.intro⟩

theorem seat92_862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(-1,6),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_860 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_861 fit),
    True.intro⟩

theorem seat92_863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 17 (tr a (-2,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_862 fit),
    True.intro⟩

theorem seat92_864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 18 (tr a (-3,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_863 fit),
    True.intro⟩

theorem seat92_865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 19 (tr a (-1,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_864 fit),
    True.intro⟩

theorem seat92_866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 16 (tr a (-2,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 20 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_865 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_866 fit),
    True.intro⟩

theorem seat92_868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat92_870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 19 (tr a (-3,9)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_864 fit),
    True.intro⟩

theorem seat92_871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 20 (tr a (-1,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_870 fit),
    True.intro⟩

theorem seat92_872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_863 fit),
    True.intro⟩

theorem seat92_873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 21 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_872 fit),
    True.intro⟩

theorem seat92_874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_873 fit),
    True.intro⟩

theorem seat92_875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_873 fit),
    True.intro⟩

theorem seat92_876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,12⟩) :
    Win n 23 (tr a (-1,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_875 fit),
    True.intro⟩

theorem seat92_877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 20 (tr a (-2,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_530 fit),
    True.intro⟩

theorem seat92_878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 19 (tr a (-3,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat92_879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 17 (tr a (-2,8)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat92_880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 19 (tr a (-3,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_864 fit),
    True.intro⟩

theorem seat92_881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,12⟩) :
    Win n 23 (tr a (-3,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-2,8)) (t:=(3,11)) (children:=[(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_880 fit),
    True.intro⟩

theorem seat92_882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,12⟩) :
    Win n 24 (tr a (-3,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_881 fit),
    True.intro⟩

theorem seat92_883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,11⟩) :
    Win n 22 (tr a (-4,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_692 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_703 fit),
    True.intro⟩

theorem seat92_884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_739 fit),
    True.intro⟩

theorem seat92_885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat92_886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat92_887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 15 (tr a (-2,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_519 fit),
    True.intro⟩

theorem seat92_888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_887 fit),
    True.intro⟩

theorem seat92_889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 18 (tr a (-3,8)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_888 fit),
    True.intro⟩

theorem seat92_890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_505 fit),
    True.intro⟩

theorem seat92_891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_663 fit),
    True.intro⟩

theorem seat92_892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,12⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_736 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1411 fit),
    True.intro⟩

theorem seat92_893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_519 fit),
    True.intro⟩

theorem seat92_894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_149 fit),
    True.intro⟩

theorem seat92_895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,12⟩) :
    Win n 13 (tr a (-1,7)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,8)) (children:=[(-1,4),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1390 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_894 fit),
    True.intro⟩

theorem seat92_896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_513 fit),
    True.intro⟩

theorem seat92_897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_517 fit),
    True.intro⟩

theorem seat92_898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(-1,5),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_895 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_897 fit),
    True.intro⟩

theorem seat92_899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,8,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_892 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_893 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_898 fit),
    True.intro⟩

#print axioms seat92_899

end OMA.S_oeis_a225551.SolUpper92
