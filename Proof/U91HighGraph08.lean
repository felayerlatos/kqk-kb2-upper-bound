import U91HighGraph07

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_799 fit),
    True.intro⟩

theorem highSeat91_801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_796 fit),
    True.intro⟩

theorem highSeat91_802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_773 fit),
    True.intro⟩

theorem highSeat91_803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-2,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_803 fit),
    True.intro⟩

theorem highSeat91_805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_792 fit),
    True.intro⟩

theorem highSeat91_806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,3)) (children:=[(-1,1),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_801 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_805 fit),
    True.intro⟩

theorem highSeat91_807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_803 fit),
    True.intro⟩

theorem highSeat91_808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_807 fit),
    True.intro⟩

theorem highSeat91_809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    True.intro⟩

theorem highSeat91_810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    True.intro⟩

theorem highSeat91_811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-3,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_812 fit),
    True.intro⟩

theorem highSeat91_814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,5⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_814 fit),
    True.intro⟩

theorem highSeat91_816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_816 fit),
    True.intro⟩

theorem highSeat91_818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_810 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_811 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_817 fit),
    True.intro⟩

theorem highSeat91_819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_813 fit),
    True.intro⟩

theorem highSeat91_820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_810 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_811 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_817 fit),
    True.intro⟩

theorem highSeat91_821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_822 fit),
    True.intro⟩

theorem highSeat91_824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_812 fit),
    True.intro⟩

theorem highSeat91_825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_796 fit),
    True.intro⟩

theorem highSeat91_826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_819 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_820 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_825 fit),
    True.intro⟩

theorem highSeat91_827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,6,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_828 fit),
    True.intro⟩

theorem highSeat91_830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,5,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_830 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_831 fit),
    True.intro⟩

theorem highSeat91_833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_784 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_783 fit),
    True.intro⟩

theorem highSeat91_834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(6,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_832 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_833 fit),
    True.intro⟩

theorem highSeat91_835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_834 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_824 fit),
    True.intro⟩

theorem highSeat91_836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_836 fit),
    True.intro⟩

theorem highSeat91_838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_836 fit),
    True.intro⟩

theorem highSeat91_839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_776 fit),
    True.intro⟩

theorem highSeat91_840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_839 fit),
    True.intro⟩

theorem highSeat91_841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_772 fit),
    True.intro⟩

theorem highSeat91_842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_796 fit),
    True.intro⟩

theorem highSeat91_843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_842 fit),
    True.intro⟩

theorem highSeat91_844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_839 fit),
    True.intro⟩

theorem highSeat91_845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-2,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_772 fit),
    True.intro⟩

theorem highSeat91_847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-2,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_791 fit),
    True.intro⟩

theorem highSeat91_848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_847 fit),
    True.intro⟩

theorem highSeat91_849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_844 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_846 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_848 fit),
    True.intro⟩

theorem highSeat91_850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_849 fit),
    True.intro⟩

theorem highSeat91_851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_818 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    True.intro⟩

theorem highSeat91_852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    True.intro⟩

theorem highSeat91_853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_826 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_852 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    True.intro⟩

theorem highSeat91_854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 8 (tr a (-2,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_853 fit),
    True.intro⟩

theorem highSeat91_855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_854 fit),
    True.intro⟩

theorem highSeat91_856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_855 fit),
    True.intro⟩

theorem highSeat91_857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-2,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_856 fit),
    True.intro⟩

theorem highSeat91_858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,5,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_830 fit),
    True.intro⟩

theorem highSeat91_859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_784 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_783 fit),
    True.intro⟩

theorem highSeat91_860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_764 fit),
    True.intro⟩

theorem highSeat91_861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_859 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_860 fit),
    True.intro⟩

theorem highSeat91_862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_861 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_842 fit),
    True.intro⟩

theorem highSeat91_863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    True.intro⟩

theorem highSeat91_864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_842 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_837 fit),
    True.intro⟩

theorem highSeat91_865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_842 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_837 fit),
    True.intro⟩

theorem highSeat91_866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_862 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    True.intro⟩

theorem highSeat91_867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_861 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_841 fit),
    True.intro⟩

theorem highSeat91_868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    True.intro⟩

theorem highSeat91_869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_772 fit),
    True.intro⟩

theorem highSeat91_872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_871 fit),
    True.intro⟩

theorem highSeat91_873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_861 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_841 fit),
    True.intro⟩

theorem highSeat91_874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_836 fit),
    True.intro⟩

theorem highSeat91_875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,4)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_872 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_874 fit),
    True.intro⟩

theorem highSeat91_876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 6 (tr a (0,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_867 fit),
    True.intro⟩

theorem highSeat91_877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,4⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_836 fit),
    True.intro⟩

theorem highSeat91_878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_803 fit),
    True.intro⟩

theorem highSeat91_879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_848 fit),
    True.intro⟩

theorem highSeat91_880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_847 fit),
    True.intro⟩

theorem highSeat91_881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_880 fit),
    True.intro⟩

theorem highSeat91_882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_875 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_881 fit),
    True.intro⟩

theorem highSeat91_883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_849 fit),
    True.intro⟩

theorem highSeat91_884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_878 fit),
    True.intro⟩

theorem highSeat91_885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_884 fit),
    True.intro⟩

theorem highSeat91_886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 8 (tr a (0,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_870 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_885 fit),
    True.intro⟩

theorem highSeat91_887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    True.intro⟩

theorem highSeat91_888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_844 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_846 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_848 fit),
    True.intro⟩

theorem highSeat91_889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_881 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_888 fit),
    True.intro⟩

theorem highSeat91_890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_882 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_887 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_889 fit),
    True.intro⟩

theorem highSeat91_891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_890 fit),
    True.intro⟩

theorem highSeat91_892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,6⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 2 (tr a (-1,3)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,6)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_893 fit),
    True.intro⟩

theorem highSeat91_895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    True.intro⟩

theorem highSeat91_896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    True.intro⟩

theorem highSeat91_897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-4,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_897 fit),
    True.intro⟩

theorem highSeat91_899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_895 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_898 fit),
    True.intro⟩

#print axioms highSeat91_899

end OMA.S_oeis_a225551.SolUpper91
