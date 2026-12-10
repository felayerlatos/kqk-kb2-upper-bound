import U92Plan05

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat92_600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat92_601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_266 fit),
    True.intro⟩

theorem seat92_602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat92_603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1671 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_74 fit),
    True.intro⟩

theorem seat92_604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 12 (tr a (-3,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(1,8)) (children:=[(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_603 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_409 fit),
    True.intro⟩

theorem seat92_605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_601 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_604 fit),
    True.intro⟩

theorem seat92_606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 13 (tr a (-4,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat92_607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_112 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_606 fit),
    True.intro⟩

theorem seat92_608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 15 (tr a (-1,5)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(5,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_605 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_607 fit),
    True.intro⟩

theorem seat92_609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(4,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_608 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_354 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_115 fit),
    True.intro⟩

theorem seat92_610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 17 (tr a (-5,3)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_609 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_125 fit),
    True.intro⟩

theorem seat92_611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-7,3)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_125 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1543 fit),
    True.intro⟩

theorem seat92_612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 18 (tr a (-7,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,3)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_611 fit),
    True.intro⟩

theorem seat92_613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 19 (tr a (-6,4)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-6,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_575 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_596 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_612 fit),
    True.intro⟩

theorem seat92_614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 20 (tr a (-4,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-4,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_562 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_372 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_367 fit),
    True.intro⟩

theorem seat92_615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_149 fit),
    True.intro⟩

theorem seat92_616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_148 fit),
    True.intro⟩

theorem seat92_617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_149 fit),
    True.intro⟩

theorem seat92_618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_617 fit),
    True.intro⟩

theorem seat92_619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_604 fit),
    True.intro⟩

theorem seat92_620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_150 fit),
    True.intro⟩

theorem seat92_621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_154 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_620 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat92_622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 15 (tr a (-1,5)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(-4,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_619 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_621 fit),
    True.intro⟩

theorem seat92_623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 16 (tr a (0,5)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_151 fit),
    True.intro⟩

theorem seat92_624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 13 (tr a (-2,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_150 fit),
    True.intro⟩

theorem seat92_625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 17 (tr a (0,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_624 fit),
    True.intro⟩

theorem seat92_626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_625 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_409 fit),
    True.intro⟩

theorem seat92_627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_693 fit),
    True.intro⟩

theorem seat92_628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat92_629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_628 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_91 fit),
    True.intro⟩

theorem seat92_630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1200 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1201 fit),
    True.intro⟩

theorem seat92_631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_630 fit),
    True.intro⟩

theorem seat92_632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_631 fit),
    True.intro⟩

theorem seat92_633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (0,6)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(3,7)) (children:=[(-1,2),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_198 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_447 fit),
    True.intro⟩

theorem seat92_634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_220 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat92_635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_37 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat92_636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1334 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_635 fit),
    True.intro⟩

theorem seat92_637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1325 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2193 fit),
    True.intro⟩

theorem seat92_638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-2,6)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_637 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2253 fit),
    True.intro⟩

theorem seat92_639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat92_640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(2,7)) (children:=[(-1,3),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_633 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_639 fit),
    True.intro⟩

theorem seat92_641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_639 fit),
    True.intro⟩

theorem seat92_642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_640 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_641 fit),
    True.intro⟩

theorem seat92_643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_632 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_642 fit),
    True.intro⟩

theorem seat92_644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-3,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat92_645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-1,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat92_646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 12 (tr a (-2,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat92_647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-3,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat92_648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 19 (tr a (-2,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_627 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_647 fit),
    True.intro⟩

theorem seat92_649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-4,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_692 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_432 fit),
    True.intro⟩

theorem seat92_650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 20 (tr a (-3,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_648 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_649 fit),
    True.intro⟩

theorem seat92_651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-2,6)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat92_652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-3,7)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat92_653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-1,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat92_654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat92_655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-2,6)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat92_656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 18 (tr a (-1,6)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,6)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_655 fit),
    True.intro⟩

theorem seat92_657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 19 (tr a (0,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_656 fit),
    True.intro⟩

theorem seat92_658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 12 (tr a (-2,6)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat92_659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-1,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat92_660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 14 (tr a (-2,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat92_661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_660 fit),
    True.intro⟩

theorem seat92_662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 19 (tr a (-2,6)) (tr a (-1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-2,6)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_658 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_661 fit),
    True.intro⟩

theorem seat92_663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat92_664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-2,8)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_663 fit),
    True.intro⟩

theorem seat92_665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 18 (tr a (-1,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat92_666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-3,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-1,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat92_668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 16 (tr a (-2,6)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat92_669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 20 (tr a (-2,6)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-2,6)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_667 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_668 fit),
    True.intro⟩

theorem seat92_670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 21 (tr a (-1,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_669 fit),
    True.intro⟩

theorem seat92_671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 14 (tr a (-2,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_515 fit),
    True.intro⟩

theorem seat92_672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_671 fit),
    True.intro⟩

theorem seat92_673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat92_674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_673 fit),
    True.intro⟩

theorem seat92_675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 21 (tr a (0,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_674 fit),
    True.intro⟩

theorem seat92_676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-2,7)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat92_677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 18 (tr a (-2,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat92_678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 22 (tr a (-1,7)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,7)) (t:=(4,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    True.intro⟩

theorem seat92_679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_530 fit),
    True.intro⟩

theorem seat92_680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 23 (tr a (-1,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_678 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_679 fit),
    True.intro⟩

theorem seat92_681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-3,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat92_682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 21 (tr a (-3,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_679 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    True.intro⟩

theorem seat92_683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 24 (tr a (-3,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_670 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_682 fit),
    True.intro⟩

theorem seat92_684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 13 (tr a (-2,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_150 fit),
    True.intro⟩

theorem seat92_685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-2,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat92_686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat92_688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-2,5)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat92_689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-2,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat92_690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 17 (tr a (-3,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,5)) (t:=(1,9)) (children:=[(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_689 fit),
    True.intro⟩

theorem seat92_691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 18 (tr a (-4,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_686 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_687 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_690 fit),
    True.intro⟩

theorem seat92_692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 19 (tr a (-3,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_684 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_691 fit),
    True.intro⟩

theorem seat92_693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 13 (tr a (-2,7)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat92_694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,10⟩) :
    Win n 13 (tr a (-2,7)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat92_695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_640 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_641 fit),
    True.intro⟩

theorem seat92_696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(2,7)) (children:=[(-1,3),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_633 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_639 fit),
    True.intro⟩

theorem seat92_697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_639 fit),
    True.intro⟩

theorem seat92_699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_697 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_698 fit),
    True.intro⟩

#print axioms seat92_699

end OMA.S_oeis_a225551.SolUpper92
