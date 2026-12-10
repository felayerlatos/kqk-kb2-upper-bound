import U92Plan06

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat92_700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 14 (tr a (-3,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_508 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_699 fit),
    True.intro⟩

theorem seat92_701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 17 (tr a (-3,7)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_700 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat92_702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 17 (tr a (-4,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_694 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_700 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat92_703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_702 fit),
    True.intro⟩

theorem seat92_704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,10⟩) :
    Win n 22 (tr a (-5,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_692 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_703 fit),
    True.intro⟩

theorem seat92_705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 25 (tr a (-4,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_683 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_704 fit),
    True.intro⟩

theorem seat92_706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_270 fit),
    True.intro⟩

theorem seat92_707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 15 (tr a (-4,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_124 fit),
    True.intro⟩

theorem seat92_708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,10⟩) :
    Win n 22 (tr a (-4,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_703 fit),
    True.intro⟩

theorem seat92_709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_61 fit),
    True.intro⟩

theorem seat92_710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 10 (tr a (-3,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1689 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_63 fit),
    True.intro⟩

theorem seat92_711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-4,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat92_712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 12 (tr a (-3,5)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1688 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_711 fit),
    True.intro⟩

theorem seat92_713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 14 (tr a (-2,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_270 fit),
    True.intro⟩

theorem seat92_714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-3,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_713 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_193 fit),
    True.intro⟩

theorem seat92_715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_352 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_448 fit),
    True.intro⟩

theorem seat92_716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 20 (tr a (-5,5)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-4,5)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_712 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_714 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_715 fit),
    True.intro⟩

theorem seat92_717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,10⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-5,5)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_707 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_708 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_716 fit),
    True.intro⟩

theorem seat92_718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 21 (tr a (-5,4)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-5,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_456 fit),
    True.intro⟩

theorem seat92_719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-5,5)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_459 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_537 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_568 fit),
    True.intro⟩

theorem seat92_720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 21 (tr a (-3,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-3,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_531 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_536 fit),
    True.intro⟩

theorem seat92_721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 18 (tr a (-1,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_514 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat92_722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat92_723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_722 fit),
    True.intro⟩

theorem seat92_724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 21 (tr a (0,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_721 fit),
    True.intro⟩

theorem seat92_725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,11⟩) :
    Win n 22 (tr a (-1,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,7)) (t:=(4,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_533 fit),
    True.intro⟩

theorem seat92_726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1309 fit),
    True.intro⟩

theorem seat92_727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    True.intro⟩

theorem seat92_728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat92_729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_30 fit),
    True.intro⟩

theorem seat92_730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,7⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat92_731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_730 fit),
    True.intro⟩

theorem seat92_732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1292 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1298 fit),
    True.intro⟩

theorem seat92_733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,7)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_726 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_727 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_732 fit),
    True.intro⟩

theorem seat92_734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1306 fit),
    True.intro⟩

theorem seat92_735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_726 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_727 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_732 fit),
    True.intro⟩

theorem seat92_736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat92_737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 3 (tr a (-2,3)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat92_738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 5 (tr a (-2,3)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_39 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1054 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_42 fit),
    True.intro⟩

theorem seat92_739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_734 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_728 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_737 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_738 fit),
    True.intro⟩

theorem seat92_740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 4 (tr a (-2,4)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat92_741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_43 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat92_742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 6 (tr a (-2,4)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_50 fit),
    True.intro⟩

theorem seat92_743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_733 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_735 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_736 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_739 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_742 fit),
    True.intro⟩

theorem seat92_744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat92_745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,7)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1297 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1298 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1083 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1293 fit),
    True.intro⟩

theorem seat92_746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1334 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_635 fit),
    True.intro⟩

theorem seat92_747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,2)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1255 fit),
    True.intro⟩

theorem seat92_748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1166 fit),
    True.intro⟩

theorem seat92_749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_747 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_582 fit),
    True.intro⟩

theorem seat92_750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_749 fit),
    True.intro⟩

theorem seat92_751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_745 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1325 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_746 fit),
    link91 (d:=0) (m:=false) (c:=⟨-1,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2193 fit),
    True.intro⟩

theorem seat92_752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat92_753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1334 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_635 fit),
    True.intro⟩

theorem seat92_754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_249 fit),
    True.intro⟩

theorem seat92_755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_170 fit),
    True.intro⟩

theorem seat92_756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat92_757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,7⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,8,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_756 fit),
    True.intro⟩

theorem seat92_758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1904 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1008 fit),
    True.intro⟩

theorem seat92_759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 7 (tr a (-2,5)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_753 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_757 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_758 fit),
    True.intro⟩

theorem seat92_760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 7 (tr a (-2,5)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,7)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    True.intro⟩

theorem seat92_761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,9⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(2,7)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_743 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_744 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    True.intro⟩

theorem seat92_762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_296 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_2141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_2143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_201 fit),
    True.intro⟩

theorem seat92_763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 9 (tr a (0,6)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    True.intro⟩

theorem seat92_764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1325 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2193 fit),
    True.intro⟩

theorem seat92_765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,9⟩) :
    Win n 9 (tr a (-1,6)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_759 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    True.intro⟩

theorem seat92_766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_761 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_510 fit),
    True.intro⟩

theorem seat92_767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat92_768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-2,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2193 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_576 fit),
    True.intro⟩

theorem seat92_769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat92_770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 7 (tr a (0,5)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,7)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    True.intro⟩

theorem seat92_771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_768 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_770 fit),
    True.intro⟩

theorem seat92_772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat92_773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,7)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1307 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1308 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_496 fit),
    True.intro⟩

theorem seat92_774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-4,7)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_739 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1299 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1300 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_733 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_773 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1314 fit),
    True.intro⟩

theorem seat92_775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-3,7)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_751 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_764 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_743 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_498 fit),
    True.intro⟩

theorem seat92_776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_765 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_771 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_510 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_761 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_499 fit),
    True.intro⟩

theorem seat92_777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,7)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_771 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_510 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_499 fit),
    True.intro⟩

theorem seat92_778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-1,7)) (children:=[(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_766 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_777 fit),
    True.intro⟩

theorem seat92_779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_771 fit),
    True.intro⟩

theorem seat92_780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,9⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-1,7)) (children:=[(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_777 fit),
    True.intro⟩

theorem seat92_781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_780 fit),
    True.intro⟩

theorem seat92_782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_780 fit),
    True.intro⟩

theorem seat92_783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(4,7)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1314 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1300 fit),
    True.intro⟩

theorem seat92_784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,7)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_496 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1308 fit),
    True.intro⟩

theorem seat92_785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,6,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,7)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_495 fit),
    True.intro⟩

theorem seat92_786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-9,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1105 fit),
    True.intro⟩

theorem seat92_787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,7)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_786 fit),
    True.intro⟩

theorem seat92_788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-8,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    True.intro⟩

theorem seat92_789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-7,7)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_788 fit),
    True.intro⟩

theorem seat92_790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 7 (tr a (-1,4)) (tr a (-7,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,7)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2192 fit),
    True.intro⟩

theorem seat92_791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-6,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,4)) (t:=(-6,7)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_784 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_790 fit),
    True.intro⟩

theorem seat92_792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1891 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat92_793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1893 fit),
    True.intro⟩

theorem seat92_794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1094 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1101 fit),
    True.intro⟩

theorem seat92_795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,5,3⟩) :
    Win n 1 (tr a (-1,2)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat92_796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat92_797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_796 fit),
    True.intro⟩

theorem seat92_798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1155 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1157 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1158 fit),
    True.intro⟩

theorem seat92_799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_797 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_798 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_45 fit),
    True.intro⟩

#print axioms seat92_799

end OMA.S_oeis_a225551.SolUpper92
