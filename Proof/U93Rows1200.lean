import U92Receivers
import U93Rows0800
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows1000
import U93Rows1001
import U93Rows1100
import U93Rows1101

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_3 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 12 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,4)) (t:=(1,7)) (children:=[(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_0 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2 fit),
    True.intro⟩

theorem seat93_14 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 12 (tr a (-3,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_10 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_13 fit),
    True.intro⟩

theorem seat93_18 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 12 (tr a (-2,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_119 fit),
    True.intro⟩

theorem seat93_26 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_65 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-4,5)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_44 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_119 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_64 fit),
    True.intro⟩

theorem seat93_76 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    True.intro⟩

theorem seat93_82 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_77 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_78 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_81 fit),
    True.intro⟩

theorem seat93_87 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_77 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_78 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_81 fit),
    True.intro⟩

theorem seat93_137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_95 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_136 fit),
    True.intro⟩

theorem seat93_248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_247 fit),
    True.intro⟩

theorem seat93_268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_267 fit),
    True.intro⟩

theorem seat93_269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat93_300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat93_313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_312 fit),
    True.intro⟩

theorem seat93_358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-4,6)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_357 fit),
    True.intro⟩

theorem seat93_383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat93_413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (8,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat93_455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-5,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_454 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_69 fit),
    True.intro⟩

theorem seat93_490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_489 fit),
    True.intro⟩

theorem seat93_581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-3,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_489 fit),
    True.intro⟩

theorem seat93_588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_587 fit),
    True.intro⟩

theorem seat93_594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,7⟩) :
    Win n 12 (tr a (-6,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-6,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_45 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_51 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_618 fit),
    True.intro⟩

theorem seat93_637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-4,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_667 fit),
    True.intro⟩

theorem seat93_672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-4,7)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_671 fit),
    True.intro⟩

theorem seat93_754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 12 (tr a (-3,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_753 fit),
    True.intro⟩

theorem seat93_755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    True.intro⟩

theorem seat93_756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-5,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_357 fit),
    True.intro⟩

theorem seat93_765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_111 fit),
    True.intro⟩

theorem seat93_776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-4,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_772 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_775 fit),
    True.intro⟩

theorem seat93_817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-5,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_774 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_816 fit),
    True.intro⟩

theorem seat93_976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-7,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_975 fit),
    True.intro⟩

theorem seat93_988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_1042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1036 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_1150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat93_1152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_247 fit),
    True.intro⟩

theorem seat93_1153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_667 fit),
    True.intro⟩

theorem seat93_1156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1155 fit),
    True.intro⟩

theorem seat93_1206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_1225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_1226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1155 fit),
    True.intro⟩

theorem seat93_1253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_1257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-4,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_488 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_698 fit),
    True.intro⟩

theorem seat93_1260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1036 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_1263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_753 fit),
    True.intro⟩

theorem seat93_1267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1053 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1266 fit),
    True.intro⟩

theorem seat93_1325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_1333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-5,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_671 fit),
    True.intro⟩

theorem seat93_1422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1370 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1421 fit),
    True.intro⟩

theorem seat93_1443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 12 (tr a (-3,7)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    True.intro⟩

theorem seat93_1446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 12 (tr a (-4,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat93_1541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,9)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1509 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_571 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1540 fit),
    True.intro⟩

theorem seat93_1545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-1,7)) (children:=[(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1544 fit),
    True.intro⟩

theorem seat93_1554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(1,9)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1547 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1548 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1553 fit),
    True.intro⟩

theorem seat93_1555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_1584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1583 fit),
    True.intro⟩

theorem seat93_1585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1036 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat93_1604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1603 fit),
    True.intro⟩

theorem seat93_1608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1607 fit),
    True.intro⟩

theorem seat93_1611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1583 fit),
    True.intro⟩

theorem seat93_1612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1607 fit),
    True.intro⟩

theorem seat93_1688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1687 fit),
    True.intro⟩

theorem seat93_1693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1687 fit),
    True.intro⟩

theorem seat93_1708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1707 fit),
    True.intro⟩

theorem seat93_1770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_1809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-4,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1796 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1808 fit),
    True.intro⟩

theorem seat93_1810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_1814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1813 fit),
    True.intro⟩

theorem seat93_1863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1862 fit),
    True.intro⟩

theorem seat93_1877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    True.intro⟩

theorem seat93_1885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    True.intro⟩

theorem seat93_1886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_1900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1889 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1887 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1899 fit),
    True.intro⟩

theorem seat93_1902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1603 fit),
    True.intro⟩

theorem seat93_1918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1914 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1917 fit),
    True.intro⟩

theorem seat93_1939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1813 fit),
    True.intro⟩

theorem seat93_1940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat93_1984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_2015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-5,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2002 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2014 fit),
    True.intro⟩

theorem seat93_2016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_2033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-6,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2032 fit),
    True.intro⟩

theorem seat93_2058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2057 fit),
    True.intro⟩

theorem seat93_2059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1796 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1808 fit),
    True.intro⟩

theorem seat93_2088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-8,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-7,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2087 fit),
    True.intro⟩

theorem seat93_2091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_2092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 12 (tr a (-4,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    True.intro⟩

theorem seat93_2098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 12 (tr a (-6,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1942 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2097 fit),
    True.intro⟩

theorem seat93_2100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_2111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-5,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_772 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_775 fit),
    True.intro⟩

theorem seat93_2145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-7,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2144 fit),
    True.intro⟩

theorem seat93_2160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-7,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-7,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2159 fit),
    True.intro⟩

theorem seat93_2167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-7,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2166 fit),
    True.intro⟩

theorem seat93_2179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-9,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2178 fit),
    True.intro⟩

theorem seat93_2181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2166 fit),
    True.intro⟩

theorem seat93_2185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-6,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2183 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2121 fit),
    True.intro⟩

theorem seat93_2193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,12⟩) :
    Win n 12 (tr a (-7,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-7,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2192 fit),
    True.intro⟩

theorem seat93_2194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-8,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2144 fit),
    True.intro⟩

theorem seat93_2208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 12 (tr a (-9,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,7)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2207 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2144 fit),
    True.intro⟩

theorem seat93_2254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    True.intro⟩

theorem seat93_2255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_2260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_2265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_667 fit),
    True.intro⟩

theorem seat93_2326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 12 (tr a (-5,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2320 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2325 fit),
    True.intro⟩

theorem seat93_2402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-7,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2401 fit),
    True.intro⟩

theorem seat93_2407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 12 (tr a (-5,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2320 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2325 fit),
    True.intro⟩

theorem seat93_2436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-7,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2401 fit),
    True.intro⟩

theorem seat93_2472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2453 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2470 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2471 fit),
    True.intro⟩

theorem seat93_2476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-7,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2401 fit),
    True.intro⟩

theorem seat93_2578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-8,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_2589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,3)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2586 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2587 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2588 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_2619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_2624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 12 (tr a (-5,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2620 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2621 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2623 fit),
    True.intro⟩

theorem seat93_2634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 12 (tr a (-7,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2625 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2623 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2633 fit),
    True.intro⟩

theorem seat93_2643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,12⟩) :
    Win n 12 (tr a (-7,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2184 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2641 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2642 fit),
    True.intro⟩

theorem seat93_2666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,11⟩) :
    Win n 12 (tr a (-9,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2206 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2642 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2665 fit),
    True.intro⟩

theorem seat93_2676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-6,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2674 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2034 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2675 fit),
    True.intro⟩

theorem seat93_2693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-8,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2684 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2692 fit),
    True.intro⟩

theorem seat93_2696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-8,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2684 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2692 fit),
    True.intro⟩

theorem seat93_2704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-8,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_975 fit),
    True.intro⟩

theorem seat93_2708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 12 (tr a (-9,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2705 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2706 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2707 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_975 fit),
    True.intro⟩

theorem seat93_2749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2748 fit),
    True.intro⟩

theorem seat93_2774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2773 fit),
    True.intro⟩

theorem seat93_2775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_2777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2773 fit),
    True.intro⟩

#print axioms seat93_2777

end OMA.S_oeis_a225551.SolUpper93
