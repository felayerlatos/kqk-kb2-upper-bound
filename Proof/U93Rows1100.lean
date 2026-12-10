import U92Receivers
import U93Rows0800
import U93Rows0801
import U93Rows0900
import U93Rows0901
import U93Rows1000
import U93Rows1001

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_0 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-1,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_77 fit),
    True.intro⟩

theorem seat93_13 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 11 (tr a (-4,4)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_72 fit),
    True.intro⟩

theorem seat93_19 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 11 (tr a (-4,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_72 fit),
    True.intro⟩

theorem seat93_24 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 11 (tr a (-3,5)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_405 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_54 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_66 fit),
    True.intro⟩

theorem seat93_25 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 11 (tr a (-4,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_31 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-3,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_77 fit),
    True.intro⟩

theorem seat93_38 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_74 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat93_75 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-3,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_77 fit),
    True.intro⟩

theorem seat93_78 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_77 fit),
    True.intro⟩

theorem seat93_85 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_86 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_95 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-4,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat93_140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat93_224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2223 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_200 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_223 fit),
    True.intro⟩

theorem seat93_247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_246 fit),
    True.intro⟩

theorem seat93_250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2223 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_200 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_223 fit),
    True.intro⟩

theorem seat93_265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (-2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-4,6)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat93_363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-3,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_362 fit),
    True.intro⟩

theorem seat93_384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat93_404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 11 (tr a (-3,4)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_550 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_14 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_120 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 11 (tr a (-3,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_362 fit),
    True.intro⟩

theorem seat93_452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-4,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_72 fit),
    True.intro⟩

theorem seat93_454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 11 (tr a (-4,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_72 fit),
    True.intro⟩

theorem seat93_463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 11 (tr a (-3,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_462 fit),
    True.intro⟩

theorem seat93_487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(2,7)) (children:=[(-1,3),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_633 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_486 fit),
    True.intro⟩

theorem seat93_488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_634 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_638 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_486 fit),
    True.intro⟩

theorem seat93_571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(-1,3),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_582 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_81 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 11 (tr a (-4,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_583 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_77 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_584 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 11 (tr a (-4,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 11 (tr a (-4,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_49 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_50 fit),
    True.intro⟩

theorem seat93_626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,7⟩) :
    Win n 11 (tr a (-3,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,4)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_623 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_624 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_11 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_625 fit),
    True.intro⟩

theorem seat93_633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 11 (tr a (-5,3)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1474 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_632 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2440 fit),
    True.intro⟩

theorem seat93_636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (-4,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_669 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_670 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_37 fit),
    True.intro⟩

theorem seat93_749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-2,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_748 fit),
    True.intro⟩

theorem seat93_750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(3,6)) (children:=[(-1,4),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_223 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_308 fit),
    True.intro⟩

theorem seat93_773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 11 (tr a (-3,6)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_362 fit),
    True.intro⟩

theorem seat93_775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 11 (tr a (-5,6)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-4,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat93_787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-5,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_355 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_786 fit),
    True.intro⟩

theorem seat93_788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-4,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_382 fit),
    True.intro⟩

theorem seat93_816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_815 fit),
    True.intro⟩

theorem seat93_839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 11 (tr a (-6,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-6,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_815 fit),
    True.intro⟩

theorem seat93_975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 11 (tr a (-8,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_886 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_974 fit),
    True.intro⟩

theorem seat93_1033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,7)) (tr a (5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    True.intro⟩

theorem seat93_1034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_1035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_1041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(4,6)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    True.intro⟩

theorem seat93_1053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1138 fit),
    True.intro⟩

theorem seat93_1148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1143 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1147 fit),
    True.intro⟩

theorem seat93_1149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_1155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_1171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 11 (tr a (-3,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1157 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1159 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    True.intro⟩

theorem seat93_1173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 11 (tr a (-3,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1159 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    True.intro⟩

theorem seat93_1205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1169 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1204 fit),
    True.intro⟩

theorem seat93_1211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1223 fit),
    True.intro⟩

theorem seat93_1227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    True.intro⟩

theorem seat93_1252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1251 fit),
    True.intro⟩

theorem seat93_1255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_1266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_1283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 11 (tr a (-4,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1281 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1282 fit),
    True.intro⟩

theorem seat93_1285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 11 (tr a (-4,8)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1282 fit),
    True.intro⟩

theorem seat93_1324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,12⟩) :
    Win n 11 (tr a (-6,8)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1281 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1323 fit),
    True.intro⟩

theorem seat93_1354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_748 fit),
    True.intro⟩

theorem seat93_1370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1369 fit),
    True.intro⟩

theorem seat93_1419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1392 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1418 fit),
    True.intro⟩

theorem seat93_1421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1420 fit),
    True.intro⟩

theorem seat93_1439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 11 (tr a (-2,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1159 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1170 fit),
    True.intro⟩

theorem seat93_1440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (-2,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(4,6)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_381 fit),
    True.intro⟩

theorem seat93_1441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1172 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2005 fit),
    True.intro⟩

theorem seat93_1442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_362 fit),
    True.intro⟩

theorem seat93_1444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(3,6)) (children:=[(-1,4),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_223 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_308 fit),
    True.intro⟩

theorem seat93_1509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1493 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1507 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1508 fit),
    True.intro⟩

theorem seat93_1510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_1540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-4,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1511 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1512 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1539 fit),
    True.intro⟩

theorem seat93_1544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,7)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1543 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_199 fit),
    True.intro⟩

theorem seat93_1547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1507 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1508 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1494 fit),
    True.intro⟩

theorem seat93_1548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_279 fit),
    True.intro⟩

theorem seat93_1553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,9)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1549 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1552 fit),
    True.intro⟩

theorem seat93_1578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1572 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1576 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1577 fit),
    True.intro⟩

theorem seat93_1579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1030 fit),
    True.intro⟩

theorem seat93_1599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-1,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1593 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1598 fit),
    True.intro⟩

theorem seat93_1600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    True.intro⟩

theorem seat93_1605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_1606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat93_1636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1635 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1607 fit),
    True.intro⟩

theorem seat93_1643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-3,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1635 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1607 fit),
    True.intro⟩

theorem seat93_1685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1678 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1684 fit),
    True.intro⟩

theorem seat93_1686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (0,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1029 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    True.intro⟩

theorem seat93_1689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1635 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1607 fit),
    True.intro⟩

theorem seat93_1701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 11 (tr a (-2,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1700 fit),
    True.intro⟩

theorem seat93_1706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 11 (tr a (-2,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    True.intro⟩

theorem seat93_1757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1711 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1756 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat93_1788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1780 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1785 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1787 fit),
    True.intro⟩

theorem seat93_1796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,13⟩) :
    Win n 11 (tr a (-3,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1795 fit),
    True.intro⟩

theorem seat93_1803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1802 fit),
    True.intro⟩

theorem seat93_1812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1811 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    True.intro⟩

theorem seat93_1825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,11⟩) :
    Win n 11 (tr a (-6,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1815 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1816 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1824 fit),
    True.intro⟩

theorem seat93_1846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1845 fit),
    True.intro⟩

theorem seat93_1855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-2,9)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1854 fit),
    True.intro⟩

theorem seat93_1862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,13⟩) :
    Win n 11 (tr a (-4,9)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,9)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1861 fit),
    True.intro⟩

theorem seat93_1864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 11 (tr a (-1,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1847 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1853 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1854 fit),
    True.intro⟩

theorem seat93_1875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 11 (tr a (-1,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1873 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1874 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    True.intro⟩

theorem seat93_1883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,9)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1882 fit),
    True.intro⟩

theorem seat93_1887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 11 (tr a (-4,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1172 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2005 fit),
    True.intro⟩

theorem seat93_1889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-4,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1786 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1802 fit),
    True.intro⟩

theorem seat93_1899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1892 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1898 fit),
    True.intro⟩

theorem seat93_1910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1903 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1909 fit),
    True.intro⟩

theorem seat93_1914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 11 (tr a (-3,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1913 fit),
    True.intro⟩

theorem seat93_1936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-5,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1935 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_753 fit),
    True.intro⟩

theorem seat93_1979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,13⟩) :
    Win n 11 (tr a (-6,8)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1941 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1942 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1978 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat93_1998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,8)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1992 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1995 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1997 fit),
    True.intro⟩

theorem seat93_2002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 11 (tr a (-4,8)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1999 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2000 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    True.intro⟩

theorem seat93_2013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,8)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1996 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2012 fit),
    True.intro⟩

theorem seat93_2019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,12⟩) :
    Win n 11 (tr a (-5,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2018 fit),
    True.intro⟩

#print axioms seat93_2019

end OMA.S_oeis_a225551.SolUpper93
