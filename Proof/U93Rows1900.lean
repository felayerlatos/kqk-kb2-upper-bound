import U92Receivers
import U93Rows1500
import U93Rows1501
import U93Rows1600
import U93Rows1601
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 19 (tr a (-2,4)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_71 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_146 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    True.intro⟩

theorem seat93_162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 19 (tr a (-4,4)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 19 (tr a (-2,5)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_71 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_146 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    True.intro⟩

theorem seat93_165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 19 (tr a (0,6)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,6)) (t:=(5,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_930 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_151 fit),
    True.intro⟩

theorem seat93_285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (8,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(8,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_932 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_936 fit),
    True.intro⟩

theorem seat93_295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-10,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-10,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_294 fit),
    True.intro⟩

theorem seat93_298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 19 (tr a (-1,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_369 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_370 fit),
    True.intro⟩

theorem seat93_377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(5,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_376 fit),
    True.intro⟩

theorem seat93_392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 19 (tr a (-2,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_647 fit),
    True.intro⟩

theorem seat93_395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 19 (tr a (-4,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_397 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_399 fit),
    True.intro⟩

theorem seat93_445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 19 (tr a (-3,4)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_71 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_146 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    True.intro⟩

theorem seat93_447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 19 (tr a (-5,4)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_369 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_370 fit),
    True.intro⟩

theorem seat93_504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 19 (tr a (-1,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_503 fit),
    True.intro⟩

theorem seat93_509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 19 (tr a (-3,9)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_503 fit),
    True.intro⟩

theorem seat93_531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 19 (tr a (-3,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_397 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_399 fit),
    True.intro⟩

theorem seat93_532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 19 (tr a (-2,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_503 fit),
    True.intro⟩

theorem seat93_564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 19 (tr a (-3,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_503 fit),
    True.intro⟩

theorem seat93_575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 19 (tr a (-4,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_568 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_574 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_511 fit),
    True.intro⟩

theorem seat93_593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 19 (tr a (-4,5)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 19 (tr a (-6,4)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-6,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_608 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_609 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_644 fit),
    True.intro⟩

theorem seat93_664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-1,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_663 fit),
    True.intro⟩

theorem seat93_984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_1339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-5,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1337 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1338 fit),
    True.intro⟩

theorem seat93_1346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 19 (tr a (-3,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1345 fit),
    True.intro⟩

theorem seat93_1434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-3,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1433 fit),
    True.intro⟩

theorem seat93_1456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_1660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-3,9)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_1666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,9)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_1671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,9)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_2215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_2227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-4,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2226 fit),
    True.intro⟩

theorem seat93_2289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_2293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-1,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_2301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 19 (tr a (-2,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_2304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 19 (tr a (-3,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1345 fit),
    True.intro⟩

theorem seat93_2305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_2308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_2595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 19 (tr a (-5,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2594 fit),
    True.intro⟩

theorem seat93_2605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_2607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-4,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2226 fit),
    True.intro⟩

theorem seat93_2715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_2718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_2788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_2793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (-1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-3,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1433 fit),
    True.intro⟩

theorem seat93_2796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_2975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_2977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_2978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_2980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_3172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-3,10)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_3256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 19 (tr a (-3,10)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3255 fit),
    True.intro⟩

theorem seat93_3262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 19 (tr a (-4,10)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3261 fit),
    True.intro⟩

theorem seat93_3638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,13⟩) :
    Win n 19 (tr a (-6,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3342 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3637 fit),
    True.intro⟩

theorem seat93_3642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 19 (tr a (-2,10)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_3656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_3664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_3665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_3671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_3675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 19 (tr a (-2,9)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_3696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(4,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    True.intro⟩

theorem seat93_3725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 19 (tr a (-2,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_3726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-3,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_3775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-4,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_3788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 19 (tr a (-5,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2594 fit),
    True.intro⟩

theorem seat93_3792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-5,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_3893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 19 (tr a (-6,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3892 fit),
    True.intro⟩

theorem seat93_4021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 19 (tr a (-8,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4020 fit),
    True.intro⟩

theorem seat93_4031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 19 (tr a (-1,4)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-1,4)) (t:=(-2,8)) (children:=[(-1,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4030 fit),
    True.intro⟩

theorem seat93_4086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,9⟩) :
    Win n 19 (tr a (0,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,6)) (t:=(-7,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_94 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4085 fit),
    True.intro⟩

theorem seat93_4117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(6,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4116 fit),
    True.intro⟩

theorem seat93_4138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (0,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4127 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4137 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4035 fit),
    True.intro⟩

theorem seat93_4139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_4144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-6,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4143 fit),
    True.intro⟩

theorem seat93_4147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_4164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_4173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 19 (tr a (-3,9)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,9)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4170 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4171 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4172 fit),
    True.intro⟩

theorem seat93_4188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-5,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1337 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1338 fit),
    True.intro⟩

theorem seat93_4189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_4203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_4204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_4205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 19 (tr a (-4,10)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3261 fit),
    True.intro⟩

theorem seat93_4213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_4214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_4220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,10)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4219 fit),
    True.intro⟩

theorem seat93_4223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 19 (tr a (-4,10)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3261 fit),
    True.intro⟩

theorem seat93_4242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_4243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_4262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_4303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 19 (tr a (-6,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4302 fit),
    True.intro⟩

theorem seat93_4313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_4323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-3,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4320 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4321 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4322 fit),
    True.intro⟩

theorem seat93_4328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-2,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4320 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4321 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4322 fit),
    True.intro⟩

theorem seat93_4338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 19 (tr a (-5,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4336 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4337 fit),
    True.intro⟩

theorem seat93_4406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4336 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4337 fit),
    True.intro⟩

theorem seat93_4414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(6,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_950 fit),
    True.intro⟩

theorem seat93_4418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_4429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 19 (tr a (-6,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4427 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4428 fit),
    True.intro⟩

theorem seat93_4505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 19 (tr a (-8,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4431 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4504 fit),
    True.intro⟩

theorem seat93_4508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,8⟩) :
    Win n 19 (tr a (-8,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4431 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4504 fit),
    True.intro⟩

theorem seat93_4562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 19 (tr a (-10,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-9,3)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4542 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4561 fit),
    True.intro⟩

theorem seat93_4575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 19 (tr a (-3,9)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,9)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4170 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4171 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4172 fit),
    True.intro⟩

theorem seat93_4577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,12⟩) :
    Win n 19 (tr a (-2,9)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_4580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_4670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,13⟩) :
    Win n 19 (tr a (-6,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4583 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4669 fit),
    True.intro⟩

theorem seat93_4677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,10)) (tr a (-2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1665 fit),
    True.intro⟩

theorem seat93_4774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 19 (tr a (-4,10)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3261 fit),
    True.intro⟩

theorem seat93_4847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 19 (tr a (-1,11)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-1,11)) (t:=(2,9)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4846 fit),
    True.intro⟩

theorem seat93_5006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 19 (tr a (-1,11)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,10)) (t:=(2,11)) (children:=[(-1,7),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5005 fit),
    True.intro⟩

theorem seat93_5015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,10)) (tr a (1,13)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_5180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 19 (tr a (-3,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5142 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5179 fit),
    True.intro⟩

theorem seat93_5182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-3,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(3,10)) (children:=[(-1,8),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4680 fit),
    True.intro⟩

theorem seat93_5201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 19 (tr a (-2,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5200 fit),
    True.intro⟩

theorem seat93_5202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,11)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(3,10)) (children:=[(-1,8),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4680 fit),
    True.intro⟩

theorem seat93_5348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,9,15⟩) :
    Win n 19 (tr a (-5,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5347 fit),
    True.intro⟩

theorem seat93_5350 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 19 (tr a (-3,10)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3255 fit),
    True.intro⟩

theorem seat93_5351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-5,10)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_5580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,8,15⟩) :
    Win n 19 (tr a (-6,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-6,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5573 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5579 fit),
    True.intro⟩

theorem seat93_5649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,15⟩) :
    Win n 19 (tr a (-6,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5581 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5648 fit),
    True.intro⟩

theorem seat93_5945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,7,15⟩) :
    Win n 19 (tr a (-8,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5745 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5944 fit),
    True.intro⟩

theorem seat93_5967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 19 (tr a (0,11)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,10)) (t:=(2,11)) (children:=[(-1,7),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5005 fit),
    True.intro⟩

theorem seat93_5970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-3,11)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2843 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2974 fit),
    True.intro⟩

theorem seat93_6042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 19 (tr a (-2,11)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,11)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6038 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6041 fit),
    True.intro⟩

theorem seat93_6044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-2,11)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(4,10)) (children:=[(-1,8),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6043 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    True.intro⟩

theorem seat93_6045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 19 (tr a (-4,11)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3255 fit),
    True.intro⟩

theorem seat93_6054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 19 (tr a (-3,11)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,11)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6050 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6051 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6053 fit),
    True.intro⟩

theorem seat93_6055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-3,11)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,10)) (t:=(4,10)) (children:=[(-1,8),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6043 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    True.intro⟩

theorem seat93_6059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 19 (tr a (-4,11)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,11)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6052 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6058 fit),
    True.intro⟩

#print axioms seat93_6059

end OMA.S_oeis_a225551.SolUpper93
