import U92Receivers
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901
import U93Rows2000
import U93Rows2001

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_7193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (0,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_984 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_667 fit),
    True.intro⟩

theorem seat93_7220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,12⟩) :
    Win n 21 (tr a (-1,6)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(-3,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7199 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7206 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7219 fit),
    True.intro⟩

theorem seat93_7224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (0,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7206 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7223 fit),
    True.intro⟩

theorem seat93_7234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-2,5)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7233 fit),
    True.intro⟩

theorem seat93_7243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7242 fit),
    True.intro⟩

theorem seat93_7252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-1,6)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,6)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7233 fit),
    True.intro⟩

theorem seat93_7254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7242 fit),
    True.intro⟩

theorem seat93_7285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 21 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3683 fit),
    True.intro⟩

theorem seat93_7299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-1,8)) (tr a (-2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7298 fit),
    True.intro⟩

theorem seat93_7304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_7306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-3,11)) (children:=[(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2722 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2790 fit),
    True.intro⟩

theorem seat93_7309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 21 (tr a (-4,9)) (tr a (-5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-4,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4671 fit),
    True.intro⟩

theorem seat93_7316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,13⟩) :
    Win n 21 (tr a (-2,9)) (tr a (-3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7298 fit),
    True.intro⟩

theorem seat93_7329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-4,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7328 fit),
    True.intro⟩

theorem seat93_7347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1435 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1457 fit),
    True.intro⟩

theorem seat93_7351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-4,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7328 fit),
    True.intro⟩

theorem seat93_7381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,12⟩) :
    Win n 21 (tr a (-1,5)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4145 fit),
    True.intro⟩

theorem seat93_7382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 21 (tr a (-1,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7206 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7223 fit),
    True.intro⟩

theorem seat93_7398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,12⟩) :
    Win n 21 (tr a (-1,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4139 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    True.intro⟩

theorem seat93_7399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,12⟩) :
    Win n 21 (tr a (-3,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7242 fit),
    True.intro⟩

theorem seat93_7420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7206 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7418 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7419 fit),
    True.intro⟩

theorem seat93_7429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,12⟩) :
    Win n 21 (tr a (0,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4139 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4148 fit),
    True.intro⟩

theorem seat93_7439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 21 (tr a (-3,5)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7437 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7327 fit),
    True.intro⟩

theorem seat93_7441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 21 (tr a (-5,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7328 fit),
    True.intro⟩

theorem seat93_7452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_7460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 21 (tr a (-4,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2718 fit),
    True.intro⟩

theorem seat93_7462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 21 (tr a (-6,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-6,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6297 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6837 fit),
    True.intro⟩

theorem seat93_7476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7437 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7327 fit),
    True.intro⟩

#print axioms seat93_7476

end OMA.S_oeis_a225551.SolUpper93
