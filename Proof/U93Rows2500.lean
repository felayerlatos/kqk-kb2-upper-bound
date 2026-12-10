import U92Receivers
import U93Rows1700
import U93Rows1800
import U93Rows1900
import U93Rows2000
import U93Rows2100
import U93Rows2101
import U93Rows2200
import U93Rows2201
import U93Rows2300
import U93Rows2400

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 25 (tr a (-4,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_495 fit),
    True.intro⟩

theorem seat93_536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 25 (tr a (-3,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_535 fit),
    True.intro⟩

theorem seat93_540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 25 (tr a (-4,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_535 fit),
    True.intro⟩

theorem seat93_578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,11⟩) :
    Win n 25 (tr a (-5,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_538 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_566 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_577 fit),
    True.intro⟩

theorem seat93_601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 25 (tr a (-7,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-6,6)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_591 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_577 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_600 fit),
    True.intro⟩

theorem seat93_2597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-3,5)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2596 fit),
    True.intro⟩

theorem seat93_3681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,14,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3650 fit),
    link91 (d:=0) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3680 fit),
    True.intro⟩

theorem seat93_3692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3687 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3691 fit),
    True.intro⟩

theorem seat93_4024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-5,5)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-5,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4023 fit),
    True.intro⟩

theorem seat93_4100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 25 (tr a (-2,4)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=24) (u:=(-2,4)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4075 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_35 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4070 fit),
    True.intro⟩

theorem seat93_4105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 25 (tr a (-2,4)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-2,5)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4104 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_485 fit),
    True.intro⟩

theorem seat93_4106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 25 (tr a (-4,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_495 fit),
    True.intro⟩

theorem seat93_4113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 25 (tr a (-1,7)) (tr a (7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-1,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4112 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_525 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_530 fit),
    True.intro⟩

theorem seat93_4120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 25 (tr a (-3,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_535 fit),
    True.intro⟩

theorem seat93_4184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-2,5)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-2,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4182 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1347 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4183 fit),
    True.intro⟩

theorem seat93_4233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(-6,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4197 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4209 fit),
    link91 (d:=0) (m:=true) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4232 fit),
    True.intro⟩

theorem seat93_4252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4238 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    True.intro⟩

theorem seat93_4254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (0,7)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4238 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    True.intro⟩

theorem seat93_4257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-2,7)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4255 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4256 fit),
    True.intro⟩

theorem seat93_4404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-5,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4402 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4403 fit),
    True.intro⟩

theorem seat93_4675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (-6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4571 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4674 fit),
    True.intro⟩

theorem seat93_4791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_5951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-6,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5011 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5950 fit),
    True.intro⟩

theorem seat93_5959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,13⟩) :
    Win n 25 (tr a (-1,10)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(4,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5952 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5958 fit),
    True.intro⟩

theorem seat93_5962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (-7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_5978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(6,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5963 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5977 fit),
    True.intro⟩

theorem seat93_5982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-8,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-8,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5979 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5980 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5981 fit),
    True.intro⟩

theorem seat93_5985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (0,8)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4238 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    True.intro⟩

theorem seat93_5987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5986 fit),
    True.intro⟩

theorem seat93_5988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (-5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_5991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-4,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5992 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6064 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6065 fit),
    True.intro⟩

theorem seat93_6073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (0,8)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3687 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3691 fit),
    True.intro⟩

theorem seat93_6075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4255 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4256 fit),
    True.intro⟩

theorem seat93_6086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-3,7)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-2,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3650 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6085 fit),
    True.intro⟩

theorem seat93_6261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-5,5)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-5,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3787 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4023 fit),
    True.intro⟩

theorem seat93_6264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3650 fit),
    True.intro⟩

theorem seat93_6608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-7,5)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-7,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6270 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6607 fit),
    True.intro⟩

theorem seat93_6648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 25 (tr a (-6,4)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-5,5)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6635 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6646 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6647 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6292 fit),
    True.intro⟩

theorem seat93_6650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-8,4)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-7,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6270 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6607 fit),
    True.intro⟩

theorem seat93_6669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-3,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-2,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4182 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1347 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4183 fit),
    True.intro⟩

theorem seat93_6692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-2,7)) (tr a (-6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-6,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6687 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6691 fit),
    True.intro⟩

theorem seat93_6696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6695 fit),
    True.intro⟩

theorem seat93_6697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (-6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(5,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6703 fit),
    True.intro⟩

theorem seat93_6708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-7,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-7,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6705 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6707 fit),
    True.intro⟩

theorem seat93_6711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-5,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6719 fit),
    True.intro⟩

theorem seat93_6724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (0,8)) (tr a (6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3650 fit),
    True.intro⟩

theorem seat93_6725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (-7,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-6,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6687 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6691 fit),
    True.intro⟩

theorem seat93_6726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (-8,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (7,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(7,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6742 fit),
    True.intro⟩

theorem seat93_6747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 25 (tr a (-1,10)) (tr a (-9,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,11)) (t:=(-9,13)) (children:=[(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6746 fit),
    True.intro⟩

theorem seat93_6765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (-5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3687 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6764 fit),
    True.intro⟩

theorem seat93_6767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (-4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,9)) (t:=(0,13)) (children:=[(-1,11),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4790 fit),
    True.intro⟩

theorem seat93_6770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-1,9)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=24) (u:=(-2,10)) (t:=(2,13)) (children:=[(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6769 fit),
    True.intro⟩

theorem seat93_6803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-3,8)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-3,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6802 fit),
    True.intro⟩

theorem seat93_6807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-2,7)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6695 fit),
    True.intro⟩

theorem seat93_6808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-4,7)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-3,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6802 fit),
    True.intro⟩

theorem seat93_6928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-4,5)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4402 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4403 fit),
    True.intro⟩

theorem seat93_6931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,13⟩) :
    Win n 25 (tr a (0,7)) (tr a (6,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(6,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4211 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4209 fit),
    True.intro⟩

theorem seat93_6940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-7,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-6,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6647 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6938 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6939 fit),
    True.intro⟩

theorem seat93_7238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-2,5)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-2,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7198 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7230 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7237 fit),
    True.intro⟩

theorem seat93_7246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (0,7)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3687 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3688 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3689 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3691 fit),
    True.intro⟩

theorem seat93_7257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-4,5)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_923 fit),
    True.intro⟩

theorem seat93_7280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 25 (tr a (-2,7)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4571 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4674 fit),
    True.intro⟩

theorem seat93_7283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,14,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (-4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(-4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    link91 (d:=0) (m:=true) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4238 fit),
    True.intro⟩

theorem seat93_7290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-1,7)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7286 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7289 fit),
    True.intro⟩

theorem seat93_7313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,13⟩) :
    Win n 25 (tr a (-1,8)) (tr a (-4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(-3,12)) (children:=[(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7312 fit),
    True.intro⟩

theorem seat93_7315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (0,8)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7286 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7289 fit),
    True.intro⟩

theorem seat93_7333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,13⟩) :
    Win n 25 (tr a (-2,7)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-1,8)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4239 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5986 fit),
    True.intro⟩

theorem seat93_7340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-4,5)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7251 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_923 fit),
    True.intro⟩

theorem seat93_7342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,13⟩) :
    Win n 25 (tr a (0,7)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(0,8)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3662 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3650 fit),
    True.intro⟩

theorem seat93_7355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,13⟩) :
    Win n 25 (tr a (-6,5)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-6,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_719 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7354 fit),
    True.intro⟩

theorem seat93_7395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-2,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-1,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7392 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7393 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7394 fit),
    True.intro⟩

theorem seat93_7407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-1,5)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-1,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7392 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7393 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7394 fit),
    True.intro⟩

theorem seat93_7433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-4,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7428 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7432 fit),
    True.intro⟩

theorem seat93_7453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-2,8)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-2,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7452 fit),
    True.intro⟩

theorem seat93_7457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,11,13⟩) :
    Win n 25 (tr a (-3,7)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=24) (u:=(-2,8)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4240 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7452 fit),
    True.intro⟩

theorem seat93_7468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-3,5)) (tr a (4,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7428 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7432 fit),
    True.intro⟩

theorem seat93_7482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 25 (tr a (-6,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-5,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7475 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7480 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_719 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7481 fit),
    True.intro⟩

#print axioms seat93_7482

end OMA.S_oeis_a225551.SolUpper93
