import U92Receivers
import U93Rows2000
import U93Rows2200
import U93Rows2300
import U93Rows2400
import U93Rows2500

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 26 (tr a (-2,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_515 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_520 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_521 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_524 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_536 fit),
    True.intro⟩

theorem seat93_551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,11⟩) :
    Win n 26 (tr a (-6,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_539 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_550 fit),
    True.intro⟩

theorem seat93_602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,11⟩) :
    Win n 26 (tr a (-5,4)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-6,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_542 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_601 fit),
    True.intro⟩

theorem seat93_647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,11⟩) :
    Win n 26 (tr a (-4,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_539 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_550 fit),
    True.intro⟩

theorem seat93_3693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,13⟩) :
    Win n 26 (tr a (-1,6)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2721 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3692 fit),
    True.intro⟩

theorem seat93_3777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-3,6)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3776 fit),
    True.intro⟩

theorem seat93_4107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 26 (tr a (-3,4)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=25) (u:=(-3,4)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4105 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_448 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4106 fit),
    True.intro⟩

theorem seat93_4121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 26 (tr a (-1,6)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(6,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4120 fit),
    True.intro⟩

theorem seat93_4253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,13⟩) :
    Win n 26 (tr a (0,6)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4196 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4252 fit),
    True.intro⟩

theorem seat93_4258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-2,6)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4257 fit),
    True.intro⟩

theorem seat93_4316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 26 (tr a (-5,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=25) (u:=(-5,4)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_448 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4106 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4315 fit),
    True.intro⟩

theorem seat93_4566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-6,4)) (tr a (2,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-6,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4565 fit),
    True.intro⟩

theorem seat93_4569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,13⟩) :
    Win n 26 (tr a (0,7)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2721 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3692 fit),
    True.intro⟩

theorem seat93_5960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,15,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(5,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5959 fit),
    True.intro⟩

theorem seat93_5983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-7,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-7,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5978 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5982 fit),
    True.intro⟩

theorem seat93_5989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-5,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5951 fit),
    True.intro⟩

theorem seat93_6068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(3,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6066 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6067 fit),
    True.intro⟩

theorem seat93_6071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-1,7)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4257 fit),
    True.intro⟩

theorem seat93_6072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-2,7)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3776 fit),
    True.intro⟩

theorem seat93_6077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (0,9)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(3,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6066 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6067 fit),
    True.intro⟩

theorem seat93_6258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-4,7)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-4,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6086 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6257 fit),
    True.intro⟩

theorem seat93_6266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-3,6)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6264 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6265 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6083 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6086 fit),
    True.intro⟩

theorem seat93_6268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-5,6)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-4,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6086 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6257 fit),
    True.intro⟩

theorem seat93_6651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 26 (tr a (-7,4)) (tr a (1,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-7,4)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6634 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6648 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6649 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6650 fit),
    True.intro⟩

theorem seat93_6671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-4,4)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-4,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6669 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6670 fit),
    True.intro⟩

theorem seat93_6672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-6,4)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-6,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4565 fit),
    True.intro⟩

theorem seat93_6693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,13⟩) :
    Win n 26 (tr a (-1,7)) (tr a (-6,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6692 fit),
    True.intro⟩

theorem seat93_6709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-6,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6708 fit),
    True.intro⟩

theorem seat93_6722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(4,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6720 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6721 fit),
    True.intro⟩

theorem seat93_6727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(6,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6708 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6704 fit),
    True.intro⟩

theorem seat93_6748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-8,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-8,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6747 fit),
    True.intro⟩

theorem seat93_6768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-4,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6720 fit),
    True.intro⟩

theorem seat93_6809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-4,6)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-3,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6807 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6083 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6808 fit),
    True.intro⟩

theorem seat93_6927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-6,4)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-6,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4398 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4565 fit),
    True.intro⟩

theorem seat93_6932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,13⟩) :
    Win n 26 (tr a (-2,6)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6930 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6931 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6265 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6807 fit),
    True.intro⟩

theorem seat93_7181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-8,4)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-8,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6649 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7180 fit),
    True.intro⟩

theorem seat93_7240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,13⟩) :
    Win n 26 (tr a (0,6)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2721 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3692 fit),
    True.intro⟩

theorem seat93_7249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-2,6)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7245 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7248 fit),
    True.intro⟩

theorem seat93_7281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,14,13⟩) :
    Win n 26 (tr a (-1,7)) (tr a (-5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(-4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7245 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7246 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7280 fit),
    True.intro⟩

theorem seat93_7291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (0,7)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7274 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7290 fit),
    True.intro⟩

theorem seat93_7292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-1,7)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7245 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7248 fit),
    True.intro⟩

theorem seat93_7319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,14,15⟩) :
    Win n 26 (tr a (-1,9)) (tr a (-3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=25) (u:=(0,10)) (t:=(-3,13)) (children:=[(-1,12),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6066 fit),
    True.intro⟩

theorem seat93_7325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-1,6)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7274 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7290 fit),
    True.intro⟩

theorem seat93_7337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-3,7)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-3,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7336 fit),
    True.intro⟩

theorem seat93_7343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,13⟩) :
    Win n 26 (tr a (-2,6)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-1,7)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4234 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7333 fit),
    True.intro⟩

theorem seat93_7345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 26 (tr a (-4,6)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-3,7)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7336 fit),
    True.intro⟩

theorem seat93_7406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-3,4)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-3,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7391 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7405 fit),
    True.intro⟩

theorem seat93_7423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,15,13⟩) :
    Win n 26 (tr a (-1,6)) (tr a (-5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(-5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4236 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4252 fit),
    link91 (d:=0) (m:=true) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4233 fit),
    True.intro⟩

theorem seat93_7445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-5,4)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7444 fit),
    True.intro⟩

theorem seat93_7458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,13⟩) :
    Win n 26 (tr a (-3,6)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4252 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7457 fit),
    True.intro⟩

theorem seat93_7467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-5,4)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7444 fit),
    True.intro⟩

theorem seat93_7470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,13⟩) :
    Win n 26 (tr a (-1,6)) (tr a (5,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=25) (u:=(0,7)) (t:=(5,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4196 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4252 fit),
    True.intro⟩

theorem seat93_7484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,13⟩) :
    Win n 26 (tr a (-7,4)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-7,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7474 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7483 fit),
    True.intro⟩

#print axioms seat93_7484

end OMA.S_oeis_a225551.SolUpper93
