import U107TinyData14_01
import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U91Base
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U96Foot1001

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_322 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3061 g))

theorem tinyNode107_14_323 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (3,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5390 g))

theorem tinyNode107_14_324 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-5,2)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-4) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5153 g))

theorem tinyNode107_14_325 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-5,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_326 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-5,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5400 g))

theorem tinyNode107_14_327 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-4,2)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

theorem tinyNode107_14_328 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_329 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_330 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_331 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (0,1)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(0,1))
    (children:=[(-4,0),(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_120 room, (liftBudget (tinyNode107_14_60 room) (by decide)), True.intro⟩

theorem tinyNode107_14_332 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_333 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_166 room, True.intro⟩

theorem tinyNode107_14_334 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_335 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_336 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_167 room, tinyNode107_14_169 room, True.intro⟩

theorem tinyNode107_14_337 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_167 room, tinyNode107_14_169 room, True.intro⟩

theorem tinyNode107_14_338 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (4,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_339 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (4,2)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

theorem tinyNode107_14_340 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (5,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5400 g))

theorem tinyNode107_14_341 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,10)) (tr a (5,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_342 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,11)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5370 g))

theorem tinyNode107_14_343 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,11)) (tr a (2,1)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1))
    (children:=[(-2,0),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_129 room, tinyNode107_14_131 room, True.intro⟩

theorem tinyNode107_14_344 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,11)) (tr a (3,1)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_133 room, True.intro⟩

theorem tinyNode107_14_345 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,7)) (tr a (-2,1)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1500 g))

theorem tinyNode107_14_346 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,7)) (tr a (-2,1)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-7,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1502 g))

theorem tinyNode107_14_347 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(1,7)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_170 room, tinyNode107_14_171 room, (liftBudget (tinyNode107_14_85 room) (by decide)), True.intro⟩

theorem tinyNode107_14_348 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,7)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(1,7)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_173 room, tinyNode107_14_174 room, tinyNode107_14_175 room, tinyNode107_14_176 room, True.intro⟩

theorem tinyNode107_14_349 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-9,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1598 g))

theorem tinyNode107_14_350 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1587 g))

theorem tinyNode107_14_351 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1593 g))

theorem tinyNode107_14_352 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2728 g))

theorem tinyNode107_14_353 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(1,8)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_177 room, (liftBudget (tinyNode107_14_86 room) (by decide)), (liftBudget (tinyNode107_14_87 room) (by decide)), tinyNode107_14_178 room, True.intro⟩

theorem tinyNode107_14_354 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3070 g))

theorem tinyNode107_14_355 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3071 g))

theorem tinyNode107_14_356 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1678 g))

theorem tinyNode107_14_357 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_3066 g))

theorem tinyNode107_14_358 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,5,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_2235 g))

theorem tinyNode107_14_359 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,8)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(1,8)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_88 room) (by decide)), (liftBudget (tinyNode107_14_89 room) (by decide)), tinyNode107_14_179 room, True.intro⟩

theorem tinyNode107_14_360 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-9,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3294 g))

theorem tinyNode107_14_361 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3293 g))

theorem tinyNode107_14_362 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (-3,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5374 g))

theorem tinyNode107_14_363 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (0,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5055 g))

theorem tinyNode107_14_364 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5052 g))

theorem tinyNode107_14_365 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (2,4)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,9)) (t:=(-1,1))
    (children:=[(-4,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_182 room, True.intro⟩

theorem tinyNode107_14_366 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (2,4)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,9)) (t:=(2,1))
    (children:=[(-2,0),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_184 room, (liftBudget (tinyNode107_14_95 room) (by decide)), True.intro⟩

theorem tinyNode107_14_367 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,9)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,9)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_185 room, True.intro⟩

#print axioms tinyNode107_14_367
end OMA.S_oeis_a225551.SolUpper107
