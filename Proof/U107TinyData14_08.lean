import U107TinyData14_00
import U107TinyData14_02
import U107TinyData14_03
import U107TinyData14_04
import U91Base
import U92Plan02
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1004
import U93Rows1101
import U96Foot1101

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_368 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-4,2)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5153 g))

theorem tinyNode107_14_369 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_370 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

theorem tinyNode107_14_371 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_372 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5584 g))

theorem tinyNode107_14_373 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-1,1)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5215 g))

theorem tinyNode107_14_374 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_375 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (-1,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,10)) (t:=(-1,1))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_191 room, True.intro⟩

theorem tinyNode107_14_376 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5033 g))

theorem tinyNode107_14_377 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5033 g))

theorem tinyNode107_14_378 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5215 g))

theorem tinyNode107_14_379 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_380 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (3,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_192 room, True.intro⟩

theorem tinyNode107_14_381 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (5,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5584 g))

theorem tinyNode107_14_382 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,10)) (tr a (5,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_383 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,11)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5366 g))

theorem tinyNode107_14_384 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (1,11)) (tr a (3,1)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(0,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_168 room, True.intro⟩

theorem tinyNode107_14_385 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,7)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(2,7)) (t:=(0,3))
    (children:=[(-1,0),(-1,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_97 room) (by decide)), tinyNode107_14_194 room, (liftBudget (tinyNode107_14_43 room) (by decide)), (liftBudget (tinyNode107_14_98 room) (by decide)), True.intro⟩

theorem tinyNode107_14_386 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,7)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(2,7)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_195 room, tinyNode107_14_196 room, tinyNode107_14_197 room, tinyNode107_14_198 room, True.intro⟩

theorem tinyNode107_14_387 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,8)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2248 g))

theorem tinyNode107_14_388 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,8)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2249 g))

theorem tinyNode107_14_389 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,8)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1576 g))

theorem tinyNode107_14_390 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,8)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-5,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2236 g))

theorem tinyNode107_14_391 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,8)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(2,8)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_99 room) (by decide)), (liftBudget (tinyNode107_14_100 room) (by decide)), tinyNode107_14_199 room, True.intro⟩

theorem tinyNode107_14_392 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,9)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-9,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3475 g))

theorem tinyNode107_14_393 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,9)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3474 g))

theorem tinyNode107_14_394 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,9)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(2,9)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_202 room, (liftBudget (tinyNode107_14_102 room) (by decide)), True.intro⟩

theorem tinyNode107_14_395 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5153 g))

theorem tinyNode107_14_396 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_397 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_398 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-2,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5584 g))

theorem tinyNode107_14_399 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_400 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-1,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_401 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (-1,6)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(2,10)) (t:=(-1,1))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_205 room, True.intro⟩

theorem tinyNode107_14_402 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (0,1)) (tr a (4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5215 g))

theorem tinyNode107_14_403 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (0,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_404 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (0,4)) (tr a (2,0)) := by
  apply checkedMove91 (k:=9) (u:=(2,10)) (t:=(0,1))
    (children:=[(3,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_207 room, True.intro⟩

theorem tinyNode107_14_405 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (3,1)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(2,10)) (t:=(-3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_204 room, True.intro⟩

theorem tinyNode107_14_406 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,10)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5033 g))

theorem tinyNode107_14_407 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,11)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5383 g))

theorem tinyNode107_14_408 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (2,11)) (tr a (3,1)) (tr a (1,0)) := by
  apply checkedMove91 (k:=9) (u:=(1,10)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_192 room, True.intro⟩

theorem tinyNode107_14_409 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (3,9)) (tr a (2,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_6003 g))

theorem tinyNode107_14_410 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (3,9)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5057 g))

theorem tinyNode107_14_411 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-3,9)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-10,4,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3193 g))

theorem tinyNode107_14_412 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-4,1)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-5,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1563 g))

theorem tinyNode107_14_413 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,7)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_211 g))

#print axioms tinyNode107_14_413
end OMA.S_oeis_a225551.SolUpper107
