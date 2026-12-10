import U107TinyData14_01
import U107TinyData14_02
import U107TinyData14_04
import U107TinyData14_05
import U91Base
import U92Plan02
import U93Rows1100
import U93Rows1101
import U93Rows1103

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_414 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_218 g))

theorem tinyNode107_14_415 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3))
    (children:=[(-1,0),(0,1),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_103 room) (by decide)), tinyNode107_14_215 room, (liftBudget (tinyNode107_14_104 room) (by decide)), tinyNode107_14_217 room, True.intro⟩

theorem tinyNode107_14_416 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3))
    (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_103 room) (by decide)), tinyNode107_14_214 room, tinyNode107_14_216 room, (liftBudget (tinyNode107_14_104 room) (by decide)), tinyNode107_14_217 room, tinyNode107_14_218 room, True.intro⟩

theorem tinyNode107_14_417 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,8)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_214 room, tinyNode107_14_215 room, tinyNode107_14_217 room, tinyNode107_14_218 room, True.intro⟩

theorem tinyNode107_14_418 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3057 g))

theorem tinyNode107_14_419 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-6,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3058 g))

theorem tinyNode107_14_420 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5046 g))

theorem tinyNode107_14_421 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5047 g))

theorem tinyNode107_14_422 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-4,3))
    (children:=[(0,0),(0,1),(1,1),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_114 room) (by decide)), tinyNode107_14_239 room, tinyNode107_14_240 room, (liftBudget (tinyNode107_14_115 room) (by decide)), tinyNode107_14_241 room, True.intro⟩

theorem tinyNode107_14_423 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5415 g))

theorem tinyNode107_14_424 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (-4,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5416 g))

theorem tinyNode107_14_425 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3123 g))

theorem tinyNode107_14_426 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3076 g))

theorem tinyNode107_14_427 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (2,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5284 g))

theorem tinyNode107_14_428 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5025 g))

theorem tinyNode107_14_429 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,9)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3182 g))

theorem tinyNode107_14_430 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (0,2)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5034 g))

theorem tinyNode107_14_431 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (0,2)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5035 g))

theorem tinyNode107_14_432 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3350 g))

theorem tinyNode107_14_433 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (1,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5258 g))

theorem tinyNode107_14_434 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (2,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5585 g))

theorem tinyNode107_14_435 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5081 g))

theorem tinyNode107_14_436 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (2,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5586 g))

theorem tinyNode107_14_437 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-9,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5401 g))

theorem tinyNode107_14_438 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,10)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-10,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5402 g))

theorem tinyNode107_14_439 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-2,11)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=10) (u:=(-2,11)) (t:=(1,1))
    (children:=[(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_232 room, True.intro⟩

theorem tinyNode107_14_440 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-6,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_263 g))

theorem tinyNode107_14_441 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,7)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=false) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_215 g))

theorem tinyNode107_14_442 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,7)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_266 g))

theorem tinyNode107_14_443 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-6,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2744 g))

theorem tinyNode107_14_444 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,8)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2748 g))

theorem tinyNode107_14_445 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,8)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-3,3))
    (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_57 room) (by decide)), tinyNode107_14_242 room, tinyNode107_14_244 room, (liftBudget (tinyNode107_14_116 room) (by decide)), tinyNode107_14_245 room, tinyNode107_14_246 room, True.intro⟩

theorem tinyNode107_14_446 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,8)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_242 room, tinyNode107_14_243 room, tinyNode107_14_245 room, tinyNode107_14_246 room, True.intro⟩

theorem tinyNode107_14_447 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,8)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,8)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_247 room, tinyNode107_14_248 room, tinyNode107_14_249 room, True.intro⟩

theorem tinyNode107_14_448 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3121 g))

theorem tinyNode107_14_449 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3122 g))

theorem tinyNode107_14_450 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3356 g))

theorem tinyNode107_14_451 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3357 g))

theorem tinyNode107_14_452 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5303 g))

theorem tinyNode107_14_453 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-4,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5304 g))

theorem tinyNode107_14_454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5040 g))

theorem tinyNode107_14_455 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=false) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3057 g))

theorem tinyNode107_14_456 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5046 g))

theorem tinyNode107_14_457 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=false) (c:=⟨-8,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5047 g))

theorem tinyNode107_14_458 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-1) (m:=true) (c:=⟨-9,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2987 g))

theorem tinyNode107_14_459 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 11 (tr a (-1,9)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=-2) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3057 g))

#print axioms tinyNode107_14_459
end OMA.S_oeis_a225551.SolUpper107
