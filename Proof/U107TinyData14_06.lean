import U107TinyData14_01
import U107TinyData14_02
import U107TinyData14_03
import U91Base
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U96Foot1000

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_276 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

theorem tinyNode107_14_277 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_132 room, tinyNode107_14_134 room, True.intro⟩

theorem tinyNode107_14_278 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (4,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5400 g))

theorem tinyNode107_14_279 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (4,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_280 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (4,2)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5153 g))

theorem tinyNode107_14_281 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (6,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5436 g))

theorem tinyNode107_14_282 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (6,2)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5441 g))

theorem tinyNode107_14_283 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,11)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5370 g))

theorem tinyNode107_14_284 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (0,5)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-6,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_680 g))

theorem tinyNode107_14_285 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (0,5)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-6,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_680 g))

theorem tinyNode107_14_286 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_69 room) (by decide)), tinyNode107_14_135 room, tinyNode107_14_136 room, True.intro⟩

theorem tinyNode107_14_287 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,6))
    (children:=[(-1,3),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_109 room, (liftBudget (tinyNode107_14_48 room) (by decide)), True.intro⟩

theorem tinyNode107_14_288 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_138 room, tinyNode107_14_139 room, (liftBudget (tinyNode107_14_70 room) (by decide)), True.intro⟩

theorem tinyNode107_14_289 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_141 room, tinyNode107_14_142 room, tinyNode107_14_143 room, tinyNode107_14_144 room, True.intro⟩

theorem tinyNode107_14_290 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_3051 g))

theorem tinyNode107_14_291 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1587 g))

theorem tinyNode107_14_292 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3055 g))

theorem tinyNode107_14_293 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3056 g))

theorem tinyNode107_14_294 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-9,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1684 g))

theorem tinyNode107_14_295 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1678 g))

theorem tinyNode107_14_296 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1679 g))

theorem tinyNode107_14_297 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1583 g))

theorem tinyNode107_14_298 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(-4,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_74 room) (by decide)), tinyNode107_14_146 room, (liftBudget (tinyNode107_14_75 room) (by decide)), tinyNode107_14_147 room, tinyNode107_14_148 room, True.intro⟩

theorem tinyNode107_14_299 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1583 g))

theorem tinyNode107_14_300 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(-3,2))
    (children:=[(-1,1),(0,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_149 room, (liftBudget (tinyNode107_14_76 room) (by decide)), tinyNode107_14_150 room, tinyNode107_14_151 room, True.intro⟩

theorem tinyNode107_14_301 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3055 g))

theorem tinyNode107_14_302 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3056 g))

theorem tinyNode107_14_303 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1587 g))

theorem tinyNode107_14_304 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_3051 g))

theorem tinyNode107_14_305 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,5,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3074 g))

theorem tinyNode107_14_306 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_77 room) (by decide)), tinyNode107_14_152 room, tinyNode107_14_153 room, True.intro⟩

theorem tinyNode107_14_307 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_1843 g))

theorem tinyNode107_14_308 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-4,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5218 g))

theorem tinyNode107_14_309 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-4,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-6,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5256 g))

theorem tinyNode107_14_310 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-4,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5374 g))

theorem tinyNode107_14_311 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3349 g))

theorem tinyNode107_14_312 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3347 g))

theorem tinyNode107_14_313 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-6,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3348 g))

theorem tinyNode107_14_314 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-2,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5042 g))

theorem tinyNode107_14_315 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-1,2)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-4) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5057 g))

theorem tinyNode107_14_316 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (-1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5055 g))

theorem tinyNode107_14_317 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5052 g))

theorem tinyNode107_14_318 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (1,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5055 g))

theorem tinyNode107_14_319 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (1,2)) (tr a (4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5057 g))

theorem tinyNode107_14_320 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (1,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5122 g))

theorem tinyNode107_14_321 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (0,9)) (tr a (2,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5042 g))

#print axioms tinyNode107_14_321
end OMA.S_oeis_a225551.SolUpper107
