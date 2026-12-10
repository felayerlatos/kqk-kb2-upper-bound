import U107TinyData14_00
import U107TinyData14_01
import U107TinyData14_02
import U91Base
import U92Plan02
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U96Foot1000

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_230 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5400 g))

theorem tinyNode107_14_231 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_232 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,11)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=false) (c:=⟨-10,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_5370 g))

theorem tinyNode107_14_233 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_50 room) (by decide)), tinyNode107_14_111 room, tinyNode107_14_112 room, True.intro⟩

theorem tinyNode107_14_234 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat92_264 g))

theorem tinyNode107_14_235 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-6,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2963 g))

theorem tinyNode107_14_236 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_17 room) (by decide)), (liftBudget (tinyNode107_14_49 room) (by decide)), tinyNode107_14_110 room, True.intro⟩

theorem tinyNode107_14_237 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,5,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1613 g))

theorem tinyNode107_14_238 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_515 g))

theorem tinyNode107_14_239 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3055 g))

theorem tinyNode107_14_240 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-4,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3371 g))

theorem tinyNode107_14_241 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-4,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-7,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5326 g))

theorem tinyNode107_14_242 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-7,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_3066 g))

theorem tinyNode107_14_243 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1678 g))

theorem tinyNode107_14_244 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1679 g))

theorem tinyNode107_14_245 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3070 g))

theorem tinyNode107_14_246 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3071 g))

theorem tinyNode107_14_247 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1572 g))

theorem tinyNode107_14_248 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1576 g))

theorem tinyNode107_14_249 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1577 g))

theorem tinyNode107_14_250 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-8,4,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2728 g))

theorem tinyNode107_14_251 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,8)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,8)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_58 room) (by decide)), tinyNode107_14_118 room, (liftBudget (tinyNode107_14_59 room) (by decide)), True.intro⟩

theorem tinyNode107_14_252 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5113 g))

theorem tinyNode107_14_253 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (-4,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5390 g))

theorem tinyNode107_14_254 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3061 g))

theorem tinyNode107_14_255 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (2,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5390 g))

theorem tinyNode107_14_256 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (2,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5113 g))

theorem tinyNode107_14_257 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,9)) (tr a (3,4)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,9)) (t:=(0,1))
    (children:=[(-3,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_121 room, True.intro⟩

theorem tinyNode107_14_258 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-6,2)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5148 g))

theorem tinyNode107_14_259 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-6,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5400 g))

theorem tinyNode107_14_260 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-5,2)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-4) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

theorem tinyNode107_14_261 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-5,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_262 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-4,2)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_263 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=true) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_264 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5033 g))

theorem tinyNode107_14_265 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (0,1)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5033 g))

theorem tinyNode107_14_266 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (1,1)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5215 g))

theorem tinyNode107_14_267 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_268 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (1,4)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(1,1))
    (children:=[(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_127 room, True.intro⟩

theorem tinyNode107_14_269 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_270 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_271 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_130 room, True.intro⟩

theorem tinyNode107_14_272 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_130 room, True.intro⟩

theorem tinyNode107_14_273 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=9) (u:=(-1,10)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_130 room, True.intro⟩

theorem tinyNode107_14_274 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5584 g))

theorem tinyNode107_14_275 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-1,10)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

#print axioms tinyNode107_14_275
end OMA.S_oeis_a225551.SolUpper107
