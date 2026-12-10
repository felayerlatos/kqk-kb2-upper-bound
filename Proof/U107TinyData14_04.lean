import U107TinyData14_02
import U91Base
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U96Foot1000
import U96Foot1002

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_184 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (2,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-2) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5389 g))

theorem tinyNode107_14_185 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3088 g))

theorem tinyNode107_14_186 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5051 g))

theorem tinyNode107_14_187 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (2,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5121 g))

theorem tinyNode107_14_188 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (2,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=8) (u:=(1,9)) (t:=(-1,1))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_94 room, True.intro⟩

theorem tinyNode107_14_189 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(1,9)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_92 room, tinyNode107_14_93 room, True.intro⟩

theorem tinyNode107_14_190 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,10)) (tr a (-1,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5214 g))

theorem tinyNode107_14_191 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,10)) (tr a (-1,1)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-3,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5116 g))

theorem tinyNode107_14_192 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,10)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-3,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5116 g))

theorem tinyNode107_14_193 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,10)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5214 g))

theorem tinyNode107_14_194 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,7)) (tr a (0,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-5,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3218 g))

theorem tinyNode107_14_195 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,7)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-8,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_2740 g))

theorem tinyNode107_14_196 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,7)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-8,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_2741 g))

theorem tinyNode107_14_197 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,7)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1362 g))

theorem tinyNode107_14_198 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,7)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_2731 g))

theorem tinyNode107_14_199 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,8)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1595 g))

theorem tinyNode107_14_200 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,9)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3184 g))

theorem tinyNode107_14_201 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,9)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-9,4,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5514 g))

theorem tinyNode107_14_202 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,9)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5389 g))

theorem tinyNode107_14_203 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,9)) (tr a (3,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5121 g))

theorem tinyNode107_14_204 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,10)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5083 g))

theorem tinyNode107_14_205 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,10)) (tr a (-1,1)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=true) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5036 g))

theorem tinyNode107_14_206 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,10)) (tr a (0,1)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=true) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5214 g))

theorem tinyNode107_14_207 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,10)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=3) (m:=false) (c:=⟨-3,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5116 g))

theorem tinyNode107_14_208 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (2,10)) (tr a (3,1)) (tr a (1,0)) := by
  apply checkedMove91 (k:=8) (u:=(1,9)) (t:=(3,1))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_96 room, True.intro⟩

theorem tinyNode107_14_209 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-4,1)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-4,7,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1246 g))

theorem tinyNode107_14_210 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1635 g))

theorem tinyNode107_14_211 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_1670 g))

theorem tinyNode107_14_212 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat96_675 g))

theorem tinyNode107_14_213 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-6,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_667 g))

theorem tinyNode107_14_214 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-5,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2236 g))

theorem tinyNode107_14_215 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1576 g))

theorem tinyNode107_14_216 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1577 g))

theorem tinyNode107_14_217 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2248 g))

theorem tinyNode107_14_218 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2249 g))

theorem tinyNode107_14_219 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-8,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5042 g))

theorem tinyNode107_14_220 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,9)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=false) (c:=⟨-8,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3061 g))

theorem tinyNode107_14_221 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,9)) (tr a (2,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-3) (m:=true) (c:=⟨-8,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5374 g))

theorem tinyNode107_14_222 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (0,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5037 g))

theorem tinyNode107_14_223 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5117 g))

theorem tinyNode107_14_224 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=0) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5118 g))

theorem tinyNode107_14_225 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(1,1))
    (children:=[(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_108 room, True.intro⟩

theorem tinyNode107_14_226 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (1,4)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=9) (u:=(-2,10)) (t:=(1,1))
    (children:=[(-2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_108 room, True.intro⟩

theorem tinyNode107_14_227 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (2,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-2) (m:=false) (c:=⟨-10,4,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5584 g))

theorem tinyNode107_14_228 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=-1) (m:=false) (c:=⟨-10,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5080 g))

theorem tinyNode107_14_229 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 10 (tr a (-2,10)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-10,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5084 g))

#print axioms tinyNode107_14_229
end OMA.S_oeis_a225551.SolUpper107
