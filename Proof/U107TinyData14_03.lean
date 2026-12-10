import U107TinyData14_00
import U107TinyData14_01
import U91Base
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_138 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1015 g))

theorem tinyNode107_14_139 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1055 g))

theorem tinyNode107_14_140 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_24 room) (by decide)), tinyNode107_14_67 room, tinyNode107_14_68 room, True.intro⟩

theorem tinyNode107_14_141 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1590 g))

theorem tinyNode107_14_142 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1591 g))

theorem tinyNode107_14_143 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-7,5,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1084 g))

theorem tinyNode107_14_144 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1592 g))

theorem tinyNode107_14_145 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,7)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_71 room, tinyNode107_14_72 room, (liftBudget (tinyNode107_14_27 room) (by decide)), tinyNode107_14_73 room, True.intro⟩

theorem tinyNode107_14_146 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-7,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1595 g))

theorem tinyNode107_14_147 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-4,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3270 g))

theorem tinyNode107_14_148 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-4,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3292 g))

theorem tinyNode107_14_149 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-7,5,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_1842 g))

theorem tinyNode107_14_150 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1840 g))

theorem tinyNode107_14_151 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-5,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_1841 g))

theorem tinyNode107_14_152 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1568 g))

theorem tinyNode107_14_153 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,8)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-5,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1569 g))

theorem tinyNode107_14_154 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1837 g))

theorem tinyNode107_14_155 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (-4,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,4,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5149 g))

theorem tinyNode107_14_156 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,4,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5373 g))

theorem tinyNode107_14_157 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3060 g))

theorem tinyNode107_14_158 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5039 g))

theorem tinyNode107_14_159 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5051 g))

theorem tinyNode107_14_160 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5121 g))

theorem tinyNode107_14_161 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5039 g))

theorem tinyNode107_14_162 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(2,1))
    (children:=[(-1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_83 room, True.intro⟩

theorem tinyNode107_14_163 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3060 g))

theorem tinyNode107_14_164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3063 g))

theorem tinyNode107_14_165 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,9)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(0,9)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_81 room, tinyNode107_14_82 room, True.intro⟩

theorem tinyNode107_14_166 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,10)) (tr a (2,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-3,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5116 g))

theorem tinyNode107_14_167 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,10)) (tr a (3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-4,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5364 g))

theorem tinyNode107_14_168 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,10)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-9,3,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5036 g))

theorem tinyNode107_14_169 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (0,10)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-9,2,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_5365 g))

theorem tinyNode107_14_170 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1362 g))

theorem tinyNode107_14_171 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-7,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1363 g))

theorem tinyNode107_14_172 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(1,7)) (t:=(-2,2))
    (children:=[(-1,0),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_35 room) (by decide)), (liftBudget (tinyNode107_14_36 room) (by decide)), tinyNode107_14_84 room, True.intro⟩

theorem tinyNode107_14_173 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-6,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1027 g))

theorem tinyNode107_14_174 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-7,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1028 g))

theorem tinyNode107_14_175 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_1015 g))

theorem tinyNode107_14_176 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,7)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-6,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1005 g))

theorem tinyNode107_14_177 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,8)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-1) (m:=true) (c:=⟨-8,3,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_2985 g))

theorem tinyNode107_14_178 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,8)) (tr a (-3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2984 g))

theorem tinyNode107_14_179 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,8)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1682 g))

theorem tinyNode107_14_180 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-9,3,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1837 g))

theorem tinyNode107_14_181 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (-3,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-9,4,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5149 g))

theorem tinyNode107_14_182 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (-1,1)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=-4) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5056 g))

theorem tinyNode107_14_183 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 9 (tr a (1,9)) (tr a (0,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-9,2,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_5051 g))

#print axioms tinyNode107_14_183
end OMA.S_oeis_a225551.SolUpper107
