import U107TinyData14_05
import U107TinyData14_10
import U107TinyData14_12
import U107TinyData14_16
import U107TinyData14_18
import U107TinyData14_19
import U91Base
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U93Rows1303
import U96Foot1300

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1196 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (3,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(3,2))
    (children:=[(-2,0),(-2,1),(-1,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_754 room, tinyNode107_14_755 room, (liftBudget (tinyNode107_14_480 room) (by decide)), (liftBudget (tinyNode107_14_275 room) (by decide)), (liftBudget (tinyNode107_14_481 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1197 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (3,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(3,2))
    (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_754 room, tinyNode107_14_755 room, (liftBudget (tinyNode107_14_274 room) (by decide)), (liftBudget (tinyNode107_14_275 room) (by decide)), (liftBudget (tinyNode107_14_481 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1198 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-4,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1827 g))

theorem tinyNode107_14_1199 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-4,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1256 g))

theorem tinyNode107_14_1200 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-4,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1765 g))

theorem tinyNode107_14_1201 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-4,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2258 g))

theorem tinyNode107_14_1202 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-4,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-8,8,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2259 g))

theorem tinyNode107_14_1203 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (-1,4)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-7,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1556 g))

theorem tinyNode107_14_1204 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,8,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1459 g))

theorem tinyNode107_14_1205 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,8,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1592 g))

theorem tinyNode107_14_1206 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(1,8)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_867 room, tinyNode107_14_868 room, (liftBudget (tinyNode107_14_575 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1207 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4700 g))

theorem tinyNode107_14_1208 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (2,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4703 g))

theorem tinyNode107_14_1209 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4797 g))

theorem tinyNode107_14_1210 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(1,9)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_590 room) (by decide)), tinyNode107_14_874 room, tinyNode107_14_875 room, True.intro⟩

theorem tinyNode107_14_1211 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6019 g))

theorem tinyNode107_14_1212 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6022 g))

theorem tinyNode107_14_1213 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3018 g))

theorem tinyNode107_14_1214 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2997 g))

theorem tinyNode107_14_1215 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3044 g))

theorem tinyNode107_14_1216 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4792 g))

theorem tinyNode107_14_1217 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,9)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(1,9)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_886 room, tinyNode107_14_887 room, tinyNode107_14_888 room, tinyNode107_14_889 room, True.intro⟩

theorem tinyNode107_14_1218 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-4,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5313 g))

theorem tinyNode107_14_1219 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3367 g))

theorem tinyNode107_14_1220 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-4,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-11,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5288 g))

theorem tinyNode107_14_1221 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-4,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5311 g))

theorem tinyNode107_14_1222 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5522 g))

theorem tinyNode107_14_1223 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5509 g))

theorem tinyNode107_14_1224 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_1225 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1226 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1227 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1228 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5099 g))

theorem tinyNode107_14_1229 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1230 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-1,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1231 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-1,4)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1232 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_900 room, tinyNode107_14_901 room, tinyNode107_14_905 room, True.intro⟩

theorem tinyNode107_14_1233 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (-1,6)) (tr a (1,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(-1,3))
    (children:=[(0,1),(2,1),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_895 room, tinyNode107_14_896 room, tinyNode107_14_897 room, True.intro⟩

theorem tinyNode107_14_1234 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5120 g))

theorem tinyNode107_14_1235 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5128 g))

theorem tinyNode107_14_1236 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (0,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5129 g))

theorem tinyNode107_14_1237 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6016 g))

theorem tinyNode107_14_1238 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6017 g))

theorem tinyNode107_14_1239 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5060 g))

theorem tinyNode107_14_1240 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5061 g))

theorem tinyNode107_14_1241 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5999 g))

#print axioms tinyNode107_14_1241
end OMA.S_oeis_a225551.SolUpper107
