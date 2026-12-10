import U107TinyData14_07
import U107TinyData14_12
import U107TinyData14_13
import U107TinyData14_18
import U107TinyData14_19
import U107TinyData14_20
import U91Base
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U96Foot1300
import U96Foot1301

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1242 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5050 g))

theorem tinyNode107_14_1243 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5128 g))

theorem tinyNode107_14_1244 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5129 g))

theorem tinyNode107_14_1245 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5120 g))

theorem tinyNode107_14_1246 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_900 room, tinyNode107_14_901 room, tinyNode107_14_905 room, True.intro⟩

theorem tinyNode107_14_1247 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,5)) (tr a (1,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(4,3))
    (children:=[(0,1),(0,2),(1,1),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_917 room, tinyNode107_14_918 room, tinyNode107_14_919 room, tinyNode107_14_920 room, True.intro⟩

theorem tinyNode107_14_1248 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_900 room, tinyNode107_14_901 room, tinyNode107_14_902 room, tinyNode107_14_903 room, tinyNode107_14_904 room, tinyNode107_14_905 room, True.intro⟩

theorem tinyNode107_14_1249 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_900 room, tinyNode107_14_901 room, tinyNode107_14_905 room, True.intro⟩

theorem tinyNode107_14_1250 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1251 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1252 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1253 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(3,3))
    (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_910 room, tinyNode107_14_911 room, tinyNode107_14_912 room, tinyNode107_14_913 room, tinyNode107_14_914 room, tinyNode107_14_915 room, True.intro⟩

theorem tinyNode107_14_1254 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,10)) (tr a (3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_891 room, tinyNode107_14_892 room, tinyNode107_14_893 room, tinyNode107_14_894 room, True.intro⟩

theorem tinyNode107_14_1255 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (2,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_838 room, tinyNode107_14_839 room, tinyNode107_14_840 room, tinyNode107_14_842 room, tinyNode107_14_843 room, tinyNode107_14_844 room, True.intro⟩

theorem tinyNode107_14_1256 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (2,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3))
    (children:=[(-2,1),(-2,2),(-1,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_839 room, tinyNode107_14_840 room, tinyNode107_14_841 room, tinyNode107_14_844 room, True.intro⟩

theorem tinyNode107_14_1257 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_841 room, tinyNode107_14_842 room, tinyNode107_14_845 room, True.intro⟩

theorem tinyNode107_14_1258 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (2,3)) (tr a (1,0)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(2,3))
    (children:=[(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_902 room, tinyNode107_14_905 room, True.intro⟩

theorem tinyNode107_14_1259 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,11)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_924 room, tinyNode107_14_925 room, (liftBudget (tinyNode107_14_620 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1260 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (3,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(3,2))
    (children:=[(-2,0),(-2,1),(-1,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_849 room, tinyNode107_14_850 room, (liftBudget (tinyNode107_14_559 room) (by decide)), (liftBudget (tinyNode107_14_334 room) (by decide)), (liftBudget (tinyNode107_14_560 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1261 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (3,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,11)) (t:=(-3,2))
    (children:=[(-2,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_616 room) (by decide)), (liftBudget (tinyNode107_14_617 room) (by decide)), tinyNode107_14_921 room, True.intro⟩

theorem tinyNode107_14_1262 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (1,11)) (tr a (3,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,11)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_924 room, tinyNode107_14_925 room, (liftBudget (tinyNode107_14_620 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1263 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (-3,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2282 g))

theorem tinyNode107_14_1264 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (-3,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-10,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1827 g))

theorem tinyNode107_14_1265 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (-3,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1765 g))

theorem tinyNode107_14_1266 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (-3,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1771 g))

theorem tinyNode107_14_1267 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1576 g))

theorem tinyNode107_14_1268 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1581 g))

theorem tinyNode107_14_1269 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,8)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-7,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1567 g))

theorem tinyNode107_14_1270 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,9)) (tr a (3,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=12) (u:=(2,9)) (t:=(3,4))
    (children:=[(-2,2),(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_931 room, tinyNode107_14_932 room, tinyNode107_14_933 room, tinyNode107_14_935 room, tinyNode107_14_936 room, True.intro⟩

theorem tinyNode107_14_1271 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,9)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4700 g))

theorem tinyNode107_14_1272 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,9)) (tr a (3,5)) (tr a (1,4)) := by
  apply checkedMove91 (k:=12) (u:=(1,8)) (t:=(3,5))
    (children:=[(0,3),(0,4),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_871 room, tinyNode107_14_872 room, (liftBudget (tinyNode107_14_580 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1273 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,9)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(2,9)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_933 room, tinyNode107_14_934 room, tinyNode107_14_935 room, tinyNode107_14_937 room, True.intro⟩

theorem tinyNode107_14_1274 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5313 g))

theorem tinyNode107_14_1275 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3367 g))

theorem tinyNode107_14_1276 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3377 g))

theorem tinyNode107_14_1277 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-3,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-11,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5288 g))

theorem tinyNode107_14_1278 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5311 g))

theorem tinyNode107_14_1279 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5522 g))

theorem tinyNode107_14_1280 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5509 g))

theorem tinyNode107_14_1281 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_1282 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-4,3))
    (children:=[(-2,2),(-1,1),(0,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_939 room, tinyNode107_14_940 room, tinyNode107_14_941 room, tinyNode107_14_942 room, True.intro⟩

theorem tinyNode107_14_1283 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_952 room, tinyNode107_14_953 room, tinyNode107_14_954 room, True.intro⟩

theorem tinyNode107_14_1284 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-2,5)) (tr a (2,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(0,3))
    (children:=[(1,1),(3,1),(3,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_963 room, tinyNode107_14_964 room, tinyNode107_14_965 room, True.intro⟩

theorem tinyNode107_14_1285 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1286 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1287 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5393 g))

#print axioms tinyNode107_14_1287
end OMA.S_oeis_a225551.SolUpper107
