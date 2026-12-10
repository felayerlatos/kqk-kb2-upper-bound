import U107TinyData14_04
import U107TinyData14_07
import U107TinyData14_12
import U107TinyData14_13
import U107TinyData14_14
import U107TinyData14_19
import U107TinyData14_20
import U107TinyData14_21
import U91Base
import U92Plan04
import U92Plan08
import U93Rows1302
import U93Rows1303
import U93Rows1400
import U93Rows1401

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1288 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5394 g))

theorem tinyNode107_14_1289 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_970 room, tinyNode107_14_971 room, tinyNode107_14_972 room, True.intro⟩

theorem tinyNode107_14_1290 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,6)) (tr a (1,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-1,3))
    (children:=[(0,1),(2,1),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_955 room, tinyNode107_14_957 room, tinyNode107_14_958 room, True.intro⟩

theorem tinyNode107_14_1291 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (-1,6)) (tr a (2,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-1,3))
    (children:=[(1,2),(2,1),(3,1),(3,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_956 room, tinyNode107_14_957 room, tinyNode107_14_959 room, tinyNode107_14_960 room, True.intro⟩

theorem tinyNode107_14_1292 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1293 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (0,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=12) (u:=(1,9)) (t:=(0,4))
    (children:=[(1,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_591 room) (by decide)), tinyNode107_14_876 room, tinyNode107_14_877 room, True.intro⟩

theorem tinyNode107_14_1294 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1295 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (0,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1296 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,9)) (t:=(2,4))
    (children:=[(-3,0),(-3,1),(-3,2),(-2,2),(-1,0),(-1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_365 room) (by decide)), tinyNode107_14_878 room, tinyNode107_14_879 room, tinyNode107_14_880 room, (liftBudget (tinyNode107_14_366 room) (by decide)), tinyNode107_14_881 room, True.intro⟩

theorem tinyNode107_14_1297 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6016 g))

theorem tinyNode107_14_1298 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6017 g))

theorem tinyNode107_14_1299 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5060 g))

theorem tinyNode107_14_1300 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5061 g))

theorem tinyNode107_14_1301 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_968 room, tinyNode107_14_969 room, (liftBudget (tinyNode107_14_643 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1302 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5999 g))

theorem tinyNode107_14_1303 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,9)) (t:=(2,4))
    (children:=[(0,0),(0,1),(1,0),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_595 room) (by decide)), tinyNode107_14_882 room, (liftBudget (tinyNode107_14_188 room) (by decide)), (liftBudget (tinyNode107_14_596 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1304 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-3,3))
    (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_943 room, tinyNode107_14_944 room, tinyNode107_14_946 room, tinyNode107_14_947 room, tinyNode107_14_948 room, tinyNode107_14_949 room, True.intro⟩

theorem tinyNode107_14_1305 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,10)) (tr a (3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(2,10)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_944 room, tinyNode107_14_945 room, tinyNode107_14_948 room, tinyNode107_14_949 room, True.intro⟩

theorem tinyNode107_14_1306 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-12,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5385 g))

theorem tinyNode107_14_1307 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-11,9,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5372 g))

theorem tinyNode107_14_1308 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (-1,3)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5378 g))

theorem tinyNode107_14_1309 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (-1,6)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(2,11)) (t:=(-1,2))
    (children:=[(0,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_973 room, tinyNode107_14_974 room, tinyNode107_14_975 room, True.intro⟩

theorem tinyNode107_14_1310 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (3,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(3,2))
    (children:=[(-2,0),(-2,1),(-1,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_906 room, tinyNode107_14_907 room, tinyNode107_14_909 room, (liftBudget (tinyNode107_14_608 room) (by decide)), (liftBudget (tinyNode107_14_609 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1311 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (3,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(3,2))
    (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_906 room, tinyNode107_14_907 room, tinyNode107_14_908 room, (liftBudget (tinyNode107_14_608 room) (by decide)), (liftBudget (tinyNode107_14_609 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1312 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (2,11)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(1,10)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,1),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_908 room, tinyNode107_14_909 room, (liftBudget (tinyNode107_14_609 room) (by decide)), (liftBudget (tinyNode107_14_610 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1313 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-3,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4704 g))

theorem tinyNode107_14_1314 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4741 g))

theorem tinyNode107_14_1315 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4742 g))

theorem tinyNode107_14_1316 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,7)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3085 g))

theorem tinyNode107_14_1317 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3041 g))

theorem tinyNode107_14_1318 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,10)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,10))
    (children:=[(-3,5),(-2,5),(-1,5),(-1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_992 room, tinyNode107_14_993 room, tinyNode107_14_994 room, tinyNode107_14_995 room, True.intro⟩

theorem tinyNode107_14_1319 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,10)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_978 room, tinyNode107_14_979 room, (liftBudget (tinyNode107_14_649 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1320 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(1,6))
    (children:=[(-1,3),(-1,5),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_982 room, tinyNode107_14_983 room, tinyNode107_14_984 room, True.intro⟩

theorem tinyNode107_14_1321 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-3,10)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5107 g))

theorem tinyNode107_14_1322 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-8,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat92_494 g))

theorem tinyNode107_14_1323 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-4,10)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2967 g))

theorem tinyNode107_14_1324 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-4,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2958 g))

theorem tinyNode107_14_1325 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4704 g))

theorem tinyNode107_14_1326 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4741 g))

theorem tinyNode107_14_1327 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-2,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4742 g))

theorem tinyNode107_14_1328 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (0,10)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2958 g))

theorem tinyNode107_14_1329 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (0,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2967 g))

theorem tinyNode107_14_1330 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3022 g))

theorem tinyNode107_14_1331 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3023 g))

theorem tinyNode107_14_1332 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2832 g))

theorem tinyNode107_14_1333 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-9,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat92_854 g))

#print axioms tinyNode107_14_1333
end OMA.S_oeis_a225551.SolUpper107
