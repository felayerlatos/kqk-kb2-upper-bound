import U107TinyData14_05
import U107TinyData14_10
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_23
import U91Base
import U93Rows1400
import U93Rows1401
import U93Rows1402

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1334 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3104 g))

theorem tinyNode107_14_1335 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3105 g))

theorem tinyNode107_14_1336 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2833 g))

theorem tinyNode107_14_1337 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5139 g))

theorem tinyNode107_14_1338 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-8,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2841 g))

theorem tinyNode107_14_1339 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,9)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6))
    (children:=[(-2,4),(-2,5),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1001 room, tinyNode107_14_1002 room, tinyNode107_14_1006 room, True.intro⟩

theorem tinyNode107_14_1340 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6))
    (children:=[(-1,3),(-1,5),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1003 room, tinyNode107_14_1004 room, tinyNode107_14_1005 room, True.intro⟩

theorem tinyNode107_14_1341 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,9)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1560 g))

theorem tinyNode107_14_1342 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,10)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,10))
    (children:=[(-3,5),(-2,5),(-1,5),(-1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_992 room, tinyNode107_14_993 room, tinyNode107_14_994 room, tinyNode107_14_995 room, True.intro⟩

theorem tinyNode107_14_1343 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6))
    (children:=[(-2,4),(-2,5),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1001 room, tinyNode107_14_1002 room, tinyNode107_14_1006 room, True.intro⟩

theorem tinyNode107_14_1344 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5474 g))

theorem tinyNode107_14_1345 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5475 g))

theorem tinyNode107_14_1346 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5163 g))

theorem tinyNode107_14_1347 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5166 g))

theorem tinyNode107_14_1348 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4833 g))

theorem tinyNode107_14_1349 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,10)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5))
    (children:=[(-3,3),(-3,4),(-2,3),(-1,3),(-1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1009 room, tinyNode107_14_1010 room, tinyNode107_14_1011 room, tinyNode107_14_1012 room, tinyNode107_14_1013 room, True.intro⟩

theorem tinyNode107_14_1350 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,10)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-3,5))
    (children:=[(-2,3),(0,3),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_668 room) (by decide)), tinyNode107_14_997 room, tinyNode107_14_998 room, True.intro⟩

theorem tinyNode107_14_1351 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,10))
    (children:=[(-2,5),(-1,5),(0,5),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1048 room, tinyNode107_14_1049 room, tinyNode107_14_1050 room, tinyNode107_14_1051 room, True.intro⟩

theorem tinyNode107_14_1352 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1012 room, tinyNode107_14_1013 room, (liftBudget (tinyNode107_14_675 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1353 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,10)) (tr a (1,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6))
    (children:=[(0,3),(0,5),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1016 room, tinyNode107_14_1017 room, tinyNode107_14_1018 room, True.intro⟩

theorem tinyNode107_14_1354 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5532 g))

theorem tinyNode107_14_1355 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5533 g))

theorem tinyNode107_14_1356 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3033 g))

theorem tinyNode107_14_1357 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5544 g))

theorem tinyNode107_14_1358 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5998 g))

theorem tinyNode107_14_1359 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5062 g))

theorem tinyNode107_14_1360 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5063 g))

theorem tinyNode107_14_1361 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6018 g))

theorem tinyNode107_14_1362 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6023 g))

theorem tinyNode107_14_1363 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5087 g))

theorem tinyNode107_14_1364 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5098 g))

theorem tinyNode107_14_1365 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1023 room, tinyNode107_14_1024 room, tinyNode107_14_1026 room, True.intro⟩

theorem tinyNode107_14_1366 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(1,6))
    (children:=[(-2,4),(-2,5),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_980 room, tinyNode107_14_981 room, tinyNode107_14_985 room, True.intro⟩

theorem tinyNode107_14_1367 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1039 room, tinyNode107_14_1040 room, tinyNode107_14_1041 room, tinyNode107_14_1042 room, True.intro⟩

theorem tinyNode107_14_1368 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5135 g))

theorem tinyNode107_14_1369 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_694 room) (by decide)), tinyNode107_14_1025 room, (liftBudget (tinyNode107_14_696 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1370 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1023 room, tinyNode107_14_1024 room, tinyNode107_14_1026 room, True.intro⟩

theorem tinyNode107_14_1371 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_694 room) (by decide)), tinyNode107_14_1025 room, (liftBudget (tinyNode107_14_696 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1372 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5412 g))

theorem tinyNode107_14_1373 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5422 g))

theorem tinyNode107_14_1374 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5156 g))

theorem tinyNode107_14_1375 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5157 g))

theorem tinyNode107_14_1376 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,10)) (tr a (2,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5423 g))

theorem tinyNode107_14_1377 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,11)) (tr a (1,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-2,0),(-2,2),(-1,0),(0,0),(0,1),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_477 room) (by decide)), tinyNode107_14_1083 room, (liftBudget (tinyNode107_14_268 room) (by decide)), (liftBudget (tinyNode107_14_478 room) (by decide)), (liftBudget (tinyNode107_14_741 room) (by decide)), tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1378 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,11)) (tr a (1,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_987 room, tinyNode107_14_988 room, tinyNode107_14_989 room, True.intro⟩

theorem tinyNode107_14_1379 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,11)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-1,0),(-1,1),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_268 room) (by decide)), (liftBudget (tinyNode107_14_740 room) (by decide)), (liftBudget (tinyNode107_14_478 room) (by decide)), tinyNode107_14_1086 room, True.intro⟩

#print axioms tinyNode107_14_1379
end OMA.S_oeis_a225551.SolUpper107
