import U107TinyData14_09
import U107TinyData14_14
import U107TinyData14_16
import U107TinyData14_17
import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_24
import U91Base
import U92Plan08
import U93Rows1400
import U93Rows1401
import U93Rows1402

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1380 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,11)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=13) (u:=(-2,11)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_439 room) (by decide)), tinyNode107_14_1045 room, True.intro⟩

theorem tinyNode107_14_1381 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-2,11)) (tr a (1,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(-2,11)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_439 room) (by decide)), tinyNode107_14_1043 room, tinyNode107_14_1044 room, True.intro⟩

theorem tinyNode107_14_1382 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8))
    (children:=[(-1,5),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_991 room, (liftBudget (tinyNode107_14_663 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1383 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,9)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4838 g))

theorem tinyNode107_14_1384 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2958 g))

theorem tinyNode107_14_1385 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2967 g))

theorem tinyNode107_14_1386 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6025 g))

theorem tinyNode107_14_1387 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_6026 g))

theorem tinyNode107_14_1388 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3022 g))

theorem tinyNode107_14_1389 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3023 g))

theorem tinyNode107_14_1390 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2832 g))

theorem tinyNode107_14_1391 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-9,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat92_854 g))

theorem tinyNode107_14_1392 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3104 g))

theorem tinyNode107_14_1393 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3105 g))

theorem tinyNode107_14_1394 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_2833 g))

theorem tinyNode107_14_1395 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5137 g))

theorem tinyNode107_14_1396 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5138 g))

theorem tinyNode107_14_1397 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1053 room, tinyNode107_14_1054 room, tinyNode107_14_1056 room, True.intro⟩

theorem tinyNode107_14_1398 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5163 g))

theorem tinyNode107_14_1399 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5166 g))

theorem tinyNode107_14_1400 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-5,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5423 g))

theorem tinyNode107_14_1401 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-5,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5156 g))

theorem tinyNode107_14_1402 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-5,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5157 g))

theorem tinyNode107_14_1403 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-5,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5412 g))

theorem tinyNode107_14_1404 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-5,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5422 g))

theorem tinyNode107_14_1405 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-4,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(0,1),(0,3),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_750 room) (by decide)), tinyNode107_14_1099 room, (liftBudget (tinyNode107_14_752 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1406 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-4,4)) (tr a (2,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(4,4))
    (children:=[(1,2),(1,3),(2,1),(2,3),(3,1),(3,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1109 room, tinyNode107_14_1110 room, (liftBudget (tinyNode107_14_761 room) (by decide)), tinyNode107_14_1111 room, (liftBudget (tinyNode107_14_762 room) (by decide)), tinyNode107_14_1112 room, True.intro⟩

theorem tinyNode107_14_1407 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-4,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-1,4))
    (children:=[(1,3),(2,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1078 room, tinyNode107_14_1079 room, tinyNode107_14_1081 room, tinyNode107_14_1082 room, True.intro⟩

theorem tinyNode107_14_1408 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1409 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1068 room, tinyNode107_14_1069 room, tinyNode107_14_1070 room, True.intro⟩

theorem tinyNode107_14_1410 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5997 g))

theorem tinyNode107_14_1411 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,6)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-1,4))
    (children:=[(0,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1077 room, tinyNode107_14_1079 room, tinyNode107_14_1080 room, True.intro⟩

theorem tinyNode107_14_1412 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,6)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-1,4))
    (children:=[(1,3),(2,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1078 room, tinyNode107_14_1079 room, tinyNode107_14_1081 room, tinyNode107_14_1082 room, True.intro⟩

theorem tinyNode107_14_1413 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5998 g))

theorem tinyNode107_14_1414 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5062 g))

theorem tinyNode107_14_1415 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5063 g))

theorem tinyNode107_14_1416 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (2,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-2,5))
    (children:=[(1,1),(1,3),(2,3),(3,1),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_793 room) (by decide)), tinyNode107_14_1129 room, tinyNode107_14_1131 room, (liftBudget (tinyNode107_14_794 room) (by decide)), tinyNode107_14_1132 room, tinyNode107_14_1133 room, True.intro⟩

theorem tinyNode107_14_1417 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6018 g))

theorem tinyNode107_14_1418 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,5)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6023 g))

theorem tinyNode107_14_1419 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-4,4))
    (children:=[(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1063 room, tinyNode107_14_1064 room, tinyNode107_14_1066 room, tinyNode107_14_1067 room, True.intro⟩

theorem tinyNode107_14_1420 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1071 room, tinyNode107_14_1072 room, tinyNode107_14_1073 room, True.intro⟩

theorem tinyNode107_14_1421 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-8,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5130 g))

theorem tinyNode107_14_1422 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5131 g))

theorem tinyNode107_14_1423 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,5)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_999 room, tinyNode107_14_1000 room, (liftBudget (tinyNode107_14_671 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1424 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1083 room, tinyNode107_14_1084 room, tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1425 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5997 g))

#print axioms tinyNode107_14_1425
end OMA.S_oeis_a225551.SolUpper107
