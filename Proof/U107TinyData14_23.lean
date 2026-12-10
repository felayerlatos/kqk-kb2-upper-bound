import U107TinyData14_09
import U107TinyData14_10
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U91Base
import U93Rows1300
import U93Rows1302
import U93Rows1303

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1058 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_458 room) (by decide)), tinyNode107_14_713 room, tinyNode107_14_714 room, True.intro⟩

theorem tinyNode107_14_1059 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1674 g))

theorem tinyNode107_14_1060 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5167 g))

theorem tinyNode107_14_1061 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-5,5)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-4) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5161 g))

theorem tinyNode107_14_1062 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1063 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1064 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1065 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1066 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5393 g))

theorem tinyNode107_14_1067 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5394 g))

theorem tinyNode107_14_1068 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1069 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1070 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1071 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5120 g))

theorem tinyNode107_14_1072 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5128 g))

theorem tinyNode107_14_1073 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5129 g))

theorem tinyNode107_14_1074 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-4,3))
    (children:=[(-2,2),(-1,1),(0,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_723 room, tinyNode107_14_724 room, tinyNode107_14_725 room, tinyNode107_14_726 room, True.intro⟩

theorem tinyNode107_14_1075 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5029 g))

theorem tinyNode107_14_1076 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_729 room, tinyNode107_14_730 room, tinyNode107_14_731 room, True.intro⟩

theorem tinyNode107_14_1077 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5050 g))

theorem tinyNode107_14_1078 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5999 g))

theorem tinyNode107_14_1079 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5060 g))

theorem tinyNode107_14_1080 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5061 g))

theorem tinyNode107_14_1081 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6016 g))

theorem tinyNode107_14_1082 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6017 g))

theorem tinyNode107_14_1083 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1084 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1085 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_669 room, tinyNode107_14_670 room, (liftBudget (tinyNode107_14_426 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1086 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1087 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_734 room, tinyNode107_14_735 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1088 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_756 room, tinyNode107_14_757 room, tinyNode107_14_758 room, tinyNode107_14_759 room, True.intro⟩

theorem tinyNode107_14_1089 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5132 g))

theorem tinyNode107_14_1090 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,6)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_734 room, tinyNode107_14_735 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1091 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_729 room, tinyNode107_14_730 room, tinyNode107_14_731 room, True.intro⟩

theorem tinyNode107_14_1092 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_736 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1093 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_736 room, tinyNode107_14_737 room, tinyNode107_14_738 room, True.intro⟩

theorem tinyNode107_14_1094 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_734 room, tinyNode107_14_735 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1095 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5393 g))

theorem tinyNode107_14_1096 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5394 g))

theorem tinyNode107_14_1097 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1098 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1099 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1100 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1101 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_745 room, tinyNode107_14_746 room, tinyNode107_14_749 room, True.intro⟩

theorem tinyNode107_14_1102 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,2))
    (children:=[(-3,0),(-3,1),(-2,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_732 room, tinyNode107_14_733 room, (liftBudget (tinyNode107_14_474 room) (by decide)), (liftBudget (tinyNode107_14_476 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1103 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3))
    (children:=[(-2,1),(-2,2),(-1,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_743 room, tinyNode107_14_744 room, tinyNode107_14_745 room, tinyNode107_14_747 room, True.intro⟩

#print axioms tinyNode107_14_1103
end OMA.S_oeis_a225551.SolUpper107
