import U107TinyData14_10
import U107TinyData14_11
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_17
import U107TinyData14_18
import U91Base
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

theorem tinyNode107_14_1104 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(3,4))
    (children:=[(-2,2),(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_676 room, tinyNode107_14_677 room, tinyNode107_14_678 room, tinyNode107_14_679 room, tinyNode107_14_680 room, True.intro⟩

theorem tinyNode107_14_1105 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5509 g))

theorem tinyNode107_14_1106 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_1107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5522 g))

theorem tinyNode107_14_1108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5161 g))

theorem tinyNode107_14_1109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3367 g))

theorem tinyNode107_14_1110 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3377 g))

theorem tinyNode107_14_1111 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5313 g))

theorem tinyNode107_14_1112 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3393 g))

theorem tinyNode107_14_1113 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (1,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-2,1),(0,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_734 room, tinyNode107_14_738 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1114 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (1,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_689 room, tinyNode107_14_690 room, tinyNode107_14_693 room, True.intro⟩

theorem tinyNode107_14_1115 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_834 room, tinyNode107_14_837 room, True.intro⟩

theorem tinyNode107_14_1116 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (1,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,11)) (t:=(1,2))
    (children:=[(-2,0),(-2,1),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_763 room, tinyNode107_14_764 room, (liftBudget (tinyNode107_14_489 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1117 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(-1,11)) (t:=(1,2))
    (children:=[(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_765 room, True.intro⟩

theorem tinyNode107_14_1118 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-11,9,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5372 g))

theorem tinyNode107_14_1119 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5378 g))

theorem tinyNode107_14_1120 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-12,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5385 g))

theorem tinyNode107_14_1121 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,11)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,11)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_766 room, tinyNode107_14_767 room, tinyNode107_14_768 room, True.intro⟩

theorem tinyNode107_14_1122 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_775 room, tinyNode107_14_776 room, (liftBudget (tinyNode107_14_506 room) (by decide)), (liftBudget (tinyNode107_14_507 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1123 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-8,9,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1049 g))

theorem tinyNode107_14_1124 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7))
    (children:=[(-1,5),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_770 room, tinyNode107_14_771 room, True.intro⟩

theorem tinyNode107_14_1125 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,10,8⟩)
      room (by decide) (by decide) (fun _ g => seat96_1732 g))

theorem tinyNode107_14_1126 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-8,8,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_3039 g))

theorem tinyNode107_14_1127 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3101 g))

theorem tinyNode107_14_1128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3102 g))

theorem tinyNode107_14_1129 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2997 g))

theorem tinyNode107_14_1130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3044 g))

theorem tinyNode107_14_1131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3018 g))

theorem tinyNode107_14_1132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,5)) (tr a (3,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-1,4))
    (children:=[(2,2),(2,3),(3,1),(3,3),(4,1),(4,2),(4,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_795 room, tinyNode107_14_796 room, tinyNode107_14_797 room, tinyNode107_14_798 room, tinyNode107_14_799 room, tinyNode107_14_800 room, tinyNode107_14_801 room, True.intro⟩

theorem tinyNode107_14_1133 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,5)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6019 g))

theorem tinyNode107_14_1134 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4792 g))

theorem tinyNode107_14_1135 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_785 room, tinyNode107_14_786 room, tinyNode107_14_787 room, tinyNode107_14_788 room, True.intro⟩

theorem tinyNode107_14_1136 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (1,9)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-4,4))
    (children:=[(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_778 room, tinyNode107_14_779 room, tinyNode107_14_781 room, tinyNode107_14_782 room, True.intro⟩

theorem tinyNode107_14_1137 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-4,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_779 room, tinyNode107_14_780 room, tinyNode107_14_781 room, tinyNode107_14_783 room, tinyNode107_14_784 room, True.intro⟩

theorem tinyNode107_14_1138 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,5)) (tr a (-3,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(1,4))
    (children:=[(-4,1),(-4,2),(-4,3),(-3,1),(-3,3),(-2,2),(-2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_802 room, tinyNode107_14_803 room, tinyNode107_14_804 room, tinyNode107_14_805 room, tinyNode107_14_806 room, tinyNode107_14_807 room, tinyNode107_14_808 room, True.intro⟩

theorem tinyNode107_14_1139 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6019 g))

theorem tinyNode107_14_1140 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3018 g))

theorem tinyNode107_14_1141 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-6,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2997 g))

theorem tinyNode107_14_1142 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5066 g))

theorem tinyNode107_14_1143 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5067 g))

theorem tinyNode107_14_1144 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5068 g))

theorem tinyNode107_14_1145 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4792 g))

theorem tinyNode107_14_1146 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_530 room) (by decide)), tinyNode107_14_790 room, tinyNode107_14_791 room, True.intro⟩

theorem tinyNode107_14_1147 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5095 g))

theorem tinyNode107_14_1148 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5096 g))

theorem tinyNode107_14_1149 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3101 g))

#print axioms tinyNode107_14_1149
end OMA.S_oeis_a225551.SolUpper107
