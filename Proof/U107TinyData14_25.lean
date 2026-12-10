import U107TinyData14_02
import U107TinyData14_05
import U107TinyData14_07
import U107TinyData14_09
import U107TinyData14_12
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_17
import U107TinyData14_18
import U91Base
import U93Rows1300
import U93Rows1301
import U93Rows1302

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1150 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1609 g))

theorem tinyNode107_14_1151 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3029 g))

theorem tinyNode107_14_1152 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,7)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3109 g))

theorem tinyNode107_14_1153 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_818 room, tinyNode107_14_819 room, tinyNode107_14_820 room, tinyNode107_14_821 room, True.intro⟩

theorem tinyNode107_14_1154 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5522 g))

theorem tinyNode107_14_1155 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5509 g))

theorem tinyNode107_14_1156 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_1157 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1158 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1159 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1160 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1161 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(-3,2))
    (children:=[(0,0),(0,1),(1,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_330 room) (by decide)), (liftBudget (tinyNode107_14_554 room) (by decide)), (liftBudget (tinyNode107_14_555 room) (by decide)), tinyNode107_14_824 room, tinyNode107_14_825 room, True.intro⟩

theorem tinyNode107_14_1162 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5393 g))

theorem tinyNode107_14_1163 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5394 g))

theorem tinyNode107_14_1164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5086 g))

theorem tinyNode107_14_1165 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_458 room) (by decide)), tinyNode107_14_713 room, tinyNode107_14_714 room, True.intro⟩

theorem tinyNode107_14_1166 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5073 g))

theorem tinyNode107_14_1167 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5077 g))

theorem tinyNode107_14_1168 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5132 g))

theorem tinyNode107_14_1169 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5050 g))

theorem tinyNode107_14_1170 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5060 g))

theorem tinyNode107_14_1171 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (0,4)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=3) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5061 g))

theorem tinyNode107_14_1172 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_832 room, tinyNode107_14_833 room, tinyNode107_14_837 room, True.intro⟩

theorem tinyNode107_14_1173 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(3,3))
    (children:=[(-1,1),(-1,2),(0,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_851 room, tinyNode107_14_852 room, tinyNode107_14_853 room, tinyNode107_14_854 room, True.intro⟩

theorem tinyNode107_14_1174 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5029 g))

theorem tinyNode107_14_1175 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_834 room, tinyNode107_14_837 room, True.intro⟩

theorem tinyNode107_14_1176 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_834 room, tinyNode107_14_835 room, tinyNode107_14_836 room, True.intro⟩

theorem tinyNode107_14_1177 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (2,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_841 room, tinyNode107_14_842 room, tinyNode107_14_845 room, True.intro⟩

theorem tinyNode107_14_1178 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(3,2))
    (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_847 room, tinyNode107_14_848 room, tinyNode107_14_849 room, (liftBudget (tinyNode107_14_558 room) (by decide)), (liftBudget (tinyNode107_14_559 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1179 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(3,4))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_257 room) (by decide)), tinyNode107_14_719 room, tinyNode107_14_720 room, tinyNode107_14_721 room, (liftBudget (tinyNode107_14_126 room) (by decide)), tinyNode107_14_722 room, True.intro⟩

theorem tinyNode107_14_1180 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5393 g))

theorem tinyNode107_14_1181 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5394 g))

theorem tinyNode107_14_1182 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1183 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1184 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1185 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1186 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5099 g))

theorem tinyNode107_14_1187 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(-3,3))
    (children:=[(-1,2),(0,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_826 room, tinyNode107_14_827 room, tinyNode107_14_828 room, tinyNode107_14_829 room, True.intro⟩

theorem tinyNode107_14_1188 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (1,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_734 room, tinyNode107_14_735 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1189 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_834 room, tinyNode107_14_837 room, True.intro⟩

theorem tinyNode107_14_1190 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,11)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_859 room, tinyNode107_14_860 room, (liftBudget (tinyNode107_14_568 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1191 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (2,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_742 room, tinyNode107_14_743 room, tinyNode107_14_744 room, tinyNode107_14_746 room, (liftBudget (tinyNode107_14_271 room) (by decide)), tinyNode107_14_747 room, True.intro⟩

theorem tinyNode107_14_1192 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (2,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3))
    (children:=[(-2,1),(-2,2),(-1,1),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_743 room, tinyNode107_14_744 room, tinyNode107_14_745 room, tinyNode107_14_747 room, True.intro⟩

theorem tinyNode107_14_1193 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3))
    (children:=[(0,0),(0,2),(1,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_271 room) (by decide)), tinyNode107_14_747 room, tinyNode107_14_748 room, True.intro⟩

theorem tinyNode107_14_1194 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,11)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_859 room, tinyNode107_14_860 room, (liftBudget (tinyNode107_14_568 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1195 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (0,11)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,11)) (t:=(2,2))
    (children:=[(-1,0),(-1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_859 room, tinyNode107_14_860 room, (liftBudget (tinyNode107_14_568 room) (by decide)), True.intro⟩

#print axioms tinyNode107_14_1195
end OMA.S_oeis_a225551.SolUpper107
