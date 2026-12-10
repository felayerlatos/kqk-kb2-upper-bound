import U107TinyData14_04
import U107TinyData14_08
import U107TinyData14_09
import U107TinyData14_14
import U107TinyData14_15
import U107TinyData14_16
import U91Base
import U92Plan04
import U92Plan08
import U93Rows1300
import U93Rows1301
import U93Rows1302

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1012 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3077 g))

theorem tinyNode107_14_1013 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3078 g))

theorem tinyNode107_14_1014 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1674 g))

theorem tinyNode107_14_1015 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1675 g))

theorem tinyNode107_14_1016 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5169 g))

theorem tinyNode107_14_1017 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5167 g))

theorem tinyNode107_14_1018 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5170 g))

theorem tinyNode107_14_1019 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1641 g))

theorem tinyNode107_14_1020 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5534 g))

theorem tinyNode107_14_1021 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (-3,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5029 g))

theorem tinyNode107_14_1022 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,1)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_689 room, tinyNode107_14_690 room, tinyNode107_14_693 room, True.intro⟩

theorem tinyNode107_14_1023 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5145 g))

theorem tinyNode107_14_1024 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5146 g))

theorem tinyNode107_14_1025 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5395 g))

theorem tinyNode107_14_1026 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5155 g))

theorem tinyNode107_14_1027 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5099 g))

theorem tinyNode107_14_1028 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,6)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-3,1),(-3,2),(-2,1),(-1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_687 room, tinyNode107_14_688 room, tinyNode107_14_689 room, tinyNode107_14_691 room, True.intro⟩

theorem tinyNode107_14_1029 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,6)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_689 room, tinyNode107_14_690 room, tinyNode107_14_693 room, True.intro⟩

theorem tinyNode107_14_1030 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(-2,3))
    (children:=[(-1,1),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_681 room, tinyNode107_14_682 room, tinyNode107_14_683 room, True.intro⟩

theorem tinyNode107_14_1031 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_225 room) (by decide)), tinyNode107_14_691 room, tinyNode107_14_692 room, True.intro⟩

theorem tinyNode107_14_1032 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_689 room, tinyNode107_14_690 room, tinyNode107_14_693 room, True.intro⟩

theorem tinyNode107_14_1033 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,4)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(1,3))
    (children:=[(-3,1),(-3,2),(-2,1),(-1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_687 room, tinyNode107_14_688 room, tinyNode107_14_689 room, tinyNode107_14_691 room, True.intro⟩

theorem tinyNode107_14_1034 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(2,4))
    (children:=[(-3,2),(-3,3),(-2,2),(-1,2),(-1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_650 room, tinyNode107_14_651 room, tinyNode107_14_652 room, tinyNode107_14_653 room, tinyNode107_14_654 room, True.intro⟩

theorem tinyNode107_14_1035 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_1036 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_653 room, tinyNode107_14_654 room, (liftBudget (tinyNode107_14_411 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1037 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,5)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(0,3))
    (children:=[(-3,1),(-3,2),(-1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_684 room, tinyNode107_14_685 room, tinyNode107_14_686 room, True.intro⟩

theorem tinyNode107_14_1038 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_698 room, tinyNode107_14_699 room, tinyNode107_14_700 room, True.intro⟩

theorem tinyNode107_14_1039 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-11,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5288 g))

theorem tinyNode107_14_1040 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5311 g))

theorem tinyNode107_14_1041 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3367 g))

theorem tinyNode107_14_1042 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5313 g))

theorem tinyNode107_14_1043 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,11)) (tr a (1,3)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,10)) (t:=(1,3))
    (children:=[(-2,1),(-2,2),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_655 room, tinyNode107_14_656 room, tinyNode107_14_657 room, True.intro⟩

theorem tinyNode107_14_1044 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,11)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_736 room, tinyNode107_14_739 room, True.intro⟩

theorem tinyNode107_14_1045 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,11)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-12,7,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5385 g))

theorem tinyNode107_14_1046 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (1,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-7,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat92_492 g))

theorem tinyNode107_14_1047 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,7))
    (children:=[(-1,5),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_659 room, (liftBudget (tinyNode107_14_414 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1048 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=true) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2957 g))

theorem tinyNode107_14_1049 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2918 g))

theorem tinyNode107_14_1050 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2917 g))

theorem tinyNode107_14_1051 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat92_859 g))

theorem tinyNode107_14_1052 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_709 room, tinyNode107_14_710 room, tinyNode107_14_711 room, tinyNode107_14_712 room, True.intro⟩

theorem tinyNode107_14_1053 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1609 g))

theorem tinyNode107_14_1054 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1610 g))

theorem tinyNode107_14_1055 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3029 g))

theorem tinyNode107_14_1056 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1637 g))

theorem tinyNode107_14_1057 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,7)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3109 g))

#print axioms tinyNode107_14_1057
end OMA.S_oeis_a225551.SolUpper107
