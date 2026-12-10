import U107TinyData14_00
import U107TinyData14_04
import U107TinyData14_08
import U107TinyData14_13
import U107TinyData14_14
import U91Base
import U92Plan08
import U93Rows1202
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

theorem tinyNode107_14_966 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (0,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-2,2))
    (children:=[(0,1),(1,0),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_633 room, (liftBudget (tinyNode107_14_397 room) (by decide)), (liftBudget (tinyNode107_14_398 room) (by decide)), tinyNode107_14_634 room, True.intro⟩

theorem tinyNode107_14_967 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (0,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(0,2))
    (children:=[(1,0),(3,0),(3,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_403 room) (by decide)), tinyNode107_14_639 room, tinyNode107_14_640 room, True.intro⟩

theorem tinyNode107_14_968 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (2,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=11) (u:=(3,9)) (t:=(2,2))
    (children:=[(-2,0),(-2,1),(-1,1),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_409 room) (by decide)), tinyNode107_14_646 room, tinyNode107_14_647 room, tinyNode107_14_648 room, True.intro⟩

theorem tinyNode107_14_969 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (2,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=11) (u:=(3,9)) (t:=(2,2))
    (children:=[(-2,0),(-2,1),(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_409 room) (by decide)), tinyNode107_14_646 room, (liftBudget (tinyNode107_14_410 room) (by decide)), tinyNode107_14_648 room, True.intro⟩

theorem tinyNode107_14_970 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5126 g))

theorem tinyNode107_14_971 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=-1) (m:=true) (c:=⟨-7,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5127 g))

theorem tinyNode107_14_972 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,10)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-7,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5123 g))

theorem tinyNode107_14_973 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,11)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_635 room, True.intro⟩

theorem tinyNode107_14_974 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,11)) (tr a (-1,2)) (tr a (2,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(1,1),(2,1),(3,0),(3,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_635 room, tinyNode107_14_636 room, tinyNode107_14_637 room, tinyNode107_14_638 room, True.intro⟩

theorem tinyNode107_14_975 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,11)) (tr a (-1,2)) (tr a (2,1)) := by
  apply checkedMove91 (k:=11) (u:=(2,10)) (t:=(-1,2))
    (children:=[(1,1),(2,0),(3,0),(3,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_635 room, (liftBudget (tinyNode107_14_400 room) (by decide)), tinyNode107_14_637 room, tinyNode107_14_638 room, True.intro⟩

theorem tinyNode107_14_976 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,11)) (tr a (3,2)) (tr a (1,1)) := by
  apply checkedMove91 (k:=11) (u:=(1,10)) (t:=(3,2))
    (children:=[(0,0),(0,1),(2,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_608 room, tinyNode107_14_609 room, (liftBudget (tinyNode107_14_379 room) (by decide)), True.intro⟩

theorem tinyNode107_14_977 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 12 (tr a (2,11)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(2,11)) (t:=(3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_645 room, (liftBudget (tinyNode107_14_408 room) (by decide)), True.intro⟩

theorem tinyNode107_14_978 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3077 g))

theorem tinyNode107_14_979 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3078 g))

theorem tinyNode107_14_980 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1674 g))

theorem tinyNode107_14_981 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1675 g))

theorem tinyNode107_14_982 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-11,5,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5169 g))

theorem tinyNode107_14_983 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5167 g))

theorem tinyNode107_14_984 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5170 g))

theorem tinyNode107_14_985 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1690 g))

theorem tinyNode107_14_986 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3161 g))

theorem tinyNode107_14_987 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,10)) (tr a (1,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5509 g))

theorem tinyNode107_14_988 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,10)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5510 g))

theorem tinyNode107_14_989 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-3,10)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5522 g))

theorem tinyNode107_14_990 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(-4,1))
    (children:=[(-1,0),(-1,2),(0,0),(0,2),(1,0),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_0 room) (by decide)), (liftBudget (tinyNode107_14_209 room) (by decide)), (liftBudget (tinyNode107_14_13 room) (by decide)), (liftBudget (tinyNode107_14_412 room) (by decide)), (liftBudget (tinyNode107_14_14 room) (by decide)), tinyNode107_14_658 room, True.intro⟩

theorem tinyNode107_14_991 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-7,6,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_249 g))

theorem tinyNode107_14_992 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,10)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-7,7,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2957 g))

theorem tinyNode107_14_993 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,10)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2918 g))

theorem tinyNode107_14_994 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,10)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-7,6,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2917 g))

theorem tinyNode107_14_995 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (1,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,5,10⟩)
      room (by decide) (by decide) (fun _ g => seat92_859 g))

theorem tinyNode107_14_996 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=false) (c:=⟨-8,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2835 g))

theorem tinyNode107_14_997 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4700 g))

theorem tinyNode107_14_998 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-8,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4703 g))

theorem tinyNode107_14_999 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3101 g))

theorem tinyNode107_14_1000 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3102 g))

theorem tinyNode107_14_1001 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1609 g))

theorem tinyNode107_14_1002 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1610 g))

theorem tinyNode107_14_1003 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-10,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5102 g))

theorem tinyNode107_14_1004 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-1) (m:=false) (c:=⟨-9,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3029 g))

theorem tinyNode107_14_1005 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5106 g))

theorem tinyNode107_14_1006 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-9,6,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1637 g))

theorem tinyNode107_14_1007 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3109 g))

theorem tinyNode107_14_1008 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_664 room, tinyNode107_14_665 room, tinyNode107_14_666 room, tinyNode107_14_667 room, True.intro⟩

theorem tinyNode107_14_1009 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5419 g))

theorem tinyNode107_14_1010 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-3) (m:=true) (c:=⟨-8,9,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5420 g))

theorem tinyNode107_14_1011 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=-2) (m:=false) (c:=⟨-9,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5421 g))

#print axioms tinyNode107_14_1011
end OMA.S_oeis_a225551.SolUpper107
