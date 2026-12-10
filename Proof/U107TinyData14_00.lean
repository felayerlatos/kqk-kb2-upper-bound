import U91Base
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0703

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (-2,7)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=false) (c:=⟨-3,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1058 g))

theorem tinyNode107_14_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1082 g))

theorem tinyNode107_14_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (-1,7)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1215 g))

theorem tinyNode107_14_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (0,7)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1071 g))

theorem tinyNode107_14_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (0,7)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1771 g))

theorem tinyNode107_14_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (0,7)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1091 g))

theorem tinyNode107_14_6 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (0,7)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1090 g))

theorem tinyNode107_14_7 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (0,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1058 g))

theorem tinyNode107_14_8 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (1,7)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-6,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1230 g))

theorem tinyNode107_14_9 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (1,7)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1229 g))

theorem tinyNode107_14_10 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (1,7)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1091 g))

theorem tinyNode107_14_11 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (1,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1082 g))

theorem tinyNode107_14_12 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 6 (tr a (2,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1071 g))

theorem tinyNode107_14_13 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-4,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1216 g))

theorem tinyNode107_14_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-2,7)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3369 g))

theorem tinyNode107_14_15 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1775 g))

theorem tinyNode107_14_16 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1216 g))

theorem tinyNode107_14_17 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3003 g))

theorem tinyNode107_14_18 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (5,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=false) (c:=⟨-7,6,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_5222 g))

theorem tinyNode107_14_19 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (5,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-7,5,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1718 g))

theorem tinyNode107_14_20 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,7)) (tr a (5,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-7,4,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1176 g))

theorem tinyNode107_14_21 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-5,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1772 g))

theorem tinyNode107_14_22 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (-1,8)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1570 g))

theorem tinyNode107_14_23 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1059 g))

theorem tinyNode107_14_24 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1083 g))

theorem tinyNode107_14_25 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-4,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_3 room, tinyNode107_14_4 room, True.intro⟩

theorem tinyNode107_14_26 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_5 room, tinyNode107_14_6 room, True.intro⟩

theorem tinyNode107_14_27 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1059 g))

theorem tinyNode107_14_28 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,7)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,7)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_7 room, True.intro⟩

theorem tinyNode107_14_29 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-5,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1985 g))

theorem tinyNode107_14_30 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-5,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-6,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_5362 g))

theorem tinyNode107_14_31 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1566 g))

theorem tinyNode107_14_32 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_5030 g))

theorem tinyNode107_14_33 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1835 g))

theorem tinyNode107_14_34 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (0,8)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,7,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1834 g))

theorem tinyNode107_14_35 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,7)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1072 g))

theorem tinyNode107_14_36 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_1059 g))

theorem tinyNode107_14_37 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,7)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(1,7)) (t:=(-3,1))
    (children:=[(-1,0),(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_8 room, tinyNode107_14_9 room, True.intro⟩

theorem tinyNode107_14_38 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,7)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(1,7)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_11 room, True.intro⟩

theorem tinyNode107_14_39 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,8)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1596 g))

theorem tinyNode107_14_40 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,8)) (tr a (-4,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,5,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_5516 g))

theorem tinyNode107_14_41 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,8)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1773 g))

theorem tinyNode107_14_42 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (1,8)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,4,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1772 g))

theorem tinyNode107_14_43 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (2,7)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,3,7⟩)
      room (by decide) (by decide) (fun _ g => seat93_3207 g))

theorem tinyNode107_14_44 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (2,7)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(2,7)) (t:=(-2,1))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_12 room, True.intro⟩

theorem tinyNode107_14_45 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 7 (tr a (2,8)) (tr a (-3,1)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=-1) (m:=true) (c:=⟨-7,2,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_1986 g))

#print axioms tinyNode107_14_45
end OMA.S_oeis_a225551.SolUpper107
