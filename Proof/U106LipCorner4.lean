import U106CornerCore
import U91Graph01
import U91HighGraph00
import U91HighGraph01
import U91HighGraph08
import U91HighGraph10
import U91HighGraph13
import U91HighGraph15
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0501
import U96Foot0500
import U96Foot0601

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem lipcorner4Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,3)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=true) (c:=⟨-2,4,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_919 g))

private theorem lipcorner4Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,3)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_895 g))

private theorem lipcorner4Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,0)) (tr 0 (2,3)) (tr 0 (3,0)) := by
  apply cornerMove106 (k:=10) (u:=(6,1)) (t:=(2,3))
    (children:=[(4,0),(3,1)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_0 room, lipcorner4Node106_1 room, True.intro⟩

private theorem lipcorner4Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,0)) (tr 0 (2,3)) (tr 0 (4,2)) := by
  apply cornerMove106 (k:=10) (u:=(6,1)) (t:=(2,3))
    (children:=[(3,1)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_1 room, True.intro⟩

private theorem lipcorner4Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,3)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,0)) (t:=(2,3))
    (children:=[(3,0),(4,2)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_2 room, lipcorner4Node106_3 room, True.intro⟩

private theorem lipcorner4Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,4)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner4Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,4)) (tr 0 (4,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2536 g))

private theorem lipcorner4Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,4)) (tr 0 (4,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_930 g))

private theorem lipcorner4Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,0)) (tr 0 (2,4)) (tr 0 (3,2)) := by
  apply cornerMove106 (k:=10) (u:=(6,1)) (t:=(2,4))
    (children:=[(3,1),(4,3),(4,1)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_5 room, lipcorner4Node106_6 room, lipcorner4Node106_7 room, True.intro⟩

private theorem lipcorner4Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (6,1)) (tr 0 (2,4)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=4) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_929 g))

private theorem lipcorner4Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,0)) (tr 0 (2,4)) (tr 0 (3,0)) := by
  apply cornerMove106 (k:=10) (u:=(6,1)) (t:=(2,4))
    (children:=[(4,0),(3,1),(4,1)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_9 room, lipcorner4Node106_5 room, lipcorner4Node106_7 room, True.intro⟩

private theorem lipcorner4Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,0)) (t:=(2,4))
    (children:=[(3,2),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_8 room, lipcorner4Node106_10 room, True.intro⟩

private theorem lipcorner4Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,0)) (tr 0 (1,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,2,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2440 g))

private theorem lipcorner4Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,5)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,0)) (t:=(1,2))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_12 room, True.intro⟩

private theorem lipcorner4Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (2,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_114 g))

private theorem lipcorner4Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,3)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,1)) (t:=(2,3))
    (children:=[(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_14 room, True.intro⟩

private theorem lipcorner4Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner4Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_929 g))

private theorem lipcorner4Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_933 g))

private theorem lipcorner4Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_932 g))

private theorem lipcorner4Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,1)) (t:=(1,4))
    (children:=[(2,1),(3,0),(2,2),(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_16 room, lipcorner4Node106_17 room, lipcorner4Node106_18 room, lipcorner4Node106_19 room, True.intro⟩

private theorem lipcorner4Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,1)) (tr 0 (1,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1520 g))

private theorem lipcorner4Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,5)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,1)) (t:=(1,2))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_21 room, True.intro⟩

private theorem lipcorner4Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (2,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_22 g))

private theorem lipcorner4Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (2,3)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-1,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_21 g))

private theorem lipcorner4Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,3)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,2)) (t:=(2,3))
    (children:=[(3,0),(4,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_23 room, lipcorner4Node106_24 room, True.intro⟩

private theorem lipcorner4Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (2,4)) (tr 0 (3,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_911 g))

private theorem lipcorner4Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (2,4)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_910 g))

private theorem lipcorner4Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (2,4)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_0 g))

private theorem lipcorner4Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,2)) (t:=(2,4))
    (children:=[(3,2),(3,0),(4,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_26 room, lipcorner4Node106_27 room, lipcorner4Node106_28 room, True.intro⟩

private theorem lipcorner4Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (1,2)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-2,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat91_119 g))

private theorem lipcorner4Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,2)) (tr 0 (1,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-3,2,2⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1086 g))

private theorem lipcorner4Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,5)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,2)) (t:=(1,2))
    (children:=[(4,0),(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_30 room, lipcorner4Node106_31 room, True.intro⟩

private theorem lipcorner4Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,3)) (tr 0 (2,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem lipcorner4Node106_34 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,3)) (tr 0 (2,3)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem lipcorner4Node106_35 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,3)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,3)) (t:=(2,3))
    (children:=[(3,0),(4,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_33 room, lipcorner4Node106_34 room, True.intro⟩

private theorem lipcorner4Node106_36 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=true) (c:=⟨-4,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_969 g))

private theorem lipcorner4Node106_37 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,5)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,3)) (t:=(2,3))
    (children:=[(3,0),(4,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_33 room, lipcorner4Node106_34 room, True.intro⟩

private theorem lipcorner4Node106_38 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,3)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_1293 g))

private theorem lipcorner4Node106_39 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,4)) (tr 0 (3,3)) (tr 0 (4,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1345 g))

private theorem lipcorner4Node106_40 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,4)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1364 g))

private theorem lipcorner4Node106_41 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,4)) (tr 0 (3,3)) (tr 0 (4,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=4) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1344 g))

private theorem lipcorner4Node106_42 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (5,4)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1363 g))

private theorem lipcorner4Node106_43 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  apply cornerMove106 (k:=11) (u:=(5,4)) (t:=(3,3))
    (children:=[(4,1),(2,1),(4,0),(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner4Node106_39 room, lipcorner4Node106_40 room, lipcorner4Node106_41 room, lipcorner4Node106_42 room, True.intro⟩

private theorem lipcorner4Node106_44 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,5)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=3) (m:=true) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat96_1291 g))

theorem lipCorner106_4_0_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,3)) (tr 0 (3,1)) :=
  lipcorner4Node106_4 room

theorem lipCorner106_4_0_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,4)) (tr 0 (3,1)) :=
  lipcorner4Node106_11 room

theorem lipCorner106_4_0_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,0)) (tr 0 (4,5)) (tr 0 (3,1)) :=
  lipcorner4Node106_13 room

theorem lipCorner106_4_1_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,3)) (tr 0 (3,1)) :=
  lipcorner4Node106_15 room

theorem lipCorner106_4_1_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,4)) (tr 0 (3,1)) :=
  lipcorner4Node106_20 room

theorem lipCorner106_4_1_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,1)) (tr 0 (4,5)) (tr 0 (3,1)) :=
  lipcorner4Node106_22 room

theorem lipCorner106_4_2_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,3)) (tr 0 (3,1)) :=
  lipcorner4Node106_25 room

theorem lipCorner106_4_2_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,4)) (tr 0 (3,1)) :=
  lipcorner4Node106_29 room

theorem lipCorner106_4_2_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,2)) (tr 0 (4,5)) (tr 0 (3,1)) :=
  lipcorner4Node106_32 room

theorem lipCorner106_4_3_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,3)) (tr 0 (3,1)) :=
  lipcorner4Node106_35 room

theorem lipCorner106_4_3_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,4)) (tr 0 (3,1)) :=
  lipcorner4Node106_36 room

theorem lipCorner106_4_3_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,3)) (tr 0 (4,5)) (tr 0 (3,1)) :=
  lipcorner4Node106_37 room

theorem lipCorner106_4_4_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,3)) (tr 0 (3,1)) :=
  lipcorner4Node106_38 room

theorem lipCorner106_4_4_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,4)) (tr 0 (3,1)) :=
  lipcorner4Node106_43 room

theorem lipCorner106_4_4_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (5,4)) (tr 0 (4,5)) (tr 0 (3,1)) :=
  lipcorner4Node106_44 room

#print axioms lipCorner106_4_0_3
#print axioms lipCorner106_4_0_4
#print axioms lipCorner106_4_0_5
#print axioms lipCorner106_4_1_3
#print axioms lipCorner106_4_1_4
#print axioms lipCorner106_4_1_5
#print axioms lipCorner106_4_2_3
#print axioms lipCorner106_4_2_4
#print axioms lipCorner106_4_2_5
#print axioms lipCorner106_4_3_3
#print axioms lipCorner106_4_3_4
#print axioms lipCorner106_4_3_5
#print axioms lipCorner106_4_4_3
#print axioms lipCorner106_4_4_4
#print axioms lipCorner106_4_4_5
end OMA.S_oeis_a225551.SolUpper106
