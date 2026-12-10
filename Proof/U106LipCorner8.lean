import U106CornerCore
import U91Graph01
import U91HighGraph00
import U91HighGraph01
import U91HighGraph08
import U91HighGraph10
import U91HighGraph13
import U91HighGraph15
import U91HighGraph16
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

private theorem lipcorner8Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (8,1)) (tr 0 (5,3)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=6) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_114 g))

private theorem lipcorner8Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,3)) (tr 0 (6,1)) := by
  apply cornerMove106 (k:=10) (u:=(8,1)) (t:=(5,3))
    (children:=[(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_0 room, True.intro⟩

private theorem lipcorner8Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,3)) (tr 0 (7,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2339 g))

private theorem lipcorner8Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,3)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,4,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2338 g))

private theorem lipcorner8Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (10,1)) (tr 0 (5,3)) (tr 0 (7,2)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=7) (m:=true) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1688 g))

private theorem lipcorner8Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (10,1)) (tr 0 (5,3)) (tr 0 (8,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=8) (m:=true) (c:=⟨-2,3,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2335 g))

private theorem lipcorner8Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,3)) (tr 0 (8,2)) := by
  apply cornerMove106 (k:=10) (u:=(10,1)) (t:=(5,3))
    (children:=[(7,2),(8,1)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_4 room, lipcorner8Node106_5 room, True.intro⟩

private theorem lipcorner8Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,3)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2340 g))

private theorem lipcorner8Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,3)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,0)) (t:=(5,3))
    (children:=[(6,1),(7,2),(7,0),(8,2),(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_1 room, lipcorner8Node106_2 room, lipcorner8Node106_3 room, lipcorner8Node106_6 room, lipcorner8Node106_7 room, True.intro⟩

private theorem lipcorner8Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (10,1)) (tr 0 (6,4)) (tr 0 (7,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=7) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner8Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (10,1)) (tr 0 (6,4)) (tr 0 (8,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=8) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2536 g))

private theorem lipcorner8Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (10,1)) (tr 0 (6,4)) (tr 0 (8,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=8) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_930 g))

private theorem lipcorner8Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (6,4)) (tr 0 (7,2)) := by
  apply cornerMove106 (k:=10) (u:=(10,1)) (t:=(6,4))
    (children:=[(7,1),(8,3),(8,1)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_9 room, lipcorner8Node106_10 room, lipcorner8Node106_11 room, True.intro⟩

private theorem lipcorner8Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (9,0)) (tr 0 (3,1)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=6) (m:=true) (c:=⟨-3,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2337 g))

private theorem lipcorner8Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (6,4)) (tr 0 (7,0)) := by
  apply cornerMove106 (k:=10) (u:=(9,0)) (t:=(3,1))
    (children:=[(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_13 room, True.intro⟩

private theorem lipcorner8Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,4)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,0)) (t:=(6,4))
    (children:=[(7,2),(7,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_12 room, lipcorner8Node106_14 room, True.intro⟩

private theorem lipcorner8Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,0)) (tr 0 (5,2)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,2,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2440 g))

private theorem lipcorner8Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,5)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,0)) (t:=(5,2))
    (children:=[(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_16 room, True.intro⟩

private theorem lipcorner8Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (6,3)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_114 g))

private theorem lipcorner8Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,3)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,1)) (t:=(6,3))
    (children:=[(7,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_18 room, True.intro⟩

private theorem lipcorner8Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (5,4)) (tr 0 (6,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner8Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (5,4)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_929 g))

private theorem lipcorner8Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (5,4)) (tr 0 (6,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_933 g))

private theorem lipcorner8Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (5,4)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_932 g))

private theorem lipcorner8Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,4)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,1)) (t:=(5,4))
    (children:=[(6,1),(7,0),(6,2),(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_20 room, lipcorner8Node106_21 room, lipcorner8Node106_22 room, lipcorner8Node106_23 room, True.intro⟩

private theorem lipcorner8Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,1)) (tr 0 (5,2)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1520 g))

private theorem lipcorner8Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,5)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,1)) (t:=(5,2))
    (children:=[(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_25 room, True.intro⟩

private theorem lipcorner8Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (6,3)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_22 g))

private theorem lipcorner8Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (6,3)) (tr 0 (8,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-1,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_21 g))

private theorem lipcorner8Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,3)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,2)) (t:=(6,3))
    (children:=[(7,0),(8,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_27 room, lipcorner8Node106_28 room, True.intro⟩

private theorem lipcorner8Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (6,4)) (tr 0 (7,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_911 g))

private theorem lipcorner8Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (6,4)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_910 g))

private theorem lipcorner8Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (6,4)) (tr 0 (8,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_0 g))

private theorem lipcorner8Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,4)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,2)) (t:=(6,4))
    (children:=[(7,2),(7,0),(8,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_30 room, lipcorner8Node106_31 room, lipcorner8Node106_32 room, True.intro⟩

private theorem lipcorner8Node106_34 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (5,2)) (tr 0 (8,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-2,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat91_119 g))

private theorem lipcorner8Node106_35 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,2)) (tr 0 (5,2)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-3,2,2⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1086 g))

private theorem lipcorner8Node106_36 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,5)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,2)) (t:=(5,2))
    (children:=[(8,0),(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_34 room, lipcorner8Node106_35 room, True.intro⟩

private theorem lipcorner8Node106_37 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,3)) (tr 0 (6,3)) (tr 0 (7,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=7) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem lipcorner8Node106_38 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,3)) (tr 0 (6,3)) (tr 0 (8,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem lipcorner8Node106_39 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,3)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,3)) (t:=(6,3))
    (children:=[(7,0),(8,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_37 room, lipcorner8Node106_38 room, True.intro⟩

private theorem lipcorner8Node106_40 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,4)) (tr 0 (7,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=7) (m:=true) (c:=⟨-4,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_969 g))

private theorem lipcorner8Node106_41 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,5)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,3)) (t:=(6,3))
    (children:=[(7,0),(8,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_37 room, lipcorner8Node106_38 room, True.intro⟩

private theorem lipcorner8Node106_42 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,3)) (tr 0 (7,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=7) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_1293 g))

private theorem lipcorner8Node106_43 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,4)) (tr 0 (7,3)) (tr 0 (8,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1345 g))

private theorem lipcorner8Node106_44 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,4)) (tr 0 (7,3)) (tr 0 (6,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1364 g))

private theorem lipcorner8Node106_45 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,4)) (tr 0 (7,3)) (tr 0 (8,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=8) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1344 g))

private theorem lipcorner8Node106_46 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (9,4)) (tr 0 (7,3)) (tr 0 (6,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=6) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1363 g))

private theorem lipcorner8Node106_47 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,4)) (tr 0 (7,1)) := by
  apply cornerMove106 (k:=11) (u:=(9,4)) (t:=(7,3))
    (children:=[(8,1),(6,1),(8,0),(6,0)]) room (by decide) (by decide)
  exact ⟨lipcorner8Node106_43 room, lipcorner8Node106_44 room, lipcorner8Node106_45 room, lipcorner8Node106_46 room, True.intro⟩

private theorem lipcorner8Node106_48 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,5)) (tr 0 (7,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=7) (m:=true) (c:=⟨-5,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat96_1291 g))

theorem lipCorner106_8_0_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,3)) (tr 0 (7,1)) :=
  lipcorner8Node106_8 room

theorem lipCorner106_8_0_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,4)) (tr 0 (7,1)) :=
  lipcorner8Node106_15 room

theorem lipCorner106_8_0_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,0)) (tr 0 (8,5)) (tr 0 (7,1)) :=
  lipcorner8Node106_17 room

theorem lipCorner106_8_1_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,3)) (tr 0 (7,1)) :=
  lipcorner8Node106_19 room

theorem lipCorner106_8_1_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,4)) (tr 0 (7,1)) :=
  lipcorner8Node106_24 room

theorem lipCorner106_8_1_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,1)) (tr 0 (8,5)) (tr 0 (7,1)) :=
  lipcorner8Node106_26 room

theorem lipCorner106_8_2_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,3)) (tr 0 (7,1)) :=
  lipcorner8Node106_29 room

theorem lipCorner106_8_2_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,4)) (tr 0 (7,1)) :=
  lipcorner8Node106_33 room

theorem lipCorner106_8_2_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,2)) (tr 0 (8,5)) (tr 0 (7,1)) :=
  lipcorner8Node106_36 room

theorem lipCorner106_8_3_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,3)) (tr 0 (7,1)) :=
  lipcorner8Node106_39 room

theorem lipCorner106_8_3_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,4)) (tr 0 (7,1)) :=
  lipcorner8Node106_40 room

theorem lipCorner106_8_3_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,3)) (tr 0 (8,5)) (tr 0 (7,1)) :=
  lipcorner8Node106_41 room

theorem lipCorner106_8_4_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,3)) (tr 0 (7,1)) :=
  lipcorner8Node106_42 room

theorem lipCorner106_8_4_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,4)) (tr 0 (7,1)) :=
  lipcorner8Node106_47 room

theorem lipCorner106_8_4_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (9,4)) (tr 0 (8,5)) (tr 0 (7,1)) :=
  lipcorner8Node106_48 room

#print axioms lipCorner106_8_0_3
#print axioms lipCorner106_8_0_4
#print axioms lipCorner106_8_0_5
#print axioms lipCorner106_8_1_3
#print axioms lipCorner106_8_1_4
#print axioms lipCorner106_8_1_5
#print axioms lipCorner106_8_2_3
#print axioms lipCorner106_8_2_4
#print axioms lipCorner106_8_2_5
#print axioms lipCorner106_8_3_3
#print axioms lipCorner106_8_3_4
#print axioms lipCorner106_8_3_5
#print axioms lipCorner106_8_4_3
#print axioms lipCorner106_8_4_4
#print axioms lipCorner106_8_4_5
end OMA.S_oeis_a225551.SolUpper106
