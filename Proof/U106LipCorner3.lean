import U106CornerCore
import U91Graph10
import U91HighGraph00
import U91HighGraph01
import U91HighGraph02
import U91HighGraph08
import U91HighGraph10
import U91HighGraph11
import U91HighGraph13
import U91HighGraph15
import U92Plan08
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0501
import U96Foot0500
import U96Foot0601

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem lipcorner3Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (4,1)) (tr 0 (1,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_928 g))

private theorem lipcorner3Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,0)) (tr 0 (1,3)) (tr 0 (2,0)) := by
  apply cornerMove106 (k:=10) (u:=(4,1)) (t:=(1,3))
    (children:=[(2,1)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_0 room, True.intro⟩

private theorem lipcorner3Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (5,1)) (tr 0 (1,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_895 g))

private theorem lipcorner3Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,0)) (tr 0 (1,3)) (tr 0 (3,2)) := by
  apply cornerMove106 (k:=10) (u:=(5,1)) (t:=(1,3))
    (children:=[(2,1)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_2 room, True.intro⟩

private theorem lipcorner3Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,0)) (t:=(1,3))
    (children:=[(2,0),(3,2)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_1 room, lipcorner3Node106_3 room, True.intro⟩

private theorem lipcorner3Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner3Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (3,3)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2536 g))

private theorem lipcorner3Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_930 g))

private theorem lipcorner3Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,0)) (tr 0 (1,4)) (tr 0 (2,2)) := by
  apply cornerMove106 (k:=10) (u:=(5,1)) (t:=(1,4))
    (children:=[(2,1),(3,3),(3,1)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_5 room, lipcorner3Node106_6 room, lipcorner3Node106_7 room, True.intro⟩

private theorem lipcorner3Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 10 (tr 0 (5,1)) (tr 0 (1,4)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=10) (d:=3) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_929 g))

private theorem lipcorner3Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,0)) (tr 0 (1,4)) (tr 0 (2,0)) := by
  apply cornerMove106 (k:=10) (u:=(5,1)) (t:=(1,4))
    (children:=[(3,0),(2,1),(3,1)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_9 room, lipcorner3Node106_5 room, lipcorner3Node106_7 room, True.intro⟩

private theorem lipcorner3Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,4)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,0)) (t:=(1,4))
    (children:=[(2,2),(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_8 room, lipcorner3Node106_10 room, True.intro⟩

private theorem lipcorner3Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,0)) (t:=(1,3))
    (children:=[(2,0),(3,2)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_1 room, lipcorner3Node106_3 room, True.intro⟩

private theorem lipcorner3Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (1,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_114 g))

private theorem lipcorner3Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,1)) (t:=(1,3))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_13 room, True.intro⟩

private theorem lipcorner3Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (0,4)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_2539 g))

private theorem lipcorner3Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (0,4)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_929 g))

private theorem lipcorner3Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (0,4)) (tr 0 (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_933 g))

private theorem lipcorner3Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (0,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_932 g))

private theorem lipcorner3Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,4)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,1)) (t:=(0,4))
    (children:=[(1,1),(2,0),(1,2),(1,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_15 room, lipcorner3Node106_16 room, lipcorner3Node106_17 room, lipcorner3Node106_18 room, True.intro⟩

private theorem lipcorner3Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,1)) (tr 0 (0,2)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1520 g))

private theorem lipcorner3Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,1)) (t:=(0,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_20 room, True.intro⟩

private theorem lipcorner3Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,2)) (tr 0 (1,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_22 g))

private theorem lipcorner3Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,2)) (tr 0 (1,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-1,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_21 g))

private theorem lipcorner3Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,2)) (t:=(1,3))
    (children:=[(2,0),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_22 room, lipcorner3Node106_23 room, True.intro⟩

private theorem lipcorner3Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,2)) (tr 0 (1,4)) (tr 0 (2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_911 g))

private theorem lipcorner3Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,2)) (tr 0 (1,4)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_910 g))

private theorem lipcorner3Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,2)) (tr 0 (1,4)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_0 g))

private theorem lipcorner3Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,4)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,2)) (t:=(1,4))
    (children:=[(2,2),(2,0),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_25 room, lipcorner3Node106_26 room, lipcorner3Node106_27 room, True.intro⟩

private theorem lipcorner3Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,2)) (t:=(1,3))
    (children:=[(2,0),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_22 room, lipcorner3Node106_23 room, True.intro⟩

private theorem lipcorner3Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,3)) (tr 0 (1,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem lipcorner3Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,3)) (tr 0 (1,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem lipcorner3Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,3)) (t:=(1,3))
    (children:=[(2,0),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_30 room, lipcorner3Node106_31 room, True.intro⟩

private theorem lipcorner3Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,4)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-4,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_969 g))

private theorem lipcorner3Node106_34 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,3)) (t:=(1,3))
    (children:=[(2,0),(3,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_30 room, lipcorner3Node106_31 room, True.intro⟩

private theorem lipcorner3Node106_35 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>seat96_1293 g))

private theorem lipcorner3Node106_36 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (2,3)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1345 g))

private theorem lipcorner3Node106_37 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (2,3)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1364 g))

private theorem lipcorner3Node106_38 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (2,3)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1344 g))

private theorem lipcorner3Node106_39 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (2,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1363 g))

private theorem lipcorner3Node106_40 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,4)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,4)) (t:=(2,3))
    (children:=[(3,1),(1,1),(3,0),(1,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_36 room, lipcorner3Node106_37 room, lipcorner3Node106_38 room, lipcorner3Node106_39 room, True.intro⟩

private theorem lipcorner3Node106_41 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-2,3,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1008 g))

private theorem lipcorner3Node106_42 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g=>seat91_1087 g))

private theorem lipcorner3Node106_43 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (2,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-4,2,5⟩)
      room (by decide) (by decide) (fun _ g=>seat91_1068 g))

private theorem lipcorner3Node106_44 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=2) (m:=true) (c:=⟨-4,2,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1134 g))

private theorem lipcorner3Node106_45 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=3) (m:=true) (c:=⟨-3,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat92_841 g))

private theorem lipcorner3Node106_46 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (1,2)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_237 g))

private theorem lipcorner3Node106_47 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 11 (tr 0 (4,4)) (tr 0 (0,5)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-4,1,5⟩)
      room (by decide) (by decide) (fun _ g=>seat92_842 g))

private theorem lipcorner3Node106_48 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=11) (u:=(4,4)) (t:=(0,5))
    (children:=[(3,1),(1,1),(2,2),(2,0),(3,0),(1,2),(1,0)]) room (by decide) (by decide)
  exact ⟨lipcorner3Node106_41 room, lipcorner3Node106_42 room, lipcorner3Node106_43 room, lipcorner3Node106_44 room, lipcorner3Node106_45 room, lipcorner3Node106_46 room, lipcorner3Node106_47 room, True.intro⟩

theorem lipCorner106_3_0_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,3)) (tr 0 (2,1)) :=
  lipcorner3Node106_4 room

theorem lipCorner106_3_0_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,4)) (tr 0 (2,1)) :=
  lipcorner3Node106_11 room

theorem lipCorner106_3_0_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,0)) (tr 0 (3,5)) (tr 0 (2,1)) :=
  lipcorner3Node106_12 room

theorem lipCorner106_3_1_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,3)) (tr 0 (2,1)) :=
  lipcorner3Node106_14 room

theorem lipCorner106_3_1_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,4)) (tr 0 (2,1)) :=
  lipcorner3Node106_19 room

theorem lipCorner106_3_1_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,1)) (tr 0 (3,5)) (tr 0 (2,1)) :=
  lipcorner3Node106_21 room

theorem lipCorner106_3_2_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,3)) (tr 0 (2,1)) :=
  lipcorner3Node106_24 room

theorem lipCorner106_3_2_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,4)) (tr 0 (2,1)) :=
  lipcorner3Node106_28 room

theorem lipCorner106_3_2_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,2)) (tr 0 (3,5)) (tr 0 (2,1)) :=
  lipcorner3Node106_29 room

theorem lipCorner106_3_3_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,3)) (tr 0 (2,1)) :=
  lipcorner3Node106_32 room

theorem lipCorner106_3_3_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,4)) (tr 0 (2,1)) :=
  lipcorner3Node106_33 room

theorem lipCorner106_3_3_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,3)) (tr 0 (3,5)) (tr 0 (2,1)) :=
  lipcorner3Node106_34 room

theorem lipCorner106_3_4_3 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,3)) (tr 0 (2,1)) :=
  lipcorner3Node106_35 room

theorem lipCorner106_3_4_4 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,4)) (tr 0 (2,1)) :=
  lipcorner3Node106_40 room

theorem lipCorner106_3_4_5 {n : ℕ} (room : Room91 n 0 ⟨0,18,10⟩) :
    Win n 12 (tr 0 (4,4)) (tr 0 (3,5)) (tr 0 (2,1)) :=
  lipcorner3Node106_48 room

#print axioms lipCorner106_3_0_3
#print axioms lipCorner106_3_0_4
#print axioms lipCorner106_3_0_5
#print axioms lipCorner106_3_1_3
#print axioms lipCorner106_3_1_4
#print axioms lipCorner106_3_1_5
#print axioms lipCorner106_3_2_3
#print axioms lipCorner106_3_2_4
#print axioms lipCorner106_3_2_5
#print axioms lipCorner106_3_3_3
#print axioms lipCorner106_3_3_4
#print axioms lipCorner106_3_3_5
#print axioms lipCorner106_3_4_3
#print axioms lipCorner106_3_4_4
#print axioms lipCorner106_3_4_5
end OMA.S_oeis_a225551.SolUpper106
