import U106CornerCore
import U91Graph00
import U91HighGraph00
import U91HighGraph01
import U91HighGraph03
import U91HighGraph07
import U91HighGraph08
import U91HighGraph10
import U91HighGraph13
import U91HighGraph18
import U93Rows0200
import U93Rows0300
import U93Rows0400

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem thincorner1Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,2)) (tr 0 (4,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(1,2)) (t:=(4,0))
    (children:=[]) room (by decide) (by decide)
  exact True.intro

private theorem thincorner1Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=6) (u:=(1,2)) (t:=(4,2))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_0 room, True.intro⟩

private theorem thincorner1Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (0,2)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_22 g))

private theorem thincorner1Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (0,2)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_115 g))

private theorem thincorner1Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,2)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=4) (u:=(0,2)) (t:=(3,3))
    (children:=[(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_2 room, thincorner1Node106_3 room, True.intro⟩

private theorem thincorner1Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(0,2)) (t:=(4,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_4 room, True.intro⟩

private theorem thincorner1Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1343 g))

private theorem thincorner1Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (0,3)) (tr 0 (4,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-1,3,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_347 g))

private theorem thincorner1Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=4) (u:=(0,3)) (t:=(4,4))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_7 room, True.intro⟩

private theorem thincorner1Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner1Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem thincorner1Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(2,1),(0,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_6 room, thincorner1Node106_8 room, thincorner1Node106_9 room, thincorner1Node106_10 room, True.intro⟩

private theorem thincorner1Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_858 g))

private theorem thincorner1Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner1Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_13 room, True.intro⟩

private theorem thincorner1Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1343 g))

private theorem thincorner1Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (4,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,3,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_347 g))

private theorem thincorner1Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(4,4))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_16 room, True.intro⟩

private theorem thincorner1Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner1Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem thincorner1Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=6) (u:=(0,3)) (t:=(3,3))
    (children:=[(2,1),(0,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_15 room, thincorner1Node106_17 room, thincorner1Node106_18 room, thincorner1Node106_19 room, True.intro⟩

private theorem thincorner1Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,2)) (tr 0 (4,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=4) (u:=(1,2)) (t:=(4,0))
    (children:=[]) room (by decide) (by decide)
  exact True.intro

private theorem thincorner1Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(1,2)) (t:=(4,2))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_21 room, True.intro⟩

private theorem thincorner1Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=6) (u:=(1,2)) (t:=(4,2))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_0 room, True.intro⟩

private theorem thincorner1Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(0,2)) (t:=(4,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_4 room, True.intro⟩

private theorem thincorner1Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_67 g))

private theorem thincorner1Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner1Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=4) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_26 room, True.intro⟩

private theorem thincorner1Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner1Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_10 g))

private theorem thincorner1Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(3,3))
    (children:=[(2,1),(0,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_25 room, thincorner1Node106_27 room, thincorner1Node106_28 room, thincorner1Node106_29 room, True.intro⟩

private theorem thincorner1Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_10 g))

private theorem thincorner1Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner1Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(3,3))
    (children:=[(2,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_31 room, thincorner1Node106_32 room, True.intro⟩

private theorem thincorner1Node106_34 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_32 room, True.intro⟩

private theorem thincorner1Node106_35 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_67 g))

private theorem thincorner1Node106_36 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_13 room, True.intro⟩

private theorem thincorner1Node106_37 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner1Node106_38 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_10 g))

private theorem thincorner1Node106_39 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=6) (u:=(1,3)) (t:=(3,3))
    (children:=[(2,1),(0,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_35 room, thincorner1Node106_36 room, thincorner1Node106_37 room, thincorner1Node106_38 room, True.intro⟩

private theorem thincorner1Node106_40 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(1,2)) (t:=(4,2))
    (children:=[(0,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_21 room, True.intro⟩

private theorem thincorner1Node106_41 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-3,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_210 g))

private theorem thincorner1Node106_42 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-2,1,6⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_186 g))

private theorem thincorner1Node106_43 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-3,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_211 g))

private theorem thincorner1Node106_44 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=6) (u:=(2,3)) (t:=(0,6))
    (children:=[(2,0),(1,1),(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_41 room, thincorner1Node106_42 room, thincorner1Node106_43 room, True.intro⟩

private theorem thincorner1Node106_45 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,2)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-4,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1084 g))

private theorem thincorner1Node106_46 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_45 room, True.intro⟩

private theorem thincorner1Node106_47 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_211 g))

private theorem thincorner1Node106_48 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_213 g))

private theorem thincorner1Node106_49 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_210 g))

private theorem thincorner1Node106_50 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,6))
    (children:=[(2,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_47 room, thincorner1Node106_48 room, thincorner1Node106_49 room, True.intro⟩

private theorem thincorner1Node106_51 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1816 g))

private theorem thincorner1Node106_52 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,6⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_186 g))

private theorem thincorner1Node106_53 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,6))
    (children:=[(1,1),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_52 room, thincorner1Node106_48 room, True.intro⟩

private theorem thincorner1Node106_54 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (0,6)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-2,1,6⟩)
      room (by decide) (by decide) (fun _ g=>seat93_213 g))

private theorem thincorner1Node106_55 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=6) (u:=(2,3)) (t:=(0,6))
    (children:=[(2,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_43 room, thincorner1Node106_54 room, thincorner1Node106_41 room, True.intro⟩

private theorem thincorner1Node106_56 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,6))
    (children:=[(2,0),(1,1),(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner1Node106_49 room, thincorner1Node106_52 room, thincorner1Node106_47 room, True.intro⟩

theorem thinReady106_C1_0_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,0)) ∧
      After n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  refine ⟨thincorner1Node106_1 room,?_⟩
  apply cornerAfter106 (children:=[(0,0),(1,1),(2,1),(0,1)]) room (by decide)
  exact ⟨thincorner1Node106_5 room, thincorner1Node106_11 room, thincorner1Node106_12 room, thincorner1Node106_14 room, True.intro⟩

theorem thinReady106_C1_0_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,1)) ∧
      After n 6 (tr 0 (0,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  refine ⟨thincorner1Node106_20 room,?_⟩
  apply cornerAfter106 (children:=[(2,1),(0,1),(1,0),(0,0)]) room (by decide)
  exact ⟨thincorner1Node106_12 room, thincorner1Node106_14 room, thincorner1Node106_22 room, thincorner1Node106_5 room, True.intro⟩

theorem thinReady106_C1_1_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,0)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  refine ⟨thincorner1Node106_23 room,?_⟩
  apply cornerAfter106 (children:=[(0,0),(1,1),(2,1),(0,1)]) room (by decide)
  exact ⟨thincorner1Node106_24 room, thincorner1Node106_30 room, thincorner1Node106_33 room, thincorner1Node106_34 room, True.intro⟩

theorem thinReady106_C1_1_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,1)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  refine ⟨thincorner1Node106_39 room,?_⟩
  apply cornerAfter106 (children:=[(2,1),(0,1),(1,0),(0,0)]) room (by decide)
  exact ⟨thincorner1Node106_33 room, thincorner1Node106_34 room, thincorner1Node106_40 room, thincorner1Node106_24 room, True.intro⟩

theorem thinReady106_C1_2_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,0)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,0)) := by
  refine ⟨thincorner1Node106_44 room,?_⟩
  apply cornerAfter106 (children:=[(0,0),(1,1),(2,1),(0,1)]) room (by decide)
  exact ⟨thincorner1Node106_46 room, thincorner1Node106_50 room, thincorner1Node106_51 room, thincorner1Node106_53 room, True.intro⟩

theorem thinReady106_C1_2_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,1)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (4,2)) (tr 0 (1,1)) := by
  refine ⟨thincorner1Node106_55 room,?_⟩
  apply cornerAfter106 (children:=[(2,1),(0,1),(1,0),(0,0)]) room (by decide)
  exact ⟨thincorner1Node106_51 room, thincorner1Node106_53 room, thincorner1Node106_56 room, thincorner1Node106_46 room, True.intro⟩

#print axioms thinReady106_C1_0_0
#print axioms thinReady106_C1_0_1
#print axioms thinReady106_C1_1_0
#print axioms thinReady106_C1_1_1
#print axioms thinReady106_C1_2_0
#print axioms thinReady106_C1_2_1
end OMA.S_oeis_a225551.SolUpper106
