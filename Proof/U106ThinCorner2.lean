import U106CornerCore
import U91Graph01
import U91Graph14
import U91Graph21
import U91HighGraph01
import U91HighGraph07
import U91HighGraph10
import U91HighGraph15
import U92Plan00
import U92Plan06
import U92Plan07
import U93Rows0100
import U93Rows0200
import U93Rows0300
import U93Rows0400

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem thincorner2Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-2,3,7⟩)
      room (by decide) (by decide) (fun _ g=>seat93_107 g))

private theorem thincorner2Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,2)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat91_119 g))

private theorem thincorner2Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,2)) (tr 0 (5,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=4) (u:=(1,2)) (t:=(5,0))
    (children:=[]) room (by decide) (by decide)
  exact True.intro

private theorem thincorner2Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(1,2)) (t:=(5,2))
    (children:=[(2,0),(0,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_1 room, thincorner2Node106_2 room, True.intro⟩

private theorem thincorner2Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=3) (m:=false) (c:=⟨-3,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_941 g))

private theorem thincorner2Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_940 g))

private theorem thincorner2Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,4,2⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1517 g))

private theorem thincorner2Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,2)) (t:=(5,2))
    (children:=[(3,1),(2,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_4 room, thincorner2Node106_5 room, thincorner2Node106_6 room, True.intro⟩

private theorem thincorner2Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_188 g))

private theorem thincorner2Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner2Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,0)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=4) (u:=(1,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_9 room, True.intro⟩

private theorem thincorner2Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(3,0))
    (children:=[(0,1)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_10 room, True.intro⟩

private theorem thincorner2Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_941 g))

private theorem thincorner2Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,3,2⟩)
      room (by decide) (by decide) (fun _ g=>seat93_940 g))

private theorem thincorner2Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,2)) (tr 0 (5,2)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,4,2⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1517 g))

private theorem thincorner2Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=6) (u:=(0,2)) (t:=(5,2))
    (children:=[(3,1),(2,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_12 room, thincorner2Node106_13 room, thincorner2Node106_14 room, True.intro⟩

private theorem thincorner2Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,3,7⟩)
      room (by decide) (by decide) (fun _ g=>seat93_107 g))

private theorem thincorner2Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-2,5,7⟩)
      room (by decide) (by decide) (fun _ g=>seat91_1413 g))

private theorem thincorner2Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,7)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-2,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_13 g))

private theorem thincorner2Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,7)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_635 g))

private theorem thincorner2Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,7)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat91_2184 g))

private theorem thincorner2Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,7))
    (children:=[(2,0),(1,1),(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_18 room, thincorner2Node106_19 room, thincorner2Node106_20 room, True.intro⟩

private theorem thincorner2Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat91_2170 g))

private theorem thincorner2Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_199 g))

private theorem thincorner2Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-4,1,7⟩)
      room (by decide) (by decide) (fun _ g=>seat93_205 g))

private theorem thincorner2Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-2,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat91_2170 g))

private theorem thincorner2Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,5,7⟩)
      room (by decide) (by decide) (fun _ g=>seat91_1413 g))

private theorem thincorner2Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=2) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

private theorem thincorner2Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (3,3)) (tr 0 (0,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_199 g))

private theorem thincorner2Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(3,3)) (t:=(0,2))
    (children:=[(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_28 room, True.intro⟩

private theorem thincorner2Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thincorner2Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_3285 g))

private theorem thincorner2Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (3,3)) (tr 0 (0,7)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,7⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1049 g))

private theorem thincorner2Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (3,3)) (tr 0 (0,7)) (tr 0 (1,2)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-4,1,7⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1094 g))

private theorem thincorner2Node106_34 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,2)) (tr 0 (0,7)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=2) (m:=true) (c:=⟨-1,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat93_105 g))

private theorem thincorner2Node106_35 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (3,3)) (tr 0 (0,7)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=4) (u:=(2,2)) (t:=(0,7))
    (children:=[(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_34 room, True.intro⟩

private theorem thincorner2Node106_36 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (3,3)) (tr 0 (0,7)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-2,2,7⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1048 g))

private theorem thincorner2Node106_37 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(3,3)) (t:=(0,7))
    (children:=[(2,1),(1,2),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner2Node106_32 room, thincorner2Node106_33 room, thincorner2Node106_35 room, thincorner2Node106_36 room, True.intro⟩

private theorem thincorner2Node106_38 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=2) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thincorner2Node106_39 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

theorem thinReady106_C2_0_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,0)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  refine ⟨thincorner2Node106_0 room,?_⟩
  apply cornerAfter106 (children:=[(1,0),(2,1),(3,1),(1,1)]) room (by decide)
  exact ⟨thincorner2Node106_3 room, thincorner2Node106_7 room, thincorner2Node106_8 room, thincorner2Node106_11 room, True.intro⟩

theorem thinReady106_C2_0_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,1)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  refine ⟨thincorner2Node106_15 room,?_⟩
  apply cornerAfter106 (children:=[(3,1),(1,1),(2,0),(1,0)]) room (by decide)
  exact ⟨thincorner2Node106_8 room, thincorner2Node106_11 room, thincorner2Node106_16 room, thincorner2Node106_3 room, True.intro⟩

theorem thinReady106_C2_1_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,0)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  refine ⟨thincorner2Node106_17 room,?_⟩
  apply cornerAfter106 (children:=[(1,0),(2,1),(3,1),(1,1)]) room (by decide)
  exact ⟨thincorner2Node106_21 room, thincorner2Node106_22 room, thincorner2Node106_23 room, thincorner2Node106_24 room, True.intro⟩

theorem thinReady106_C2_1_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,1)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  refine ⟨thincorner2Node106_25 room,?_⟩
  apply cornerAfter106 (children:=[(3,1),(1,1),(2,0),(1,0)]) room (by decide)
  exact ⟨thincorner2Node106_23 room, thincorner2Node106_24 room, thincorner2Node106_26 room, thincorner2Node106_21 room, True.intro⟩

theorem thinReady106_C2_2_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,0)) ∧
      After n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,0)) := by
  refine ⟨thincorner2Node106_27 room,?_⟩
  apply cornerAfter106 (children:=[(1,0),(2,1),(3,1),(1,1)]) room (by decide)
  exact ⟨thincorner2Node106_29 room, thincorner2Node106_30 room, thincorner2Node106_31 room, thincorner2Node106_37 room, True.intro⟩

theorem thinReady106_C2_2_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,1)) ∧
      After n 6 (tr 0 (3,3)) (tr 0 (5,2)) (tr 0 (2,1)) := by
  refine ⟨thincorner2Node106_38 room,?_⟩
  apply cornerAfter106 (children:=[(3,1),(1,1),(2,0),(1,0)]) room (by decide)
  exact ⟨thincorner2Node106_31 room, thincorner2Node106_37 room, thincorner2Node106_39 room, thincorner2Node106_29 room, True.intro⟩

#print axioms thinReady106_C2_0_0
#print axioms thinReady106_C2_0_1
#print axioms thinReady106_C2_1_0
#print axioms thinReady106_C2_1_1
#print axioms thinReady106_C2_2_0
#print axioms thinReady106_C2_2_1
end OMA.S_oeis_a225551.SolUpper106
