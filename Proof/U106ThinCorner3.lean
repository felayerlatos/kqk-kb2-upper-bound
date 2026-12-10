import U106CornerCore
import U91Graph01
import U91Graph12
import U91HighGraph00
import U91HighGraph01
import U91HighGraph02
import U91HighGraph12
import U91HighGraph16
import U92Plan07
import U93Rows0300
import U93Rows0400

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem thincorner3Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thincorner3Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-2,6,8⟩)
      room (by decide) (by decide) (fun _ g=>seat91_1253 g))

private theorem thincorner3Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thincorner3Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (4,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=4) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_188 g))

private theorem thincorner3Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (4,4)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=3) (m:=false) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_11 g))

private theorem thincorner3Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (4,4)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_5 g))

private theorem thincorner3Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (4,4)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=3) (m:=false) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_7 g))

private theorem thincorner3Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (4,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-3,1,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1 g))

private theorem thincorner3Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(4,4))
    (children:=[(3,1),(2,0),(3,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner3Node106_4 room, thincorner3Node106_5 room, thincorner3Node106_6 room, thincorner3Node106_7 room, True.intro⟩

private theorem thincorner3Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thincorner3Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thincorner3Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_200 g))

private theorem thincorner3Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-4,2,8⟩)
      room (by decide) (by decide) (fun _ g=>seat93_203 g))

private theorem thincorner3Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_211 g))

private theorem thincorner3Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (4,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=4) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_199 g))

private theorem thincorner3Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-4,1,7⟩)
      room (by decide) (by decide) (fun _ g=>seat93_205 g))

private theorem thincorner3Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_211 g))

private theorem thincorner3Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_200 g))

private theorem thincorner3Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

private theorem thincorner3Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (4,3)) (tr 0 (0,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=3) (m:=true) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thincorner3Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (4,3)) (tr 0 (0,2)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1658 g))

private theorem thincorner3Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (4,3)) (tr 0 (0,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-2,2,4⟩)
      room (by decide) (by decide) (fun _ g=>seat93_858 g))

private theorem thincorner3Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (4,3)) (tr 0 (0,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=3) (m:=true) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thincorner3Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (2,0)) := by
  apply cornerMove106 (k:=5) (u:=(4,3)) (t:=(0,2))
    (children:=[(3,0),(1,0),(2,1),(3,1)]) room (by decide) (by decide)
  exact ⟨thincorner3Node106_19 room, thincorner3Node106_20 room, thincorner3Node106_21 room, thincorner3Node106_22 room, True.intro⟩

private theorem thincorner3Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thincorner3Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (4,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=4) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_3285 g))

private theorem thincorner3Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=5) (u:=(4,3)) (t:=(0,2))
    (children:=[(3,1),(3,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner3Node106_22 room, thincorner3Node106_19 room, thincorner3Node106_20 room, True.intro⟩

private theorem thincorner3Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=3) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thincorner3Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=3) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

theorem thinReady106_C3_0_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,0)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  refine ⟨thincorner3Node106_0 room,?_⟩
  apply cornerAfter106 (children:=[(2,0),(3,1),(4,1),(2,1)]) room (by decide)
  exact ⟨thincorner3Node106_1 room, thincorner3Node106_2 room, thincorner3Node106_3 room, thincorner3Node106_8 room, True.intro⟩

theorem thinReady106_C3_0_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,1)) ∧
      After n 6 (tr 0 (2,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  refine ⟨thincorner3Node106_9 room,?_⟩
  apply cornerAfter106 (children:=[(4,1),(2,1),(3,0),(2,0)]) room (by decide)
  exact ⟨thincorner3Node106_3 room, thincorner3Node106_8 room, thincorner3Node106_10 room, thincorner3Node106_1 room, True.intro⟩

theorem thinReady106_C3_1_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,0)) ∧
      After n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  refine ⟨thincorner3Node106_11 room,?_⟩
  apply cornerAfter106 (children:=[(2,0),(3,1),(4,1),(2,1)]) room (by decide)
  exact ⟨thincorner3Node106_12 room, thincorner3Node106_13 room, thincorner3Node106_14 room, thincorner3Node106_15 room, True.intro⟩

theorem thinReady106_C3_1_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,1)) ∧
      After n 6 (tr 0 (3,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  refine ⟨thincorner3Node106_16 room,?_⟩
  apply cornerAfter106 (children:=[(4,1),(2,1),(3,0),(2,0)]) room (by decide)
  exact ⟨thincorner3Node106_14 room, thincorner3Node106_15 room, thincorner3Node106_17 room, thincorner3Node106_12 room, True.intro⟩

theorem thinReady106_C3_2_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,0)) ∧
      After n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,0)) := by
  refine ⟨thincorner3Node106_18 room,?_⟩
  apply cornerAfter106 (children:=[(2,0),(3,1),(4,1),(2,1)]) room (by decide)
  exact ⟨thincorner3Node106_23 room, thincorner3Node106_24 room, thincorner3Node106_25 room, thincorner3Node106_26 room, True.intro⟩

theorem thinReady106_C3_2_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,1)) ∧
      After n 6 (tr 0 (4,3)) (tr 0 (6,2)) (tr 0 (3,1)) := by
  refine ⟨thincorner3Node106_27 room,?_⟩
  apply cornerAfter106 (children:=[(4,1),(2,1),(3,0),(2,0)]) room (by decide)
  exact ⟨thincorner3Node106_25 room, thincorner3Node106_26 room, thincorner3Node106_28 room, thincorner3Node106_23 room, True.intro⟩

#print axioms thinReady106_C3_0_0
#print axioms thinReady106_C3_0_1
#print axioms thinReady106_C3_1_0
#print axioms thinReady106_C3_1_1
#print axioms thinReady106_C3_2_0
#print axioms thinReady106_C3_2_1
end OMA.S_oeis_a225551.SolUpper106
