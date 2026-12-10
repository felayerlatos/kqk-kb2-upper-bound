import U106CornerCore
import U91HighGraph00
import U91HighGraph03
import U91HighGraph07
import U91HighGraph08
import U91HighGraph13
import U93Rows0200
import U93Rows0300

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem thincorner0Node106_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner0Node106_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (4,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,3,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_347 g))

private theorem thincorner0Node106_2 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(4,4))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_1 room, True.intro⟩

private theorem thincorner0Node106_3 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=6) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_0 room, thincorner0Node106_2 room, True.intro⟩

private theorem thincorner0Node106_4 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner0Node106_5 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_4 room, True.intro⟩

private theorem thincorner0Node106_6 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1343 g))

private theorem thincorner0Node106_7 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (0,3)) (tr 0 (4,4)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-1,3,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_347 g))

private theorem thincorner0Node106_8 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=4) (u:=(0,3)) (t:=(4,4))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_7 room, True.intro⟩

private theorem thincorner0Node106_9 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner0Node106_10 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_803 g))

private theorem thincorner0Node106_11 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(2,1),(0,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_6 room, thincorner0Node106_8 room, thincorner0Node106_9 room, thincorner0Node106_10 room, True.intro⟩

private theorem thincorner0Node106_12 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_802 g))

private theorem thincorner0Node106_13 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=6) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_12 room, True.intro⟩

private theorem thincorner0Node106_14 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(0,3)) (t:=(3,3))
    (children:=[(1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_9 room, thincorner0Node106_8 room, True.intro⟩

private theorem thincorner0Node106_15 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (2,3)) (tr 0 (0,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_3285 g))

private theorem thincorner0Node106_16 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (0,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=5) (u:=(2,3)) (t:=(0,2))
    (children:=[(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_15 room, True.intro⟩

private theorem thincorner0Node106_17 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=6) (u:=(1,3)) (t:=(0,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_16 room, True.intro⟩

private theorem thincorner0Node106_18 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner0Node106_19 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_18 room, True.intro⟩

private theorem thincorner0Node106_20 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,5)) (tr 0 (3,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=3) (m:=false) (c:=⟨-3,2,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_36 g))

private theorem thincorner0Node106_21 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,5)) (tr 0 (1,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=true) (c:=⟨-2,1,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_41 g))

private theorem thincorner0Node106_22 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,5)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=2) (m:=true) (c:=⟨-3,2,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_39 g))

private theorem thincorner0Node106_23 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,5)) (tr 0 (3,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=3) (m:=false) (c:=⟨-3,2,5⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_30 g))

private theorem thincorner0Node106_24 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,5)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=1) (m:=true) (c:=⟨-2,1,5⟩)
      room (by decide) (by decide) (fun _ g=>seat93_131 g))

private theorem thincorner0Node106_25 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (0,5)) (tr 0 (2,1)) := by
  apply cornerMove106 (k:=4) (u:=(2,3)) (t:=(0,5))
    (children:=[(3,1),(1,1),(2,0),(3,0),(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_20 room, thincorner0Node106_21 room, thincorner0Node106_22 room, thincorner0Node106_23 room, thincorner0Node106_24 room, True.intro⟩

private theorem thincorner0Node106_26 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (0,5)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,5⟩)
      room (by decide) (by decide) (fun _ g=>seat93_190 g))

private theorem thincorner0Node106_27 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (0,5)) (tr 0 (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-2,3,5⟩)
      room (by decide) (by decide) (fun _ g=>seat93_188 g))

private theorem thincorner0Node106_28 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (1,1)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(0,5))
    (children:=[(2,1),(1,0),(2,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_25 room, thincorner0Node106_26 room, thincorner0Node106_27 room, True.intro⟩

private theorem thincorner0Node106_29 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,3)) (tr 0 (1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-1,2,4⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_795 g))

private theorem thincorner0Node106_30 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  apply cornerMove106 (k:=6) (u:=(1,3)) (t:=(3,3))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_29 room, True.intro⟩

private theorem thincorner0Node106_31 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 4 (tr 0 (2,3)) (tr 0 (0,2)) (tr 0 (2,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=2) (m:=true) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_3285 g))

private theorem thincorner0Node106_32 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 5 (tr 0 (1,3)) (tr 0 (0,2)) (tr 0 (1,0)) := by
  apply cornerMove106 (k:=4) (u:=(2,3)) (t:=(0,2))
    (children:=[(2,1)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_31 room, True.intro⟩

private theorem thincorner0Node106_33 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 6 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  apply cornerMove106 (k:=5) (u:=(1,3)) (t:=(0,2))
    (children:=[(1,0)]) room (by decide) (by decide)
  exact ⟨thincorner0Node106_32 room, True.intro⟩

theorem thinReady106_C0_1_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,0)) ∧
      After n 6 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  refine ⟨thincorner0Node106_3 room,?_⟩
  apply cornerAfter106 (children:=[(0,1),(1,1)]) room (by decide)
  exact ⟨thincorner0Node106_5 room, thincorner0Node106_11 room, True.intro⟩

theorem thinReady106_C0_1_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,1)) ∧
      After n 6 (tr 0 (0,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  refine ⟨thincorner0Node106_13 room,?_⟩
  apply cornerAfter106 (children:=[(1,1),(0,0)]) room (by decide)
  exact ⟨thincorner0Node106_11 room, thincorner0Node106_14 room, True.intro⟩

theorem thinReady106_C0_2_0 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,0)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,0)) := by
  refine ⟨thincorner0Node106_17 room,?_⟩
  apply cornerAfter106 (children:=[(0,1),(1,1)]) room (by decide)
  exact ⟨thincorner0Node106_19 room, thincorner0Node106_28 room, True.intro⟩

theorem thinReady106_C0_2_1 {n : ℕ} (room : Room91 n 0 ⟨0,11,8⟩) :
    Win n 7 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,1)) ∧
      After n 6 (tr 0 (1,3)) (tr 0 (3,2)) (tr 0 (0,1)) := by
  refine ⟨thincorner0Node106_30 room,?_⟩
  apply cornerAfter106 (children:=[(1,1),(0,0)]) room (by decide)
  exact ⟨thincorner0Node106_28 room, thincorner0Node106_33 room, True.intro⟩

#print axioms thinReady106_C0_1_0
#print axioms thinReady106_C0_1_1
#print axioms thinReady106_C0_2_0
#print axioms thinReady106_C0_2_1
end OMA.S_oeis_a225551.SolUpper106
