import U91Base
import U91Graph01
import U91Graph22
import U91HighGraph01
import U91HighGraph02
import U91HighGraph10
import U91HighGraph12
import U91HighGraph16
import U92Plan07
import U93Rows0300
import U96Foot0400

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem thinshoreNode106_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thinshoreNode106_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=false) (c:=⟨-3,4,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1219 g))

private theorem thinshoreNode106_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thinshoreNode106_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_188 g))

private theorem thinshoreNode106_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=false) (c:=⟨-3,4,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1220 g))

private theorem thinshoreNode106_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (-1,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thinshoreNode106_6 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thinshoreNode106_7 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (0,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_200 g))

private theorem thinshoreNode106_8 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (0,3)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-4,2,8⟩)
      room (by decide) (by decide) (fun _ g=>seat93_203 g))

private theorem thinshoreNode106_9 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (0,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_211 g))

private theorem thinshoreNode106_10 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (0,3)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_199 g))

private theorem thinshoreNode106_11 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (0,3)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=-1) (m:=true) (c:=⟨-4,3,3⟩)
      room (by decide) (by decide) (fun _ g=>seat96_45 g))

private theorem thinshoreNode106_12 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (0,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_211 g))

private theorem thinshoreNode106_13 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (0,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_200 g))

private theorem thinshoreNode106_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (1,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

private theorem thinshoreNode106_15 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 5 (tr a (1,3)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-4,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1084 g))

private theorem thinshoreNode106_16 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 5 (tr a (1,3)) (tr a (-1,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-2) (m:=true) (c:=⟨-4,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat91_2223 g))

private theorem thinshoreNode106_17 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (1,3)) (tr a (3,2)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=5) (u:=(1,3)) (t:=(-1,2))
    (children:=[(0,0),(-2,0)]) room (by decide) (by decide)
  exact ⟨thinshoreNode106_15 room, thinshoreNode106_16 room, True.intro⟩

private theorem thinshoreNode106_18 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (1,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thinshoreNode106_19 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (1,3)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g=>seat93_3285 g))

private theorem thinshoreNode106_20 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 5 (tr a (1,3)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1657 g))

private theorem thinshoreNode106_21 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 5 (tr a (1,3)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-3,3,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1221 g))

private theorem thinshoreNode106_22 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 5 (tr a (1,3)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=-2) (m:=true) (c:=⟨-3,1,3⟩)
      room (by decide) (by decide) (fun _ g=>highSeat91_1658 g))

private theorem thinshoreNode106_23 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (1,3)) (tr a (3,2)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=5) (u:=(1,3)) (t:=(-3,2))
    (children:=[(0,1),(0,0),(-2,0)]) room (by decide) (by decide)
  exact ⟨thinshoreNode106_20 room, thinshoreNode106_21 room, thinshoreNode106_22 room, True.intro⟩

private theorem thinshoreNode106_24 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (1,3)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-5,2,6⟩)
      room (by decide) (by decide) (fun _ g=>seat92_748 g))

private theorem thinshoreNode106_25 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 6 (tr a (1,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,2,7⟩)
      room (by decide) (by decide) (fun _ g=>seat92_747 g))

theorem thinReady106_S_0_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) ∧
      After n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  refine ⟨thinshoreNode106_0 room,?_⟩
  apply checkedAfter91 (children:=[(-1,0),(0,1),(1,1),(-1,1)]) room (by decide)
  exact ⟨thinshoreNode106_1 room, thinshoreNode106_2 room, thinshoreNode106_3 room, thinshoreNode106_4 room, True.intro⟩

theorem thinReady106_S_0_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (-1,3)) (tr a (3,2)) (tr a (0,1)) ∧
      After n 6 (tr a (-1,3)) (tr a (3,2)) (tr a (0,1)) := by
  refine ⟨thinshoreNode106_5 room,?_⟩
  apply checkedAfter91 (children:=[(1,1),(-1,1),(0,0),(-1,0)]) room (by decide)
  exact ⟨thinshoreNode106_3 room, thinshoreNode106_4 room, thinshoreNode106_6 room, thinshoreNode106_1 room, True.intro⟩

theorem thinReady106_S_1_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (0,3)) (tr a (3,2)) (tr a (0,0)) ∧
      After n 6 (tr a (0,3)) (tr a (3,2)) (tr a (0,0)) := by
  refine ⟨thinshoreNode106_7 room,?_⟩
  apply checkedAfter91 (children:=[(-1,0),(0,1),(1,1),(-1,1)]) room (by decide)
  exact ⟨thinshoreNode106_8 room, thinshoreNode106_9 room, thinshoreNode106_10 room, thinshoreNode106_11 room, True.intro⟩

theorem thinReady106_S_1_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (0,3)) (tr a (3,2)) (tr a (0,1)) ∧
      After n 6 (tr a (0,3)) (tr a (3,2)) (tr a (0,1)) := by
  refine ⟨thinshoreNode106_12 room,?_⟩
  apply checkedAfter91 (children:=[(1,1),(-1,1),(0,0),(-1,0)]) room (by decide)
  exact ⟨thinshoreNode106_10 room, thinshoreNode106_11 room, thinshoreNode106_13 room, thinshoreNode106_8 room, True.intro⟩

theorem thinReady106_S_2_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (1,3)) (tr a (3,2)) (tr a (0,0)) ∧
      After n 6 (tr a (1,3)) (tr a (3,2)) (tr a (0,0)) := by
  refine ⟨thinshoreNode106_14 room,?_⟩
  apply checkedAfter91 (children:=[(-1,0),(0,1),(1,1),(-1,1)]) room (by decide)
  exact ⟨thinshoreNode106_17 room, thinshoreNode106_18 room, thinshoreNode106_19 room, thinshoreNode106_23 room, True.intro⟩

theorem thinReady106_S_2_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,8⟩) :
    Win n 7 (tr a (1,3)) (tr a (3,2)) (tr a (0,1)) ∧
      After n 6 (tr a (1,3)) (tr a (3,2)) (tr a (0,1)) := by
  refine ⟨thinshoreNode106_24 room,?_⟩
  apply checkedAfter91 (children:=[(1,1),(-1,1),(0,0),(-1,0)]) room (by decide)
  exact ⟨thinshoreNode106_19 room, thinshoreNode106_23 room, thinshoreNode106_25 room, thinshoreNode106_17 room, True.intro⟩

#print axioms thinReady106_S_0_0
#print axioms thinReady106_S_0_1
#print axioms thinReady106_S_1_0
#print axioms thinReady106_S_1_1
#print axioms thinReady106_S_2_0
#print axioms thinReady106_S_2_1
end OMA.S_oeis_a225551.SolUpper106
