import U92Plan00
import U92Plan01
import U92Plan02
import U92Plan03
import U92Plan04
import U92Plan07
import U92Plan08
import U93Rows0800
import U93Rows1000
import U93Rows1002
import U93Rows1100
import U93Rows1103
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U93Rows1400
import U93Rows1401
import U94Feet1000
import U94Feet1100
import U94Feet1200
import U94Feet1300
import U95Root
import U96Data
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Foot1102
import U96Foot1200
import U96Foot1201
import U96Foot1202
import U96Foot1300
import U96Foot1301
import U96Foot1400
import U96Foot1500
import U96Foot1600
import U96Foot1700

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem berthMate96_0 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_0.hull) :
    Win n berth96_0.clock (add45 (x,4) berth96_0.w)
      (add45 (x,4) berth96_0.q) (x,4) := by
  simpa [berth96_0,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2106 fit))

theorem berthMate96_1 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_1.hull) :
    Win n berth96_1.clock (add45 (x,4) berth96_1.w)
      (add45 (x,4) berth96_1.q) (x,4) := by
  simpa [berth96_1,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2136 fit))

theorem berthMate96_2 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_2.hull) :
    Win n berth96_2.clock (add45 (x,4) berth96_2.w)
      (add45 (x,4) berth96_2.q) (x,4) := by
  simpa [berth96_2,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2106 fit))

theorem berthMate96_3 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_3.hull) :
    Win n berth96_3.clock (add45 (x,4) berth96_3.w)
      (add45 (x,4) berth96_3.q) (x,4) := by
  simpa [berth96_3,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2136 fit))

theorem berthMate96_4 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_4.hull) :
    Win n berth96_4.clock (add45 (x,4) berth96_4.w)
      (add45 (x,4) berth96_4.q) (x,4) := by
  simpa [berth96_4,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1173 fit))

theorem berthMate96_5 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_5.hull) :
    Win n berth96_5.clock (add45 (x,4) berth96_5.w)
      (add45 (x,4) berth96_5.q) (x,4) := by
  simpa [berth96_5,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1887 fit))

theorem berthMate96_6 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_6.hull) :
    Win n berth96_6.clock (add45 (x,4) berth96_6.w)
      (add45 (x,4) berth96_6.q) (x,4) := by
  simpa [berth96_6,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1173 fit))

theorem berthMate96_7 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_7.hull) :
    Win n berth96_7.clock (add45 (x,4) berth96_7.w)
      (add45 (x,4) berth96_7.q) (x,4) := by
  simpa [berth96_7,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1887 fit))

theorem berthMate96_8 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_8.hull) :
    Win n berth96_8.clock (add45 (x,4) berth96_8.w)
      (add45 (x,4) berth96_8.q) (x,4) := by
  simpa [berth96_8,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1042 fit))

theorem berthMate96_9 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_9.hull) :
    Win n berth96_9.clock (add45 (x,4) berth96_9.w)
      (add45 (x,4) berth96_9.q) (x,4) := by
  simpa [berth96_9,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1140 fit))

theorem berthMate96_10 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_10.hull) :
    Win n berth96_10.clock (add45 (x,4) berth96_10.w)
      (add45 (x,4) berth96_10.q) (x,4) := by
  simpa [berth96_10,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1042 fit))

theorem berthMate96_11 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_11.hull) :
    Win n berth96_11.clock (add45 (x,4) berth96_11.w)
      (add45 (x,4) berth96_11.q) (x,4) := by
  simpa [berth96_11,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1140 fit))

theorem berthMate96_12 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_12.hull) :
    Win n berth96_12.clock (add45 (x,4) berth96_12.w)
      (add45 (x,4) berth96_12.q) (x,4) := by
  simpa [berth96_12,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2257 fit))

theorem berthMate96_13 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_13.hull) :
    Win n berth96_13.clock (add45 (x,4) berth96_13.w)
      (add45 (x,4) berth96_13.q) (x,4) := by
  simpa [berth96_13,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2260 fit))

theorem berthMate96_14 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_14.hull) :
    Win n berth96_14.clock (add45 (x,4) berth96_14.w)
      (add45 (x,4) berth96_14.q) (x,4) := by
  simpa [berth96_14,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2257 fit))

theorem berthMate96_15 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_15.hull) :
    Win n berth96_15.clock (add45 (x,4) berth96_15.w)
      (add45 (x,4) berth96_15.q) (x,4) := by
  simpa [berth96_15,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2260 fit))

theorem berthMate96_16 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_16.hull) :
    Win n berth96_16.clock (add45 (x,4) berth96_16.w)
      (add45 (x,4) berth96_16.q) (x,4) := by
  simpa [berth96_16,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1681 fit))

theorem berthMate96_17 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_17.hull) :
    Win n berth96_17.clock (add45 (x,4) berth96_17.w)
      (add45 (x,4) berth96_17.q) (x,4) := by
  simpa [berth96_17,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1681 fit))

theorem berthMate96_18 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_18.hull) :
    Win n berth96_18.clock (add45 (x,4) berth96_18.w)
      (add45 (x,4) berth96_18.q) (x,4) := by
  simpa [berth96_18,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1214 fit))

theorem berthMate96_19 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_19.hull) :
    Win n berth96_19.clock (add45 (x,4) berth96_19.w)
      (add45 (x,4) berth96_19.q) (x,4) := by
  simpa [berth96_19,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4818 fit))

theorem berthMate96_20 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_20.hull) :
    Win n berth96_20.clock (add45 (x,4) berth96_20.w)
      (add45 (x,4) berth96_20.q) (x,4) := by
  simpa [berth96_20,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1214 fit))

theorem berthMate96_21 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_21.hull) :
    Win n berth96_21.clock (add45 (x,4) berth96_21.w)
      (add45 (x,4) berth96_21.q) (x,4) := by
  simpa [berth96_21,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4818 fit))

theorem berthMate96_22 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_22.hull) :
    Win n berth96_22.clock (add45 (x,4) berth96_22.w)
      (add45 (x,4) berth96_22.q) (x,4) := by
  simpa [berth96_22,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1605 fit))

theorem berthMate96_23 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_23.hull) :
    Win n berth96_23.clock (add45 (x,4) berth96_23.w)
      (add45 (x,4) berth96_23.q) (x,4) := by
  simpa [berth96_23,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1607 fit))

theorem berthMate96_24 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_24.hull) :
    Win n berth96_24.clock (add45 (x,4) berth96_24.w)
      (add45 (x,4) berth96_24.q) (x,4) := by
  simpa [berth96_24,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1605 fit))

theorem berthMate96_25 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_25.hull) :
    Win n berth96_25.clock (add45 (x,4) berth96_25.w)
      (add45 (x,4) berth96_25.q) (x,4) := by
  simpa [berth96_25,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1607 fit))

theorem berthMate96_26 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_26.hull) :
    Win n berth96_26.clock (add45 (x,4) berth96_26.w)
      (add45 (x,4) berth96_26.q) (x,4) := by
  simpa [berth96_26,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_778 fit))

theorem berthMate96_27 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_27.hull) :
    Win n berth96_27.clock (add45 (x,4) berth96_27.w)
      (add45 (x,4) berth96_27.q) (x,4) := by
  simpa [berth96_27,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_778 fit))

theorem berthMate96_28 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_28.hull) :
    Win n berth96_28.clock (add45 (x,4) berth96_28.w)
      (add45 (x,4) berth96_28.q) (x,4) := by
  simpa [berth96_28,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2804 fit))

theorem berthMate96_29 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_29.hull) :
    Win n berth96_29.clock (add45 (x,4) berth96_29.w)
      (add45 (x,4) berth96_29.q) (x,4) := by
  simpa [berth96_29,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2823 fit))

theorem berthMate96_30 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_30.hull) :
    Win n berth96_30.clock (add45 (x,4) berth96_30.w)
      (add45 (x,4) berth96_30.q) (x,4) := by
  simpa [berth96_30,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2804 fit))

theorem berthMate96_31 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_31.hull) :
    Win n berth96_31.clock (add45 (x,4) berth96_31.w)
      (add45 (x,4) berth96_31.q) (x,4) := by
  simpa [berth96_31,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2823 fit))

theorem berthMate96_32 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_32.hull) :
    Win n berth96_32.clock (add45 (x,4) berth96_32.w)
      (add45 (x,4) berth96_32.q) (x,4) := by
  simpa [berth96_32,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1242 fit))

theorem berthMate96_33 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_33.hull) :
    Win n berth96_33.clock (add45 (x,4) berth96_33.w)
      (add45 (x,4) berth96_33.q) (x,4) := by
  simpa [berth96_33,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1160 fit))

theorem berthMate96_34 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_34.hull) :
    Win n berth96_34.clock (add45 (x,4) berth96_34.w)
      (add45 (x,4) berth96_34.q) (x,4) := by
  simpa [berth96_34,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1242 fit))

theorem berthMate96_35 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_35.hull) :
    Win n berth96_35.clock (add45 (x,4) berth96_35.w)
      (add45 (x,4) berth96_35.q) (x,4) := by
  simpa [berth96_35,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1160 fit))

theorem berthMate96_36 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_36.hull) :
    Win n berth96_36.clock (add45 (x,4) berth96_36.w)
      (add45 (x,4) berth96_36.q) (x,4) := by
  simpa [berth96_36,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_224 fit))

theorem berthMate96_37 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_37.hull) :
    Win n berth96_37.clock (add45 (x,4) berth96_37.w)
      (add45 (x,4) berth96_37.q) (x,4) := by
  simpa [berth96_37,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_231 fit))

theorem berthMate96_38 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_38.hull) :
    Win n berth96_38.clock (add45 (x,4) berth96_38.w)
      (add45 (x,4) berth96_38.q) (x,4) := by
  simpa [berth96_38,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_224 fit))

theorem berthMate96_39 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_39.hull) :
    Win n berth96_39.clock (add45 (x,4) berth96_39.w)
      (add45 (x,4) berth96_39.q) (x,4) := by
  simpa [berth96_39,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_231 fit))

theorem berthMate96_40 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_40.hull) :
    Win n berth96_40.clock (add45 (x,4) berth96_40.w)
      (add45 (x,4) berth96_40.q) (x,4) := by
  simpa [berth96_40,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_779 fit))

theorem berthMate96_41 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_41.hull) :
    Win n berth96_41.clock (add45 (x,4) berth96_41.w)
      (add45 (x,4) berth96_41.q) (x,4) := by
  simpa [berth96_41,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_777 fit))

theorem berthMate96_42 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_42.hull) :
    Win n berth96_42.clock (add45 (x,4) berth96_42.w)
      (add45 (x,4) berth96_42.q) (x,4) := by
  simpa [berth96_42,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_779 fit))

theorem berthMate96_43 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_43.hull) :
    Win n berth96_43.clock (add45 (x,4) berth96_43.w)
      (add45 (x,4) berth96_43.q) (x,4) := by
  simpa [berth96_43,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_777 fit))

theorem berthMate96_44 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_44.hull) :
    Win n berth96_44.clock (add45 (x,4) berth96_44.w)
      (add45 (x,4) berth96_44.q) (x,4) := by
  simpa [berth96_44,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_463 fit))

theorem berthMate96_45 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_45.hull) :
    Win n berth96_45.clock (add45 (x,4) berth96_45.w)
      (add45 (x,4) berth96_45.q) (x,4) := by
  simpa [berth96_45,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_463 fit))

theorem berthMate96_46 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_46.hull) :
    Win n berth96_46.clock (add45 (x,4) berth96_46.w)
      (add45 (x,4) berth96_46.q) (x,4) := by
  simpa [berth96_46,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1079 fit))

theorem berthMate96_47 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_47.hull) :
    Win n berth96_47.clock (add45 (x,4) berth96_47.w)
      (add45 (x,4) berth96_47.q) (x,4) := by
  simpa [berth96_47,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1086 fit))

theorem berthMate96_48 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_48.hull) :
    Win n berth96_48.clock (add45 (x,4) berth96_48.w)
      (add45 (x,4) berth96_48.q) (x,4) := by
  simpa [berth96_48,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1079 fit))

theorem berthMate96_49 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_49.hull) :
    Win n berth96_49.clock (add45 (x,4) berth96_49.w)
      (add45 (x,4) berth96_49.q) (x,4) := by
  simpa [berth96_49,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1086 fit))

theorem berthMate96_50 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_50.hull) :
    Win n berth96_50.clock (add45 (x,4) berth96_50.w)
      (add45 (x,4) berth96_50.q) (x,4) := by
  simpa [berth96_50,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_514 fit))

theorem berthMate96_51 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_51.hull) :
    Win n berth96_51.clock (add45 (x,4) berth96_51.w)
      (add45 (x,4) berth96_51.q) (x,4) := by
  simpa [berth96_51,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1669 fit))

theorem berthMate96_52 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_52.hull) :
    Win n berth96_52.clock (add45 (x,4) berth96_52.w)
      (add45 (x,4) berth96_52.q) (x,4) := by
  simpa [berth96_52,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_514 fit))

theorem berthMate96_53 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_53.hull) :
    Win n berth96_53.clock (add45 (x,4) berth96_53.w)
      (add45 (x,4) berth96_53.q) (x,4) := by
  simpa [berth96_53,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1669 fit))

theorem berthMate96_54 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_54.hull) :
    Win n berth96_54.clock (add45 (x,4) berth96_54.w)
      (add45 (x,4) berth96_54.q) (x,4) := by
  simpa [berth96_54,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3107 fit))

theorem berthMate96_55 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_55.hull) :
    Win n berth96_55.clock (add45 (x,4) berth96_55.w)
      (add45 (x,4) berth96_55.q) (x,4) := by
  simpa [berth96_55,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_900 fit))

theorem berthMate96_56 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_56.hull) :
    Win n berth96_56.clock (add45 (x,4) berth96_56.w)
      (add45 (x,4) berth96_56.q) (x,4) := by
  simpa [berth96_56,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3107 fit))

theorem berthMate96_57 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_57.hull) :
    Win n berth96_57.clock (add45 (x,4) berth96_57.w)
      (add45 (x,4) berth96_57.q) (x,4) := by
  simpa [berth96_57,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_900 fit))

theorem berthMate96_58 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_58.hull) :
    Win n berth96_58.clock (add45 (x,4) berth96_58.w)
      (add45 (x,4) berth96_58.q) (x,4) := by
  simpa [berth96_58,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_678 fit))

theorem berthMate96_59 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_59.hull) :
    Win n berth96_59.clock (add45 (x,4) berth96_59.w)
      (add45 (x,4) berth96_59.q) (x,4) := by
  simpa [berth96_59,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1054 fit))

theorem berthMate96_60 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_60.hull) :
    Win n berth96_60.clock (add45 (x,4) berth96_60.w)
      (add45 (x,4) berth96_60.q) (x,4) := by
  simpa [berth96_60,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1081 fit))

theorem berthMate96_61 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_61.hull) :
    Win n berth96_61.clock (add45 (x,4) berth96_61.w)
      (add45 (x,4) berth96_61.q) (x,4) := by
  simpa [berth96_61,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_678 fit))

theorem berthMate96_62 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_62.hull) :
    Win n berth96_62.clock (add45 (x,4) berth96_62.w)
      (add45 (x,4) berth96_62.q) (x,4) := by
  simpa [berth96_62,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1054 fit))

theorem berthMate96_63 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_63.hull) :
    Win n berth96_63.clock (add45 (x,4) berth96_63.w)
      (add45 (x,4) berth96_63.q) (x,4) := by
  simpa [berth96_63,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1081 fit))

theorem berthMate96_64 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_64.hull) :
    Win n berth96_64.clock (add45 (x,4) berth96_64.w)
      (add45 (x,4) berth96_64.q) (x,4) := by
  simpa [berth96_64,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_480 fit))

theorem berthMate96_65 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_65.hull) :
    Win n berth96_65.clock (add45 (x,4) berth96_65.w)
      (add45 (x,4) berth96_65.q) (x,4) := by
  simpa [berth96_65,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_480 fit))

theorem berthMate96_66 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_66.hull) :
    Win n berth96_66.clock (add45 (x,4) berth96_66.w)
      (add45 (x,4) berth96_66.q) (x,4) := by
  simpa [berth96_66,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_511 fit))

theorem berthMate96_67 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_67.hull) :
    Win n berth96_67.clock (add45 (x,4) berth96_67.w)
      (add45 (x,4) berth96_67.q) (x,4) := by
  simpa [berth96_67,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_511 fit))

theorem berthMate96_68 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_68.hull) :
    Win n berth96_68.clock (add45 (x,4) berth96_68.w)
      (add45 (x,4) berth96_68.q) (x,4) := by
  simpa [berth96_68,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_803 fit))

theorem berthMate96_69 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_69.hull) :
    Win n berth96_69.clock (add45 (x,4) berth96_69.w)
      (add45 (x,4) berth96_69.q) (x,4) := by
  simpa [berth96_69,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_803 fit))

theorem berthMate96_70 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_70.hull) :
    Win n berth96_70.clock (add45 (x,4) berth96_70.w)
      (add45 (x,4) berth96_70.q) (x,4) := by
  simpa [berth96_70,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2109 fit))

theorem berthMate96_71 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_71.hull) :
    Win n berth96_71.clock (add45 (x,4) berth96_71.w)
      (add45 (x,4) berth96_71.q) (x,4) := by
  simpa [berth96_71,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2109 fit))

theorem berthMate96_72 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_72.hull) :
    Win n berth96_72.clock (add45 (x,4) berth96_72.w)
      (add45 (x,4) berth96_72.q) (x,4) := by
  simpa [berth96_72,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2116 fit))

theorem berthMate96_73 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_73.hull) :
    Win n berth96_73.clock (add45 (x,4) berth96_73.w)
      (add45 (x,4) berth96_73.q) (x,4) := by
  simpa [berth96_73,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2116 fit))

theorem berthMate96_74 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_74.hull) :
    Win n berth96_74.clock (add45 (x,4) berth96_74.w)
      (add45 (x,4) berth96_74.q) (x,4) := by
  simpa [berth96_74,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_58 fit))

theorem berthMate96_75 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_75.hull) :
    Win n berth96_75.clock (add45 (x,4) berth96_75.w)
      (add45 (x,4) berth96_75.q) (x,4) := by
  simpa [berth96_75,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_58 fit))

theorem berthMate96_76 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_76.hull) :
    Win n berth96_76.clock (add45 (x,4) berth96_76.w)
      (add45 (x,4) berth96_76.q) (x,4) := by
  simpa [berth96_76,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_554 fit))

theorem berthMate96_77 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_77.hull) :
    Win n berth96_77.clock (add45 (x,4) berth96_77.w)
      (add45 (x,4) berth96_77.q) (x,4) := by
  simpa [berth96_77,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_554 fit))

theorem berthMate96_78 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_78.hull) :
    Win n berth96_78.clock (add45 (x,4) berth96_78.w)
      (add45 (x,4) berth96_78.q) (x,4) := by
  simpa [berth96_78,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_497 fit))

theorem berthMate96_79 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_79.hull) :
    Win n berth96_79.clock (add45 (x,4) berth96_79.w)
      (add45 (x,4) berth96_79.q) (x,4) := by
  simpa [berth96_79,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_279 fit))

theorem berthMate96_80 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_80.hull) :
    Win n berth96_80.clock (add45 (x,4) berth96_80.w)
      (add45 (x,4) berth96_80.q) (x,4) := by
  simpa [berth96_80,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_497 fit))

theorem berthMate96_81 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_81.hull) :
    Win n berth96_81.clock (add45 (x,4) berth96_81.w)
      (add45 (x,4) berth96_81.q) (x,4) := by
  simpa [berth96_81,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_279 fit))

theorem berthMate96_82 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_82.hull) :
    Win n berth96_82.clock (add45 (x,4) berth96_82.w)
      (add45 (x,4) berth96_82.q) (x,4) := by
  simpa [berth96_82,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_464 fit))

theorem berthMate96_83 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_83.hull) :
    Win n berth96_83.clock (add45 (x,4) berth96_83.w)
      (add45 (x,4) berth96_83.q) (x,4) := by
  simpa [berth96_83,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_314 fit))

theorem berthMate96_84 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_84.hull) :
    Win n berth96_84.clock (add45 (x,4) berth96_84.w)
      (add45 (x,4) berth96_84.q) (x,4) := by
  simpa [berth96_84,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_464 fit))

theorem berthMate96_85 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_85.hull) :
    Win n berth96_85.clock (add45 (x,4) berth96_85.w)
      (add45 (x,4) berth96_85.q) (x,4) := by
  simpa [berth96_85,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_314 fit))

theorem berthMate96_86 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_86.hull) :
    Win n berth96_86.clock (add45 (x,4) berth96_86.w)
      (add45 (x,4) berth96_86.q) (x,4) := by
  simpa [berth96_86,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1426 fit))

theorem berthMate96_87 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_87.hull) :
    Win n berth96_87.clock (add45 (x,4) berth96_87.w)
      (add45 (x,4) berth96_87.q) (x,4) := by
  simpa [berth96_87,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_487 fit))

theorem berthMate96_88 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_88.hull) :
    Win n berth96_88.clock (add45 (x,4) berth96_88.w)
      (add45 (x,4) berth96_88.q) (x,4) := by
  simpa [berth96_88,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1426 fit))

theorem berthMate96_89 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_89.hull) :
    Win n berth96_89.clock (add45 (x,4) berth96_89.w)
      (add45 (x,4) berth96_89.q) (x,4) := by
  simpa [berth96_89,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_487 fit))

theorem berthMate96_90 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_90.hull) :
    Win n berth96_90.clock (add45 (x,4) berth96_90.w)
      (add45 (x,4) berth96_90.q) (x,4) := by
  simpa [berth96_90,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1657 fit))

theorem berthMate96_91 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_91.hull) :
    Win n berth96_91.clock (add45 (x,4) berth96_91.w)
      (add45 (x,4) berth96_91.q) (x,4) := by
  simpa [berth96_91,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1656 fit))

theorem berthMate96_92 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_92.hull) :
    Win n berth96_92.clock (add45 (x,4) berth96_92.w)
      (add45 (x,4) berth96_92.q) (x,4) := by
  simpa [berth96_92,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1657 fit))

theorem berthMate96_93 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_93.hull) :
    Win n berth96_93.clock (add45 (x,4) berth96_93.w)
      (add45 (x,4) berth96_93.q) (x,4) := by
  simpa [berth96_93,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1656 fit))

theorem berthMate96_94 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_94.hull) :
    Win n berth96_94.clock (add45 (x,4) berth96_94.w)
      (add45 (x,4) berth96_94.q) (x,4) := by
  simpa [berth96_94,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1042 fit))

theorem berthMate96_95 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_95.hull) :
    Win n berth96_95.clock (add45 (x,4) berth96_95.w)
      (add45 (x,4) berth96_95.q) (x,4) := by
  simpa [berth96_95,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1459 fit))

theorem berthMate96_96 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_96.hull) :
    Win n berth96_96.clock (add45 (x,4) berth96_96.w)
      (add45 (x,4) berth96_96.q) (x,4) := by
  simpa [berth96_96,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1042 fit))

theorem berthMate96_97 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_97.hull) :
    Win n berth96_97.clock (add45 (x,4) berth96_97.w)
      (add45 (x,4) berth96_97.q) (x,4) := by
  simpa [berth96_97,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1459 fit))

theorem berthMate96_98 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_98.hull) :
    Win n berth96_98.clock (add45 (x,4) berth96_98.w)
      (add45 (x,4) berth96_98.q) (x,4) := by
  simpa [berth96_98,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1049 fit))

theorem berthMate96_99 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_99.hull) :
    Win n berth96_99.clock (add45 (x,4) berth96_99.w)
      (add45 (x,4) berth96_99.q) (x,4) := by
  simpa [berth96_99,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1082 fit))

theorem berthMate96_100 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_100.hull) :
    Win n berth96_100.clock (add45 (x,4) berth96_100.w)
      (add45 (x,4) berth96_100.q) (x,4) := by
  simpa [berth96_100,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1049 fit))

theorem berthMate96_101 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_101.hull) :
    Win n berth96_101.clock (add45 (x,4) berth96_101.w)
      (add45 (x,4) berth96_101.q) (x,4) := by
  simpa [berth96_101,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1082 fit))

theorem berthMate96_102 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_102.hull) :
    Win n berth96_102.clock (add45 (x,4) berth96_102.w)
      (add45 (x,4) berth96_102.q) (x,4) := by
  simpa [berth96_102,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2113 fit))

theorem berthMate96_103 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_103.hull) :
    Win n berth96_103.clock (add45 (x,4) berth96_103.w)
      (add45 (x,4) berth96_103.q) (x,4) := by
  simpa [berth96_103,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2037 fit))

theorem berthMate96_104 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_104.hull) :
    Win n berth96_104.clock (add45 (x,4) berth96_104.w)
      (add45 (x,4) berth96_104.q) (x,4) := by
  simpa [berth96_104,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2038 fit))

theorem berthMate96_105 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_105.hull) :
    Win n berth96_105.clock (add45 (x,4) berth96_105.w)
      (add45 (x,4) berth96_105.q) (x,4) := by
  simpa [berth96_105,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2113 fit))

theorem berthMate96_106 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_106.hull) :
    Win n berth96_106.clock (add45 (x,4) berth96_106.w)
      (add45 (x,4) berth96_106.q) (x,4) := by
  simpa [berth96_106,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2037 fit))

theorem berthMate96_107 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_107.hull) :
    Win n berth96_107.clock (add45 (x,4) berth96_107.w)
      (add45 (x,4) berth96_107.q) (x,4) := by
  simpa [berth96_107,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2038 fit))

theorem berthMate96_108 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_108.hull) :
    Win n berth96_108.clock (add45 (x,4) berth96_108.w)
      (add45 (x,4) berth96_108.q) (x,4) := by
  simpa [berth96_108,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_827 fit))

theorem berthMate96_109 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_109.hull) :
    Win n berth96_109.clock (add45 (x,4) berth96_109.w)
      (add45 (x,4) berth96_109.q) (x,4) := by
  simpa [berth96_109,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_827 fit))

theorem berthMate96_110 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_110.hull) :
    Win n berth96_110.clock (add45 (x,4) berth96_110.w)
      (add45 (x,4) berth96_110.q) (x,4) := by
  simpa [berth96_110,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2831 fit))

theorem berthMate96_111 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_111.hull) :
    Win n berth96_111.clock (add45 (x,4) berth96_111.w)
      (add45 (x,4) berth96_111.q) (x,4) := by
  simpa [berth96_111,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1137 fit))

theorem berthMate96_112 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_112.hull) :
    Win n berth96_112.clock (add45 (x,4) berth96_112.w)
      (add45 (x,4) berth96_112.q) (x,4) := by
  simpa [berth96_112,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2831 fit))

theorem berthMate96_113 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_113.hull) :
    Win n berth96_113.clock (add45 (x,4) berth96_113.w)
      (add45 (x,4) berth96_113.q) (x,4) := by
  simpa [berth96_113,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1137 fit))

theorem berthMate96_114 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_114.hull) :
    Win n berth96_114.clock (add45 (x,4) berth96_114.w)
      (add45 (x,4) berth96_114.q) (x,4) := by
  simpa [berth96_114,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_303 fit))

theorem berthMate96_115 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_115.hull) :
    Win n berth96_115.clock (add45 (x,4) berth96_115.w)
      (add45 (x,4) berth96_115.q) (x,4) := by
  simpa [berth96_115,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_303 fit))

theorem berthMate96_116 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_116.hull) :
    Win n berth96_116.clock (add45 (x,4) berth96_116.w)
      (add45 (x,4) berth96_116.q) (x,4) := by
  simpa [berth96_116,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_211 fit))

theorem berthMate96_117 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_117.hull) :
    Win n berth96_117.clock (add45 (x,4) berth96_117.w)
      (add45 (x,4) berth96_117.q) (x,4) := by
  simpa [berth96_117,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_667 fit))

theorem berthMate96_118 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_118.hull) :
    Win n berth96_118.clock (add45 (x,4) berth96_118.w)
      (add45 (x,4) berth96_118.q) (x,4) := by
  simpa [berth96_118,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_211 fit))

theorem berthMate96_119 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_119.hull) :
    Win n berth96_119.clock (add45 (x,4) berth96_119.w)
      (add45 (x,4) berth96_119.q) (x,4) := by
  simpa [berth96_119,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_667 fit))

theorem berthMate96_120 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_120.hull) :
    Win n berth96_120.clock (add45 (x,4) berth96_120.w)
      (add45 (x,4) berth96_120.q) (x,4) := by
  simpa [berth96_120,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1055 fit))

theorem berthMate96_121 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_121.hull) :
    Win n berth96_121.clock (add45 (x,4) berth96_121.w)
      (add45 (x,4) berth96_121.q) (x,4) := by
  simpa [berth96_121,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_250 fit))

theorem berthMate96_122 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_122.hull) :
    Win n berth96_122.clock (add45 (x,4) berth96_122.w)
      (add45 (x,4) berth96_122.q) (x,4) := by
  simpa [berth96_122,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_268 fit))

theorem berthMate96_123 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_123.hull) :
    Win n berth96_123.clock (add45 (x,4) berth96_123.w)
      (add45 (x,4) berth96_123.q) (x,4) := by
  simpa [berth96_123,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1055 fit))

theorem berthMate96_124 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_124.hull) :
    Win n berth96_124.clock (add45 (x,4) berth96_124.w)
      (add45 (x,4) berth96_124.q) (x,4) := by
  simpa [berth96_124,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_250 fit))

theorem berthMate96_125 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_125.hull) :
    Win n berth96_125.clock (add45 (x,4) berth96_125.w)
      (add45 (x,4) berth96_125.q) (x,4) := by
  simpa [berth96_125,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_268 fit))

theorem berthMate96_126 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_126.hull) :
    Win n berth96_126.clock (add45 (x,4) berth96_126.w)
      (add45 (x,4) berth96_126.q) (x,4) := by
  simpa [berth96_126,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1540 fit))

theorem berthMate96_127 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_127.hull) :
    Win n berth96_127.clock (add45 (x,4) berth96_127.w)
      (add45 (x,4) berth96_127.q) (x,4) := by
  simpa [berth96_127,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1510 fit))

theorem berthMate96_128 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_128.hull) :
    Win n berth96_128.clock (add45 (x,4) berth96_128.w)
      (add45 (x,4) berth96_128.q) (x,4) := by
  simpa [berth96_128,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1509 fit))

theorem berthMate96_129 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_129.hull) :
    Win n berth96_129.clock (add45 (x,4) berth96_129.w)
      (add45 (x,4) berth96_129.q) (x,4) := by
  simpa [berth96_129,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1540 fit))

theorem berthMate96_130 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_130.hull) :
    Win n berth96_130.clock (add45 (x,4) berth96_130.w)
      (add45 (x,4) berth96_130.q) (x,4) := by
  simpa [berth96_130,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1510 fit))

theorem berthMate96_131 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_131.hull) :
    Win n berth96_131.clock (add45 (x,4) berth96_131.w)
      (add45 (x,4) berth96_131.q) (x,4) := by
  simpa [berth96_131,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1509 fit))

theorem berthMate96_132 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_132.hull) :
    Win n berth96_132.clock (add45 (x,4) berth96_132.w)
      (add45 (x,4) berth96_132.q) (x,4) := by
  simpa [berth96_132,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_224 fit))

theorem berthMate96_133 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_133.hull) :
    Win n berth96_133.clock (add45 (x,4) berth96_133.w)
      (add45 (x,4) berth96_133.q) (x,4) := by
  simpa [berth96_133,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_225 fit))

theorem berthMate96_134 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_134.hull) :
    Win n berth96_134.clock (add45 (x,4) berth96_134.w)
      (add45 (x,4) berth96_134.q) (x,4) := by
  simpa [berth96_134,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_224 fit))

theorem berthMate96_135 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_135.hull) :
    Win n berth96_135.clock (add45 (x,4) berth96_135.w)
      (add45 (x,4) berth96_135.q) (x,4) := by
  simpa [berth96_135,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_225 fit))

theorem berthMate96_136 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_136.hull) :
    Win n berth96_136.clock (add45 (x,4) berth96_136.w)
      (add45 (x,4) berth96_136.q) (x,4) := by
  simpa [berth96_136,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_215 fit))

theorem berthMate96_137 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_137.hull) :
    Win n berth96_137.clock (add45 (x,4) berth96_137.w)
      (add45 (x,4) berth96_137.q) (x,4) := by
  simpa [berth96_137,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2963 fit))

theorem berthMate96_138 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_138.hull) :
    Win n berth96_138.clock (add45 (x,4) berth96_138.w)
      (add45 (x,4) berth96_138.q) (x,4) := by
  simpa [berth96_138,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_215 fit))

theorem berthMate96_139 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_139.hull) :
    Win n berth96_139.clock (add45 (x,4) berth96_139.w)
      (add45 (x,4) berth96_139.q) (x,4) := by
  simpa [berth96_139,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2963 fit))

theorem berthMate96_140 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_140.hull) :
    Win n berth96_140.clock (add45 (x,4) berth96_140.w)
      (add45 (x,4) berth96_140.q) (x,4) := by
  simpa [berth96_140,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_951 fit))

theorem berthMate96_141 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_141.hull) :
    Win n berth96_141.clock (add45 (x,4) berth96_141.w)
      (add45 (x,4) berth96_141.q) (x,4) := by
  simpa [berth96_141,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_953 fit))

theorem berthMate96_142 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_142.hull) :
    Win n berth96_142.clock (add45 (x,4) berth96_142.w)
      (add45 (x,4) berth96_142.q) (x,4) := by
  simpa [berth96_142,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_951 fit))

theorem berthMate96_143 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_143.hull) :
    Win n berth96_143.clock (add45 (x,4) berth96_143.w)
      (add45 (x,4) berth96_143.q) (x,4) := by
  simpa [berth96_143,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_953 fit))

theorem berthMate96_144 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_144.hull) :
    Win n berth96_144.clock (add45 (x,4) berth96_144.w)
      (add45 (x,4) berth96_144.q) (x,4) := by
  simpa [berth96_144,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1225 fit))

theorem berthMate96_145 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_145.hull) :
    Win n berth96_145.clock (add45 (x,4) berth96_145.w)
      (add45 (x,4) berth96_145.q) (x,4) := by
  simpa [berth96_145,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1253 fit))

theorem berthMate96_146 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_146.hull) :
    Win n berth96_146.clock (add45 (x,4) berth96_146.w)
      (add45 (x,4) berth96_146.q) (x,4) := by
  simpa [berth96_146,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1225 fit))

theorem berthMate96_147 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_147.hull) :
    Win n berth96_147.clock (add45 (x,4) berth96_147.w)
      (add45 (x,4) berth96_147.q) (x,4) := by
  simpa [berth96_147,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1253 fit))

theorem berthMate96_148 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_148.hull) :
    Win n berth96_148.clock (add45 (x,4) berth96_148.w)
      (add45 (x,4) berth96_148.q) (x,4) := by
  simpa [berth96_148,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2830 fit))

theorem berthMate96_149 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_149.hull) :
    Win n berth96_149.clock (add45 (x,4) berth96_149.w)
      (add45 (x,4) berth96_149.q) (x,4) := by
  simpa [berth96_149,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2830 fit))

theorem berthMate96_150 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_150.hull) :
    Win n berth96_150.clock (add45 (x,4) berth96_150.w)
      (add45 (x,4) berth96_150.q) (x,4) := by
  simpa [berth96_150,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2040 fit))

theorem berthMate96_151 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_151.hull) :
    Win n berth96_151.clock (add45 (x,4) berth96_151.w)
      (add45 (x,4) berth96_151.q) (x,4) := by
  simpa [berth96_151,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2078 fit))

theorem berthMate96_152 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_152.hull) :
    Win n berth96_152.clock (add45 (x,4) berth96_152.w)
      (add45 (x,4) berth96_152.q) (x,4) := by
  simpa [berth96_152,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2040 fit))

theorem berthMate96_153 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_153.hull) :
    Win n berth96_153.clock (add45 (x,4) berth96_153.w)
      (add45 (x,4) berth96_153.q) (x,4) := by
  simpa [berth96_153,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2078 fit))

theorem berthMate96_154 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_154.hull) :
    Win n berth96_154.clock (add45 (x,4) berth96_154.w)
      (add45 (x,4) berth96_154.q) (x,4) := by
  simpa [berth96_154,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1960 fit))

theorem berthMate96_155 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_155.hull) :
    Win n berth96_155.clock (add45 (x,4) berth96_155.w)
      (add45 (x,4) berth96_155.q) (x,4) := by
  simpa [berth96_155,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1960 fit))

theorem berthMate96_156 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_156.hull) :
    Win n berth96_156.clock (add45 (x,4) berth96_156.w)
      (add45 (x,4) berth96_156.q) (x,4) := by
  simpa [berth96_156,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1040 fit))

theorem berthMate96_157 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_157.hull) :
    Win n berth96_157.clock (add45 (x,4) berth96_157.w)
      (add45 (x,4) berth96_157.q) (x,4) := by
  simpa [berth96_157,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_13 fit))

theorem berthMate96_158 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_158.hull) :
    Win n berth96_158.clock (add45 (x,4) berth96_158.w)
      (add45 (x,4) berth96_158.q) (x,4) := by
  simpa [berth96_158,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1151 fit))

theorem berthMate96_159 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_159.hull) :
    Win n berth96_159.clock (add45 (x,4) berth96_159.w)
      (add45 (x,4) berth96_159.q) (x,4) := by
  simpa [berth96_159,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1040 fit))

theorem berthMate96_160 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_160.hull) :
    Win n berth96_160.clock (add45 (x,4) berth96_160.w)
      (add45 (x,4) berth96_160.q) (x,4) := by
  simpa [berth96_160,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_13 fit))

theorem berthMate96_161 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_161.hull) :
    Win n berth96_161.clock (add45 (x,4) berth96_161.w)
      (add45 (x,4) berth96_161.q) (x,4) := by
  simpa [berth96_161,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1151 fit))

theorem berthMate96_162 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_162.hull) :
    Win n berth96_162.clock (add45 (x,4) berth96_162.w)
      (add45 (x,4) berth96_162.q) (x,4) := by
  simpa [berth96_162,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1072 fit))

theorem berthMate96_163 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_163.hull) :
    Win n berth96_163.clock (add45 (x,4) berth96_163.w)
      (add45 (x,4) berth96_163.q) (x,4) := by
  simpa [berth96_163,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1072 fit))

theorem berthMate96_164 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_164.hull) :
    Win n berth96_164.clock (add45 (x,4) berth96_164.w)
      (add45 (x,4) berth96_164.q) (x,4) := by
  simpa [berth96_164,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1526 fit))

theorem berthMate96_165 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_165.hull) :
    Win n berth96_165.clock (add45 (x,4) berth96_165.w)
      (add45 (x,4) berth96_165.q) (x,4) := by
  simpa [berth96_165,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1526 fit))

theorem berthMate96_166 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_166.hull) :
    Win n berth96_166.clock (add45 (x,4) berth96_166.w)
      (add45 (x,4) berth96_166.q) (x,4) := by
  simpa [berth96_166,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1415 fit))

theorem berthMate96_167 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_167.hull) :
    Win n berth96_167.clock (add45 (x,4) berth96_167.w)
      (add45 (x,4) berth96_167.q) (x,4) := by
  simpa [berth96_167,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1415 fit))

theorem berthMate96_168 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_168.hull) :
    Win n berth96_168.clock (add45 (x,4) berth96_168.w)
      (add45 (x,4) berth96_168.q) (x,4) := by
  simpa [berth96_168,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_12 fit))

theorem berthMate96_169 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_169.hull) :
    Win n berth96_169.clock (add45 (x,4) berth96_169.w)
      (add45 (x,4) berth96_169.q) (x,4) := by
  simpa [berth96_169,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_913 fit))

theorem berthMate96_170 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_170.hull) :
    Win n berth96_170.clock (add45 (x,4) berth96_170.w)
      (add45 (x,4) berth96_170.q) (x,4) := by
  simpa [berth96_170,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_12 fit))

theorem berthMate96_171 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_171.hull) :
    Win n berth96_171.clock (add45 (x,4) berth96_171.w)
      (add45 (x,4) berth96_171.q) (x,4) := by
  simpa [berth96_171,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_913 fit))

theorem berthMate96_172 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_172.hull) :
    Win n berth96_172.clock (add45 (x,4) berth96_172.w)
      (add45 (x,4) berth96_172.q) (x,4) := by
  simpa [berth96_172,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3102 fit))

theorem berthMate96_173 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_173.hull) :
    Win n berth96_173.clock (add45 (x,4) berth96_173.w)
      (add45 (x,4) berth96_173.q) (x,4) := by
  simpa [berth96_173,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5097 fit))

theorem berthMate96_174 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_174.hull) :
    Win n berth96_174.clock (add45 (x,4) berth96_174.w)
      (add45 (x,4) berth96_174.q) (x,4) := by
  simpa [berth96_174,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3102 fit))

theorem berthMate96_175 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_175.hull) :
    Win n berth96_175.clock (add45 (x,4) berth96_175.w)
      (add45 (x,4) berth96_175.q) (x,4) := by
  simpa [berth96_175,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5097 fit))

theorem berthMate96_176 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_176.hull) :
    Win n berth96_176.clock (add45 (x,4) berth96_176.w)
      (add45 (x,4) berth96_176.q) (x,4) := by
  simpa [berth96_176,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5163 fit))

theorem berthMate96_177 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_177.hull) :
    Win n berth96_177.clock (add45 (x,4) berth96_177.w)
      (add45 (x,4) berth96_177.q) (x,4) := by
  simpa [berth96_177,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1674 fit))

theorem berthMate96_178 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_178.hull) :
    Win n berth96_178.clock (add45 (x,4) berth96_178.w)
      (add45 (x,4) berth96_178.q) (x,4) := by
  simpa [berth96_178,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5163 fit))

theorem berthMate96_179 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_179.hull) :
    Win n berth96_179.clock (add45 (x,4) berth96_179.w)
      (add45 (x,4) berth96_179.q) (x,4) := by
  simpa [berth96_179,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1674 fit))

theorem berthMate96_180 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_180.hull) :
    Win n berth96_180.clock (add45 (x,4) berth96_180.w)
      (add45 (x,4) berth96_180.q) (x,4) := by
  simpa [berth96_180,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1958 fit))

theorem berthMate96_181 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_181.hull) :
    Win n berth96_181.clock (add45 (x,4) berth96_181.w)
      (add45 (x,4) berth96_181.q) (x,4) := by
  simpa [berth96_181,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1958 fit))

theorem berthMate96_182 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_182.hull) :
    Win n berth96_182.clock (add45 (x,4) berth96_182.w)
      (add45 (x,4) berth96_182.q) (x,4) := by
  simpa [berth96_182,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-3,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1071 fit))

theorem berthMate96_183 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_183.hull) :
    Win n berth96_183.clock (add45 (x,4) berth96_183.w)
      (add45 (x,4) berth96_183.q) (x,4) := by
  simpa [berth96_183,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-3,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1071 fit))

theorem berthMate96_184 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_184.hull) :
    Win n berth96_184.clock (add45 (x,4) berth96_184.w)
      (add45 (x,4) berth96_184.q) (x,4) := by
  simpa [berth96_184,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1070 fit))

theorem berthMate96_185 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_185.hull) :
    Win n berth96_185.clock (add45 (x,4) berth96_185.w)
      (add45 (x,4) berth96_185.q) (x,4) := by
  simpa [berth96_185,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1070 fit))

theorem berthMate96_186 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_186.hull) :
    Win n berth96_186.clock (add45 (x,4) berth96_186.w)
      (add45 (x,4) berth96_186.q) (x,4) := by
  simpa [berth96_186,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_223 fit))

theorem berthMate96_187 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_187.hull) :
    Win n berth96_187.clock (add45 (x,4) berth96_187.w)
      (add45 (x,4) berth96_187.q) (x,4) := by
  simpa [berth96_187,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_238 fit))

theorem berthMate96_188 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_188.hull) :
    Win n berth96_188.clock (add45 (x,4) berth96_188.w)
      (add45 (x,4) berth96_188.q) (x,4) := by
  simpa [berth96_188,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_223 fit))

theorem berthMate96_189 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_189.hull) :
    Win n berth96_189.clock (add45 (x,4) berth96_189.w)
      (add45 (x,4) berth96_189.q) (x,4) := by
  simpa [berth96_189,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_238 fit))

theorem berthMate96_190 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_190.hull) :
    Win n berth96_190.clock (add45 (x,4) berth96_190.w)
      (add45 (x,4) berth96_190.q) (x,4) := by
  simpa [berth96_190,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_675 fit))

theorem berthMate96_191 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_191.hull) :
    Win n berth96_191.clock (add45 (x,4) berth96_191.w)
      (add45 (x,4) berth96_191.q) (x,4) := by
  simpa [berth96_191,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_675 fit))

theorem berthMate96_192 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_192.hull) :
    Win n berth96_192.clock (add45 (x,4) berth96_192.w)
      (add45 (x,4) berth96_192.q) (x,4) := by
  simpa [berth96_192,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1073 fit))

theorem berthMate96_193 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_193.hull) :
    Win n berth96_193.clock (add45 (x,4) berth96_193.w)
      (add45 (x,4) berth96_193.q) (x,4) := by
  simpa [berth96_193,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1073 fit))

theorem berthMate96_194 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_194.hull) :
    Win n berth96_194.clock (add45 (x,4) berth96_194.w)
      (add45 (x,4) berth96_194.q) (x,4) := by
  simpa [berth96_194,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_102 fit))

theorem berthMate96_195 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_195.hull) :
    Win n berth96_195.clock (add45 (x,4) berth96_195.w)
      (add45 (x,4) berth96_195.q) (x,4) := by
  simpa [berth96_195,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_110 fit))

theorem berthMate96_196 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_196.hull) :
    Win n berth96_196.clock (add45 (x,4) berth96_196.w)
      (add45 (x,4) berth96_196.q) (x,4) := by
  simpa [berth96_196,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_102 fit))

theorem berthMate96_197 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_197.hull) :
    Win n berth96_197.clock (add45 (x,4) berth96_197.w)
      (add45 (x,4) berth96_197.q) (x,4) := by
  simpa [berth96_197,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_110 fit))

theorem berthMate96_198 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_198.hull) :
    Win n berth96_198.clock (add45 (x,4) berth96_198.w)
      (add45 (x,4) berth96_198.q) (x,4) := by
  simpa [berth96_198,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_75 fit))

theorem berthMate96_199 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_199.hull) :
    Win n berth96_199.clock (add45 (x,4) berth96_199.w)
      (add45 (x,4) berth96_199.q) (x,4) := by
  simpa [berth96_199,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_75 fit))

theorem berthMate96_200 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_200.hull) :
    Win n berth96_200.clock (add45 (x,4) berth96_200.w)
      (add45 (x,4) berth96_200.q) (x,4) := by
  simpa [berth96_200,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_16 fit))

theorem berthMate96_201 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_201.hull) :
    Win n berth96_201.clock (add45 (x,4) berth96_201.w)
      (add45 (x,4) berth96_201.q) (x,4) := by
  simpa [berth96_201,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_16 fit))

theorem berthMate96_202 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_202.hull) :
    Win n berth96_202.clock (add45 (x,4) berth96_202.w)
      (add45 (x,4) berth96_202.q) (x,4) := by
  simpa [berth96_202,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_303 fit))

theorem berthMate96_203 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_203.hull) :
    Win n berth96_203.clock (add45 (x,4) berth96_203.w)
      (add45 (x,4) berth96_203.q) (x,4) := by
  simpa [berth96_203,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_303 fit))

theorem berthMate96_204 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_204.hull) :
    Win n berth96_204.clock (add45 (x,4) berth96_204.w)
      (add45 (x,4) berth96_204.q) (x,4) := by
  simpa [berth96_204,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_317 fit))

theorem berthMate96_205 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_205.hull) :
    Win n berth96_205.clock (add45 (x,4) berth96_205.w)
      (add45 (x,4) berth96_205.q) (x,4) := by
  simpa [berth96_205,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_317 fit))

theorem berthMate96_206 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_206.hull) :
    Win n berth96_206.clock (add45 (x,4) berth96_206.w)
      (add45 (x,4) berth96_206.q) (x,4) := by
  simpa [berth96_206,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_237 fit))

theorem berthMate96_207 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_207.hull) :
    Win n berth96_207.clock (add45 (x,4) berth96_207.w)
      (add45 (x,4) berth96_207.q) (x,4) := by
  simpa [berth96_207,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1445 fit))

theorem berthMate96_208 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_208.hull) :
    Win n berth96_208.clock (add45 (x,4) berth96_208.w)
      (add45 (x,4) berth96_208.q) (x,4) := by
  simpa [berth96_208,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_237 fit))

theorem berthMate96_209 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_209.hull) :
    Win n berth96_209.clock (add45 (x,4) berth96_209.w)
      (add45 (x,4) berth96_209.q) (x,4) := by
  simpa [berth96_209,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1445 fit))

theorem berthMate96_210 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_210.hull) :
    Win n berth96_210.clock (add45 (x,4) berth96_210.w)
      (add45 (x,4) berth96_210.q) (x,4) := by
  simpa [berth96_210,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1206 fit))

theorem berthMate96_211 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_211.hull) :
    Win n berth96_211.clock (add45 (x,4) berth96_211.w)
      (add45 (x,4) berth96_211.q) (x,4) := by
  simpa [berth96_211,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1206 fit))

theorem berthMate96_212 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_212.hull) :
    Win n berth96_212.clock (add45 (x,4) berth96_212.w)
      (add45 (x,4) berth96_212.q) (x,4) := by
  simpa [berth96_212,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1107 fit))

theorem berthMate96_213 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_213.hull) :
    Win n berth96_213.clock (add45 (x,4) berth96_213.w)
      (add45 (x,4) berth96_213.q) (x,4) := by
  simpa [berth96_213,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1107 fit))

theorem berthMate96_214 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_214.hull) :
    Win n berth96_214.clock (add45 (x,4) berth96_214.w)
      (add45 (x,4) berth96_214.q) (x,4) := by
  simpa [berth96_214,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_585 fit))

theorem berthMate96_215 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_215.hull) :
    Win n berth96_215.clock (add45 (x,4) berth96_215.w)
      (add45 (x,4) berth96_215.q) (x,4) := by
  simpa [berth96_215,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_671 fit))

theorem berthMate96_216 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_216.hull) :
    Win n berth96_216.clock (add45 (x,4) berth96_216.w)
      (add45 (x,4) berth96_216.q) (x,4) := by
  simpa [berth96_216,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_585 fit))

theorem berthMate96_217 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_217.hull) :
    Win n berth96_217.clock (add45 (x,4) berth96_217.w)
      (add45 (x,4) berth96_217.q) (x,4) := by
  simpa [berth96_217,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_671 fit))

theorem berthMate96_218 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_218.hull) :
    Win n berth96_218.clock (add45 (x,4) berth96_218.w)
      (add45 (x,4) berth96_218.q) (x,4) := by
  simpa [berth96_218,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1354 fit))

theorem berthMate96_219 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_219.hull) :
    Win n berth96_219.clock (add45 (x,4) berth96_219.w)
      (add45 (x,4) berth96_219.q) (x,4) := by
  simpa [berth96_219,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1746 fit))

theorem berthMate96_220 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_220.hull) :
    Win n berth96_220.clock (add45 (x,4) berth96_220.w)
      (add45 (x,4) berth96_220.q) (x,4) := by
  simpa [berth96_220,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1354 fit))

theorem berthMate96_221 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_221.hull) :
    Win n berth96_221.clock (add45 (x,4) berth96_221.w)
      (add45 (x,4) berth96_221.q) (x,4) := by
  simpa [berth96_221,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1746 fit))

theorem berthMate96_222 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_222.hull) :
    Win n berth96_222.clock (add45 (x,4) berth96_222.w)
      (add45 (x,4) berth96_222.q) (x,4) := by
  simpa [berth96_222,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1561 fit))

theorem berthMate96_223 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_223.hull) :
    Win n berth96_223.clock (add45 (x,4) berth96_223.w)
      (add45 (x,4) berth96_223.q) (x,4) := by
  simpa [berth96_223,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1561 fit))

theorem berthMate96_224 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_224.hull) :
    Win n berth96_224.clock (add45 (x,4) berth96_224.w)
      (add45 (x,4) berth96_224.q) (x,4) := by
  simpa [berth96_224,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1091 fit))

theorem berthMate96_225 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_225.hull) :
    Win n berth96_225.clock (add45 (x,4) berth96_225.w)
      (add45 (x,4) berth96_225.q) (x,4) := by
  simpa [berth96_225,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_837 fit))

theorem berthMate96_226 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_226.hull) :
    Win n berth96_226.clock (add45 (x,4) berth96_226.w)
      (add45 (x,4) berth96_226.q) (x,4) := by
  simpa [berth96_226,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1091 fit))

theorem berthMate96_227 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_227.hull) :
    Win n berth96_227.clock (add45 (x,4) berth96_227.w)
      (add45 (x,4) berth96_227.q) (x,4) := by
  simpa [berth96_227,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_837 fit))

theorem berthMate96_228 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_228.hull) :
    Win n berth96_228.clock (add45 (x,4) berth96_228.w)
      (add45 (x,4) berth96_228.q) (x,4) := by
  simpa [berth96_228,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1920 fit))

theorem berthMate96_229 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_229.hull) :
    Win n berth96_229.clock (add45 (x,4) berth96_229.w)
      (add45 (x,4) berth96_229.q) (x,4) := by
  simpa [berth96_229,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1920 fit))

theorem berthMate96_230 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_230.hull) :
    Win n berth96_230.clock (add45 (x,4) berth96_230.w)
      (add45 (x,4) berth96_230.q) (x,4) := by
  simpa [berth96_230,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1148 fit))

theorem berthMate96_231 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_231.hull) :
    Win n berth96_231.clock (add45 (x,4) berth96_231.w)
      (add45 (x,4) berth96_231.q) (x,4) := by
  simpa [berth96_231,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1148 fit))

theorem berthMate96_232 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_232.hull) :
    Win n berth96_232.clock (add45 (x,4) berth96_232.w)
      (add45 (x,4) berth96_232.q) (x,4) := by
  simpa [berth96_232,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_51 fit))

theorem berthMate96_233 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_233.hull) :
    Win n berth96_233.clock (add45 (x,4) berth96_233.w)
      (add45 (x,4) berth96_233.q) (x,4) := by
  simpa [berth96_233,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_51 fit))

theorem berthMate96_234 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_234.hull) :
    Win n berth96_234.clock (add45 (x,4) berth96_234.w)
      (add45 (x,4) berth96_234.q) (x,4) := by
  simpa [berth96_234,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4793 fit))

theorem berthMate96_235 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_235.hull) :
    Win n berth96_235.clock (add45 (x,4) berth96_235.w)
      (add45 (x,4) berth96_235.q) (x,4) := by
  simpa [berth96_235,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4792 fit))

theorem berthMate96_236 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_236.hull) :
    Win n berth96_236.clock (add45 (x,4) berth96_236.w)
      (add45 (x,4) berth96_236.q) (x,4) := by
  simpa [berth96_236,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4793 fit))

theorem berthMate96_237 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_237.hull) :
    Win n berth96_237.clock (add45 (x,4) berth96_237.w)
      (add45 (x,4) berth96_237.q) (x,4) := by
  simpa [berth96_237,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4792 fit))

theorem berthMate96_238 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_238.hull) :
    Win n berth96_238.clock (add45 (x,4) berth96_238.w)
      (add45 (x,4) berth96_238.q) (x,4) := by
  simpa [berth96_238,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3104 fit))

theorem berthMate96_239 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_239.hull) :
    Win n berth96_239.clock (add45 (x,4) berth96_239.w)
      (add45 (x,4) berth96_239.q) (x,4) := by
  simpa [berth96_239,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1871 fit))

theorem berthMate96_240 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_240.hull) :
    Win n berth96_240.clock (add45 (x,4) berth96_240.w)
      (add45 (x,4) berth96_240.q) (x,4) := by
  simpa [berth96_240,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3104 fit))

theorem berthMate96_241 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_241.hull) :
    Win n berth96_241.clock (add45 (x,4) berth96_241.w)
      (add45 (x,4) berth96_241.q) (x,4) := by
  simpa [berth96_241,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1871 fit))

theorem berthMate96_242 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_242.hull) :
    Win n berth96_242.clock (add45 (x,4) berth96_242.w)
      (add45 (x,4) berth96_242.q) (x,4) := by
  simpa [berth96_242,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1601 fit))

theorem berthMate96_243 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_243.hull) :
    Win n berth96_243.clock (add45 (x,4) berth96_243.w)
      (add45 (x,4) berth96_243.q) (x,4) := by
  simpa [berth96_243,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1659 fit))

theorem berthMate96_244 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_244.hull) :
    Win n berth96_244.clock (add45 (x,4) berth96_244.w)
      (add45 (x,4) berth96_244.q) (x,4) := by
  simpa [berth96_244,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1671 fit))

theorem berthMate96_245 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_245.hull) :
    Win n berth96_245.clock (add45 (x,4) berth96_245.w)
      (add45 (x,4) berth96_245.q) (x,4) := by
  simpa [berth96_245,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1601 fit))

theorem berthMate96_246 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_246.hull) :
    Win n berth96_246.clock (add45 (x,4) berth96_246.w)
      (add45 (x,4) berth96_246.q) (x,4) := by
  simpa [berth96_246,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1659 fit))

theorem berthMate96_247 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_247.hull) :
    Win n berth96_247.clock (add45 (x,4) berth96_247.w)
      (add45 (x,4) berth96_247.q) (x,4) := by
  simpa [berth96_247,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1671 fit))

theorem berthMate96_248 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_248.hull) :
    Win n berth96_248.clock (add45 (x,4) berth96_248.w)
      (add45 (x,4) berth96_248.q) (x,4) := by
  simpa [berth96_248,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1414 fit))

theorem berthMate96_249 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_249.hull) :
    Win n berth96_249.clock (add45 (x,4) berth96_249.w)
      (add45 (x,4) berth96_249.q) (x,4) := by
  simpa [berth96_249,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,11,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1525 fit))

theorem berthMate96_250 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_250.hull) :
    Win n berth96_250.clock (add45 (x,4) berth96_250.w)
      (add45 (x,4) berth96_250.q) (x,4) := by
  simpa [berth96_250,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1600 fit))

theorem berthMate96_251 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_251.hull) :
    Win n berth96_251.clock (add45 (x,4) berth96_251.w)
      (add45 (x,4) berth96_251.q) (x,4) := by
  simpa [berth96_251,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1414 fit))

theorem berthMate96_252 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_252.hull) :
    Win n berth96_252.clock (add45 (x,4) berth96_252.w)
      (add45 (x,4) berth96_252.q) (x,4) := by
  simpa [berth96_252,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,11,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1525 fit))

theorem berthMate96_253 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_253.hull) :
    Win n berth96_253.clock (add45 (x,4) berth96_253.w)
      (add45 (x,4) berth96_253.q) (x,4) := by
  simpa [berth96_253,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1600 fit))

theorem berthMate96_254 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_254.hull) :
    Win n berth96_254.clock (add45 (x,4) berth96_254.w)
      (add45 (x,4) berth96_254.q) (x,4) := by
  simpa [berth96_254,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1394 fit))

theorem berthMate96_255 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_255.hull) :
    Win n berth96_255.clock (add45 (x,4) berth96_255.w)
      (add45 (x,4) berth96_255.q) (x,4) := by
  simpa [berth96_255,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1405 fit))

theorem berthMate96_256 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_256.hull) :
    Win n berth96_256.clock (add45 (x,4) berth96_256.w)
      (add45 (x,4) berth96_256.q) (x,4) := by
  simpa [berth96_256,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1411 fit))

theorem berthMate96_257 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_257.hull) :
    Win n berth96_257.clock (add45 (x,4) berth96_257.w)
      (add45 (x,4) berth96_257.q) (x,4) := by
  simpa [berth96_257,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1394 fit))

theorem berthMate96_258 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_258.hull) :
    Win n berth96_258.clock (add45 (x,4) berth96_258.w)
      (add45 (x,4) berth96_258.q) (x,4) := by
  simpa [berth96_258,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1405 fit))

theorem berthMate96_259 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_259.hull) :
    Win n berth96_259.clock (add45 (x,4) berth96_259.w)
      (add45 (x,4) berth96_259.q) (x,4) := by
  simpa [berth96_259,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1411 fit))

theorem berthMate96_260 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_260.hull) :
    Win n berth96_260.clock (add45 (x,4) berth96_260.w)
      (add45 (x,4) berth96_260.q) (x,4) := by
  simpa [berth96_260,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1395 fit))

theorem berthMate96_261 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_261.hull) :
    Win n berth96_261.clock (add45 (x,4) berth96_261.w)
      (add45 (x,4) berth96_261.q) (x,4) := by
  simpa [berth96_261,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1402 fit))

theorem berthMate96_262 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_262.hull) :
    Win n berth96_262.clock (add45 (x,4) berth96_262.w)
      (add45 (x,4) berth96_262.q) (x,4) := by
  simpa [berth96_262,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1398 fit))

theorem berthMate96_263 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_263.hull) :
    Win n berth96_263.clock (add45 (x,4) berth96_263.w)
      (add45 (x,4) berth96_263.q) (x,4) := by
  simpa [berth96_263,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1395 fit))

theorem berthMate96_264 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_264.hull) :
    Win n berth96_264.clock (add45 (x,4) berth96_264.w)
      (add45 (x,4) berth96_264.q) (x,4) := by
  simpa [berth96_264,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1402 fit))

theorem berthMate96_265 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_265.hull) :
    Win n berth96_265.clock (add45 (x,4) berth96_265.w)
      (add45 (x,4) berth96_265.q) (x,4) := by
  simpa [berth96_265,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1398 fit))

theorem berthMate96_266 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_266.hull) :
    Win n berth96_266.clock (add45 (x,4) berth96_266.w)
      (add45 (x,4) berth96_266.q) (x,4) := by
  simpa [berth96_266,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1092 fit))

theorem berthMate96_267 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_267.hull) :
    Win n berth96_267.clock (add45 (x,4) berth96_267.w)
      (add45 (x,4) berth96_267.q) (x,4) := by
  simpa [berth96_267,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1092 fit))

theorem berthMate96_268 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_268.hull) :
    Win n berth96_268.clock (add45 (x,4) berth96_268.w)
      (add45 (x,4) berth96_268.q) (x,4) := by
  simpa [berth96_268,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1410 fit))

theorem berthMate96_269 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_269.hull) :
    Win n berth96_269.clock (add45 (x,4) berth96_269.w)
      (add45 (x,4) berth96_269.q) (x,4) := by
  simpa [berth96_269,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1410 fit))

theorem berthMate96_270 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_270.hull) :
    Win n berth96_270.clock (add45 (x,4) berth96_270.w)
      (add45 (x,4) berth96_270.q) (x,4) := by
  simpa [berth96_270,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_16 fit))

theorem berthMate96_271 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_271.hull) :
    Win n berth96_271.clock (add45 (x,4) berth96_271.w)
      (add45 (x,4) berth96_271.q) (x,4) := by
  simpa [berth96_271,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_16 fit))

theorem berthMate96_272 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_272.hull) :
    Win n berth96_272.clock (add45 (x,4) berth96_272.w)
      (add45 (x,4) berth96_272.q) (x,4) := by
  simpa [berth96_272,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3027 fit))

theorem berthMate96_273 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_273.hull) :
    Win n berth96_273.clock (add45 (x,4) berth96_273.w)
      (add45 (x,4) berth96_273.q) (x,4) := by
  simpa [berth96_273,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3028 fit))

theorem berthMate96_274 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_274.hull) :
    Win n berth96_274.clock (add45 (x,4) berth96_274.w)
      (add45 (x,4) berth96_274.q) (x,4) := by
  simpa [berth96_274,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3027 fit))

theorem berthMate96_275 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_275.hull) :
    Win n berth96_275.clock (add45 (x,4) berth96_275.w)
      (add45 (x,4) berth96_275.q) (x,4) := by
  simpa [berth96_275,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3028 fit))

theorem berthMate96_276 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_276.hull) :
    Win n berth96_276.clock (add45 (x,4) berth96_276.w)
      (add45 (x,4) berth96_276.q) (x,4) := by
  simpa [berth96_276,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1462 fit))

theorem berthMate96_277 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_277.hull) :
    Win n berth96_277.clock (add45 (x,4) berth96_277.w)
      (add45 (x,4) berth96_277.q) (x,4) := by
  simpa [berth96_277,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1462 fit))

theorem berthMate96_278 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_278.hull) :
    Win n berth96_278.clock (add45 (x,4) berth96_278.w)
      (add45 (x,4) berth96_278.q) (x,4) := by
  simpa [berth96_278,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1419 fit))

theorem berthMate96_279 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_279.hull) :
    Win n berth96_279.clock (add45 (x,4) berth96_279.w)
      (add45 (x,4) berth96_279.q) (x,4) := by
  simpa [berth96_279,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1528 fit))

theorem berthMate96_280 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_280.hull) :
    Win n berth96_280.clock (add45 (x,4) berth96_280.w)
      (add45 (x,4) berth96_280.q) (x,4) := by
  simpa [berth96_280,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1416 fit))

theorem berthMate96_281 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_281.hull) :
    Win n berth96_281.clock (add45 (x,4) berth96_281.w)
      (add45 (x,4) berth96_281.q) (x,4) := by
  simpa [berth96_281,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1419 fit))

theorem berthMate96_282 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_282.hull) :
    Win n berth96_282.clock (add45 (x,4) berth96_282.w)
      (add45 (x,4) berth96_282.q) (x,4) := by
  simpa [berth96_282,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1528 fit))

theorem berthMate96_283 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_283.hull) :
    Win n berth96_283.clock (add45 (x,4) berth96_283.w)
      (add45 (x,4) berth96_283.q) (x,4) := by
  simpa [berth96_283,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1416 fit))

theorem berthMate96_284 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_284.hull) :
    Win n berth96_284.clock (add45 (x,4) berth96_284.w)
      (add45 (x,4) berth96_284.q) (x,4) := by
  simpa [berth96_284,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1666 fit))

theorem berthMate96_285 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_285.hull) :
    Win n berth96_285.clock (add45 (x,4) berth96_285.w)
      (add45 (x,4) berth96_285.q) (x,4) := by
  simpa [berth96_285,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1666 fit))

theorem berthMate96_286 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_286.hull) :
    Win n berth96_286.clock (add45 (x,4) berth96_286.w)
      (add45 (x,4) berth96_286.q) (x,4) := by
  simpa [berth96_286,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1558 fit))

theorem berthMate96_287 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_287.hull) :
    Win n berth96_287.clock (add45 (x,4) berth96_287.w)
      (add45 (x,4) berth96_287.q) (x,4) := by
  simpa [berth96_287,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1558 fit))

theorem berthMate96_288 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_288.hull) :
    Win n berth96_288.clock (add45 (x,4) berth96_288.w)
      (add45 (x,4) berth96_288.q) (x,4) := by
  simpa [berth96_288,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1668 fit))

theorem berthMate96_289 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_289.hull) :
    Win n berth96_289.clock (add45 (x,4) berth96_289.w)
      (add45 (x,4) berth96_289.q) (x,4) := by
  simpa [berth96_289,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1668 fit))

theorem berthMate96_290 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_290.hull) :
    Win n berth96_290.clock (add45 (x,4) berth96_290.w)
      (add45 (x,4) berth96_290.q) (x,4) := by
  simpa [berth96_290,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1877 fit))

theorem berthMate96_291 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_291.hull) :
    Win n berth96_291.clock (add45 (x,4) berth96_291.w)
      (add45 (x,4) berth96_291.q) (x,4) := by
  simpa [berth96_291,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1877 fit))

theorem berthMate96_292 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_292.hull) :
    Win n berth96_292.clock (add45 (x,4) berth96_292.w)
      (add45 (x,4) berth96_292.q) (x,4) := by
  simpa [berth96_292,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1872 fit))

theorem berthMate96_293 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_293.hull) :
    Win n berth96_293.clock (add45 (x,4) berth96_293.w)
      (add45 (x,4) berth96_293.q) (x,4) := by
  simpa [berth96_293,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1872 fit))

theorem berthMate96_294 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_294.hull) :
    Win n berth96_294.clock (add45 (x,4) berth96_294.w)
      (add45 (x,4) berth96_294.q) (x,4) := by
  simpa [berth96_294,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1842 fit))

theorem berthMate96_295 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_295.hull) :
    Win n berth96_295.clock (add45 (x,4) berth96_295.w)
      (add45 (x,4) berth96_295.q) (x,4) := by
  simpa [berth96_295,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1844 fit))

theorem berthMate96_296 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_296.hull) :
    Win n berth96_296.clock (add45 (x,4) berth96_296.w)
      (add45 (x,4) berth96_296.q) (x,4) := by
  simpa [berth96_296,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1842 fit))

theorem berthMate96_297 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_297.hull) :
    Win n berth96_297.clock (add45 (x,4) berth96_297.w)
      (add45 (x,4) berth96_297.q) (x,4) := by
  simpa [berth96_297,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1844 fit))

theorem berthMate96_298 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_298.hull) :
    Win n berth96_298.clock (add45 (x,4) berth96_298.w)
      (add45 (x,4) berth96_298.q) (x,4) := by
  simpa [berth96_298,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1497 fit))

theorem berthMate96_299 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_299.hull) :
    Win n berth96_299.clock (add45 (x,4) berth96_299.w)
      (add45 (x,4) berth96_299.q) (x,4) := by
  simpa [berth96_299,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_806 fit))

theorem berthMate96_300 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_300.hull) :
    Win n berth96_300.clock (add45 (x,4) berth96_300.w)
      (add45 (x,4) berth96_300.q) (x,4) := by
  simpa [berth96_300,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1497 fit))

theorem berthMate96_301 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_301.hull) :
    Win n berth96_301.clock (add45 (x,4) berth96_301.w)
      (add45 (x,4) berth96_301.q) (x,4) := by
  simpa [berth96_301,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_806 fit))

theorem berthMate96_302 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_302.hull) :
    Win n berth96_302.clock (add45 (x,4) berth96_302.w)
      (add45 (x,4) berth96_302.q) (x,4) := by
  simpa [berth96_302,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1908 fit))

theorem berthMate96_303 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_303.hull) :
    Win n berth96_303.clock (add45 (x,4) berth96_303.w)
      (add45 (x,4) berth96_303.q) (x,4) := by
  simpa [berth96_303,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1908 fit))

theorem berthMate96_304 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_304.hull) :
    Win n berth96_304.clock (add45 (x,4) berth96_304.w)
      (add45 (x,4) berth96_304.q) (x,4) := by
  simpa [berth96_304,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3109 fit))

theorem berthMate96_305 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_305.hull) :
    Win n berth96_305.clock (add45 (x,4) berth96_305.w)
      (add45 (x,4) berth96_305.q) (x,4) := by
  simpa [berth96_305,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3109 fit))

theorem berthMate96_306 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_306.hull) :
    Win n berth96_306.clock (add45 (x,4) berth96_306.w)
      (add45 (x,4) berth96_306.q) (x,4) := by
  simpa [berth96_306,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1928 fit))

theorem berthMate96_307 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_307.hull) :
    Win n berth96_307.clock (add45 (x,4) berth96_307.w)
      (add45 (x,4) berth96_307.q) (x,4) := by
  simpa [berth96_307,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1957 fit))

theorem berthMate96_308 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_308.hull) :
    Win n berth96_308.clock (add45 (x,4) berth96_308.w)
      (add45 (x,4) berth96_308.q) (x,4) := by
  simpa [berth96_308,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1928 fit))

theorem berthMate96_309 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_309.hull) :
    Win n berth96_309.clock (add45 (x,4) berth96_309.w)
      (add45 (x,4) berth96_309.q) (x,4) := by
  simpa [berth96_309,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1957 fit))

theorem berthMate96_310 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_310.hull) :
    Win n berth96_310.clock (add45 (x,4) berth96_310.w)
      (add45 (x,4) berth96_310.q) (x,4) := by
  simpa [berth96_310,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1226 fit))

theorem berthMate96_311 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_311.hull) :
    Win n berth96_311.clock (add45 (x,4) berth96_311.w)
      (add45 (x,4) berth96_311.q) (x,4) := by
  simpa [berth96_311,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1226 fit))

theorem berthMate96_312 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_312.hull) :
    Win n berth96_312.clock (add45 (x,4) berth96_312.w)
      (add45 (x,4) berth96_312.q) (x,4) := by
  simpa [berth96_312,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1760 fit))

theorem berthMate96_313 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_313.hull) :
    Win n berth96_313.clock (add45 (x,4) berth96_313.w)
      (add45 (x,4) berth96_313.q) (x,4) := by
  simpa [berth96_313,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1948 fit))

theorem berthMate96_314 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_314.hull) :
    Win n berth96_314.clock (add45 (x,4) berth96_314.w)
      (add45 (x,4) berth96_314.q) (x,4) := by
  simpa [berth96_314,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1760 fit))

theorem berthMate96_315 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_315.hull) :
    Win n berth96_315.clock (add45 (x,4) berth96_315.w)
      (add45 (x,4) berth96_315.q) (x,4) := by
  simpa [berth96_315,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1948 fit))

theorem berthMate96_316 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_316.hull) :
    Win n berth96_316.clock (add45 (x,4) berth96_316.w)
      (add45 (x,4) berth96_316.q) (x,4) := by
  simpa [berth96_316,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_81 fit))

theorem berthMate96_317 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_317.hull) :
    Win n berth96_317.clock (add45 (x,4) berth96_317.w)
      (add45 (x,4) berth96_317.q) (x,4) := by
  simpa [berth96_317,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_81 fit))

theorem berthMate96_318 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_318.hull) :
    Win n berth96_318.clock (add45 (x,4) berth96_318.w)
      (add45 (x,4) berth96_318.q) (x,4) := by
  simpa [berth96_318,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_8 fit))

theorem berthMate96_319 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_319.hull) :
    Win n berth96_319.clock (add45 (x,4) berth96_319.w)
      (add45 (x,4) berth96_319.q) (x,4) := by
  simpa [berth96_319,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_8 fit))

theorem berthMate96_320 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_320.hull) :
    Win n berth96_320.clock (add45 (x,4) berth96_320.w)
      (add45 (x,4) berth96_320.q) (x,4) := by
  simpa [berth96_320,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_88 fit))

theorem berthMate96_321 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_321.hull) :
    Win n berth96_321.clock (add45 (x,4) berth96_321.w)
      (add45 (x,4) berth96_321.q) (x,4) := by
  simpa [berth96_321,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_88 fit))

theorem berthMate96_322 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_322.hull) :
    Win n berth96_322.clock (add45 (x,4) berth96_322.w)
      (add45 (x,4) berth96_322.q) (x,4) := by
  simpa [berth96_322,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1129 fit))

theorem berthMate96_323 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_323.hull) :
    Win n berth96_323.clock (add45 (x,4) berth96_323.w)
      (add45 (x,4) berth96_323.q) (x,4) := by
  simpa [berth96_323,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_382 fit))

theorem berthMate96_324 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_324.hull) :
    Win n berth96_324.clock (add45 (x,4) berth96_324.w)
      (add45 (x,4) berth96_324.q) (x,4) := by
  simpa [berth96_324,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1129 fit))

theorem berthMate96_325 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_325.hull) :
    Win n berth96_325.clock (add45 (x,4) berth96_325.w)
      (add45 (x,4) berth96_325.q) (x,4) := by
  simpa [berth96_325,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_382 fit))

theorem berthMate96_326 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_326.hull) :
    Win n berth96_326.clock (add45 (x,4) berth96_326.w)
      (add45 (x,4) berth96_326.q) (x,4) := by
  simpa [berth96_326,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1949 fit))

theorem berthMate96_327 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_327.hull) :
    Win n berth96_327.clock (add45 (x,4) berth96_327.w)
      (add45 (x,4) berth96_327.q) (x,4) := by
  simpa [berth96_327,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1112 fit))

theorem berthMate96_328 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_328.hull) :
    Win n berth96_328.clock (add45 (x,4) berth96_328.w)
      (add45 (x,4) berth96_328.q) (x,4) := by
  simpa [berth96_328,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1949 fit))

theorem berthMate96_329 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_329.hull) :
    Win n berth96_329.clock (add45 (x,4) berth96_329.w)
      (add45 (x,4) berth96_329.q) (x,4) := by
  simpa [berth96_329,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1112 fit))

theorem berthMate96_330 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_330.hull) :
    Win n berth96_330.clock (add45 (x,4) berth96_330.w)
      (add45 (x,4) berth96_330.q) (x,4) := by
  simpa [berth96_330,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1114 fit))

theorem berthMate96_331 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_331.hull) :
    Win n berth96_331.clock (add45 (x,4) berth96_331.w)
      (add45 (x,4) berth96_331.q) (x,4) := by
  simpa [berth96_331,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1114 fit))

theorem berthMate96_332 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_332.hull) :
    Win n berth96_332.clock (add45 (x,4) berth96_332.w)
      (add45 (x,4) berth96_332.q) (x,4) := by
  simpa [berth96_332,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1039 fit))

theorem berthMate96_333 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_333.hull) :
    Win n berth96_333.clock (add45 (x,4) berth96_333.w)
      (add45 (x,4) berth96_333.q) (x,4) := by
  simpa [berth96_333,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1128 fit))

theorem berthMate96_334 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_334.hull) :
    Win n berth96_334.clock (add45 (x,4) berth96_334.w)
      (add45 (x,4) berth96_334.q) (x,4) := by
  simpa [berth96_334,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1039 fit))

theorem berthMate96_335 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_335.hull) :
    Win n berth96_335.clock (add45 (x,4) berth96_335.w)
      (add45 (x,4) berth96_335.q) (x,4) := by
  simpa [berth96_335,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1128 fit))

theorem berthMate96_336 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_336.hull) :
    Win n berth96_336.clock (add45 (x,4) berth96_336.w)
      (add45 (x,4) berth96_336.q) (x,4) := by
  simpa [berth96_336,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1956 fit))

theorem berthMate96_337 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_337.hull) :
    Win n berth96_337.clock (add45 (x,4) berth96_337.w)
      (add45 (x,4) berth96_337.q) (x,4) := by
  simpa [berth96_337,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1956 fit))

theorem berthMate96_338 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_338.hull) :
    Win n berth96_338.clock (add45 (x,4) berth96_338.w)
      (add45 (x,4) berth96_338.q) (x,4) := by
  simpa [berth96_338,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1697 fit))

theorem berthMate96_339 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_339.hull) :
    Win n berth96_339.clock (add45 (x,4) berth96_339.w)
      (add45 (x,4) berth96_339.q) (x,4) := by
  simpa [berth96_339,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1728 fit))

theorem berthMate96_340 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_340.hull) :
    Win n berth96_340.clock (add45 (x,4) berth96_340.w)
      (add45 (x,4) berth96_340.q) (x,4) := by
  simpa [berth96_340,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1701 fit))

theorem berthMate96_341 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_341.hull) :
    Win n berth96_341.clock (add45 (x,4) berth96_341.w)
      (add45 (x,4) berth96_341.q) (x,4) := by
  simpa [berth96_341,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1697 fit))

theorem berthMate96_342 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_342.hull) :
    Win n berth96_342.clock (add45 (x,4) berth96_342.w)
      (add45 (x,4) berth96_342.q) (x,4) := by
  simpa [berth96_342,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1728 fit))

theorem berthMate96_343 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_343.hull) :
    Win n berth96_343.clock (add45 (x,4) berth96_343.w)
      (add45 (x,4) berth96_343.q) (x,4) := by
  simpa [berth96_343,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1701 fit))

theorem berthMate96_344 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_344.hull) :
    Win n berth96_344.clock (add45 (x,4) berth96_344.w)
      (add45 (x,4) berth96_344.q) (x,4) := by
  simpa [berth96_344,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1951 fit))

theorem berthMate96_345 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_345.hull) :
    Win n berth96_345.clock (add45 (x,4) berth96_345.w)
      (add45 (x,4) berth96_345.q) (x,4) := by
  simpa [berth96_345,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1953 fit))

theorem berthMate96_346 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_346.hull) :
    Win n berth96_346.clock (add45 (x,4) berth96_346.w)
      (add45 (x,4) berth96_346.q) (x,4) := by
  simpa [berth96_346,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1954 fit))

theorem berthMate96_347 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_347.hull) :
    Win n berth96_347.clock (add45 (x,4) berth96_347.w)
      (add45 (x,4) berth96_347.q) (x,4) := by
  simpa [berth96_347,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1951 fit))

theorem berthMate96_348 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_348.hull) :
    Win n berth96_348.clock (add45 (x,4) berth96_348.w)
      (add45 (x,4) berth96_348.q) (x,4) := by
  simpa [berth96_348,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1953 fit))

theorem berthMate96_349 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_349.hull) :
    Win n berth96_349.clock (add45 (x,4) berth96_349.w)
      (add45 (x,4) berth96_349.q) (x,4) := by
  simpa [berth96_349,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1954 fit))

theorem berthMate96_350 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_350.hull) :
    Win n berth96_350.clock (add45 (x,4) berth96_350.w)
      (add45 (x,4) berth96_350.q) (x,4) := by
  simpa [berth96_350,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1524 fit))

theorem berthMate96_351 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_351.hull) :
    Win n berth96_351.clock (add45 (x,4) berth96_351.w)
      (add45 (x,4) berth96_351.q) (x,4) := by
  simpa [berth96_351,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1524 fit))

theorem berthMate96_352 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_352.hull) :
    Win n berth96_352.clock (add45 (x,4) berth96_352.w)
      (add45 (x,4) berth96_352.q) (x,4) := by
  simpa [berth96_352,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1744 fit))

theorem berthMate96_353 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_353.hull) :
    Win n berth96_353.clock (add45 (x,4) berth96_353.w)
      (add45 (x,4) berth96_353.q) (x,4) := by
  simpa [berth96_353,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1744 fit))

theorem berthMate96_354 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_354.hull) :
    Win n berth96_354.clock (add45 (x,4) berth96_354.w)
      (add45 (x,4) berth96_354.q) (x,4) := by
  simpa [berth96_354,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1142 fit))

theorem berthMate96_355 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_355.hull) :
    Win n berth96_355.clock (add45 (x,4) berth96_355.w)
      (add45 (x,4) berth96_355.q) (x,4) := by
  simpa [berth96_355,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1142 fit))

theorem berthMate96_356 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_356.hull) :
    Win n berth96_356.clock (add45 (x,4) berth96_356.w)
      (add45 (x,4) berth96_356.q) (x,4) := by
  simpa [berth96_356,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1955 fit))

theorem berthMate96_357 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_357.hull) :
    Win n berth96_357.clock (add45 (x,4) berth96_357.w)
      (add45 (x,4) berth96_357.q) (x,4) := by
  simpa [berth96_357,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1955 fit))

theorem berthMate96_358 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_358.hull) :
    Win n berth96_358.clock (add45 (x,4) berth96_358.w)
      (add45 (x,4) berth96_358.q) (x,4) := by
  simpa [berth96_358,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1088 fit))

theorem berthMate96_359 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_359.hull) :
    Win n berth96_359.clock (add45 (x,4) berth96_359.w)
      (add45 (x,4) berth96_359.q) (x,4) := by
  simpa [berth96_359,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_311 fit))

theorem berthMate96_360 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_360.hull) :
    Win n berth96_360.clock (add45 (x,4) berth96_360.w)
      (add45 (x,4) berth96_360.q) (x,4) := by
  simpa [berth96_360,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1088 fit))

theorem berthMate96_361 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_361.hull) :
    Win n berth96_361.clock (add45 (x,4) berth96_361.w)
      (add45 (x,4) berth96_361.q) (x,4) := by
  simpa [berth96_361,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_311 fit))

theorem berthMate96_362 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_362.hull) :
    Win n berth96_362.clock (add45 (x,4) berth96_362.w)
      (add45 (x,4) berth96_362.q) (x,4) := by
  simpa [berth96_362,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1959 fit))

theorem berthMate96_363 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_363.hull) :
    Win n berth96_363.clock (add45 (x,4) berth96_363.w)
      (add45 (x,4) berth96_363.q) (x,4) := by
  simpa [berth96_363,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1959 fit))

theorem berthMate96_364 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_364.hull) :
    Win n berth96_364.clock (add45 (x,4) berth96_364.w)
      (add45 (x,4) berth96_364.q) (x,4) := by
  simpa [berth96_364,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1675 fit))

theorem berthMate96_365 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_365.hull) :
    Win n berth96_365.clock (add45 (x,4) berth96_365.w)
      (add45 (x,4) berth96_365.q) (x,4) := by
  simpa [berth96_365,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1675 fit))

theorem berthMate96_366 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_366.hull) :
    Win n berth96_366.clock (add45 (x,4) berth96_366.w)
      (add45 (x,4) berth96_366.q) (x,4) := by
  simpa [berth96_366,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1990 fit))

theorem berthMate96_367 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_367.hull) :
    Win n berth96_367.clock (add45 (x,4) berth96_367.w)
      (add45 (x,4) berth96_367.q) (x,4) := by
  simpa [berth96_367,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1990 fit))

theorem berthMate96_368 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_368.hull) :
    Win n berth96_368.clock (add45 (x,4) berth96_368.w)
      (add45 (x,4) berth96_368.q) (x,4) := by
  simpa [berth96_368,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2020 fit))

theorem berthMate96_369 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_369.hull) :
    Win n berth96_369.clock (add45 (x,4) berth96_369.w)
      (add45 (x,4) berth96_369.q) (x,4) := by
  simpa [berth96_369,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2035 fit))

theorem berthMate96_370 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_370.hull) :
    Win n berth96_370.clock (add45 (x,4) berth96_370.w)
      (add45 (x,4) berth96_370.q) (x,4) := by
  simpa [berth96_370,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2020 fit))

theorem berthMate96_371 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_371.hull) :
    Win n berth96_371.clock (add45 (x,4) berth96_371.w)
      (add45 (x,4) berth96_371.q) (x,4) := by
  simpa [berth96_371,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2035 fit))

theorem berthMate96_372 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_372.hull) :
    Win n berth96_372.clock (add45 (x,4) berth96_372.w)
      (add45 (x,4) berth96_372.q) (x,4) := by
  simpa [berth96_372,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2018 fit))

theorem berthMate96_373 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_373.hull) :
    Win n berth96_373.clock (add45 (x,4) berth96_373.w)
      (add45 (x,4) berth96_373.q) (x,4) := by
  simpa [berth96_373,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2018 fit))

theorem berthMate96_374 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_374.hull) :
    Win n berth96_374.clock (add45 (x,4) berth96_374.w)
      (add45 (x,4) berth96_374.q) (x,4) := by
  simpa [berth96_374,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1527 fit))

theorem berthMate96_375 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_375.hull) :
    Win n berth96_375.clock (add45 (x,4) berth96_375.w)
      (add45 (x,4) berth96_375.q) (x,4) := by
  simpa [berth96_375,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1527 fit))

theorem berthMate96_376 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_376.hull) :
    Win n berth96_376.clock (add45 (x,4) berth96_376.w)
      (add45 (x,4) berth96_376.q) (x,4) := by
  simpa [berth96_376,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1640 fit))

theorem berthMate96_377 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_377.hull) :
    Win n berth96_377.clock (add45 (x,4) berth96_377.w)
      (add45 (x,4) berth96_377.q) (x,4) := by
  simpa [berth96_377,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1619 fit))

theorem berthMate96_378 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_378.hull) :
    Win n berth96_378.clock (add45 (x,4) berth96_378.w)
      (add45 (x,4) berth96_378.q) (x,4) := by
  simpa [berth96_378,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1652 fit))

theorem berthMate96_379 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_379.hull) :
    Win n berth96_379.clock (add45 (x,4) berth96_379.w)
      (add45 (x,4) berth96_379.q) (x,4) := by
  simpa [berth96_379,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1640 fit))

theorem berthMate96_380 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_380.hull) :
    Win n berth96_380.clock (add45 (x,4) berth96_380.w)
      (add45 (x,4) berth96_380.q) (x,4) := by
  simpa [berth96_380,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1619 fit))

theorem berthMate96_381 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_381.hull) :
    Win n berth96_381.clock (add45 (x,4) berth96_381.w)
      (add45 (x,4) berth96_381.q) (x,4) := by
  simpa [berth96_381,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1652 fit))

theorem berthMate96_382 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_382.hull) :
    Win n berth96_382.clock (add45 (x,4) berth96_382.w)
      (add45 (x,4) berth96_382.q) (x,4) := by
  simpa [berth96_382,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1488 fit))

theorem berthMate96_383 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_383.hull) :
    Win n berth96_383.clock (add45 (x,4) berth96_383.w)
      (add45 (x,4) berth96_383.q) (x,4) := by
  simpa [berth96_383,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1493 fit))

theorem berthMate96_384 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_384.hull) :
    Win n berth96_384.clock (add45 (x,4) berth96_384.w)
      (add45 (x,4) berth96_384.q) (x,4) := by
  simpa [berth96_384,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1488 fit))

theorem berthMate96_385 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_385.hull) :
    Win n berth96_385.clock (add45 (x,4) berth96_385.w)
      (add45 (x,4) berth96_385.q) (x,4) := by
  simpa [berth96_385,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1493 fit))

theorem berthMate96_386 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_386.hull) :
    Win n berth96_386.clock (add45 (x,4) berth96_386.w)
      (add45 (x,4) berth96_386.q) (x,4) := by
  simpa [berth96_386,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2028 fit))

theorem berthMate96_387 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_387.hull) :
    Win n berth96_387.clock (add45 (x,4) berth96_387.w)
      (add45 (x,4) berth96_387.q) (x,4) := by
  simpa [berth96_387,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2025 fit))

theorem berthMate96_388 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_388.hull) :
    Win n berth96_388.clock (add45 (x,4) berth96_388.w)
      (add45 (x,4) berth96_388.q) (x,4) := by
  simpa [berth96_388,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2028 fit))

theorem berthMate96_389 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_389.hull) :
    Win n berth96_389.clock (add45 (x,4) berth96_389.w)
      (add45 (x,4) berth96_389.q) (x,4) := by
  simpa [berth96_389,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2025 fit))

theorem berthMate96_390 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_390.hull) :
    Win n berth96_390.clock (add45 (x,4) berth96_390.w)
      (add45 (x,4) berth96_390.q) (x,4) := by
  simpa [berth96_390,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1237 fit))

theorem berthMate96_391 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_391.hull) :
    Win n berth96_391.clock (add45 (x,4) berth96_391.w)
      (add45 (x,4) berth96_391.q) (x,4) := by
  simpa [berth96_391,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1238 fit))

theorem berthMate96_392 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_392.hull) :
    Win n berth96_392.clock (add45 (x,4) berth96_392.w)
      (add45 (x,4) berth96_392.q) (x,4) := by
  simpa [berth96_392,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1237 fit))

theorem berthMate96_393 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_393.hull) :
    Win n berth96_393.clock (add45 (x,4) berth96_393.w)
      (add45 (x,4) berth96_393.q) (x,4) := by
  simpa [berth96_393,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1238 fit))

theorem berthMate96_394 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_394.hull) :
    Win n berth96_394.clock (add45 (x,4) berth96_394.w)
      (add45 (x,4) berth96_394.q) (x,4) := by
  simpa [berth96_394,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_264 fit))

theorem berthMate96_395 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_395.hull) :
    Win n berth96_395.clock (add45 (x,4) berth96_395.w)
      (add45 (x,4) berth96_395.q) (x,4) := by
  simpa [berth96_395,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_264 fit))

theorem berthMate96_396 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_396.hull) :
    Win n berth96_396.clock (add45 (x,4) berth96_396.w)
      (add45 (x,4) berth96_396.q) (x,4) := by
  simpa [berth96_396,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2044 fit))

theorem berthMate96_397 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_397.hull) :
    Win n berth96_397.clock (add45 (x,4) berth96_397.w)
      (add45 (x,4) berth96_397.q) (x,4) := by
  simpa [berth96_397,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2045 fit))

theorem berthMate96_398 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_398.hull) :
    Win n berth96_398.clock (add45 (x,4) berth96_398.w)
      (add45 (x,4) berth96_398.q) (x,4) := by
  simpa [berth96_398,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2066 fit))

theorem berthMate96_399 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_399.hull) :
    Win n berth96_399.clock (add45 (x,4) berth96_399.w)
      (add45 (x,4) berth96_399.q) (x,4) := by
  simpa [berth96_399,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2044 fit))

theorem berthMate96_400 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_400.hull) :
    Win n berth96_400.clock (add45 (x,4) berth96_400.w)
      (add45 (x,4) berth96_400.q) (x,4) := by
  simpa [berth96_400,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2045 fit))

theorem berthMate96_401 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_401.hull) :
    Win n berth96_401.clock (add45 (x,4) berth96_401.w)
      (add45 (x,4) berth96_401.q) (x,4) := by
  simpa [berth96_401,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2066 fit))

theorem berthMate96_402 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_402.hull) :
    Win n berth96_402.clock (add45 (x,4) berth96_402.w)
      (add45 (x,4) berth96_402.q) (x,4) := by
  simpa [berth96_402,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2108 fit))

theorem berthMate96_403 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_403.hull) :
    Win n berth96_403.clock (add45 (x,4) berth96_403.w)
      (add45 (x,4) berth96_403.q) (x,4) := by
  simpa [berth96_403,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2108 fit))

theorem berthMate96_404 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_404.hull) :
    Win n berth96_404.clock (add45 (x,4) berth96_404.w)
      (add45 (x,4) berth96_404.q) (x,4) := by
  simpa [berth96_404,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1628 fit))

theorem berthMate96_405 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_405.hull) :
    Win n berth96_405.clock (add45 (x,4) berth96_405.w)
      (add45 (x,4) berth96_405.q) (x,4) := by
  simpa [berth96_405,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1628 fit))

theorem berthMate96_406 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_406.hull) :
    Win n berth96_406.clock (add45 (x,4) berth96_406.w)
      (add45 (x,4) berth96_406.q) (x,4) := by
  simpa [berth96_406,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_914 fit))

theorem berthMate96_407 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_407.hull) :
    Win n berth96_407.clock (add45 (x,4) berth96_407.w)
      (add45 (x,4) berth96_407.q) (x,4) := by
  simpa [berth96_407,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_914 fit))

theorem berthMate96_408 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_408.hull) :
    Win n berth96_408.clock (add45 (x,4) berth96_408.w)
      (add45 (x,4) berth96_408.q) (x,4) := by
  simpa [berth96_408,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1864 fit))

theorem berthMate96_409 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_409.hull) :
    Win n berth96_409.clock (add45 (x,4) berth96_409.w)
      (add45 (x,4) berth96_409.q) (x,4) := by
  simpa [berth96_409,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1864 fit))

theorem berthMate96_410 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_410.hull) :
    Win n berth96_410.clock (add45 (x,4) berth96_410.w)
      (add45 (x,4) berth96_410.q) (x,4) := by
  simpa [berth96_410,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1034 fit))

theorem berthMate96_411 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_411.hull) :
    Win n berth96_411.clock (add45 (x,4) berth96_411.w)
      (add45 (x,4) berth96_411.q) (x,4) := by
  simpa [berth96_411,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1034 fit))

theorem berthMate96_412 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_412.hull) :
    Win n berth96_412.clock (add45 (x,4) berth96_412.w)
      (add45 (x,4) berth96_412.q) (x,4) := by
  simpa [berth96_412,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1439 fit))

theorem berthMate96_413 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_413.hull) :
    Win n berth96_413.clock (add45 (x,4) berth96_413.w)
      (add45 (x,4) berth96_413.q) (x,4) := by
  simpa [berth96_413,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1439 fit))

theorem berthMate96_414 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_414.hull) :
    Win n berth96_414.clock (add45 (x,4) berth96_414.w)
      (add45 (x,4) berth96_414.q) (x,4) := by
  simpa [berth96_414,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2126 fit))

theorem berthMate96_415 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_415.hull) :
    Win n berth96_415.clock (add45 (x,4) berth96_415.w)
      (add45 (x,4) berth96_415.q) (x,4) := by
  simpa [berth96_415,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2130 fit))

theorem berthMate96_416 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_416.hull) :
    Win n berth96_416.clock (add45 (x,4) berth96_416.w)
      (add45 (x,4) berth96_416.q) (x,4) := by
  simpa [berth96_416,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2126 fit))

theorem berthMate96_417 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_417.hull) :
    Win n berth96_417.clock (add45 (x,4) berth96_417.w)
      (add45 (x,4) berth96_417.q) (x,4) := by
  simpa [berth96_417,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2130 fit))

theorem berthMate96_418 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_418.hull) :
    Win n berth96_418.clock (add45 (x,4) berth96_418.w)
      (add45 (x,4) berth96_418.q) (x,4) := by
  simpa [berth96_418,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2127 fit))

theorem berthMate96_419 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_419.hull) :
    Win n berth96_419.clock (add45 (x,4) berth96_419.w)
      (add45 (x,4) berth96_419.q) (x,4) := by
  simpa [berth96_419,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2127 fit))

theorem berthMate96_420 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_420.hull) :
    Win n berth96_420.clock (add45 (x,4) berth96_420.w)
      (add45 (x,4) berth96_420.q) (x,4) := by
  simpa [berth96_420,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1777 fit))

theorem berthMate96_421 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_421.hull) :
    Win n berth96_421.clock (add45 (x,4) berth96_421.w)
      (add45 (x,4) berth96_421.q) (x,4) := by
  simpa [berth96_421,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1777 fit))

theorem berthMate96_422 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_422.hull) :
    Win n berth96_422.clock (add45 (x,4) berth96_422.w)
      (add45 (x,4) berth96_422.q) (x,4) := by
  simpa [berth96_422,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1105 fit))

theorem berthMate96_423 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_423.hull) :
    Win n berth96_423.clock (add45 (x,4) berth96_423.w)
      (add45 (x,4) berth96_423.q) (x,4) := by
  simpa [berth96_423,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2131 fit))

theorem berthMate96_424 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_424.hull) :
    Win n berth96_424.clock (add45 (x,4) berth96_424.w)
      (add45 (x,4) berth96_424.q) (x,4) := by
  simpa [berth96_424,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1105 fit))

theorem berthMate96_425 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_425.hull) :
    Win n berth96_425.clock (add45 (x,4) berth96_425.w)
      (add45 (x,4) berth96_425.q) (x,4) := by
  simpa [berth96_425,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2131 fit))

theorem berthMate96_426 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_426.hull) :
    Win n berth96_426.clock (add45 (x,4) berth96_426.w)
      (add45 (x,4) berth96_426.q) (x,4) := by
  simpa [berth96_426,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2137 fit))

theorem berthMate96_427 {n : ℕ} {x : ℤ} (g : Room91 n x berth96_427.hull) :
    Win n berth96_427.clock (add45 (x,4) berth96_427.w)
      (add45 (x,4) berth96_427.q) (x,4) := by
  simpa [berth96_427,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2137 fit))

private def every96 (P : Landing96 → Prop) : List Landing96 → Prop
  | [] => True
  | a::l => P a ∧ every96 P l

private theorem readEvery96 {P : Landing96 → Prop} {l : List Landing96}
    {a : Landing96} (rows : every96 P l) (ha : a∈l) : P a := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl|tail
    · exact rows.1
    · exact ih rows.2 tail

theorem topLanding96 {n : ℕ} {x : ℤ} {b : Landing96}
    (hb : b∈topFoot96.toList) (g : Room91 n x b.hull) :
    Win n b.clock (add45 (x,4) b.w) (add45 (x,4) b.q) (x,4) := by
  have all : every96 (fun s => Room91 n x s.hull →
       Win n s.clock (add45 (x,4) s.w) (add45 (x,4) s.q) (x,4)) topFoot96.toList := by
    exact ⟨
      berthMate96_0,
      berthMate96_1,
      berthMate96_2,
      berthMate96_3,
      berthMate96_4,
      berthMate96_5,
      berthMate96_6,
      berthMate96_7,
      berthMate96_8,
      berthMate96_9,
      berthMate96_10,
      berthMate96_11,
      berthMate96_12,
      berthMate96_13,
      berthMate96_14,
      berthMate96_15,
      berthMate96_16,
      berthMate96_17,
      berthMate96_18,
      berthMate96_19,
      berthMate96_20,
      berthMate96_21,
      berthMate96_22,
      berthMate96_23,
      berthMate96_24,
      berthMate96_25,
      berthMate96_26,
      berthMate96_27,
      berthMate96_28,
      berthMate96_29,
      berthMate96_30,
      berthMate96_31,
      berthMate96_32,
      berthMate96_33,
      berthMate96_34,
      berthMate96_35,
      berthMate96_36,
      berthMate96_37,
      berthMate96_38,
      berthMate96_39,
      berthMate96_40,
      berthMate96_41,
      berthMate96_42,
      berthMate96_43,
      berthMate96_44,
      berthMate96_45,
      berthMate96_46,
      berthMate96_47,
      berthMate96_48,
      berthMate96_49,
      berthMate96_50,
      berthMate96_51,
      berthMate96_52,
      berthMate96_53,
      berthMate96_54,
      berthMate96_55,
      berthMate96_56,
      berthMate96_57,
      berthMate96_58,
      berthMate96_59,
      berthMate96_60,
      berthMate96_61,
      berthMate96_62,
      berthMate96_63,
      berthMate96_64,
      berthMate96_65,
      berthMate96_66,
      berthMate96_67,
      berthMate96_68,
      berthMate96_69,
      berthMate96_70,
      berthMate96_71,
      berthMate96_72,
      berthMate96_73,
      berthMate96_74,
      berthMate96_75,
      berthMate96_76,
      berthMate96_77,
      berthMate96_78,
      berthMate96_79,
      berthMate96_80,
      berthMate96_81,
      berthMate96_82,
      berthMate96_83,
      berthMate96_84,
      berthMate96_85,
      berthMate96_86,
      berthMate96_87,
      berthMate96_88,
      berthMate96_89,
      berthMate96_90,
      berthMate96_91,
      berthMate96_92,
      berthMate96_93,
      berthMate96_94,
      berthMate96_95,
      berthMate96_96,
      berthMate96_97,
      berthMate96_98,
      berthMate96_99,
      berthMate96_100,
      berthMate96_101,
      berthMate96_102,
      berthMate96_103,
      berthMate96_104,
      berthMate96_105,
      berthMate96_106,
      berthMate96_107,
      berthMate96_108,
      berthMate96_109,
      berthMate96_110,
      berthMate96_111,
      berthMate96_112,
      berthMate96_113,
      berthMate96_114,
      berthMate96_115,
      berthMate96_116,
      berthMate96_117,
      berthMate96_118,
      berthMate96_119,
      berthMate96_120,
      berthMate96_121,
      berthMate96_122,
      berthMate96_123,
      berthMate96_124,
      berthMate96_125,
      berthMate96_126,
      berthMate96_127,
      berthMate96_128,
      berthMate96_129,
      berthMate96_130,
      berthMate96_131,
      berthMate96_132,
      berthMate96_133,
      berthMate96_134,
      berthMate96_135,
      berthMate96_136,
      berthMate96_137,
      berthMate96_138,
      berthMate96_139,
      berthMate96_140,
      berthMate96_141,
      berthMate96_142,
      berthMate96_143,
      berthMate96_144,
      berthMate96_145,
      berthMate96_146,
      berthMate96_147,
      berthMate96_148,
      berthMate96_149,
      berthMate96_150,
      berthMate96_151,
      berthMate96_152,
      berthMate96_153,
      berthMate96_154,
      berthMate96_155,
      berthMate96_156,
      berthMate96_157,
      berthMate96_158,
      berthMate96_159,
      berthMate96_160,
      berthMate96_161,
      berthMate96_162,
      berthMate96_163,
      berthMate96_164,
      berthMate96_165,
      berthMate96_166,
      berthMate96_167,
      berthMate96_168,
      berthMate96_169,
      berthMate96_170,
      berthMate96_171,
      berthMate96_172,
      berthMate96_173,
      berthMate96_174,
      berthMate96_175,
      berthMate96_176,
      berthMate96_177,
      berthMate96_178,
      berthMate96_179,
      berthMate96_180,
      berthMate96_181,
      berthMate96_182,
      berthMate96_183,
      berthMate96_184,
      berthMate96_185,
      berthMate96_186,
      berthMate96_187,
      berthMate96_188,
      berthMate96_189,
      berthMate96_190,
      berthMate96_191,
      berthMate96_192,
      berthMate96_193,
      berthMate96_194,
      berthMate96_195,
      berthMate96_196,
      berthMate96_197,
      berthMate96_198,
      berthMate96_199,
      berthMate96_200,
      berthMate96_201,
      berthMate96_202,
      berthMate96_203,
      berthMate96_204,
      berthMate96_205,
      berthMate96_206,
      berthMate96_207,
      berthMate96_208,
      berthMate96_209,
      berthMate96_210,
      berthMate96_211,
      berthMate96_212,
      berthMate96_213,
      berthMate96_214,
      berthMate96_215,
      berthMate96_216,
      berthMate96_217,
      berthMate96_218,
      berthMate96_219,
      berthMate96_220,
      berthMate96_221,
      berthMate96_222,
      berthMate96_223,
      berthMate96_224,
      berthMate96_225,
      berthMate96_226,
      berthMate96_227,
      berthMate96_228,
      berthMate96_229,
      berthMate96_230,
      berthMate96_231,
      berthMate96_232,
      berthMate96_233,
      berthMate96_234,
      berthMate96_235,
      berthMate96_236,
      berthMate96_237,
      berthMate96_238,
      berthMate96_239,
      berthMate96_240,
      berthMate96_241,
      berthMate96_242,
      berthMate96_243,
      berthMate96_244,
      berthMate96_245,
      berthMate96_246,
      berthMate96_247,
      berthMate96_248,
      berthMate96_249,
      berthMate96_250,
      berthMate96_251,
      berthMate96_252,
      berthMate96_253,
      berthMate96_254,
      berthMate96_255,
      berthMate96_256,
      berthMate96_257,
      berthMate96_258,
      berthMate96_259,
      berthMate96_260,
      berthMate96_261,
      berthMate96_262,
      berthMate96_263,
      berthMate96_264,
      berthMate96_265,
      berthMate96_266,
      berthMate96_267,
      berthMate96_268,
      berthMate96_269,
      berthMate96_270,
      berthMate96_271,
      berthMate96_272,
      berthMate96_273,
      berthMate96_274,
      berthMate96_275,
      berthMate96_276,
      berthMate96_277,
      berthMate96_278,
      berthMate96_279,
      berthMate96_280,
      berthMate96_281,
      berthMate96_282,
      berthMate96_283,
      berthMate96_284,
      berthMate96_285,
      berthMate96_286,
      berthMate96_287,
      berthMate96_288,
      berthMate96_289,
      berthMate96_290,
      berthMate96_291,
      berthMate96_292,
      berthMate96_293,
      berthMate96_294,
      berthMate96_295,
      berthMate96_296,
      berthMate96_297,
      berthMate96_298,
      berthMate96_299,
      berthMate96_300,
      berthMate96_301,
      berthMate96_302,
      berthMate96_303,
      berthMate96_304,
      berthMate96_305,
      berthMate96_306,
      berthMate96_307,
      berthMate96_308,
      berthMate96_309,
      berthMate96_310,
      berthMate96_311,
      berthMate96_312,
      berthMate96_313,
      berthMate96_314,
      berthMate96_315,
      berthMate96_316,
      berthMate96_317,
      berthMate96_318,
      berthMate96_319,
      berthMate96_320,
      berthMate96_321,
      berthMate96_322,
      berthMate96_323,
      berthMate96_324,
      berthMate96_325,
      berthMate96_326,
      berthMate96_327,
      berthMate96_328,
      berthMate96_329,
      berthMate96_330,
      berthMate96_331,
      berthMate96_332,
      berthMate96_333,
      berthMate96_334,
      berthMate96_335,
      berthMate96_336,
      berthMate96_337,
      berthMate96_338,
      berthMate96_339,
      berthMate96_340,
      berthMate96_341,
      berthMate96_342,
      berthMate96_343,
      berthMate96_344,
      berthMate96_345,
      berthMate96_346,
      berthMate96_347,
      berthMate96_348,
      berthMate96_349,
      berthMate96_350,
      berthMate96_351,
      berthMate96_352,
      berthMate96_353,
      berthMate96_354,
      berthMate96_355,
      berthMate96_356,
      berthMate96_357,
      berthMate96_358,
      berthMate96_359,
      berthMate96_360,
      berthMate96_361,
      berthMate96_362,
      berthMate96_363,
      berthMate96_364,
      berthMate96_365,
      berthMate96_366,
      berthMate96_367,
      berthMate96_368,
      berthMate96_369,
      berthMate96_370,
      berthMate96_371,
      berthMate96_372,
      berthMate96_373,
      berthMate96_374,
      berthMate96_375,
      berthMate96_376,
      berthMate96_377,
      berthMate96_378,
      berthMate96_379,
      berthMate96_380,
      berthMate96_381,
      berthMate96_382,
      berthMate96_383,
      berthMate96_384,
      berthMate96_385,
      berthMate96_386,
      berthMate96_387,
      berthMate96_388,
      berthMate96_389,
      berthMate96_390,
      berthMate96_391,
      berthMate96_392,
      berthMate96_393,
      berthMate96_394,
      berthMate96_395,
      berthMate96_396,
      berthMate96_397,
      berthMate96_398,
      berthMate96_399,
      berthMate96_400,
      berthMate96_401,
      berthMate96_402,
      berthMate96_403,
      berthMate96_404,
      berthMate96_405,
      berthMate96_406,
      berthMate96_407,
      berthMate96_408,
      berthMate96_409,
      berthMate96_410,
      berthMate96_411,
      berthMate96_412,
      berthMate96_413,
      berthMate96_414,
      berthMate96_415,
      berthMate96_416,
      berthMate96_417,
      berthMate96_418,
      berthMate96_419,
      berthMate96_420,
      berthMate96_421,
      berthMate96_422,
      berthMate96_423,
      berthMate96_424,
      berthMate96_425,
      berthMate96_426,
      berthMate96_427,
      True.intro⟩
  exact readEvery96 all hb g

#print axioms topLanding96

end OMA.S_oeis_a225551.SolUpper96
