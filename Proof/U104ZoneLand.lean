import U104Foot1004
import U104Foot1101
import U104Foot1102
import U104Foot1103
import U104Foot1200
import U104Foot1201
import U104Foot1202
import U104Foot1203
import U104Foot1204
import U104Foot1300
import U104Foot1301
import U104Foot1302
import U104Foot1303
import U104Foot1400
import U104Foot1401
import U104Foot1402
import U104Foot1500
import U104Foot1501
import U104Foot1600
import U104Foot1700
import U104Foot1800
import U104ZoneData
import U92Plan00
import U92Plan01
import U92Plan02
import U92Plan03
import U92Plan04
import U92Plan07
import U93Rows0800
import U93Rows1000
import U93Rows1002
import U93Rows1100
import U93Rows1101
import U93Rows1200
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U93Rows1400
import U93Rows1401
import U94Feet0900
import U94Feet1000
import U94Feet1100
import U94Feet1200
import U95Root
import U96Foot1000
import U96Foot1100
import U96Foot1101
import U96Foot1102
import U96Foot1200
import U96Foot1201
import U96Foot1202
import U96Foot1300
import U96Foot1301
import U96Foot1400
import U96Foot1600
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem berthMate104_0 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_0.hull) :
    Win n berth104_0.clock (add45 (x,4) berth104_0.w)
      (add45 (x,4) berth104_0.q) (x,4) := by
  simpa [berth104_0,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3085 fit))

theorem berthMate104_1 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_1.hull) :
    Win n berth104_1.clock (add45 (x,4) berth104_1.w)
      (add45 (x,4) berth104_1.q) (x,4) := by
  simpa [berth104_1,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2696 fit))

theorem berthMate104_2 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_2.hull) :
    Win n berth104_2.clock (add45 (x,4) berth104_2.w)
      (add45 (x,4) berth104_2.q) (x,4) := by
  simpa [berth104_2,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3085 fit))

theorem berthMate104_3 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_3.hull) :
    Win n berth104_3.clock (add45 (x,4) berth104_3.w)
      (add45 (x,4) berth104_3.q) (x,4) := by
  simpa [berth104_3,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2696 fit))

theorem berthMate104_4 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_4.hull) :
    Win n berth104_4.clock (add45 (x,4) berth104_4.w)
      (add45 (x,4) berth104_4.q) (x,4) := by
  simpa [berth104_4,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2443 fit))

theorem berthMate104_5 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_5.hull) :
    Win n berth104_5.clock (add45 (x,4) berth104_5.w)
      (add45 (x,4) berth104_5.q) (x,4) := by
  simpa [berth104_5,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5175 fit))

theorem berthMate104_6 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_6.hull) :
    Win n berth104_6.clock (add45 (x,4) berth104_6.w)
      (add45 (x,4) berth104_6.q) (x,4) := by
  simpa [berth104_6,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3233 fit))

theorem berthMate104_7 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_7.hull) :
    Win n berth104_7.clock (add45 (x,4) berth104_7.w)
      (add45 (x,4) berth104_7.q) (x,4) := by
  simpa [berth104_7,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2443 fit))

theorem berthMate104_8 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_8.hull) :
    Win n berth104_8.clock (add45 (x,4) berth104_8.w)
      (add45 (x,4) berth104_8.q) (x,4) := by
  simpa [berth104_8,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5175 fit))

theorem berthMate104_9 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_9.hull) :
    Win n berth104_9.clock (add45 (x,4) berth104_9.w)
      (add45 (x,4) berth104_9.q) (x,4) := by
  simpa [berth104_9,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3233 fit))

theorem berthMate104_10 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_10.hull) :
    Win n berth104_10.clock (add45 (x,4) berth104_10.w)
      (add45 (x,4) berth104_10.q) (x,4) := by
  simpa [berth104_10,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1600 fit))

theorem berthMate104_11 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_11.hull) :
    Win n berth104_11.clock (add45 (x,4) berth104_11.w)
      (add45 (x,4) berth104_11.q) (x,4) := by
  simpa [berth104_11,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3202 fit))

theorem berthMate104_12 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_12.hull) :
    Win n berth104_12.clock (add45 (x,4) berth104_12.w)
      (add45 (x,4) berth104_12.q) (x,4) := by
  simpa [berth104_12,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1414 fit))

theorem berthMate104_13 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_13.hull) :
    Win n berth104_13.clock (add45 (x,4) berth104_13.w)
      (add45 (x,4) berth104_13.q) (x,4) := by
  simpa [berth104_13,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1600 fit))

theorem berthMate104_14 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_14.hull) :
    Win n berth104_14.clock (add45 (x,4) berth104_14.w)
      (add45 (x,4) berth104_14.q) (x,4) := by
  simpa [berth104_14,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3202 fit))

theorem berthMate104_15 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_15.hull) :
    Win n berth104_15.clock (add45 (x,4) berth104_15.w)
      (add45 (x,4) berth104_15.q) (x,4) := by
  simpa [berth104_15,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1414 fit))

theorem berthMate104_16 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_16.hull) :
    Win n berth104_16.clock (add45 (x,4) berth104_16.w)
      (add45 (x,4) berth104_16.q) (x,4) := by
  simpa [berth104_16,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2407 fit))

theorem berthMate104_17 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_17.hull) :
    Win n berth104_17.clock (add45 (x,4) berth104_17.w)
      (add45 (x,4) berth104_17.q) (x,4) := by
  simpa [berth104_17,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2742 fit))

theorem berthMate104_18 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_18.hull) :
    Win n berth104_18.clock (add45 (x,4) berth104_18.w)
      (add45 (x,4) berth104_18.q) (x,4) := by
  simpa [berth104_18,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2407 fit))

theorem berthMate104_19 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_19.hull) :
    Win n berth104_19.clock (add45 (x,4) berth104_19.w)
      (add45 (x,4) berth104_19.q) (x,4) := by
  simpa [berth104_19,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2742 fit))

theorem berthMate104_20 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_20.hull) :
    Win n berth104_20.clock (add45 (x,4) berth104_20.w)
      (add45 (x,4) berth104_20.q) (x,4) := by
  simpa [berth104_20,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,11,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_0 fit))

theorem berthMate104_21 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_21.hull) :
    Win n berth104_21.clock (add45 (x,4) berth104_21.w)
      (add45 (x,4) berth104_21.q) (x,4) := by
  simpa [berth104_21,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3608 fit))

theorem berthMate104_22 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_22.hull) :
    Win n berth104_22.clock (add45 (x,4) berth104_22.w)
      (add45 (x,4) berth104_22.q) (x,4) := by
  simpa [berth104_22,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,11,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_0 fit))

theorem berthMate104_23 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_23.hull) :
    Win n berth104_23.clock (add45 (x,4) berth104_23.w)
      (add45 (x,4) berth104_23.q) (x,4) := by
  simpa [berth104_23,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3608 fit))

theorem berthMate104_24 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_24.hull) :
    Win n berth104_24.clock (add45 (x,4) berth104_24.w)
      (add45 (x,4) berth104_24.q) (x,4) := by
  simpa [berth104_24,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3781 fit))

theorem berthMate104_25 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_25.hull) :
    Win n berth104_25.clock (add45 (x,4) berth104_25.w)
      (add45 (x,4) berth104_25.q) (x,4) := by
  simpa [berth104_25,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,11,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3693 fit))

theorem berthMate104_26 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_26.hull) :
    Win n berth104_26.clock (add45 (x,4) berth104_26.w)
      (add45 (x,4) berth104_26.q) (x,4) := by
  simpa [berth104_26,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3781 fit))

theorem berthMate104_27 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_27.hull) :
    Win n berth104_27.clock (add45 (x,4) berth104_27.w)
      (add45 (x,4) berth104_27.q) (x,4) := by
  simpa [berth104_27,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,11,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3693 fit))

theorem berthMate104_28 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_28.hull) :
    Win n berth104_28.clock (add45 (x,4) berth104_28.w)
      (add45 (x,4) berth104_28.q) (x,4) := by
  simpa [berth104_28,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3170 fit))

theorem berthMate104_29 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_29.hull) :
    Win n berth104_29.clock (add45 (x,4) berth104_29.w)
      (add45 (x,4) berth104_29.q) (x,4) := by
  simpa [berth104_29,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3118 fit))

theorem berthMate104_30 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_30.hull) :
    Win n berth104_30.clock (add45 (x,4) berth104_30.w)
      (add45 (x,4) berth104_30.q) (x,4) := by
  simpa [berth104_30,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3170 fit))

theorem berthMate104_31 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_31.hull) :
    Win n berth104_31.clock (add45 (x,4) berth104_31.w)
      (add45 (x,4) berth104_31.q) (x,4) := by
  simpa [berth104_31,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3118 fit))

theorem berthMate104_32 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_32.hull) :
    Win n berth104_32.clock (add45 (x,4) berth104_32.w)
      (add45 (x,4) berth104_32.q) (x,4) := by
  simpa [berth104_32,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3644 fit))

theorem berthMate104_33 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_33.hull) :
    Win n berth104_33.clock (add45 (x,4) berth104_33.w)
      (add45 (x,4) berth104_33.q) (x,4) := by
  simpa [berth104_33,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3648 fit))

theorem berthMate104_34 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_34.hull) :
    Win n berth104_34.clock (add45 (x,4) berth104_34.w)
      (add45 (x,4) berth104_34.q) (x,4) := by
  simpa [berth104_34,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3644 fit))

theorem berthMate104_35 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_35.hull) :
    Win n berth104_35.clock (add45 (x,4) berth104_35.w)
      (add45 (x,4) berth104_35.q) (x,4) := by
  simpa [berth104_35,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3648 fit))

theorem berthMate104_36 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_36.hull) :
    Win n berth104_36.clock (add45 (x,4) berth104_36.w)
      (add45 (x,4) berth104_36.q) (x,4) := by
  simpa [berth104_36,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2579 fit))

theorem berthMate104_37 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_37.hull) :
    Win n berth104_37.clock (add45 (x,4) berth104_37.w)
      (add45 (x,4) berth104_37.q) (x,4) := by
  simpa [berth104_37,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3178 fit))

theorem berthMate104_38 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_38.hull) :
    Win n berth104_38.clock (add45 (x,4) berth104_38.w)
      (add45 (x,4) berth104_38.q) (x,4) := by
  simpa [berth104_38,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3369 fit))

theorem berthMate104_39 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_39.hull) :
    Win n berth104_39.clock (add45 (x,4) berth104_39.w)
      (add45 (x,4) berth104_39.q) (x,4) := by
  simpa [berth104_39,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2579 fit))

theorem berthMate104_40 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_40.hull) :
    Win n berth104_40.clock (add45 (x,4) berth104_40.w)
      (add45 (x,4) berth104_40.q) (x,4) := by
  simpa [berth104_40,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3178 fit))

theorem berthMate104_41 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_41.hull) :
    Win n berth104_41.clock (add45 (x,4) berth104_41.w)
      (add45 (x,4) berth104_41.q) (x,4) := by
  simpa [berth104_41,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3369 fit))

theorem berthMate104_42 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_42.hull) :
    Win n berth104_42.clock (add45 (x,4) berth104_42.w)
      (add45 (x,4) berth104_42.q) (x,4) := by
  simpa [berth104_42,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2209 fit))

theorem berthMate104_43 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_43.hull) :
    Win n berth104_43.clock (add45 (x,4) berth104_43.w)
      (add45 (x,4) berth104_43.q) (x,4) := by
  simpa [berth104_43,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2354 fit))

theorem berthMate104_44 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_44.hull) :
    Win n berth104_44.clock (add45 (x,4) berth104_44.w)
      (add45 (x,4) berth104_44.q) (x,4) := by
  simpa [berth104_44,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2209 fit))

theorem berthMate104_45 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_45.hull) :
    Win n berth104_45.clock (add45 (x,4) berth104_45.w)
      (add45 (x,4) berth104_45.q) (x,4) := by
  simpa [berth104_45,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2354 fit))

theorem berthMate104_46 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_46.hull) :
    Win n berth104_46.clock (add45 (x,4) berth104_46.w)
      (add45 (x,4) berth104_46.q) (x,4) := by
  simpa [berth104_46,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3669 fit))

theorem berthMate104_47 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_47.hull) :
    Win n berth104_47.clock (add45 (x,4) berth104_47.w)
      (add45 (x,4) berth104_47.q) (x,4) := by
  simpa [berth104_47,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3669 fit))

theorem berthMate104_48 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_48.hull) :
    Win n berth104_48.clock (add45 (x,4) berth104_48.w)
      (add45 (x,4) berth104_48.q) (x,4) := by
  simpa [berth104_48,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1567 fit))

theorem berthMate104_49 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_49.hull) :
    Win n berth104_49.clock (add45 (x,4) berth104_49.w)
      (add45 (x,4) berth104_49.q) (x,4) := by
  simpa [berth104_49,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1576 fit))

theorem berthMate104_50 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_50.hull) :
    Win n berth104_50.clock (add45 (x,4) berth104_50.w)
      (add45 (x,4) berth104_50.q) (x,4) := by
  simpa [berth104_50,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1567 fit))

theorem berthMate104_51 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_51.hull) :
    Win n berth104_51.clock (add45 (x,4) berth104_51.w)
      (add45 (x,4) berth104_51.q) (x,4) := by
  simpa [berth104_51,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1576 fit))

theorem berthMate104_52 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_52.hull) :
    Win n berth104_52.clock (add45 (x,4) berth104_52.w)
      (add45 (x,4) berth104_52.q) (x,4) := by
  simpa [berth104_52,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4797 fit))

theorem berthMate104_53 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_53.hull) :
    Win n berth104_53.clock (add45 (x,4) berth104_53.w)
      (add45 (x,4) berth104_53.q) (x,4) := by
  simpa [berth104_53,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2476 fit))

theorem berthMate104_54 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_54.hull) :
    Win n berth104_54.clock (add45 (x,4) berth104_54.w)
      (add45 (x,4) berth104_54.q) (x,4) := by
  simpa [berth104_54,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_4797 fit))

theorem berthMate104_55 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_55.hull) :
    Win n berth104_55.clock (add45 (x,4) berth104_55.w)
      (add45 (x,4) berth104_55.q) (x,4) := by
  simpa [berth104_55,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2476 fit))

theorem berthMate104_56 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_56.hull) :
    Win n berth104_56.clock (add45 (x,4) berth104_56.w)
      (add45 (x,4) berth104_56.q) (x,4) := by
  simpa [berth104_56,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2355 fit))

theorem berthMate104_57 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_57.hull) :
    Win n berth104_57.clock (add45 (x,4) berth104_57.w)
      (add45 (x,4) berth104_57.q) (x,4) := by
  simpa [berth104_57,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2285 fit))

theorem berthMate104_58 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_58.hull) :
    Win n berth104_58.clock (add45 (x,4) berth104_58.w)
      (add45 (x,4) berth104_58.q) (x,4) := by
  simpa [berth104_58,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2355 fit))

theorem berthMate104_59 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_59.hull) :
    Win n berth104_59.clock (add45 (x,4) berth104_59.w)
      (add45 (x,4) berth104_59.q) (x,4) := by
  simpa [berth104_59,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2285 fit))

theorem berthMate104_60 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_60.hull) :
    Win n berth104_60.clock (add45 (x,4) berth104_60.w)
      (add45 (x,4) berth104_60.q) (x,4) := by
  simpa [berth104_60,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3811 fit))

theorem berthMate104_61 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_61.hull) :
    Win n berth104_61.clock (add45 (x,4) berth104_61.w)
      (add45 (x,4) berth104_61.q) (x,4) := by
  simpa [berth104_61,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3811 fit))

theorem berthMate104_62 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_62.hull) :
    Win n berth104_62.clock (add45 (x,4) berth104_62.w)
      (add45 (x,4) berth104_62.q) (x,4) := by
  simpa [berth104_62,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3691 fit))

theorem berthMate104_63 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_63.hull) :
    Win n berth104_63.clock (add45 (x,4) berth104_63.w)
      (add45 (x,4) berth104_63.q) (x,4) := by
  simpa [berth104_63,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1006 fit))

theorem berthMate104_64 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_64.hull) :
    Win n berth104_64.clock (add45 (x,4) berth104_64.w)
      (add45 (x,4) berth104_64.q) (x,4) := by
  simpa [berth104_64,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3691 fit))

theorem berthMate104_65 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_65.hull) :
    Win n berth104_65.clock (add45 (x,4) berth104_65.w)
      (add45 (x,4) berth104_65.q) (x,4) := by
  simpa [berth104_65,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1006 fit))

theorem berthMate104_66 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_66.hull) :
    Win n berth104_66.clock (add45 (x,4) berth104_66.w)
      (add45 (x,4) berth104_66.q) (x,4) := by
  simpa [berth104_66,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_215 fit))

theorem berthMate104_67 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_67.hull) :
    Win n berth104_67.clock (add45 (x,4) berth104_67.w)
      (add45 (x,4) berth104_67.q) (x,4) := by
  simpa [berth104_67,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2963 fit))

theorem berthMate104_68 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_68.hull) :
    Win n berth104_68.clock (add45 (x,4) berth104_68.w)
      (add45 (x,4) berth104_68.q) (x,4) := by
  simpa [berth104_68,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_215 fit))

theorem berthMate104_69 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_69.hull) :
    Win n berth104_69.clock (add45 (x,4) berth104_69.w)
      (add45 (x,4) berth104_69.q) (x,4) := by
  simpa [berth104_69,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2963 fit))

theorem berthMate104_70 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_70.hull) :
    Win n berth104_70.clock (add45 (x,4) berth104_70.w)
      (add45 (x,4) berth104_70.q) (x,4) := by
  simpa [berth104_70,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_480 fit))

theorem berthMate104_71 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_71.hull) :
    Win n berth104_71.clock (add45 (x,4) berth104_71.w)
      (add45 (x,4) berth104_71.q) (x,4) := by
  simpa [berth104_71,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_224 fit))

theorem berthMate104_72 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_72.hull) :
    Win n berth104_72.clock (add45 (x,4) berth104_72.w)
      (add45 (x,4) berth104_72.q) (x,4) := by
  simpa [berth104_72,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_231 fit))

theorem berthMate104_73 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_73.hull) :
    Win n berth104_73.clock (add45 (x,4) berth104_73.w)
      (add45 (x,4) berth104_73.q) (x,4) := by
  simpa [berth104_73,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_480 fit))

theorem berthMate104_74 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_74.hull) :
    Win n berth104_74.clock (add45 (x,4) berth104_74.w)
      (add45 (x,4) berth104_74.q) (x,4) := by
  simpa [berth104_74,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_224 fit))

theorem berthMate104_75 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_75.hull) :
    Win n berth104_75.clock (add45 (x,4) berth104_75.w)
      (add45 (x,4) berth104_75.q) (x,4) := by
  simpa [berth104_75,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_231 fit))

theorem berthMate104_76 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_76.hull) :
    Win n berth104_76.clock (add45 (x,4) berth104_76.w)
      (add45 (x,4) berth104_76.q) (x,4) := by
  simpa [berth104_76,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1509 fit))

theorem berthMate104_77 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_77.hull) :
    Win n berth104_77.clock (add45 (x,4) berth104_77.w)
      (add45 (x,4) berth104_77.q) (x,4) := by
  simpa [berth104_77,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1510 fit))

theorem berthMate104_78 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_78.hull) :
    Win n berth104_78.clock (add45 (x,4) berth104_78.w)
      (add45 (x,4) berth104_78.q) (x,4) := by
  simpa [berth104_78,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1540 fit))

theorem berthMate104_79 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_79.hull) :
    Win n berth104_79.clock (add45 (x,4) berth104_79.w)
      (add45 (x,4) berth104_79.q) (x,4) := by
  simpa [berth104_79,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1509 fit))

theorem berthMate104_80 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_80.hull) :
    Win n berth104_80.clock (add45 (x,4) berth104_80.w)
      (add45 (x,4) berth104_80.q) (x,4) := by
  simpa [berth104_80,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1510 fit))

theorem berthMate104_81 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_81.hull) :
    Win n berth104_81.clock (add45 (x,4) berth104_81.w)
      (add45 (x,4) berth104_81.q) (x,4) := by
  simpa [berth104_81,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1540 fit))

theorem berthMate104_82 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_82.hull) :
    Win n berth104_82.clock (add45 (x,4) berth104_82.w)
      (add45 (x,4) berth104_82.q) (x,4) := by
  simpa [berth104_82,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2437 fit))

theorem berthMate104_83 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_83.hull) :
    Win n berth104_83.clock (add45 (x,4) berth104_83.w)
      (add45 (x,4) berth104_83.q) (x,4) := by
  simpa [berth104_83,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2737 fit))

theorem berthMate104_84 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_84.hull) :
    Win n berth104_84.clock (add45 (x,4) berth104_84.w)
      (add45 (x,4) berth104_84.q) (x,4) := by
  simpa [berth104_84,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2437 fit))

theorem berthMate104_85 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_85.hull) :
    Win n berth104_85.clock (add45 (x,4) berth104_85.w)
      (add45 (x,4) berth104_85.q) (x,4) := by
  simpa [berth104_85,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2737 fit))

theorem berthMate104_86 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_86.hull) :
    Win n berth104_86.clock (add45 (x,4) berth104_86.w)
      (add45 (x,4) berth104_86.q) (x,4) := by
  simpa [berth104_86,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2426 fit))

theorem berthMate104_87 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_87.hull) :
    Win n berth104_87.clock (add45 (x,4) berth104_87.w)
      (add45 (x,4) berth104_87.q) (x,4) := by
  simpa [berth104_87,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2578 fit))

theorem berthMate104_88 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_88.hull) :
    Win n berth104_88.clock (add45 (x,4) berth104_88.w)
      (add45 (x,4) berth104_88.q) (x,4) := by
  simpa [berth104_88,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2426 fit))

theorem berthMate104_89 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_89.hull) :
    Win n berth104_89.clock (add45 (x,4) berth104_89.w)
      (add45 (x,4) berth104_89.q) (x,4) := by
  simpa [berth104_89,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2578 fit))

theorem berthMate104_90 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_90.hull) :
    Win n berth104_90.clock (add45 (x,4) berth104_90.w)
      (add45 (x,4) berth104_90.q) (x,4) := by
  simpa [berth104_90,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2741 fit))

theorem berthMate104_91 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_91.hull) :
    Win n berth104_91.clock (add45 (x,4) berth104_91.w)
      (add45 (x,4) berth104_91.q) (x,4) := by
  simpa [berth104_91,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2743 fit))

theorem berthMate104_92 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_92.hull) :
    Win n berth104_92.clock (add45 (x,4) berth104_92.w)
      (add45 (x,4) berth104_92.q) (x,4) := by
  simpa [berth104_92,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2741 fit))

theorem berthMate104_93 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_93.hull) :
    Win n berth104_93.clock (add45 (x,4) berth104_93.w)
      (add45 (x,4) berth104_93.q) (x,4) := by
  simpa [berth104_93,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2743 fit))

theorem berthMate104_94 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_94.hull) :
    Win n berth104_94.clock (add45 (x,4) berth104_94.w)
      (add45 (x,4) berth104_94.q) (x,4) := by
  simpa [berth104_94,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2408 fit))

theorem berthMate104_95 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_95.hull) :
    Win n berth104_95.clock (add45 (x,4) berth104_95.w)
      (add45 (x,4) berth104_95.q) (x,4) := by
  simpa [berth104_95,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2408 fit))

theorem berthMate104_96 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_96.hull) :
    Win n berth104_96.clock (add45 (x,4) berth104_96.w)
      (add45 (x,4) berth104_96.q) (x,4) := by
  simpa [berth104_96,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_12 fit))

theorem berthMate104_97 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_97.hull) :
    Win n berth104_97.clock (add45 (x,4) berth104_97.w)
      (add45 (x,4) berth104_97.q) (x,4) := by
  simpa [berth104_97,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2679 fit))

theorem berthMate104_98 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_98.hull) :
    Win n berth104_98.clock (add45 (x,4) berth104_98.w)
      (add45 (x,4) berth104_98.q) (x,4) := by
  simpa [berth104_98,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_12 fit))

theorem berthMate104_99 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_99.hull) :
    Win n berth104_99.clock (add45 (x,4) berth104_99.w)
      (add45 (x,4) berth104_99.q) (x,4) := by
  simpa [berth104_99,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2679 fit))

theorem berthMate104_100 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_100.hull) :
    Win n berth104_100.clock (add45 (x,4) berth104_100.w)
      (add45 (x,4) berth104_100.q) (x,4) := by
  simpa [berth104_100,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_463 fit))

theorem berthMate104_101 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_101.hull) :
    Win n berth104_101.clock (add45 (x,4) berth104_101.w)
      (add45 (x,4) berth104_101.q) (x,4) := by
  simpa [berth104_101,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_463 fit))

theorem berthMate104_102 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_102.hull) :
    Win n berth104_102.clock (add45 (x,4) berth104_102.w)
      (add45 (x,4) berth104_102.q) (x,4) := by
  simpa [berth104_102,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_779 fit))

theorem berthMate104_103 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_103.hull) :
    Win n berth104_103.clock (add45 (x,4) berth104_103.w)
      (add45 (x,4) berth104_103.q) (x,4) := by
  simpa [berth104_103,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_777 fit))

theorem berthMate104_104 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_104.hull) :
    Win n berth104_104.clock (add45 (x,4) berth104_104.w)
      (add45 (x,4) berth104_104.q) (x,4) := by
  simpa [berth104_104,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_779 fit))

theorem berthMate104_105 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_105.hull) :
    Win n berth104_105.clock (add45 (x,4) berth104_105.w)
      (add45 (x,4) berth104_105.q) (x,4) := by
  simpa [berth104_105,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_777 fit))

theorem berthMate104_106 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_106.hull) :
    Win n berth104_106.clock (add45 (x,4) berth104_106.w)
      (add45 (x,4) berth104_106.q) (x,4) := by
  simpa [berth104_106,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_778 fit))

theorem berthMate104_107 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_107.hull) :
    Win n berth104_107.clock (add45 (x,4) berth104_107.w)
      (add45 (x,4) berth104_107.q) (x,4) := by
  simpa [berth104_107,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_778 fit))

theorem berthMate104_108 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_108.hull) :
    Win n berth104_108.clock (add45 (x,4) berth104_108.w)
      (add45 (x,4) berth104_108.q) (x,4) := by
  simpa [berth104_108,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2180 fit))

theorem berthMate104_109 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_109.hull) :
    Win n berth104_109.clock (add45 (x,4) berth104_109.w)
      (add45 (x,4) berth104_109.q) (x,4) := by
  simpa [berth104_109,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2188 fit))

theorem berthMate104_110 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_110.hull) :
    Win n berth104_110.clock (add45 (x,4) berth104_110.w)
      (add45 (x,4) berth104_110.q) (x,4) := by
  simpa [berth104_110,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2180 fit))

theorem berthMate104_111 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_111.hull) :
    Win n berth104_111.clock (add45 (x,4) berth104_111.w)
      (add45 (x,4) berth104_111.q) (x,4) := by
  simpa [berth104_111,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2188 fit))

theorem berthMate104_112 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_112.hull) :
    Win n berth104_112.clock (add45 (x,4) berth104_112.w)
      (add45 (x,4) berth104_112.q) (x,4) := by
  simpa [berth104_112,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2418 fit))

theorem berthMate104_113 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_113.hull) :
    Win n berth104_113.clock (add45 (x,4) berth104_113.w)
      (add45 (x,4) berth104_113.q) (x,4) := by
  simpa [berth104_113,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2418 fit))

theorem berthMate104_114 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_114.hull) :
    Win n berth104_114.clock (add45 (x,4) berth104_114.w)
      (add45 (x,4) berth104_114.q) (x,4) := by
  simpa [berth104_114,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2356 fit))

theorem berthMate104_115 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_115.hull) :
    Win n berth104_115.clock (add45 (x,4) berth104_115.w)
      (add45 (x,4) berth104_115.q) (x,4) := by
  simpa [berth104_115,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3654 fit))

theorem berthMate104_116 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_116.hull) :
    Win n berth104_116.clock (add45 (x,4) berth104_116.w)
      (add45 (x,4) berth104_116.q) (x,4) := by
  simpa [berth104_116,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2356 fit))

theorem berthMate104_117 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_117.hull) :
    Win n berth104_117.clock (add45 (x,4) berth104_117.w)
      (add45 (x,4) berth104_117.q) (x,4) := by
  simpa [berth104_117,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3654 fit))

theorem berthMate104_118 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_118.hull) :
    Win n berth104_118.clock (add45 (x,4) berth104_118.w)
      (add45 (x,4) berth104_118.q) (x,4) := by
  simpa [berth104_118,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3675 fit))

theorem berthMate104_119 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_119.hull) :
    Win n berth104_119.clock (add45 (x,4) berth104_119.w)
      (add45 (x,4) berth104_119.q) (x,4) := by
  simpa [berth104_119,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3679 fit))

theorem berthMate104_120 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_120.hull) :
    Win n berth104_120.clock (add45 (x,4) berth104_120.w)
      (add45 (x,4) berth104_120.q) (x,4) := by
  simpa [berth104_120,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3675 fit))

theorem berthMate104_121 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_121.hull) :
    Win n berth104_121.clock (add45 (x,4) berth104_121.w)
      (add45 (x,4) berth104_121.q) (x,4) := by
  simpa [berth104_121,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3679 fit))

theorem berthMate104_122 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_122.hull) :
    Win n berth104_122.clock (add45 (x,4) berth104_122.w)
      (add45 (x,4) berth104_122.q) (x,4) := by
  simpa [berth104_122,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2220 fit))

theorem berthMate104_123 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_123.hull) :
    Win n berth104_123.clock (add45 (x,4) berth104_123.w)
      (add45 (x,4) berth104_123.q) (x,4) := by
  simpa [berth104_123,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2220 fit))

theorem berthMate104_124 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_124.hull) :
    Win n berth104_124.clock (add45 (x,4) berth104_124.w)
      (add45 (x,4) berth104_124.q) (x,4) := by
  simpa [berth104_124,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1561 fit))

theorem berthMate104_125 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_125.hull) :
    Win n berth104_125.clock (add45 (x,4) berth104_125.w)
      (add45 (x,4) berth104_125.q) (x,4) := by
  simpa [berth104_125,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1613 fit))

theorem berthMate104_126 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_126.hull) :
    Win n berth104_126.clock (add45 (x,4) berth104_126.w)
      (add45 (x,4) berth104_126.q) (x,4) := by
  simpa [berth104_126,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1561 fit))

theorem berthMate104_127 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_127.hull) :
    Win n berth104_127.clock (add45 (x,4) berth104_127.w)
      (add45 (x,4) berth104_127.q) (x,4) := by
  simpa [berth104_127,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1613 fit))

theorem berthMate104_128 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_128.hull) :
    Win n berth104_128.clock (add45 (x,4) berth104_128.w)
      (add45 (x,4) berth104_128.q) (x,4) := by
  simpa [berth104_128,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3161 fit))

theorem berthMate104_129 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_129.hull) :
    Win n berth104_129.clock (add45 (x,4) berth104_129.w)
      (add45 (x,4) berth104_129.q) (x,4) := by
  simpa [berth104_129,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3161 fit))

theorem berthMate104_130 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_130.hull) :
    Win n berth104_130.clock (add45 (x,4) berth104_130.w)
      (add45 (x,4) berth104_130.q) (x,4) := by
  simpa [berth104_130,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_314 fit))

theorem berthMate104_131 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_131.hull) :
    Win n berth104_131.clock (add45 (x,4) berth104_131.w)
      (add45 (x,4) berth104_131.q) (x,4) := by
  simpa [berth104_131,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_303 fit))

theorem berthMate104_132 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_132.hull) :
    Win n berth104_132.clock (add45 (x,4) berth104_132.w)
      (add45 (x,4) berth104_132.q) (x,4) := by
  simpa [berth104_132,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_314 fit))

theorem berthMate104_133 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_133.hull) :
    Win n berth104_133.clock (add45 (x,4) berth104_133.w)
      (add45 (x,4) berth104_133.q) (x,4) := by
  simpa [berth104_133,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_303 fit))

theorem berthMate104_134 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_134.hull) :
    Win n berth104_134.clock (add45 (x,4) berth104_134.w)
      (add45 (x,4) berth104_134.q) (x,4) := by
  simpa [berth104_134,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1426 fit))

theorem berthMate104_135 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_135.hull) :
    Win n berth104_135.clock (add45 (x,4) berth104_135.w)
      (add45 (x,4) berth104_135.q) (x,4) := by
  simpa [berth104_135,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_487 fit))

theorem berthMate104_136 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_136.hull) :
    Win n berth104_136.clock (add45 (x,4) berth104_136.w)
      (add45 (x,4) berth104_136.q) (x,4) := by
  simpa [berth104_136,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1426 fit))

theorem berthMate104_137 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_137.hull) :
    Win n berth104_137.clock (add45 (x,4) berth104_137.w)
      (add45 (x,4) berth104_137.q) (x,4) := by
  simpa [berth104_137,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_487 fit))

theorem berthMate104_138 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_138.hull) :
    Win n berth104_138.clock (add45 (x,4) berth104_138.w)
      (add45 (x,4) berth104_138.q) (x,4) := by
  simpa [berth104_138,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1657 fit))

theorem berthMate104_139 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_139.hull) :
    Win n berth104_139.clock (add45 (x,4) berth104_139.w)
      (add45 (x,4) berth104_139.q) (x,4) := by
  simpa [berth104_139,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1656 fit))

theorem berthMate104_140 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_140.hull) :
    Win n berth104_140.clock (add45 (x,4) berth104_140.w)
      (add45 (x,4) berth104_140.q) (x,4) := by
  simpa [berth104_140,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1657 fit))

theorem berthMate104_141 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_141.hull) :
    Win n berth104_141.clock (add45 (x,4) berth104_141.w)
      (add45 (x,4) berth104_141.q) (x,4) := by
  simpa [berth104_141,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1656 fit))

theorem berthMate104_142 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_142.hull) :
    Win n berth104_142.clock (add45 (x,4) berth104_142.w)
      (add45 (x,4) berth104_142.q) (x,4) := by
  simpa [berth104_142,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1042 fit))

theorem berthMate104_143 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_143.hull) :
    Win n berth104_143.clock (add45 (x,4) berth104_143.w)
      (add45 (x,4) berth104_143.q) (x,4) := by
  simpa [berth104_143,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2477 fit))

theorem berthMate104_144 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_144.hull) :
    Win n berth104_144.clock (add45 (x,4) berth104_144.w)
      (add45 (x,4) berth104_144.q) (x,4) := by
  simpa [berth104_144,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1042 fit))

theorem berthMate104_145 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_145.hull) :
    Win n berth104_145.clock (add45 (x,4) berth104_145.w)
      (add45 (x,4) berth104_145.q) (x,4) := by
  simpa [berth104_145,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2477 fit))

theorem berthMate104_146 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_146.hull) :
    Win n berth104_146.clock (add45 (x,4) berth104_146.w)
      (add45 (x,4) berth104_146.q) (x,4) := by
  simpa [berth104_146,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_497 fit))

theorem berthMate104_147 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_147.hull) :
    Win n berth104_147.clock (add45 (x,4) berth104_147.w)
      (add45 (x,4) berth104_147.q) (x,4) := by
  simpa [berth104_147,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_279 fit))

theorem berthMate104_148 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_148.hull) :
    Win n berth104_148.clock (add45 (x,4) berth104_148.w)
      (add45 (x,4) berth104_148.q) (x,4) := by
  simpa [berth104_148,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_497 fit))

theorem berthMate104_149 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_149.hull) :
    Win n berth104_149.clock (add45 (x,4) berth104_149.w)
      (add45 (x,4) berth104_149.q) (x,4) := by
  simpa [berth104_149,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_279 fit))

theorem berthMate104_150 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_150.hull) :
    Win n berth104_150.clock (add45 (x,4) berth104_150.w)
      (add45 (x,4) berth104_150.q) (x,4) := by
  simpa [berth104_150,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_464 fit))

theorem berthMate104_151 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_151.hull) :
    Win n berth104_151.clock (add45 (x,4) berth104_151.w)
      (add45 (x,4) berth104_151.q) (x,4) := by
  simpa [berth104_151,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_464 fit))

theorem berthMate104_152 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_152.hull) :
    Win n berth104_152.clock (add45 (x,4) berth104_152.w)
      (add45 (x,4) berth104_152.q) (x,4) := by
  simpa [berth104_152,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_224 fit))

theorem berthMate104_153 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_153.hull) :
    Win n berth104_153.clock (add45 (x,4) berth104_153.w)
      (add45 (x,4) berth104_153.q) (x,4) := by
  simpa [berth104_153,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_225 fit))

theorem berthMate104_154 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_154.hull) :
    Win n berth104_154.clock (add45 (x,4) berth104_154.w)
      (add45 (x,4) berth104_154.q) (x,4) := by
  simpa [berth104_154,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_224 fit))

theorem berthMate104_155 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_155.hull) :
    Win n berth104_155.clock (add45 (x,4) berth104_155.w)
      (add45 (x,4) berth104_155.q) (x,4) := by
  simpa [berth104_155,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_225 fit))

theorem berthMate104_156 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_156.hull) :
    Win n berth104_156.clock (add45 (x,4) berth104_156.w)
      (add45 (x,4) berth104_156.q) (x,4) := by
  simpa [berth104_156,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_102 fit))

theorem berthMate104_157 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_157.hull) :
    Win n berth104_157.clock (add45 (x,4) berth104_157.w)
      (add45 (x,4) berth104_157.q) (x,4) := by
  simpa [berth104_157,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_110 fit))

theorem berthMate104_158 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_158.hull) :
    Win n berth104_158.clock (add45 (x,4) berth104_158.w)
      (add45 (x,4) berth104_158.q) (x,4) := by
  simpa [berth104_158,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_102 fit))

theorem berthMate104_159 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_159.hull) :
    Win n berth104_159.clock (add45 (x,4) berth104_159.w)
      (add45 (x,4) berth104_159.q) (x,4) := by
  simpa [berth104_159,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_110 fit))

theorem berthMate104_160 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_160.hull) :
    Win n berth104_160.clock (add45 (x,4) berth104_160.w)
      (add45 (x,4) berth104_160.q) (x,4) := by
  simpa [berth104_160,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_250 fit))

theorem berthMate104_161 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_161.hull) :
    Win n berth104_161.clock (add45 (x,4) berth104_161.w)
      (add45 (x,4) berth104_161.q) (x,4) := by
  simpa [berth104_161,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_268 fit))

theorem berthMate104_162 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_162.hull) :
    Win n berth104_162.clock (add45 (x,4) berth104_162.w)
      (add45 (x,4) berth104_162.q) (x,4) := by
  simpa [berth104_162,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_250 fit))

theorem berthMate104_163 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_163.hull) :
    Win n berth104_163.clock (add45 (x,4) berth104_163.w)
      (add45 (x,4) berth104_163.q) (x,4) := by
  simpa [berth104_163,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_268 fit))

theorem berthMate104_164 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_164.hull) :
    Win n berth104_164.clock (add45 (x,4) berth104_164.w)
      (add45 (x,4) berth104_164.q) (x,4) := by
  simpa [berth104_164,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2288 fit))

theorem berthMate104_165 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_165.hull) :
    Win n berth104_165.clock (add45 (x,4) berth104_165.w)
      (add45 (x,4) berth104_165.q) (x,4) := by
  simpa [berth104_165,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1082 fit))

theorem berthMate104_166 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_166.hull) :
    Win n berth104_166.clock (add45 (x,4) berth104_166.w)
      (add45 (x,4) berth104_166.q) (x,4) := by
  simpa [berth104_166,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2288 fit))

theorem berthMate104_167 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_167.hull) :
    Win n berth104_167.clock (add45 (x,4) berth104_167.w)
      (add45 (x,4) berth104_167.q) (x,4) := by
  simpa [berth104_167,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1082 fit))

theorem berthMate104_168 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_168.hull) :
    Win n berth104_168.clock (add45 (x,4) berth104_168.w)
      (add45 (x,4) berth104_168.q) (x,4) := by
  simpa [berth104_168,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2736 fit))

theorem berthMate104_169 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_169.hull) :
    Win n berth104_169.clock (add45 (x,4) berth104_169.w)
      (add45 (x,4) berth104_169.q) (x,4) := by
  simpa [berth104_169,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3212 fit))

theorem berthMate104_170 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_170.hull) :
    Win n berth104_170.clock (add45 (x,4) berth104_170.w)
      (add45 (x,4) berth104_170.q) (x,4) := by
  simpa [berth104_170,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2736 fit))

theorem berthMate104_171 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_171.hull) :
    Win n berth104_171.clock (add45 (x,4) berth104_171.w)
      (add45 (x,4) berth104_171.q) (x,4) := by
  simpa [berth104_171,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3212 fit))

theorem berthMate104_172 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_172.hull) :
    Win n berth104_172.clock (add45 (x,4) berth104_172.w)
      (add45 (x,4) berth104_172.q) (x,4) := by
  simpa [berth104_172,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2481 fit))

theorem berthMate104_173 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_173.hull) :
    Win n berth104_173.clock (add45 (x,4) berth104_173.w)
      (add45 (x,4) berth104_173.q) (x,4) := by
  simpa [berth104_173,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5107 fit))

theorem berthMate104_174 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_174.hull) :
    Win n berth104_174.clock (add45 (x,4) berth104_174.w)
      (add45 (x,4) berth104_174.q) (x,4) := by
  simpa [berth104_174,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2481 fit))

theorem berthMate104_175 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_175.hull) :
    Win n berth104_175.clock (add45 (x,4) berth104_175.w)
      (add45 (x,4) berth104_175.q) (x,4) := by
  simpa [berth104_175,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5107 fit))

theorem berthMate104_176 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_176.hull) :
    Win n berth104_176.clock (add45 (x,4) berth104_176.w)
      (add45 (x,4) berth104_176.q) (x,4) := by
  simpa [berth104_176,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2749 fit))

theorem berthMate104_177 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_177.hull) :
    Win n berth104_177.clock (add45 (x,4) berth104_177.w)
      (add45 (x,4) berth104_177.q) (x,4) := by
  simpa [berth104_177,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3048 fit))

theorem berthMate104_178 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_178.hull) :
    Win n berth104_178.clock (add45 (x,4) berth104_178.w)
      (add45 (x,4) berth104_178.q) (x,4) := by
  simpa [berth104_178,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2749 fit))

theorem berthMate104_179 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_179.hull) :
    Win n berth104_179.clock (add45 (x,4) berth104_179.w)
      (add45 (x,4) berth104_179.q) (x,4) := by
  simpa [berth104_179,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3048 fit))

theorem berthMate104_180 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_180.hull) :
    Win n berth104_180.clock (add45 (x,4) berth104_180.w)
      (add45 (x,4) berth104_180.q) (x,4) := by
  simpa [berth104_180,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3378 fit))

theorem berthMate104_181 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_181.hull) :
    Win n berth104_181.clock (add45 (x,4) berth104_181.w)
      (add45 (x,4) berth104_181.q) (x,4) := by
  simpa [berth104_181,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3377 fit))

theorem berthMate104_182 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_182.hull) :
    Win n berth104_182.clock (add45 (x,4) berth104_182.w)
      (add45 (x,4) berth104_182.q) (x,4) := by
  simpa [berth104_182,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3378 fit))

theorem berthMate104_183 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_183.hull) :
    Win n berth104_183.clock (add45 (x,4) berth104_183.w)
      (add45 (x,4) berth104_183.q) (x,4) := by
  simpa [berth104_183,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3377 fit))

theorem berthMate104_184 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_184.hull) :
    Win n berth104_184.clock (add45 (x,4) berth104_184.w)
      (add45 (x,4) berth104_184.q) (x,4) := by
  simpa [berth104_184,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2478 fit))

theorem berthMate104_185 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_185.hull) :
    Win n berth104_185.clock (add45 (x,4) berth104_185.w)
      (add45 (x,4) berth104_185.q) (x,4) := by
  simpa [berth104_185,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2478 fit))

theorem berthMate104_186 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_186.hull) :
    Win n berth104_186.clock (add45 (x,4) berth104_186.w)
      (add45 (x,4) berth104_186.q) (x,4) := by
  simpa [berth104_186,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1282 fit))

theorem berthMate104_187 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_187.hull) :
    Win n berth104_187.clock (add45 (x,4) berth104_187.w)
      (add45 (x,4) berth104_187.q) (x,4) := by
  simpa [berth104_187,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1142 fit))

theorem berthMate104_188 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_188.hull) :
    Win n berth104_188.clock (add45 (x,4) berth104_188.w)
      (add45 (x,4) berth104_188.q) (x,4) := by
  simpa [berth104_188,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1282 fit))

theorem berthMate104_189 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_189.hull) :
    Win n berth104_189.clock (add45 (x,4) berth104_189.w)
      (add45 (x,4) berth104_189.q) (x,4) := by
  simpa [berth104_189,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1142 fit))

theorem berthMate104_190 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_190.hull) :
    Win n berth104_190.clock (add45 (x,4) berth104_190.w)
      (add45 (x,4) berth104_190.q) (x,4) := by
  simpa [berth104_190,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3316 fit))

theorem berthMate104_191 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_191.hull) :
    Win n berth104_191.clock (add45 (x,4) berth104_191.w)
      (add45 (x,4) berth104_191.q) (x,4) := by
  simpa [berth104_191,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2829 fit))

theorem berthMate104_192 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_192.hull) :
    Win n berth104_192.clock (add45 (x,4) berth104_192.w)
      (add45 (x,4) berth104_192.q) (x,4) := by
  simpa [berth104_192,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3316 fit))

theorem berthMate104_193 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_193.hull) :
    Win n berth104_193.clock (add45 (x,4) berth104_193.w)
      (add45 (x,4) berth104_193.q) (x,4) := by
  simpa [berth104_193,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2829 fit))

theorem berthMate104_194 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_194.hull) :
    Win n berth104_194.clock (add45 (x,4) berth104_194.w)
      (add45 (x,4) berth104_194.q) (x,4) := by
  simpa [berth104_194,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3214 fit))

theorem berthMate104_195 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_195.hull) :
    Win n berth104_195.clock (add45 (x,4) berth104_195.w)
      (add45 (x,4) berth104_195.q) (x,4) := by
  simpa [berth104_195,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3049 fit))

theorem berthMate104_196 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_196.hull) :
    Win n berth104_196.clock (add45 (x,4) berth104_196.w)
      (add45 (x,4) berth104_196.q) (x,4) := by
  simpa [berth104_196,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3214 fit))

theorem berthMate104_197 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_197.hull) :
    Win n berth104_197.clock (add45 (x,4) berth104_197.w)
      (add45 (x,4) berth104_197.q) (x,4) := by
  simpa [berth104_197,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3049 fit))

theorem berthMate104_198 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_198.hull) :
    Win n berth104_198.clock (add45 (x,4) berth104_198.w)
      (add45 (x,4) berth104_198.q) (x,4) := by
  simpa [berth104_198,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3667 fit))

theorem berthMate104_199 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_199.hull) :
    Win n berth104_199.clock (add45 (x,4) berth104_199.w)
      (add45 (x,4) berth104_199.q) (x,4) := by
  simpa [berth104_199,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3668 fit))

theorem berthMate104_200 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_200.hull) :
    Win n berth104_200.clock (add45 (x,4) berth104_200.w)
      (add45 (x,4) berth104_200.q) (x,4) := by
  simpa [berth104_200,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3667 fit))

theorem berthMate104_201 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_201.hull) :
    Win n berth104_201.clock (add45 (x,4) berth104_201.w)
      (add45 (x,4) berth104_201.q) (x,4) := by
  simpa [berth104_201,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3668 fit))

theorem berthMate104_202 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_202.hull) :
    Win n berth104_202.clock (add45 (x,4) berth104_202.w)
      (add45 (x,4) berth104_202.q) (x,4) := by
  simpa [berth104_202,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3649 fit))

theorem berthMate104_203 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_203.hull) :
    Win n berth104_203.clock (add45 (x,4) berth104_203.w)
      (add45 (x,4) berth104_203.q) (x,4) := by
  simpa [berth104_203,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3253 fit))

theorem berthMate104_204 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_204.hull) :
    Win n berth104_204.clock (add45 (x,4) berth104_204.w)
      (add45 (x,4) berth104_204.q) (x,4) := by
  simpa [berth104_204,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3292 fit))

theorem berthMate104_205 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_205.hull) :
    Win n berth104_205.clock (add45 (x,4) berth104_205.w)
      (add45 (x,4) berth104_205.q) (x,4) := by
  simpa [berth104_205,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3649 fit))

theorem berthMate104_206 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_206.hull) :
    Win n berth104_206.clock (add45 (x,4) berth104_206.w)
      (add45 (x,4) berth104_206.q) (x,4) := by
  simpa [berth104_206,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3253 fit))

theorem berthMate104_207 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_207.hull) :
    Win n berth104_207.clock (add45 (x,4) berth104_207.w)
      (add45 (x,4) berth104_207.q) (x,4) := by
  simpa [berth104_207,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3292 fit))

theorem berthMate104_208 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_208.hull) :
    Win n berth104_208.clock (add45 (x,4) berth104_208.w)
      (add45 (x,4) berth104_208.q) (x,4) := by
  simpa [berth104_208,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2740 fit))

theorem berthMate104_209 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_209.hull) :
    Win n berth104_209.clock (add45 (x,4) berth104_209.w)
      (add45 (x,4) berth104_209.q) (x,4) := by
  simpa [berth104_209,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3305 fit))

theorem berthMate104_210 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_210.hull) :
    Win n berth104_210.clock (add45 (x,4) berth104_210.w)
      (add45 (x,4) berth104_210.q) (x,4) := by
  simpa [berth104_210,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3307 fit))

theorem berthMate104_211 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_211.hull) :
    Win n berth104_211.clock (add45 (x,4) berth104_211.w)
      (add45 (x,4) berth104_211.q) (x,4) := by
  simpa [berth104_211,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2740 fit))

theorem berthMate104_212 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_212.hull) :
    Win n berth104_212.clock (add45 (x,4) berth104_212.w)
      (add45 (x,4) berth104_212.q) (x,4) := by
  simpa [berth104_212,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3305 fit))

theorem berthMate104_213 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_213.hull) :
    Win n berth104_213.clock (add45 (x,4) berth104_213.w)
      (add45 (x,4) berth104_213.q) (x,4) := by
  simpa [berth104_213,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3307 fit))

theorem berthMate104_214 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_214.hull) :
    Win n berth104_214.clock (add45 (x,4) berth104_214.w)
      (add45 (x,4) berth104_214.q) (x,4) := by
  simpa [berth104_214,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1137 fit))

theorem berthMate104_215 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_215.hull) :
    Win n berth104_215.clock (add45 (x,4) berth104_215.w)
      (add45 (x,4) berth104_215.q) (x,4) := by
  simpa [berth104_215,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1137 fit))

theorem berthMate104_216 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_216.hull) :
    Win n berth104_216.clock (add45 (x,4) berth104_216.w)
      (add45 (x,4) berth104_216.q) (x,4) := by
  simpa [berth104_216,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3276 fit))

theorem berthMate104_217 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_217.hull) :
    Win n berth104_217.clock (add45 (x,4) berth104_217.w)
      (add45 (x,4) berth104_217.q) (x,4) := by
  simpa [berth104_217,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3271 fit))

theorem berthMate104_218 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_218.hull) :
    Win n berth104_218.clock (add45 (x,4) berth104_218.w)
      (add45 (x,4) berth104_218.q) (x,4) := by
  simpa [berth104_218,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1526 fit))

theorem berthMate104_219 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_219.hull) :
    Win n berth104_219.clock (add45 (x,4) berth104_219.w)
      (add45 (x,4) berth104_219.q) (x,4) := by
  simpa [berth104_219,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3276 fit))

theorem berthMate104_220 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_220.hull) :
    Win n berth104_220.clock (add45 (x,4) berth104_220.w)
      (add45 (x,4) berth104_220.q) (x,4) := by
  simpa [berth104_220,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3271 fit))

theorem berthMate104_221 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_221.hull) :
    Win n berth104_221.clock (add45 (x,4) berth104_221.w)
      (add45 (x,4) berth104_221.q) (x,4) := by
  simpa [berth104_221,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1526 fit))

theorem berthMate104_222 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_222.hull) :
    Win n berth104_222.clock (add45 (x,4) berth104_222.w)
      (add45 (x,4) berth104_222.q) (x,4) := by
  simpa [berth104_222,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2536 fit))

theorem berthMate104_223 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_223.hull) :
    Win n berth104_223.clock (add45 (x,4) berth104_223.w)
      (add45 (x,4) berth104_223.q) (x,4) := by
  simpa [berth104_223,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1609 fit))

theorem berthMate104_224 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_224.hull) :
    Win n berth104_224.clock (add45 (x,4) berth104_224.w)
      (add45 (x,4) berth104_224.q) (x,4) := by
  simpa [berth104_224,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2536 fit))

theorem berthMate104_225 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_225.hull) :
    Win n berth104_225.clock (add45 (x,4) berth104_225.w)
      (add45 (x,4) berth104_225.q) (x,4) := by
  simpa [berth104_225,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1609 fit))

theorem berthMate104_226 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_226.hull) :
    Win n berth104_226.clock (add45 (x,4) berth104_226.w)
      (add45 (x,4) berth104_226.q) (x,4) := by
  simpa [berth104_226,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3641 fit))

theorem berthMate104_227 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_227.hull) :
    Win n berth104_227.clock (add45 (x,4) berth104_227.w)
      (add45 (x,4) berth104_227.q) (x,4) := by
  simpa [berth104_227,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3641 fit))

theorem berthMate104_228 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_228.hull) :
    Win n berth104_228.clock (add45 (x,4) berth104_228.w)
      (add45 (x,4) berth104_228.q) (x,4) := by
  simpa [berth104_228,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2714 fit))

theorem berthMate104_229 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_229.hull) :
    Win n berth104_229.clock (add45 (x,4) berth104_229.w)
      (add45 (x,4) berth104_229.q) (x,4) := by
  simpa [berth104_229,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3501 fit))

theorem berthMate104_230 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_230.hull) :
    Win n berth104_230.clock (add45 (x,4) berth104_230.w)
      (add45 (x,4) berth104_230.q) (x,4) := by
  simpa [berth104_230,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2714 fit))

theorem berthMate104_231 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_231.hull) :
    Win n berth104_231.clock (add45 (x,4) berth104_231.w)
      (add45 (x,4) berth104_231.q) (x,4) := by
  simpa [berth104_231,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3501 fit))

theorem berthMate104_232 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_232.hull) :
    Win n berth104_232.clock (add45 (x,4) berth104_232.w)
      (add45 (x,4) berth104_232.q) (x,4) := by
  simpa [berth104_232,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3635 fit))

theorem berthMate104_233 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_233.hull) :
    Win n berth104_233.clock (add45 (x,4) berth104_233.w)
      (add45 (x,4) berth104_233.q) (x,4) := by
  simpa [berth104_233,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3640 fit))

theorem berthMate104_234 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_234.hull) :
    Win n berth104_234.clock (add45 (x,4) berth104_234.w)
      (add45 (x,4) berth104_234.q) (x,4) := by
  simpa [berth104_234,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3635 fit))

theorem berthMate104_235 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_235.hull) :
    Win n berth104_235.clock (add45 (x,4) berth104_235.w)
      (add45 (x,4) berth104_235.q) (x,4) := by
  simpa [berth104_235,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3640 fit))

theorem berthMate104_236 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_236.hull) :
    Win n berth104_236.clock (add45 (x,4) berth104_236.w)
      (add45 (x,4) berth104_236.q) (x,4) := by
  simpa [berth104_236,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1605 fit))

theorem berthMate104_237 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_237.hull) :
    Win n berth104_237.clock (add45 (x,4) berth104_237.w)
      (add45 (x,4) berth104_237.q) (x,4) := by
  simpa [berth104_237,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_675 fit))

theorem berthMate104_238 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_238.hull) :
    Win n berth104_238.clock (add45 (x,4) berth104_238.w)
      (add45 (x,4) berth104_238.q) (x,4) := by
  simpa [berth104_238,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1605 fit))

theorem berthMate104_239 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_239.hull) :
    Win n berth104_239.clock (add45 (x,4) berth104_239.w)
      (add45 (x,4) berth104_239.q) (x,4) := by
  simpa [berth104_239,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_675 fit))

theorem berthMate104_240 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_240.hull) :
    Win n berth104_240.clock (add45 (x,4) berth104_240.w)
      (add45 (x,4) berth104_240.q) (x,4) := by
  simpa [berth104_240,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-4,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2367 fit))

theorem berthMate104_241 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_241.hull) :
    Win n berth104_241.clock (add45 (x,4) berth104_241.w)
      (add45 (x,4) berth104_241.q) (x,4) := by
  simpa [berth104_241,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2360 fit))

theorem berthMate104_242 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_242.hull) :
    Win n berth104_242.clock (add45 (x,4) berth104_242.w)
      (add45 (x,4) berth104_242.q) (x,4) := by
  simpa [berth104_242,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2367 fit))

theorem berthMate104_243 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_243.hull) :
    Win n berth104_243.clock (add45 (x,4) berth104_243.w)
      (add45 (x,4) berth104_243.q) (x,4) := by
  simpa [berth104_243,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2360 fit))

theorem berthMate104_244 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_244.hull) :
    Win n berth104_244.clock (add45 (x,4) berth104_244.w)
      (add45 (x,4) berth104_244.q) (x,4) := by
  simpa [berth104_244,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2514 fit))

theorem berthMate104_245 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_245.hull) :
    Win n berth104_245.clock (add45 (x,4) berth104_245.w)
      (add45 (x,4) berth104_245.q) (x,4) := by
  simpa [berth104_245,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1669 fit))

theorem berthMate104_246 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_246.hull) :
    Win n berth104_246.clock (add45 (x,4) berth104_246.w)
      (add45 (x,4) berth104_246.q) (x,4) := by
  simpa [berth104_246,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2514 fit))

theorem berthMate104_247 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_247.hull) :
    Win n berth104_247.clock (add45 (x,4) berth104_247.w)
      (add45 (x,4) berth104_247.q) (x,4) := by
  simpa [berth104_247,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1669 fit))

theorem berthMate104_248 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_248.hull) :
    Win n berth104_248.clock (add45 (x,4) berth104_248.w)
      (add45 (x,4) berth104_248.q) (x,4) := by
  simpa [berth104_248,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_223 fit))

theorem berthMate104_249 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_249.hull) :
    Win n berth104_249.clock (add45 (x,4) berth104_249.w)
      (add45 (x,4) berth104_249.q) (x,4) := by
  simpa [berth104_249,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_238 fit))

theorem berthMate104_250 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_250.hull) :
    Win n berth104_250.clock (add45 (x,4) berth104_250.w)
      (add45 (x,4) berth104_250.q) (x,4) := by
  simpa [berth104_250,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_223 fit))

theorem berthMate104_251 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_251.hull) :
    Win n berth104_251.clock (add45 (x,4) berth104_251.w)
      (add45 (x,4) berth104_251.q) (x,4) := by
  simpa [berth104_251,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_238 fit))

theorem berthMate104_252 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_252.hull) :
    Win n berth104_252.clock (add45 (x,4) berth104_252.w)
      (add45 (x,4) berth104_252.q) (x,4) := by
  simpa [berth104_252,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_554 fit))

theorem berthMate104_253 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_253.hull) :
    Win n berth104_253.clock (add45 (x,4) berth104_253.w)
      (add45 (x,4) berth104_253.q) (x,4) := by
  simpa [berth104_253,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_554 fit))

theorem berthMate104_254 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_254.hull) :
    Win n berth104_254.clock (add45 (x,4) berth104_254.w)
      (add45 (x,4) berth104_254.q) (x,4) := by
  simpa [berth104_254,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_211 fit))

theorem berthMate104_255 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_255.hull) :
    Win n berth104_255.clock (add45 (x,4) berth104_255.w)
      (add45 (x,4) berth104_255.q) (x,4) := by
  simpa [berth104_255,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_667 fit))

theorem berthMate104_256 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_256.hull) :
    Win n berth104_256.clock (add45 (x,4) berth104_256.w)
      (add45 (x,4) berth104_256.q) (x,4) := by
  simpa [berth104_256,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_211 fit))

theorem berthMate104_257 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_257.hull) :
    Win n berth104_257.clock (add45 (x,4) berth104_257.w)
      (add45 (x,4) berth104_257.q) (x,4) := by
  simpa [berth104_257,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_667 fit))

theorem berthMate104_258 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_258.hull) :
    Win n berth104_258.clock (add45 (x,4) berth104_258.w)
      (add45 (x,4) berth104_258.q) (x,4) := by
  simpa [berth104_258,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_678 fit))

theorem berthMate104_259 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_259.hull) :
    Win n berth104_259.clock (add45 (x,4) berth104_259.w)
      (add45 (x,4) berth104_259.q) (x,4) := by
  simpa [berth104_259,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2460 fit))

theorem berthMate104_260 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_260.hull) :
    Win n berth104_260.clock (add45 (x,4) berth104_260.w)
      (add45 (x,4) berth104_260.q) (x,4) := by
  simpa [berth104_260,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1081 fit))

theorem berthMate104_261 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_261.hull) :
    Win n berth104_261.clock (add45 (x,4) berth104_261.w)
      (add45 (x,4) berth104_261.q) (x,4) := by
  simpa [berth104_261,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_678 fit))

theorem berthMate104_262 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_262.hull) :
    Win n berth104_262.clock (add45 (x,4) berth104_262.w)
      (add45 (x,4) berth104_262.q) (x,4) := by
  simpa [berth104_262,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2460 fit))

theorem berthMate104_263 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_263.hull) :
    Win n berth104_263.clock (add45 (x,4) berth104_263.w)
      (add45 (x,4) berth104_263.q) (x,4) := by
  simpa [berth104_263,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1081 fit))

theorem berthMate104_264 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_264.hull) :
    Win n berth104_264.clock (add45 (x,4) berth104_264.w)
      (add45 (x,4) berth104_264.q) (x,4) := by
  simpa [berth104_264,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3626 fit))

theorem berthMate104_265 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_265.hull) :
    Win n berth104_265.clock (add45 (x,4) berth104_265.w)
      (add45 (x,4) berth104_265.q) (x,4) := by
  simpa [berth104_265,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2113 fit))

theorem berthMate104_266 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_266.hull) :
    Win n berth104_266.clock (add45 (x,4) berth104_266.w)
      (add45 (x,4) berth104_266.q) (x,4) := by
  simpa [berth104_266,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2037 fit))

theorem berthMate104_267 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_267.hull) :
    Win n berth104_267.clock (add45 (x,4) berth104_267.w)
      (add45 (x,4) berth104_267.q) (x,4) := by
  simpa [berth104_267,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3626 fit))

theorem berthMate104_268 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_268.hull) :
    Win n berth104_268.clock (add45 (x,4) berth104_268.w)
      (add45 (x,4) berth104_268.q) (x,4) := by
  simpa [berth104_268,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2113 fit))

theorem berthMate104_269 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_269.hull) :
    Win n berth104_269.clock (add45 (x,4) berth104_269.w)
      (add45 (x,4) berth104_269.q) (x,4) := by
  simpa [berth104_269,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2037 fit))

theorem berthMate104_270 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_270.hull) :
    Win n berth104_270.clock (add45 (x,4) berth104_270.w)
      (add45 (x,4) berth104_270.q) (x,4) := by
  simpa [berth104_270,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2739 fit))

theorem berthMate104_271 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_271.hull) :
    Win n berth104_271.clock (add45 (x,4) berth104_271.w)
      (add45 (x,4) berth104_271.q) (x,4) := by
  simpa [berth104_271,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3622 fit))

theorem berthMate104_272 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_272.hull) :
    Win n berth104_272.clock (add45 (x,4) berth104_272.w)
      (add45 (x,4) berth104_272.q) (x,4) := by
  simpa [berth104_272,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3623 fit))

theorem berthMate104_273 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_273.hull) :
    Win n berth104_273.clock (add45 (x,4) berth104_273.w)
      (add45 (x,4) berth104_273.q) (x,4) := by
  simpa [berth104_273,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2739 fit))

theorem berthMate104_274 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_274.hull) :
    Win n berth104_274.clock (add45 (x,4) berth104_274.w)
      (add45 (x,4) berth104_274.q) (x,4) := by
  simpa [berth104_274,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3622 fit))

theorem berthMate104_275 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_275.hull) :
    Win n berth104_275.clock (add45 (x,4) berth104_275.w)
      (add45 (x,4) berth104_275.q) (x,4) := by
  simpa [berth104_275,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3623 fit))

theorem berthMate104_276 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_276.hull) :
    Win n berth104_276.clock (add45 (x,4) berth104_276.w)
      (add45 (x,4) berth104_276.q) (x,4) := by
  simpa [berth104_276,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3110 fit))

theorem berthMate104_277 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_277.hull) :
    Win n berth104_277.clock (add45 (x,4) berth104_277.w)
      (add45 (x,4) berth104_277.q) (x,4) := by
  simpa [berth104_277,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3110 fit))

theorem berthMate104_278 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_278.hull) :
    Win n berth104_278.clock (add45 (x,4) berth104_278.w)
      (add45 (x,4) berth104_278.q) (x,4) := by
  simpa [berth104_278,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3619 fit))

theorem berthMate104_279 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_279.hull) :
    Win n berth104_279.clock (add45 (x,4) berth104_279.w)
      (add45 (x,4) berth104_279.q) (x,4) := by
  simpa [berth104_279,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3620 fit))

theorem berthMate104_280 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_280.hull) :
    Win n berth104_280.clock (add45 (x,4) berth104_280.w)
      (add45 (x,4) berth104_280.q) (x,4) := by
  simpa [berth104_280,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3621 fit))

theorem berthMate104_281 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_281.hull) :
    Win n berth104_281.clock (add45 (x,4) berth104_281.w)
      (add45 (x,4) berth104_281.q) (x,4) := by
  simpa [berth104_281,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3619 fit))

theorem berthMate104_282 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_282.hull) :
    Win n berth104_282.clock (add45 (x,4) berth104_282.w)
      (add45 (x,4) berth104_282.q) (x,4) := by
  simpa [berth104_282,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3620 fit))

theorem berthMate104_283 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_283.hull) :
    Win n berth104_283.clock (add45 (x,4) berth104_283.w)
      (add45 (x,4) berth104_283.q) (x,4) := by
  simpa [berth104_283,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3621 fit))

theorem berthMate104_284 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_284.hull) :
    Win n berth104_284.clock (add45 (x,4) berth104_284.w)
      (add45 (x,4) berth104_284.q) (x,4) := by
  simpa [berth104_284,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3514 fit))

theorem berthMate104_285 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_285.hull) :
    Win n berth104_285.clock (add45 (x,4) berth104_285.w)
      (add45 (x,4) berth104_285.q) (x,4) := by
  simpa [berth104_285,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3514 fit))

theorem berthMate104_286 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_286.hull) :
    Win n berth104_286.clock (add45 (x,4) berth104_286.w)
      (add45 (x,4) berth104_286.q) (x,4) := by
  simpa [berth104_286,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1443 fit))

theorem berthMate104_287 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_287.hull) :
    Win n berth104_287.clock (add45 (x,4) berth104_287.w)
      (add45 (x,4) berth104_287.q) (x,4) := by
  simpa [berth104_287,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1443 fit))

theorem berthMate104_288 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_288.hull) :
    Win n berth104_288.clock (add45 (x,4) berth104_288.w)
      (add45 (x,4) berth104_288.q) (x,4) := by
  simpa [berth104_288,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3089 fit))

theorem berthMate104_289 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_289.hull) :
    Win n berth104_289.clock (add45 (x,4) berth104_289.w)
      (add45 (x,4) berth104_289.q) (x,4) := by
  simpa [berth104_289,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5135 fit))

theorem berthMate104_290 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_290.hull) :
    Win n berth104_290.clock (add45 (x,4) berth104_290.w)
      (add45 (x,4) berth104_290.q) (x,4) := by
  simpa [berth104_290,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3089 fit))

theorem berthMate104_291 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_291.hull) :
    Win n berth104_291.clock (add45 (x,4) berth104_291.w)
      (add45 (x,4) berth104_291.q) (x,4) := by
  simpa [berth104_291,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_5135 fit))

theorem berthMate104_292 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_292.hull) :
    Win n berth104_292.clock (add45 (x,4) berth104_292.w)
      (add45 (x,4) berth104_292.q) (x,4) := by
  simpa [berth104_292,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_803 fit))

theorem berthMate104_293 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_293.hull) :
    Win n berth104_293.clock (add45 (x,4) berth104_293.w)
      (add45 (x,4) berth104_293.q) (x,4) := by
  simpa [berth104_293,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2535 fit))

theorem berthMate104_294 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_294.hull) :
    Win n berth104_294.clock (add45 (x,4) berth104_294.w)
      (add45 (x,4) berth104_294.q) (x,4) := by
  simpa [berth104_294,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_803 fit))

theorem berthMate104_295 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_295.hull) :
    Win n berth104_295.clock (add45 (x,4) berth104_295.w)
      (add45 (x,4) berth104_295.q) (x,4) := by
  simpa [berth104_295,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2535 fit))

theorem berthMate104_296 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_296.hull) :
    Win n berth104_296.clock (add45 (x,4) berth104_296.w)
      (add45 (x,4) berth104_296.q) (x,4) := by
  simpa [berth104_296,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2676 fit))

theorem berthMate104_297 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_297.hull) :
    Win n berth104_297.clock (add45 (x,4) berth104_297.w)
      (add45 (x,4) berth104_297.q) (x,4) := by
  simpa [berth104_297,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2676 fit))

theorem berthMate104_298 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_298.hull) :
    Win n berth104_298.clock (add45 (x,4) berth104_298.w)
      (add45 (x,4) berth104_298.q) (x,4) := by
  simpa [berth104_298,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1558 fit))

theorem berthMate104_299 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_299.hull) :
    Win n berth104_299.clock (add45 (x,4) berth104_299.w)
      (add45 (x,4) berth104_299.q) (x,4) := by
  simpa [berth104_299,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1561 fit))

theorem berthMate104_300 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_300.hull) :
    Win n berth104_300.clock (add45 (x,4) berth104_300.w)
      (add45 (x,4) berth104_300.q) (x,4) := by
  simpa [berth104_300,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1558 fit))

theorem berthMate104_301 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_301.hull) :
    Win n berth104_301.clock (add45 (x,4) berth104_301.w)
      (add45 (x,4) berth104_301.q) (x,4) := by
  simpa [berth104_301,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,2,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1561 fit))

theorem berthMate104_302 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_302.hull) :
    Win n berth104_302.clock (add45 (x,4) berth104_302.w)
      (add45 (x,4) berth104_302.q) (x,4) := by
  simpa [berth104_302,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3511 fit))

theorem berthMate104_303 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_303.hull) :
    Win n berth104_303.clock (add45 (x,4) berth104_303.w)
      (add45 (x,4) berth104_303.q) (x,4) := by
  simpa [berth104_303,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3153 fit))

theorem berthMate104_304 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_304.hull) :
    Win n berth104_304.clock (add45 (x,4) berth104_304.w)
      (add45 (x,4) berth104_304.q) (x,4) := by
  simpa [berth104_304,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3511 fit))

theorem berthMate104_305 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_305.hull) :
    Win n berth104_305.clock (add45 (x,4) berth104_305.w)
      (add45 (x,4) berth104_305.q) (x,4) := by
  simpa [berth104_305,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3153 fit))

theorem berthMate104_306 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_306.hull) :
    Win n berth104_306.clock (add45 (x,4) berth104_306.w)
      (add45 (x,4) berth104_306.q) (x,4) := by
  simpa [berth104_306,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3179 fit))

theorem berthMate104_307 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_307.hull) :
    Win n berth104_307.clock (add45 (x,4) berth104_307.w)
      (add45 (x,4) berth104_307.q) (x,4) := by
  simpa [berth104_307,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3510 fit))

theorem berthMate104_308 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_308.hull) :
    Win n berth104_308.clock (add45 (x,4) berth104_308.w)
      (add45 (x,4) berth104_308.q) (x,4) := by
  simpa [berth104_308,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3179 fit))

theorem berthMate104_309 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_309.hull) :
    Win n berth104_309.clock (add45 (x,4) berth104_309.w)
      (add45 (x,4) berth104_309.q) (x,4) := by
  simpa [berth104_309,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3510 fit))

theorem berthMate104_310 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_310.hull) :
    Win n berth104_310.clock (add45 (x,4) berth104_310.w)
      (add45 (x,4) berth104_310.q) (x,4) := by
  simpa [berth104_310,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3496 fit))

theorem berthMate104_311 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_311.hull) :
    Win n berth104_311.clock (add45 (x,4) berth104_311.w)
      (add45 (x,4) berth104_311.q) (x,4) := by
  simpa [berth104_311,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3496 fit))

theorem berthMate104_312 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_312.hull) :
    Win n berth104_312.clock (add45 (x,4) berth104_312.w)
      (add45 (x,4) berth104_312.q) (x,4) := by
  simpa [berth104_312,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3465 fit))

theorem berthMate104_313 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_313.hull) :
    Win n berth104_313.clock (add45 (x,4) berth104_313.w)
      (add45 (x,4) berth104_313.q) (x,4) := by
  simpa [berth104_313,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3479 fit))

theorem berthMate104_314 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_314.hull) :
    Win n berth104_314.clock (add45 (x,4) berth104_314.w)
      (add45 (x,4) berth104_314.q) (x,4) := by
  simpa [berth104_314,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3465 fit))

theorem berthMate104_315 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_315.hull) :
    Win n berth104_315.clock (add45 (x,4) berth104_315.w)
      (add45 (x,4) berth104_315.q) (x,4) := by
  simpa [berth104_315,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3479 fit))

theorem berthMate104_316 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_316.hull) :
    Win n berth104_316.clock (add45 (x,4) berth104_316.w)
      (add45 (x,4) berth104_316.q) (x,4) := by
  simpa [berth104_316,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3172 fit))

theorem berthMate104_317 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_317.hull) :
    Win n berth104_317.clock (add45 (x,4) berth104_317.w)
      (add45 (x,4) berth104_317.q) (x,4) := by
  simpa [berth104_317,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3245 fit))

theorem berthMate104_318 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_318.hull) :
    Win n berth104_318.clock (add45 (x,4) berth104_318.w)
      (add45 (x,4) berth104_318.q) (x,4) := by
  simpa [berth104_318,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3252 fit))

theorem berthMate104_319 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_319.hull) :
    Win n berth104_319.clock (add45 (x,4) berth104_319.w)
      (add45 (x,4) berth104_319.q) (x,4) := by
  simpa [berth104_319,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3172 fit))

theorem berthMate104_320 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_320.hull) :
    Win n berth104_320.clock (add45 (x,4) berth104_320.w)
      (add45 (x,4) berth104_320.q) (x,4) := by
  simpa [berth104_320,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3245 fit))

theorem berthMate104_321 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_321.hull) :
    Win n berth104_321.clock (add45 (x,4) berth104_321.w)
      (add45 (x,4) berth104_321.q) (x,4) := by
  simpa [berth104_321,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3252 fit))

theorem berthMate104_322 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_322.hull) :
    Win n berth104_322.clock (add45 (x,4) berth104_322.w)
      (add45 (x,4) berth104_322.q) (x,4) := by
  simpa [berth104_322,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1462 fit))

theorem berthMate104_323 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_323.hull) :
    Win n berth104_323.clock (add45 (x,4) berth104_323.w)
      (add45 (x,4) berth104_323.q) (x,4) := by
  simpa [berth104_323,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1394 fit))

theorem berthMate104_324 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_324.hull) :
    Win n berth104_324.clock (add45 (x,4) berth104_324.w)
      (add45 (x,4) berth104_324.q) (x,4) := by
  simpa [berth104_324,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1405 fit))

theorem berthMate104_325 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_325.hull) :
    Win n berth104_325.clock (add45 (x,4) berth104_325.w)
      (add45 (x,4) berth104_325.q) (x,4) := by
  simpa [berth104_325,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,9,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1462 fit))

theorem berthMate104_326 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_326.hull) :
    Win n berth104_326.clock (add45 (x,4) berth104_326.w)
      (add45 (x,4) berth104_326.q) (x,4) := by
  simpa [berth104_326,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1394 fit))

theorem berthMate104_327 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_327.hull) :
    Win n berth104_327.clock (add45 (x,4) berth104_327.w)
      (add45 (x,4) berth104_327.q) (x,4) := by
  simpa [berth104_327,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1405 fit))

theorem berthMate104_328 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_328.hull) :
    Win n berth104_328.clock (add45 (x,4) berth104_328.w)
      (add45 (x,4) berth104_328.q) (x,4) := by
  simpa [berth104_328,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2553 fit))

theorem berthMate104_329 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_329.hull) :
    Win n berth104_329.clock (add45 (x,4) berth104_329.w)
      (add45 (x,4) berth104_329.q) (x,4) := by
  simpa [berth104_329,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2553 fit))

theorem berthMate104_330 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_330.hull) :
    Win n berth104_330.clock (add45 (x,4) berth104_330.w)
      (add45 (x,4) berth104_330.q) (x,4) := by
  simpa [berth104_330,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1908 fit))

theorem berthMate104_331 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_331.hull) :
    Win n berth104_331.clock (add45 (x,4) berth104_331.w)
      (add45 (x,4) berth104_331.q) (x,4) := by
  simpa [berth104_331,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2561 fit))

theorem berthMate104_332 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_332.hull) :
    Win n berth104_332.clock (add45 (x,4) berth104_332.w)
      (add45 (x,4) berth104_332.q) (x,4) := by
  simpa [berth104_332,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1908 fit))

theorem berthMate104_333 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_333.hull) :
    Win n berth104_333.clock (add45 (x,4) berth104_333.w)
      (add45 (x,4) berth104_333.q) (x,4) := by
  simpa [berth104_333,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2561 fit))

theorem berthMate104_334 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_334.hull) :
    Win n berth104_334.clock (add45 (x,4) berth104_334.w)
      (add45 (x,4) berth104_334.q) (x,4) := by
  simpa [berth104_334,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1877 fit))

theorem berthMate104_335 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_335.hull) :
    Win n berth104_335.clock (add45 (x,4) berth104_335.w)
      (add45 (x,4) berth104_335.q) (x,4) := by
  simpa [berth104_335,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1877 fit))

theorem berthMate104_336 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_336.hull) :
    Win n berth104_336.clock (add45 (x,4) berth104_336.w)
      (add45 (x,4) berth104_336.q) (x,4) := by
  simpa [berth104_336,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_511 fit))

theorem berthMate104_337 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_337.hull) :
    Win n berth104_337.clock (add45 (x,4) berth104_337.w)
      (add45 (x,4) berth104_337.q) (x,4) := by
  simpa [berth104_337,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_511 fit))

theorem berthMate104_338 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_338.hull) :
    Win n berth104_338.clock (add45 (x,4) berth104_338.w)
      (add45 (x,4) berth104_338.q) (x,4) := by
  simpa [berth104_338,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2373 fit))

theorem berthMate104_339 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_339.hull) :
    Win n berth104_339.clock (add45 (x,4) berth104_339.w)
      (add45 (x,4) berth104_339.q) (x,4) := by
  simpa [berth104_339,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2373 fit))

theorem berthMate104_340 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_340.hull) :
    Win n berth104_340.clock (add45 (x,4) berth104_340.w)
      (add45 (x,4) berth104_340.q) (x,4) := by
  simpa [berth104_340,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2919 fit))

theorem berthMate104_341 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_341.hull) :
    Win n berth104_341.clock (add45 (x,4) berth104_341.w)
      (add45 (x,4) berth104_341.q) (x,4) := by
  simpa [berth104_341,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2921 fit))

theorem berthMate104_342 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_342.hull) :
    Win n berth104_342.clock (add45 (x,4) berth104_342.w)
      (add45 (x,4) berth104_342.q) (x,4) := by
  simpa [berth104_342,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2956 fit))

theorem berthMate104_343 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_343.hull) :
    Win n berth104_343.clock (add45 (x,4) berth104_343.w)
      (add45 (x,4) berth104_343.q) (x,4) := by
  simpa [berth104_343,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2919 fit))

theorem berthMate104_344 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_344.hull) :
    Win n berth104_344.clock (add45 (x,4) berth104_344.w)
      (add45 (x,4) berth104_344.q) (x,4) := by
  simpa [berth104_344,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2921 fit))

theorem berthMate104_345 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_345.hull) :
    Win n berth104_345.clock (add45 (x,4) berth104_345.w)
      (add45 (x,4) berth104_345.q) (x,4) := by
  simpa [berth104_345,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_2956 fit))

theorem berthMate104_346 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_346.hull) :
    Win n berth104_346.clock (add45 (x,4) berth104_346.w)
      (add45 (x,4) berth104_346.q) (x,4) := by
  simpa [berth104_346,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2564 fit))

theorem berthMate104_347 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_347.hull) :
    Win n berth104_347.clock (add45 (x,4) berth104_347.w)
      (add45 (x,4) berth104_347.q) (x,4) := by
  simpa [berth104_347,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2549 fit))

theorem berthMate104_348 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_348.hull) :
    Win n berth104_348.clock (add45 (x,4) berth104_348.w)
      (add45 (x,4) berth104_348.q) (x,4) := by
  simpa [berth104_348,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2694 fit))

theorem berthMate104_349 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_349.hull) :
    Win n berth104_349.clock (add45 (x,4) berth104_349.w)
      (add45 (x,4) berth104_349.q) (x,4) := by
  simpa [berth104_349,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2564 fit))

theorem berthMate104_350 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_350.hull) :
    Win n berth104_350.clock (add45 (x,4) berth104_350.w)
      (add45 (x,4) berth104_350.q) (x,4) := by
  simpa [berth104_350,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2549 fit))

theorem berthMate104_351 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_351.hull) :
    Win n berth104_351.clock (add45 (x,4) berth104_351.w)
      (add45 (x,4) berth104_351.q) (x,4) := by
  simpa [berth104_351,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2694 fit))

theorem berthMate104_352 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_352.hull) :
    Win n berth104_352.clock (add45 (x,4) berth104_352.w)
      (add45 (x,4) berth104_352.q) (x,4) := by
  simpa [berth104_352,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1410 fit))

theorem berthMate104_353 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_353.hull) :
    Win n berth104_353.clock (add45 (x,4) berth104_353.w)
      (add45 (x,4) berth104_353.q) (x,4) := by
  simpa [berth104_353,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1410 fit))

theorem berthMate104_354 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_354.hull) :
    Win n berth104_354.clock (add45 (x,4) berth104_354.w)
      (add45 (x,4) berth104_354.q) (x,4) := by
  simpa [berth104_354,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3204 fit))

theorem berthMate104_355 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_355.hull) :
    Win n berth104_355.clock (add45 (x,4) berth104_355.w)
      (add45 (x,4) berth104_355.q) (x,4) := by
  simpa [berth104_355,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3204 fit))

theorem berthMate104_356 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_356.hull) :
    Win n berth104_356.clock (add45 (x,4) berth104_356.w)
      (add45 (x,4) berth104_356.q) (x,4) := by
  simpa [berth104_356,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3370 fit))

theorem berthMate104_357 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_357.hull) :
    Win n berth104_357.clock (add45 (x,4) berth104_357.w)
      (add45 (x,4) berth104_357.q) (x,4) := by
  simpa [berth104_357,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3370 fit))

theorem berthMate104_358 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_358.hull) :
    Win n berth104_358.clock (add45 (x,4) berth104_358.w)
      (add45 (x,4) berth104_358.q) (x,4) := by
  simpa [berth104_358,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2588 fit))

theorem berthMate104_359 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_359.hull) :
    Win n berth104_359.clock (add45 (x,4) berth104_359.w)
      (add45 (x,4) berth104_359.q) (x,4) := by
  simpa [berth104_359,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3194 fit))

theorem berthMate104_360 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_360.hull) :
    Win n berth104_360.clock (add45 (x,4) berth104_360.w)
      (add45 (x,4) berth104_360.q) (x,4) := by
  simpa [berth104_360,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2588 fit))

theorem berthMate104_361 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_361.hull) :
    Win n berth104_361.clock (add45 (x,4) berth104_361.w)
      (add45 (x,4) berth104_361.q) (x,4) := by
  simpa [berth104_361,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3194 fit))

theorem berthMate104_362 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_362.hull) :
    Win n berth104_362.clock (add45 (x,4) berth104_362.w)
      (add45 (x,4) berth104_362.q) (x,4) := by
  simpa [berth104_362,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2409 fit))

theorem berthMate104_363 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_363.hull) :
    Win n berth104_363.clock (add45 (x,4) berth104_363.w)
      (add45 (x,4) berth104_363.q) (x,4) := by
  simpa [berth104_363,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2409 fit))

theorem berthMate104_364 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_364.hull) :
    Win n berth104_364.clock (add45 (x,4) berth104_364.w)
      (add45 (x,4) berth104_364.q) (x,4) := by
  simpa [berth104_364,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3218 fit))

theorem berthMate104_365 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_365.hull) :
    Win n berth104_365.clock (add45 (x,4) berth104_365.w)
      (add45 (x,4) berth104_365.q) (x,4) := by
  simpa [berth104_365,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3219 fit))

theorem berthMate104_366 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_366.hull) :
    Win n berth104_366.clock (add45 (x,4) berth104_366.w)
      (add45 (x,4) berth104_366.q) (x,4) := by
  simpa [berth104_366,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3218 fit))

theorem berthMate104_367 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_367.hull) :
    Win n berth104_367.clock (add45 (x,4) berth104_367.w)
      (add45 (x,4) berth104_367.q) (x,4) := by
  simpa [berth104_367,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,5,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3219 fit))

theorem berthMate104_368 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_368.hull) :
    Win n berth104_368.clock (add45 (x,4) berth104_368.w)
      (add45 (x,4) berth104_368.q) (x,4) := by
  simpa [berth104_368,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2552 fit))

theorem berthMate104_369 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_369.hull) :
    Win n berth104_369.clock (add45 (x,4) berth104_369.w)
      (add45 (x,4) berth104_369.q) (x,4) := by
  simpa [berth104_369,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2552 fit))

theorem berthMate104_370 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_370.hull) :
    Win n berth104_370.clock (add45 (x,4) berth104_370.w)
      (add45 (x,4) berth104_370.q) (x,4) := by
  simpa [berth104_370,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3175 fit))

theorem berthMate104_371 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_371.hull) :
    Win n berth104_371.clock (add45 (x,4) berth104_371.w)
      (add45 (x,4) berth104_371.q) (x,4) := by
  simpa [berth104_371,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3175 fit))

theorem berthMate104_372 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_372.hull) :
    Win n berth104_372.clock (add45 (x,4) berth104_372.w)
      (add45 (x,4) berth104_372.q) (x,4) := by
  simpa [berth104_372,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1040 fit))

theorem berthMate104_373 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_373.hull) :
    Win n berth104_373.clock (add45 (x,4) berth104_373.w)
      (add45 (x,4) berth104_373.q) (x,4) := by
  simpa [berth104_373,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1040 fit))

theorem berthMate104_374 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_374.hull) :
    Win n berth104_374.clock (add45 (x,4) berth104_374.w)
      (add45 (x,4) berth104_374.q) (x,4) := by
  simpa [berth104_374,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_75 fit))

theorem berthMate104_375 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_375.hull) :
    Win n berth104_375.clock (add45 (x,4) berth104_375.w)
      (add45 (x,4) berth104_375.q) (x,4) := by
  simpa [berth104_375,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat92_75 fit))

theorem berthMate104_376 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_376.hull) :
    Win n berth104_376.clock (add45 (x,4) berth104_376.w)
      (add45 (x,4) berth104_376.q) (x,4) := by
  simpa [berth104_376,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1868 fit))

theorem berthMate104_377 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_377.hull) :
    Win n berth104_377.clock (add45 (x,4) berth104_377.w)
      (add45 (x,4) berth104_377.q) (x,4) := by
  simpa [berth104_377,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1858 fit))

theorem berthMate104_378 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_378.hull) :
    Win n berth104_378.clock (add45 (x,4) berth104_378.w)
      (add45 (x,4) berth104_378.q) (x,4) := by
  simpa [berth104_378,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1640 fit))

theorem berthMate104_379 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_379.hull) :
    Win n berth104_379.clock (add45 (x,4) berth104_379.w)
      (add45 (x,4) berth104_379.q) (x,4) := by
  simpa [berth104_379,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1868 fit))

theorem berthMate104_380 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_380.hull) :
    Win n berth104_380.clock (add45 (x,4) berth104_380.w)
      (add45 (x,4) berth104_380.q) (x,4) := by
  simpa [berth104_380,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_1858 fit))

theorem berthMate104_381 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_381.hull) :
    Win n berth104_381.clock (add45 (x,4) berth104_381.w)
      (add45 (x,4) berth104_381.q) (x,4) := by
  simpa [berth104_381,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1640 fit))

theorem berthMate104_382 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_382.hull) :
    Win n berth104_382.clock (add45 (x,4) berth104_382.w)
      (add45 (x,4) berth104_382.q) (x,4) := by
  simpa [berth104_382,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1406 fit))

theorem berthMate104_383 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_383.hull) :
    Win n berth104_383.clock (add45 (x,4) berth104_383.w)
      (add45 (x,4) berth104_383.q) (x,4) := by
  simpa [berth104_383,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3228 fit))

theorem berthMate104_384 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_384.hull) :
    Win n berth104_384.clock (add45 (x,4) berth104_384.w)
      (add45 (x,4) berth104_384.q) (x,4) := by
  simpa [berth104_384,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3231 fit))

theorem berthMate104_385 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_385.hull) :
    Win n berth104_385.clock (add45 (x,4) berth104_385.w)
      (add45 (x,4) berth104_385.q) (x,4) := by
  simpa [berth104_385,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1406 fit))

theorem berthMate104_386 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_386.hull) :
    Win n berth104_386.clock (add45 (x,4) berth104_386.w)
      (add45 (x,4) berth104_386.q) (x,4) := by
  simpa [berth104_386,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3228 fit))

theorem berthMate104_387 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_387.hull) :
    Win n berth104_387.clock (add45 (x,4) berth104_387.w)
      (add45 (x,4) berth104_387.q) (x,4) := by
  simpa [berth104_387,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3231 fit))

theorem berthMate104_388 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_388.hull) :
    Win n berth104_388.clock (add45 (x,4) berth104_388.w)
      (add45 (x,4) berth104_388.q) (x,4) := by
  simpa [berth104_388,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3232 fit))

theorem berthMate104_389 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_389.hull) :
    Win n berth104_389.clock (add45 (x,4) berth104_389.w)
      (add45 (x,4) berth104_389.q) (x,4) := by
  simpa [berth104_389,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3235 fit))

theorem berthMate104_390 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_390.hull) :
    Win n berth104_390.clock (add45 (x,4) berth104_390.w)
      (add45 (x,4) berth104_390.q) (x,4) := by
  simpa [berth104_390,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1398 fit))

theorem berthMate104_391 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_391.hull) :
    Win n berth104_391.clock (add45 (x,4) berth104_391.w)
      (add45 (x,4) berth104_391.q) (x,4) := by
  simpa [berth104_391,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3232 fit))

theorem berthMate104_392 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_392.hull) :
    Win n berth104_392.clock (add45 (x,4) berth104_392.w)
      (add45 (x,4) berth104_392.q) (x,4) := by
  simpa [berth104_392,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3235 fit))

theorem berthMate104_393 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_393.hull) :
    Win n berth104_393.clock (add45 (x,4) berth104_393.w)
      (add45 (x,4) berth104_393.q) (x,4) := by
  simpa [berth104_393,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1398 fit))

theorem berthMate104_394 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_394.hull) :
    Win n berth104_394.clock (add45 (x,4) berth104_394.w)
      (add45 (x,4) berth104_394.q) (x,4) := by
  simpa [berth104_394,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3234 fit))

theorem berthMate104_395 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_395.hull) :
    Win n berth104_395.clock (add45 (x,4) berth104_395.w)
      (add45 (x,4) berth104_395.q) (x,4) := by
  simpa [berth104_395,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3234 fit))

theorem berthMate104_396 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_396.hull) :
    Win n berth104_396.clock (add45 (x,4) berth104_396.w)
      (add45 (x,4) berth104_396.q) (x,4) := by
  simpa [berth104_396,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1151 fit))

theorem berthMate104_397 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_397.hull) :
    Win n berth104_397.clock (add45 (x,4) berth104_397.w)
      (add45 (x,4) berth104_397.q) (x,4) := by
  simpa [berth104_397,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_13 fit))

theorem berthMate104_398 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_398.hull) :
    Win n berth104_398.clock (add45 (x,4) berth104_398.w)
      (add45 (x,4) berth104_398.q) (x,4) := by
  simpa [berth104_398,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1151 fit))

theorem berthMate104_399 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_399.hull) :
    Win n berth104_399.clock (add45 (x,4) berth104_399.w)
      (add45 (x,4) berth104_399.q) (x,4) := by
  simpa [berth104_399,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_13 fit))

theorem berthMate104_400 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_400.hull) :
    Win n berth104_400.clock (add45 (x,4) berth104_400.w)
      (add45 (x,4) berth104_400.q) (x,4) := by
  simpa [berth104_400,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1233 fit))

theorem berthMate104_401 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_401.hull) :
    Win n berth104_401.clock (add45 (x,4) berth104_401.w)
      (add45 (x,4) berth104_401.q) (x,4) := by
  simpa [berth104_401,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1228 fit))

theorem berthMate104_402 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_402.hull) :
    Win n berth104_402.clock (add45 (x,4) berth104_402.w)
      (add45 (x,4) berth104_402.q) (x,4) := by
  simpa [berth104_402,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_730 fit))

theorem berthMate104_403 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_403.hull) :
    Win n berth104_403.clock (add45 (x,4) berth104_403.w)
      (add45 (x,4) berth104_403.q) (x,4) := by
  simpa [berth104_403,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1233 fit))

theorem berthMate104_404 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_404.hull) :
    Win n berth104_404.clock (add45 (x,4) berth104_404.w)
      (add45 (x,4) berth104_404.q) (x,4) := by
  simpa [berth104_404,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1228 fit))

theorem berthMate104_405 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_405.hull) :
    Win n berth104_405.clock (add45 (x,4) berth104_405.w)
      (add45 (x,4) berth104_405.q) (x,4) := by
  simpa [berth104_405,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_730 fit))

theorem berthMate104_406 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_406.hull) :
    Win n berth104_406.clock (add45 (x,4) berth104_406.w)
      (add45 (x,4) berth104_406.q) (x,4) := by
  simpa [berth104_406,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1666 fit))

theorem berthMate104_407 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_407.hull) :
    Win n berth104_407.clock (add45 (x,4) berth104_407.w)
      (add45 (x,4) berth104_407.q) (x,4) := by
  simpa [berth104_407,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1666 fit))

theorem berthMate104_408 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_408.hull) :
    Win n berth104_408.clock (add45 (x,4) berth104_408.w)
      (add45 (x,4) berth104_408.q) (x,4) := by
  simpa [berth104_408,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_18 fit))

theorem berthMate104_409 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_409.hull) :
    Win n berth104_409.clock (add45 (x,4) berth104_409.w)
      (add45 (x,4) berth104_409.q) (x,4) := by
  simpa [berth104_409,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_18 fit))

theorem berthMate104_410 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_410.hull) :
    Win n berth104_410.clock (add45 (x,4) berth104_410.w)
      (add45 (x,4) berth104_410.q) (x,4) := by
  simpa [berth104_410,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3375 fit))

theorem berthMate104_411 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_411.hull) :
    Win n berth104_411.clock (add45 (x,4) berth104_411.w)
      (add45 (x,4) berth104_411.q) (x,4) := by
  simpa [berth104_411,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-12,3,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3375 fit))

theorem berthMate104_412 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_412.hull) :
    Win n berth104_412.clock (add45 (x,4) berth104_412.w)
      (add45 (x,4) berth104_412.q) (x,4) := by
  simpa [berth104_412,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1411 fit))

theorem berthMate104_413 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_413.hull) :
    Win n berth104_413.clock (add45 (x,4) berth104_413.w)
      (add45 (x,4) berth104_413.q) (x,4) := by
  simpa [berth104_413,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1411 fit))

theorem berthMate104_414 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_414.hull) :
    Win n berth104_414.clock (add45 (x,4) berth104_414.w)
      (add45 (x,4) berth104_414.q) (x,4) := by
  simpa [berth104_414,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_58 fit))

theorem berthMate104_415 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_415.hull) :
    Win n berth104_415.clock (add45 (x,4) berth104_415.w)
      (add45 (x,4) berth104_415.q) (x,4) := by
  simpa [berth104_415,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_58 fit))

theorem berthMate104_416 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_416.hull) :
    Win n berth104_416.clock (add45 (x,4) berth104_416.w)
      (add45 (x,4) berth104_416.q) (x,4) := by
  simpa [berth104_416,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3211 fit))

theorem berthMate104_417 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_417.hull) :
    Win n berth104_417.clock (add45 (x,4) berth104_417.w)
      (add45 (x,4) berth104_417.q) (x,4) := by
  simpa [berth104_417,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1214 fit))

theorem berthMate104_418 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_418.hull) :
    Win n berth104_418.clock (add45 (x,4) berth104_418.w)
      (add45 (x,4) berth104_418.q) (x,4) := by
  simpa [berth104_418,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3211 fit))

theorem berthMate104_419 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_419.hull) :
    Win n berth104_419.clock (add45 (x,4) berth104_419.w)
      (add45 (x,4) berth104_419.q) (x,4) := by
  simpa [berth104_419,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_1214 fit))

theorem berthMate104_420 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_420.hull) :
    Win n berth104_420.clock (add45 (x,4) berth104_420.w)
      (add45 (x,4) berth104_420.q) (x,4) := by
  simpa [berth104_420,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3497 fit))

theorem berthMate104_421 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_421.hull) :
    Win n berth104_421.clock (add45 (x,4) berth104_421.w)
      (add45 (x,4) berth104_421.q) (x,4) := by
  simpa [berth104_421,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,10,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3497 fit))

theorem berthMate104_422 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_422.hull) :
    Win n berth104_422.clock (add45 (x,4) berth104_422.w)
      (add45 (x,4) berth104_422.q) (x,4) := by
  simpa [berth104_422,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2108 fit))

theorem berthMate104_423 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_423.hull) :
    Win n berth104_423.clock (add45 (x,4) berth104_423.w)
      (add45 (x,4) berth104_423.q) (x,4) := by
  simpa [berth104_423,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_2108 fit))

theorem berthMate104_424 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_424.hull) :
    Win n berth104_424.clock (add45 (x,4) berth104_424.w)
      (add45 (x,4) berth104_424.q) (x,4) := by
  simpa [berth104_424,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_51 fit))

theorem berthMate104_425 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_425.hull) :
    Win n berth104_425.clock (add45 (x,4) berth104_425.w)
      (add45 (x,4) berth104_425.q) (x,4) := by
  simpa [berth104_425,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat94_51 fit))

theorem berthMate104_426 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_426.hull) :
    Win n berth104_426.clock (add45 (x,4) berth104_426.w)
      (add45 (x,4) berth104_426.q) (x,4) := by
  simpa [berth104_426,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1497 fit))

theorem berthMate104_427 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_427.hull) :
    Win n berth104_427.clock (add45 (x,4) berth104_427.w)
      (add45 (x,4) berth104_427.q) (x,4) := by
  simpa [berth104_427,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_806 fit))

theorem berthMate104_428 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_428.hull) :
    Win n berth104_428.clock (add45 (x,4) berth104_428.w)
      (add45 (x,4) berth104_428.q) (x,4) := by
  simpa [berth104_428,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1497 fit))

theorem berthMate104_429 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_429.hull) :
    Win n berth104_429.clock (add45 (x,4) berth104_429.w)
      (add45 (x,4) berth104_429.q) (x,4) := by
  simpa [berth104_429,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,5,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_806 fit))

theorem berthMate104_430 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_430.hull) :
    Win n berth104_430.clock (add45 (x,4) berth104_430.w)
      (add45 (x,4) berth104_430.q) (x,4) := by
  simpa [berth104_430,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2515 fit))

theorem berthMate104_431 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_431.hull) :
    Win n berth104_431.clock (add45 (x,4) berth104_431.w)
      (add45 (x,4) berth104_431.q) (x,4) := by
  simpa [berth104_431,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_2515 fit))

theorem berthMate104_432 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_432.hull) :
    Win n berth104_432.clock (add45 (x,4) berth104_432.w)
      (add45 (x,4) berth104_432.q) (x,4) := by
  simpa [berth104_432,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3617 fit))

theorem berthMate104_433 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_433.hull) :
    Win n berth104_433.clock (add45 (x,4) berth104_433.w)
      (add45 (x,4) berth104_433.q) (x,4) := by
  simpa [berth104_433,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3618 fit))

theorem berthMate104_434 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_434.hull) :
    Win n berth104_434.clock (add45 (x,4) berth104_434.w)
      (add45 (x,4) berth104_434.q) (x,4) := by
  simpa [berth104_434,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3617 fit))

theorem berthMate104_435 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_435.hull) :
    Win n berth104_435.clock (add45 (x,4) berth104_435.w)
      (add45 (x,4) berth104_435.q) (x,4) := by
  simpa [berth104_435,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3618 fit))

theorem berthMate104_436 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_436.hull) :
    Win n berth104_436.clock (add45 (x,4) berth104_436.w)
      (add45 (x,4) berth104_436.q) (x,4) := by
  simpa [berth104_436,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_16 fit))

theorem berthMate104_437 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_437.hull) :
    Win n berth104_437.clock (add45 (x,4) berth104_437.w)
      (add45 (x,4) berth104_437.q) (x,4) := by
  simpa [berth104_437,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-4,1,6⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_16 fit))

theorem berthMate104_438 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_438.hull) :
    Win n berth104_438.clock (add45 (x,4) berth104_438.w)
      (add45 (x,4) berth104_438.q) (x,4) := by
  simpa [berth104_438,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3642 fit))

theorem berthMate104_439 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_439.hull) :
    Win n berth104_439.clock (add45 (x,4) berth104_439.w)
      (add45 (x,4) berth104_439.q) (x,4) := by
  simpa [berth104_439,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,4,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3642 fit))

theorem berthMate104_440 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_440.hull) :
    Win n berth104_440.clock (add45 (x,4) berth104_440.w)
      (add45 (x,4) berth104_440.q) (x,4) := by
  simpa [berth104_440,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3643 fit))

theorem berthMate104_441 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_441.hull) :
    Win n berth104_441.clock (add45 (x,4) berth104_441.w)
      (add45 (x,4) berth104_441.q) (x,4) := by
  simpa [berth104_441,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3643 fit))

theorem berthMate104_442 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_442.hull) :
    Win n berth104_442.clock (add45 (x,4) berth104_442.w)
      (add45 (x,4) berth104_442.q) (x,4) := by
  simpa [berth104_442,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3372 fit))

theorem berthMate104_443 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_443.hull) :
    Win n berth104_443.clock (add45 (x,4) berth104_443.w)
      (add45 (x,4) berth104_443.q) (x,4) := by
  simpa [berth104_443,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3372 fit))

theorem berthMate104_444 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_444.hull) :
    Win n berth104_444.clock (add45 (x,4) berth104_444.w)
      (add45 (x,4) berth104_444.q) (x,4) := by
  simpa [berth104_444,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1070 fit))

theorem berthMate104_445 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_445.hull) :
    Win n berth104_445.clock (add45 (x,4) berth104_445.w)
      (add45 (x,4) berth104_445.q) (x,4) := by
  simpa [berth104_445,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1070 fit))

theorem berthMate104_446 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_446.hull) :
    Win n berth104_446.clock (add45 (x,4) berth104_446.w)
      (add45 (x,4) berth104_446.q) (x,4) := by
  simpa [berth104_446,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3676 fit))

theorem berthMate104_447 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_447.hull) :
    Win n berth104_447.clock (add45 (x,4) berth104_447.w)
      (add45 (x,4) berth104_447.q) (x,4) := by
  simpa [berth104_447,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-11,7,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3676 fit))

theorem berthMate104_448 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_448.hull) :
    Win n berth104_448.clock (add45 (x,4) berth104_448.w)
      (add45 (x,4) berth104_448.q) (x,4) := by
  simpa [berth104_448,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1628 fit))

theorem berthMate104_449 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_449.hull) :
    Win n berth104_449.clock (add45 (x,4) berth104_449.w)
      (add45 (x,4) berth104_449.q) (x,4) := by
  simpa [berth104_449,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1628 fit))

theorem berthMate104_450 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_450.hull) :
    Win n berth104_450.clock (add45 (x,4) berth104_450.w)
      (add45 (x,4) berth104_450.q) (x,4) := by
  simpa [berth104_450,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1160 fit))

theorem berthMate104_451 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_451.hull) :
    Win n berth104_451.clock (add45 (x,4) berth104_451.w)
      (add45 (x,4) berth104_451.q) (x,4) := by
  simpa [berth104_451,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1242 fit))

theorem berthMate104_452 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_452.hull) :
    Win n berth104_452.clock (add45 (x,4) berth104_452.w)
      (add45 (x,4) berth104_452.q) (x,4) := by
  simpa [berth104_452,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3690 fit))

theorem berthMate104_453 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_453.hull) :
    Win n berth104_453.clock (add45 (x,4) berth104_453.w)
      (add45 (x,4) berth104_453.q) (x,4) := by
  simpa [berth104_453,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1160 fit))

theorem berthMate104_454 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_454.hull) :
    Win n berth104_454.clock (add45 (x,4) berth104_454.w)
      (add45 (x,4) berth104_454.q) (x,4) := by
  simpa [berth104_454,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1242 fit))

theorem berthMate104_455 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_455.hull) :
    Win n berth104_455.clock (add45 (x,4) berth104_455.w)
      (add45 (x,4) berth104_455.q) (x,4) := by
  simpa [berth104_455,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3690 fit))

theorem berthMate104_456 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_456.hull) :
    Win n berth104_456.clock (add45 (x,4) berth104_456.w)
      (add45 (x,4) berth104_456.q) (x,4) := by
  simpa [berth104_456,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3155 fit))

theorem berthMate104_457 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_457.hull) :
    Win n berth104_457.clock (add45 (x,4) berth104_457.w)
      (add45 (x,4) berth104_457.q) (x,4) := by
  simpa [berth104_457,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide)
      (fun _ fit=>seat93_3155 fit))

theorem berthMate104_458 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_458.hull) :
    Win n berth104_458.clock (add45 (x,4) berth104_458.w)
      (add45 (x,4) berth104_458.q) (x,4) := by
  simpa [berth104_458,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3680 fit))

theorem berthMate104_459 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_459.hull) :
    Win n berth104_459.clock (add45 (x,4) berth104_459.w)
      (add45 (x,4) berth104_459.q) (x,4) := by
  simpa [berth104_459,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3681 fit))

theorem berthMate104_460 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_460.hull) :
    Win n berth104_460.clock (add45 (x,4) berth104_460.w)
      (add45 (x,4) berth104_460.q) (x,4) := by
  simpa [berth104_460,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3680 fit))

theorem berthMate104_461 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_461.hull) :
    Win n berth104_461.clock (add45 (x,4) berth104_461.w)
      (add45 (x,4) berth104_461.q) (x,4) := by
  simpa [berth104_461,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3681 fit))

theorem berthMate104_462 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_462.hull) :
    Win n berth104_462.clock (add45 (x,4) berth104_462.w)
      (add45 (x,4) berth104_462.q) (x,4) := by
  simpa [berth104_462,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3687 fit))

theorem berthMate104_463 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_463.hull) :
    Win n berth104_463.clock (add45 (x,4) berth104_463.w)
      (add45 (x,4) berth104_463.q) (x,4) := by
  simpa [berth104_463,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3688 fit))

theorem berthMate104_464 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_464.hull) :
    Win n berth104_464.clock (add45 (x,4) berth104_464.w)
      (add45 (x,4) berth104_464.q) (x,4) := by
  simpa [berth104_464,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3689 fit))

theorem berthMate104_465 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_465.hull) :
    Win n berth104_465.clock (add45 (x,4) berth104_465.w)
      (add45 (x,4) berth104_465.q) (x,4) := by
  simpa [berth104_465,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3687 fit))

theorem berthMate104_466 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_466.hull) :
    Win n berth104_466.clock (add45 (x,4) berth104_466.w)
      (add45 (x,4) berth104_466.q) (x,4) := by
  simpa [berth104_466,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3688 fit))

theorem berthMate104_467 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_467.hull) :
    Win n berth104_467.clock (add45 (x,4) berth104_467.w)
      (add45 (x,4) berth104_467.q) (x,4) := by
  simpa [berth104_467,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,10⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3689 fit))

theorem berthMate104_468 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_468.hull) :
    Win n berth104_468.clock (add45 (x,4) berth104_468.w)
      (add45 (x,4) berth104_468.q) (x,4) := by
  simpa [berth104_468,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3203 fit))

theorem berthMate104_469 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_469.hull) :
    Win n berth104_469.clock (add45 (x,4) berth104_469.w)
      (add45 (x,4) berth104_469.q) (x,4) := by
  simpa [berth104_469,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3203 fit))

theorem berthMate104_470 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_470.hull) :
    Win n berth104_470.clock (add45 (x,4) berth104_470.w)
      (add45 (x,4) berth104_470.q) (x,4) := by
  simpa [berth104_470,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3692 fit))

theorem berthMate104_471 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_471.hull) :
    Win n berth104_471.clock (add45 (x,4) berth104_471.w)
      (add45 (x,4) berth104_471.q) (x,4) := by
  simpa [berth104_471,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3692 fit))

theorem berthMate104_472 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_472.hull) :
    Win n berth104_472.clock (add45 (x,4) berth104_472.w)
      (add45 (x,4) berth104_472.q) (x,4) := by
  simpa [berth104_472,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3812 fit))

theorem berthMate104_473 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_473.hull) :
    Win n berth104_473.clock (add45 (x,4) berth104_473.w)
      (add45 (x,4) berth104_473.q) (x,4) := by
  simpa [berth104_473,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3813 fit))

theorem berthMate104_474 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_474.hull) :
    Win n berth104_474.clock (add45 (x,4) berth104_474.w)
      (add45 (x,4) berth104_474.q) (x,4) := by
  simpa [berth104_474,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3812 fit))

theorem berthMate104_475 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_475.hull) :
    Win n berth104_475.clock (add45 (x,4) berth104_475.w)
      (add45 (x,4) berth104_475.q) (x,4) := by
  simpa [berth104_475,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3813 fit))

theorem berthMate104_476 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_476.hull) :
    Win n berth104_476.clock (add45 (x,4) berth104_476.w)
      (add45 (x,4) berth104_476.q) (x,4) := by
  simpa [berth104_476,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_951 fit))

theorem berthMate104_477 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_477.hull) :
    Win n berth104_477.clock (add45 (x,4) berth104_477.w)
      (add45 (x,4) berth104_477.q) (x,4) := by
  simpa [berth104_477,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_953 fit))

theorem berthMate104_478 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_478.hull) :
    Win n berth104_478.clock (add45 (x,4) berth104_478.w)
      (add45 (x,4) berth104_478.q) (x,4) := by
  simpa [berth104_478,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_951 fit))

theorem berthMate104_479 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_479.hull) :
    Win n berth104_479.clock (add45 (x,4) berth104_479.w)
      (add45 (x,4) berth104_479.q) (x,4) := by
  simpa [berth104_479,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,1,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_953 fit))

theorem berthMate104_480 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_480.hull) :
    Win n berth104_480.clock (add45 (x,4) berth104_480.w)
      (add45 (x,4) berth104_480.q) (x,4) := by
  simpa [berth104_480,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1524 fit))

theorem berthMate104_481 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_481.hull) :
    Win n berth104_481.clock (add45 (x,4) berth104_481.w)
      (add45 (x,4) berth104_481.q) (x,4) := by
  simpa [berth104_481,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1524 fit))

theorem berthMate104_482 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_482.hull) :
    Win n berth104_482.clock (add45 (x,4) berth104_482.w)
      (add45 (x,4) berth104_482.q) (x,4) := by
  simpa [berth104_482,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1015 fit))

theorem berthMate104_483 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_483.hull) :
    Win n berth104_483.clock (add45 (x,4) berth104_483.w)
      (add45 (x,4) berth104_483.q) (x,4) := by
  simpa [berth104_483,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,6,7⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1015 fit))

theorem berthMate104_484 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_484.hull) :
    Win n berth104_484.clock (add45 (x,4) berth104_484.w)
      (add45 (x,4) berth104_484.q) (x,4) := by
  simpa [berth104_484,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1148 fit))

theorem berthMate104_485 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_485.hull) :
    Win n berth104_485.clock (add45 (x,4) berth104_485.w)
      (add45 (x,4) berth104_485.q) (x,4) := by
  simpa [berth104_485,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3498 fit))

theorem berthMate104_486 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_486.hull) :
    Win n berth104_486.clock (add45 (x,4) berth104_486.w)
      (add45 (x,4) berth104_486.q) (x,4) := by
  simpa [berth104_486,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3771 fit))

theorem berthMate104_487 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_487.hull) :
    Win n berth104_487.clock (add45 (x,4) berth104_487.w)
      (add45 (x,4) berth104_487.q) (x,4) := by
  simpa [berth104_487,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1148 fit))

theorem berthMate104_488 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_488.hull) :
    Win n berth104_488.clock (add45 (x,4) berth104_488.w)
      (add45 (x,4) berth104_488.q) (x,4) := by
  simpa [berth104_488,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-7,9,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3498 fit))

theorem berthMate104_489 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_489.hull) :
    Win n berth104_489.clock (add45 (x,4) berth104_489.w)
      (add45 (x,4) berth104_489.q) (x,4) := by
  simpa [berth104_489,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3771 fit))

theorem berthMate104_490 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_490.hull) :
    Win n berth104_490.clock (add45 (x,4) berth104_490.w)
      (add45 (x,4) berth104_490.q) (x,4) := by
  simpa [berth104_490,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1528 fit))

theorem berthMate104_491 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_491.hull) :
    Win n berth104_491.clock (add45 (x,4) berth104_491.w)
      (add45 (x,4) berth104_491.q) (x,4) := by
  simpa [berth104_491,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3272 fit))

theorem berthMate104_492 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_492.hull) :
    Win n berth104_492.clock (add45 (x,4) berth104_492.w)
      (add45 (x,4) berth104_492.q) (x,4) := by
  simpa [berth104_492,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3816 fit))

theorem berthMate104_493 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_493.hull) :
    Win n berth104_493.clock (add45 (x,4) berth104_493.w)
      (add45 (x,4) berth104_493.q) (x,4) := by
  simpa [berth104_493,tr,add45,place91] using
    (link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat96_1528 fit))

theorem berthMate104_494 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_494.hull) :
    Win n berth104_494.clock (add45 (x,4) berth104_494.w)
      (add45 (x,4) berth104_494.q) (x,4) := by
  simpa [berth104_494,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3272 fit))

theorem berthMate104_495 {n : ℕ} {x : ℤ} (g : Room91 n x berth104_495.hull) :
    Win n berth104_495.clock (add45 (x,4) berth104_495.w)
      (add45 (x,4) berth104_495.q) (x,4) := by
  simpa [berth104_495,tr,add45,place91] using
    (link91 (d:=0) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide)
      (fun _ fit=>seat104_3816 fit))

private def every104 (P : Landing96 → Prop) : List Landing96 → Prop
  | [] => True
  | a::l => P a ∧ every104 P l

private theorem readEvery104 {P : Landing96 → Prop} {l : List Landing96}
    {a : Landing96} (rows : every104 P l) (ha : a∈l) : P a := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl|tail
    · exact rows.1
    · exact ih rows.2 tail

theorem topLanding104 {n : ℕ} {x : ℤ} {b : Landing96}
    (hb : b∈topFoot104.toList) (g : Room91 n x b.hull) :
    Win n b.clock (add45 (x,4) b.w) (add45 (x,4) b.q) (x,4) := by
  have all : every104 (fun s => Room91 n x s.hull →
       Win n s.clock (add45 (x,4) s.w) (add45 (x,4) s.q) (x,4)) topFoot104.toList := by
    exact ⟨
      berthMate104_0,
      berthMate104_1,
      berthMate104_2,
      berthMate104_3,
      berthMate104_4,
      berthMate104_5,
      berthMate104_6,
      berthMate104_7,
      berthMate104_8,
      berthMate104_9,
      berthMate104_10,
      berthMate104_11,
      berthMate104_12,
      berthMate104_13,
      berthMate104_14,
      berthMate104_15,
      berthMate104_16,
      berthMate104_17,
      berthMate104_18,
      berthMate104_19,
      berthMate104_20,
      berthMate104_21,
      berthMate104_22,
      berthMate104_23,
      berthMate104_24,
      berthMate104_25,
      berthMate104_26,
      berthMate104_27,
      berthMate104_28,
      berthMate104_29,
      berthMate104_30,
      berthMate104_31,
      berthMate104_32,
      berthMate104_33,
      berthMate104_34,
      berthMate104_35,
      berthMate104_36,
      berthMate104_37,
      berthMate104_38,
      berthMate104_39,
      berthMate104_40,
      berthMate104_41,
      berthMate104_42,
      berthMate104_43,
      berthMate104_44,
      berthMate104_45,
      berthMate104_46,
      berthMate104_47,
      berthMate104_48,
      berthMate104_49,
      berthMate104_50,
      berthMate104_51,
      berthMate104_52,
      berthMate104_53,
      berthMate104_54,
      berthMate104_55,
      berthMate104_56,
      berthMate104_57,
      berthMate104_58,
      berthMate104_59,
      berthMate104_60,
      berthMate104_61,
      berthMate104_62,
      berthMate104_63,
      berthMate104_64,
      berthMate104_65,
      berthMate104_66,
      berthMate104_67,
      berthMate104_68,
      berthMate104_69,
      berthMate104_70,
      berthMate104_71,
      berthMate104_72,
      berthMate104_73,
      berthMate104_74,
      berthMate104_75,
      berthMate104_76,
      berthMate104_77,
      berthMate104_78,
      berthMate104_79,
      berthMate104_80,
      berthMate104_81,
      berthMate104_82,
      berthMate104_83,
      berthMate104_84,
      berthMate104_85,
      berthMate104_86,
      berthMate104_87,
      berthMate104_88,
      berthMate104_89,
      berthMate104_90,
      berthMate104_91,
      berthMate104_92,
      berthMate104_93,
      berthMate104_94,
      berthMate104_95,
      berthMate104_96,
      berthMate104_97,
      berthMate104_98,
      berthMate104_99,
      berthMate104_100,
      berthMate104_101,
      berthMate104_102,
      berthMate104_103,
      berthMate104_104,
      berthMate104_105,
      berthMate104_106,
      berthMate104_107,
      berthMate104_108,
      berthMate104_109,
      berthMate104_110,
      berthMate104_111,
      berthMate104_112,
      berthMate104_113,
      berthMate104_114,
      berthMate104_115,
      berthMate104_116,
      berthMate104_117,
      berthMate104_118,
      berthMate104_119,
      berthMate104_120,
      berthMate104_121,
      berthMate104_122,
      berthMate104_123,
      berthMate104_124,
      berthMate104_125,
      berthMate104_126,
      berthMate104_127,
      berthMate104_128,
      berthMate104_129,
      berthMate104_130,
      berthMate104_131,
      berthMate104_132,
      berthMate104_133,
      berthMate104_134,
      berthMate104_135,
      berthMate104_136,
      berthMate104_137,
      berthMate104_138,
      berthMate104_139,
      berthMate104_140,
      berthMate104_141,
      berthMate104_142,
      berthMate104_143,
      berthMate104_144,
      berthMate104_145,
      berthMate104_146,
      berthMate104_147,
      berthMate104_148,
      berthMate104_149,
      berthMate104_150,
      berthMate104_151,
      berthMate104_152,
      berthMate104_153,
      berthMate104_154,
      berthMate104_155,
      berthMate104_156,
      berthMate104_157,
      berthMate104_158,
      berthMate104_159,
      berthMate104_160,
      berthMate104_161,
      berthMate104_162,
      berthMate104_163,
      berthMate104_164,
      berthMate104_165,
      berthMate104_166,
      berthMate104_167,
      berthMate104_168,
      berthMate104_169,
      berthMate104_170,
      berthMate104_171,
      berthMate104_172,
      berthMate104_173,
      berthMate104_174,
      berthMate104_175,
      berthMate104_176,
      berthMate104_177,
      berthMate104_178,
      berthMate104_179,
      berthMate104_180,
      berthMate104_181,
      berthMate104_182,
      berthMate104_183,
      berthMate104_184,
      berthMate104_185,
      berthMate104_186,
      berthMate104_187,
      berthMate104_188,
      berthMate104_189,
      berthMate104_190,
      berthMate104_191,
      berthMate104_192,
      berthMate104_193,
      berthMate104_194,
      berthMate104_195,
      berthMate104_196,
      berthMate104_197,
      berthMate104_198,
      berthMate104_199,
      berthMate104_200,
      berthMate104_201,
      berthMate104_202,
      berthMate104_203,
      berthMate104_204,
      berthMate104_205,
      berthMate104_206,
      berthMate104_207,
      berthMate104_208,
      berthMate104_209,
      berthMate104_210,
      berthMate104_211,
      berthMate104_212,
      berthMate104_213,
      berthMate104_214,
      berthMate104_215,
      berthMate104_216,
      berthMate104_217,
      berthMate104_218,
      berthMate104_219,
      berthMate104_220,
      berthMate104_221,
      berthMate104_222,
      berthMate104_223,
      berthMate104_224,
      berthMate104_225,
      berthMate104_226,
      berthMate104_227,
      berthMate104_228,
      berthMate104_229,
      berthMate104_230,
      berthMate104_231,
      berthMate104_232,
      berthMate104_233,
      berthMate104_234,
      berthMate104_235,
      berthMate104_236,
      berthMate104_237,
      berthMate104_238,
      berthMate104_239,
      berthMate104_240,
      berthMate104_241,
      berthMate104_242,
      berthMate104_243,
      berthMate104_244,
      berthMate104_245,
      berthMate104_246,
      berthMate104_247,
      berthMate104_248,
      berthMate104_249,
      berthMate104_250,
      berthMate104_251,
      berthMate104_252,
      berthMate104_253,
      berthMate104_254,
      berthMate104_255,
      berthMate104_256,
      berthMate104_257,
      berthMate104_258,
      berthMate104_259,
      berthMate104_260,
      berthMate104_261,
      berthMate104_262,
      berthMate104_263,
      berthMate104_264,
      berthMate104_265,
      berthMate104_266,
      berthMate104_267,
      berthMate104_268,
      berthMate104_269,
      berthMate104_270,
      berthMate104_271,
      berthMate104_272,
      berthMate104_273,
      berthMate104_274,
      berthMate104_275,
      berthMate104_276,
      berthMate104_277,
      berthMate104_278,
      berthMate104_279,
      berthMate104_280,
      berthMate104_281,
      berthMate104_282,
      berthMate104_283,
      berthMate104_284,
      berthMate104_285,
      berthMate104_286,
      berthMate104_287,
      berthMate104_288,
      berthMate104_289,
      berthMate104_290,
      berthMate104_291,
      berthMate104_292,
      berthMate104_293,
      berthMate104_294,
      berthMate104_295,
      berthMate104_296,
      berthMate104_297,
      berthMate104_298,
      berthMate104_299,
      berthMate104_300,
      berthMate104_301,
      berthMate104_302,
      berthMate104_303,
      berthMate104_304,
      berthMate104_305,
      berthMate104_306,
      berthMate104_307,
      berthMate104_308,
      berthMate104_309,
      berthMate104_310,
      berthMate104_311,
      berthMate104_312,
      berthMate104_313,
      berthMate104_314,
      berthMate104_315,
      berthMate104_316,
      berthMate104_317,
      berthMate104_318,
      berthMate104_319,
      berthMate104_320,
      berthMate104_321,
      berthMate104_322,
      berthMate104_323,
      berthMate104_324,
      berthMate104_325,
      berthMate104_326,
      berthMate104_327,
      berthMate104_328,
      berthMate104_329,
      berthMate104_330,
      berthMate104_331,
      berthMate104_332,
      berthMate104_333,
      berthMate104_334,
      berthMate104_335,
      berthMate104_336,
      berthMate104_337,
      berthMate104_338,
      berthMate104_339,
      berthMate104_340,
      berthMate104_341,
      berthMate104_342,
      berthMate104_343,
      berthMate104_344,
      berthMate104_345,
      berthMate104_346,
      berthMate104_347,
      berthMate104_348,
      berthMate104_349,
      berthMate104_350,
      berthMate104_351,
      berthMate104_352,
      berthMate104_353,
      berthMate104_354,
      berthMate104_355,
      berthMate104_356,
      berthMate104_357,
      berthMate104_358,
      berthMate104_359,
      berthMate104_360,
      berthMate104_361,
      berthMate104_362,
      berthMate104_363,
      berthMate104_364,
      berthMate104_365,
      berthMate104_366,
      berthMate104_367,
      berthMate104_368,
      berthMate104_369,
      berthMate104_370,
      berthMate104_371,
      berthMate104_372,
      berthMate104_373,
      berthMate104_374,
      berthMate104_375,
      berthMate104_376,
      berthMate104_377,
      berthMate104_378,
      berthMate104_379,
      berthMate104_380,
      berthMate104_381,
      berthMate104_382,
      berthMate104_383,
      berthMate104_384,
      berthMate104_385,
      berthMate104_386,
      berthMate104_387,
      berthMate104_388,
      berthMate104_389,
      berthMate104_390,
      berthMate104_391,
      berthMate104_392,
      berthMate104_393,
      berthMate104_394,
      berthMate104_395,
      berthMate104_396,
      berthMate104_397,
      berthMate104_398,
      berthMate104_399,
      berthMate104_400,
      berthMate104_401,
      berthMate104_402,
      berthMate104_403,
      berthMate104_404,
      berthMate104_405,
      berthMate104_406,
      berthMate104_407,
      berthMate104_408,
      berthMate104_409,
      berthMate104_410,
      berthMate104_411,
      berthMate104_412,
      berthMate104_413,
      berthMate104_414,
      berthMate104_415,
      berthMate104_416,
      berthMate104_417,
      berthMate104_418,
      berthMate104_419,
      berthMate104_420,
      berthMate104_421,
      berthMate104_422,
      berthMate104_423,
      berthMate104_424,
      berthMate104_425,
      berthMate104_426,
      berthMate104_427,
      berthMate104_428,
      berthMate104_429,
      berthMate104_430,
      berthMate104_431,
      berthMate104_432,
      berthMate104_433,
      berthMate104_434,
      berthMate104_435,
      berthMate104_436,
      berthMate104_437,
      berthMate104_438,
      berthMate104_439,
      berthMate104_440,
      berthMate104_441,
      berthMate104_442,
      berthMate104_443,
      berthMate104_444,
      berthMate104_445,
      berthMate104_446,
      berthMate104_447,
      berthMate104_448,
      berthMate104_449,
      berthMate104_450,
      berthMate104_451,
      berthMate104_452,
      berthMate104_453,
      berthMate104_454,
      berthMate104_455,
      berthMate104_456,
      berthMate104_457,
      berthMate104_458,
      berthMate104_459,
      berthMate104_460,
      berthMate104_461,
      berthMate104_462,
      berthMate104_463,
      berthMate104_464,
      berthMate104_465,
      berthMate104_466,
      berthMate104_467,
      berthMate104_468,
      berthMate104_469,
      berthMate104_470,
      berthMate104_471,
      berthMate104_472,
      berthMate104_473,
      berthMate104_474,
      berthMate104_475,
      berthMate104_476,
      berthMate104_477,
      berthMate104_478,
      berthMate104_479,
      berthMate104_480,
      berthMate104_481,
      berthMate104_482,
      berthMate104_483,
      berthMate104_484,
      berthMate104_485,
      berthMate104_486,
      berthMate104_487,
      berthMate104_488,
      berthMate104_489,
      berthMate104_490,
      berthMate104_491,
      berthMate104_492,
      berthMate104_493,
      berthMate104_494,
      berthMate104_495,
      True.intro⟩
  exact readEvery104 all hb g

#print axioms topLanding104

end OMA.S_oeis_a225551.SolUpper104
