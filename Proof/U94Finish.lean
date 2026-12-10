import U93Table
import U94Book
import U94Feet0200
import U94Feet0300
import U94Feet0400
import U94Feet0500
import U94Feet0600
import U94Feet0700
import U94Feet0800
import U94Feet0900
import U94Feet1000
import U94Feet1100
import U94Feet1200
import U94Feet1300

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun StraightTurn SolLower45 SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem finish94_0 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_0.w) (add45 (x,4) row94_0.q) (x,4) := by
  simpa [row94_0,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,6,8⟩) g (by decide) (by decide : 12≤14) (fun _ fit=>seat94_12 fit))

theorem finish94_1 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_0m.w) (add45 (x,4) row94_0m.q) (x,4) := by
  simpa [row94_0m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,6,8⟩) g (by decide) (by decide : 12≤14) (fun _ fit=>seat94_12 fit))

theorem finish94_2 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_1.w) (add45 (x,4) row94_1.q) (x,4) := by
  simpa [row94_1,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,6,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_211 fit))

theorem finish94_3 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_1m.w) (add45 (x,4) row94_1m.q) (x,4) := by
  simpa [row94_1m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,6,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_211 fit))

theorem finish94_4 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_2.w) (add45 (x,4) row94_2.q) (x,4) := by
  simpa [row94_2,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,6,8⟩) g (by decide) (by decide : 10≤16) (fun _ fit=>seat92_480 fit))

theorem finish94_5 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_2m.w) (add45 (x,4) row94_2m.q) (x,4) := by
  simpa [row94_2m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,6,8⟩) g (by decide) (by decide : 10≤16) (fun _ fit=>seat92_480 fit))

theorem finish94_6 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_3.w) (add45 (x,4) row94_3.q) (x,4) := by
  simpa [row94_3,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,7,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_13 fit))

theorem finish94_7 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_3m.w) (add45 (x,4) row94_3m.q) (x,4) := by
  simpa [row94_3m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,7,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_13 fit))

theorem finish94_8 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_4.w) (add45 (x,4) row94_4.q) (x,4) := by
  simpa [row94_4,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_15 fit))

theorem finish94_9 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_4m.w) (add45 (x,4) row94_4m.q) (x,4) := by
  simpa [row94_4m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_15 fit))

theorem finish94_10 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_5.w) (add45 (x,4) row94_5.q) (x,4) := by
  simpa [row94_5,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,6,8⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_1544 fit))

theorem finish94_11 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_5m.w) (add45 (x,4) row94_5m.q) (x,4) := by
  simpa [row94_5m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,6,8⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_1544 fit))

theorem finish94_12 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_6.w) (add45 (x,4) row94_6.q) (x,4) := by
  simpa [row94_6,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤16) (fun _ fit=>seat93_231 fit))

theorem finish94_13 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_6m.w) (add45 (x,4) row94_6m.q) (x,4) := by
  simpa [row94_6m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤16) (fun _ fit=>seat93_231 fit))

theorem finish94_14 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_7.w) (add45 (x,4) row94_7.q) (x,4) := by
  simpa [row94_7,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-9,8,12⟩) g (by decide) (by decide : 13≤16) (fun _ fit=>seat94_16 fit))

theorem finish94_15 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_7m.w) (add45 (x,4) row94_7m.q) (x,4) := by
  simpa [row94_7m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-9,8,12⟩) g (by decide) (by decide : 13≤16) (fun _ fit=>seat94_16 fit))

theorem finish94_16 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_8.w) (add45 (x,4) row94_8.q) (x,4) := by
  simpa [row94_8,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_17 fit))

theorem finish94_17 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_8m.w) (add45 (x,4) row94_8m.q) (x,4) := by
  simpa [row94_8m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_17 fit))

theorem finish94_18 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_9.w) (add45 (x,4) row94_9.q) (x,4) := by
  simpa [row94_9,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat93_1542 fit))

theorem finish94_19 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_9m.w) (add45 (x,4) row94_9m.q) (x,4) := by
  simpa [row94_9m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat93_1542 fit))

theorem finish94_20 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_10.w) (add45 (x,4) row94_10.q) (x,4) := by
  simpa [row94_10,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,5,8⟩) g (by decide) (by decide : 11≤16) (fun _ fit=>seat93_224 fit))

theorem finish94_21 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_10m.w) (add45 (x,4) row94_10m.q) (x,4) := by
  simpa [row94_10m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,5,8⟩) g (by decide) (by decide : 11≤16) (fun _ fit=>seat93_224 fit))

theorem finish94_22 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_11.w) (add45 (x,4) row94_11.q) (x,4) := by
  simpa [row94_11,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,7,11⟩) g (by decide) (by decide : 12≤15) (fun _ fit=>seat94_23 fit))

theorem finish94_23 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_11m.w) (add45 (x,4) row94_11m.q) (x,4) := by
  simpa [row94_11m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,7,11⟩) g (by decide) (by decide : 12≤15) (fun _ fit=>seat94_23 fit))

theorem finish94_24 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_12.w) (add45 (x,4) row94_12.q) (x,4) := by
  simpa [row94_12,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,2,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_18 fit))

theorem finish94_25 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_12m.w) (add45 (x,4) row94_12m.q) (x,4) := by
  simpa [row94_12m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,2,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_18 fit))

theorem finish94_26 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_13.w) (add45 (x,4) row94_13.q) (x,4) := by
  simpa [row94_13,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat92_497 fit))

theorem finish94_27 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_13m.w) (add45 (x,4) row94_13m.q) (x,4) := by
  simpa [row94_13m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat92_497 fit))

theorem finish94_28 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_14.w) (add45 (x,4) row94_14.q) (x,4) := by
  simpa [row94_14,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-8,7,12⟩) g (by decide) (by decide : 12≤16) (fun _ fit=>seat94_39 fit))

theorem finish94_29 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_14m.w) (add45 (x,4) row94_14m.q) (x,4) := by
  simpa [row94_14m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-8,7,12⟩) g (by decide) (by decide : 12≤16) (fun _ fit=>seat94_39 fit))

theorem finish94_30 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_15.w) (add45 (x,4) row94_15.q) (x,4) := by
  simpa [row94_15,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,8⟩) g (by decide) (by decide : 11≤13) (fun _ fit=>seat94_46 fit))

theorem finish94_31 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_15m.w) (add45 (x,4) row94_15m.q) (x,4) := by
  simpa [row94_15m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,8⟩) g (by decide) (by decide : 11≤13) (fun _ fit=>seat94_46 fit))

theorem finish94_32 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_16.w) (add45 (x,4) row94_16.q) (x,4) := by
  simpa [row94_16,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,7,9⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_51 fit))

theorem finish94_33 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_16m.w) (add45 (x,4) row94_16m.q) (x,4) := by
  simpa [row94_16m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,7,9⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_51 fit))

theorem finish94_34 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_17.w) (add45 (x,4) row94_17.q) (x,4) := by
  simpa [row94_17,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 11≤15) (fun _ fit=>seat94_52 fit))

theorem finish94_35 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_17m.w) (add45 (x,4) row94_17m.q) (x,4) := by
  simpa [row94_17m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 11≤15) (fun _ fit=>seat94_52 fit))

theorem finish94_36 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_18.w) (add45 (x,4) row94_18.q) (x,4) := by
  simpa [row94_18,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat93_246 fit))

theorem finish94_37 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_18m.w) (add45 (x,4) row94_18m.q) (x,4) := by
  simpa [row94_18m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 10≤14) (fun _ fit=>seat93_246 fit))

theorem finish94_38 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_19.w) (add45 (x,4) row94_19.q) (x,4) := by
  simpa [row94_19,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,3,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_53 fit))

theorem finish94_39 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_19m.w) (add45 (x,4) row94_19m.q) (x,4) := by
  simpa [row94_19m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,3,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_53 fit))

theorem finish94_40 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_20.w) (add45 (x,4) row94_20.q) (x,4) := by
  simpa [row94_20,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_314 fit))

theorem finish94_41 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_20m.w) (add45 (x,4) row94_20m.q) (x,4) := by
  simpa [row94_20m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_314 fit))

theorem finish94_42 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_21.w) (add45 (x,4) row94_21.q) (x,4) := by
  simpa [row94_21,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,7,9⟩) g (by decide) (by decide : 11≤16) (fun _ fit=>seat94_56 fit))

theorem finish94_43 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_21m.w) (add45 (x,4) row94_21m.q) (x,4) := by
  simpa [row94_21m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,7,9⟩) g (by decide) (by decide : 11≤16) (fun _ fit=>seat94_56 fit))

theorem finish94_44 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_22.w) (add45 (x,4) row94_22.q) (x,4) := by
  simpa [row94_22,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_8 fit))

theorem finish94_45 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_22m.w) (add45 (x,4) row94_22m.q) (x,4) := by
  simpa [row94_22m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_8 fit))

theorem finish94_46 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_23.w) (add45 (x,4) row94_23.q) (x,4) := by
  simpa [row94_23,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-8,4,10⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_4818 fit))

theorem finish94_47 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_23m.w) (add45 (x,4) row94_23m.q) (x,4) := by
  simpa [row94_23m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-8,4,10⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_4818 fit))

theorem finish94_48 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_24.w) (add45 (x,4) row94_24.q) (x,4) := by
  simpa [row94_24,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_4731 fit))

theorem finish94_49 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_24m.w) (add45 (x,4) row94_24m.q) (x,4) := by
  simpa [row94_24m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_4731 fit))

theorem finish94_50 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_25.w) (add45 (x,4) row94_25.q) (x,4) := by
  simpa [row94_25,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,3,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_57 fit))

theorem finish94_51 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_25m.w) (add45 (x,4) row94_25m.q) (x,4) := by
  simpa [row94_25m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,3,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_57 fit))

theorem finish94_52 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_26.w) (add45 (x,4) row94_26.q) (x,4) := by
  simpa [row94_26,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_1142 fit))

theorem finish94_53 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_26m.w) (add45 (x,4) row94_26m.q) (x,4) := by
  simpa [row94_26m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_1142 fit))

theorem finish94_54 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_27.w) (add45 (x,4) row94_27.q) (x,4) := by
  simpa [row94_27,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat93_279 fit))

theorem finish94_55 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_27m.w) (add45 (x,4) row94_27m.q) (x,4) := by
  simpa [row94_27m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat93_279 fit))

theorem finish94_56 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_28.w) (add45 (x,4) row94_28.q) (x,4) := by
  simpa [row94_28,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_303 fit))

theorem finish94_57 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_28m.w) (add45 (x,4) row94_28m.q) (x,4) := by
  simpa [row94_28m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_303 fit))

theorem finish94_58 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_29.w) (add45 (x,4) row94_29.q) (x,4) := by
  simpa [row94_29,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_213 fit))

theorem finish94_59 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_29m.w) (add45 (x,4) row94_29m.q) (x,4) := by
  simpa [row94_29m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_213 fit))

theorem finish94_60 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_30.w) (add45 (x,4) row94_30.q) (x,4) := by
  simpa [row94_30,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,5,7⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat92_212 fit))

theorem finish94_61 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_30m.w) (add45 (x,4) row94_30m.q) (x,4) := by
  simpa [row94_30m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,5,7⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat92_212 fit))

theorem finish94_62 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_31.w) (add45 (x,4) row94_31.q) (x,4) := by
  simpa [row94_31,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat93_1214 fit))

theorem finish94_63 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_31m.w) (add45 (x,4) row94_31m.q) (x,4) := by
  simpa [row94_31m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,7⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat93_1214 fit))

theorem finish94_64 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_32.w) (add45 (x,4) row94_32.q) (x,4) := by
  simpa [row94_32,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,7,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_1605 fit))

theorem finish94_65 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_32m.w) (add45 (x,4) row94_32m.q) (x,4) := by
  simpa [row94_32m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,7,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat93_1605 fit))

theorem finish94_66 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_33.w) (add45 (x,4) row94_33.q) (x,4) := by
  simpa [row94_33,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,2,8⟩) g (by decide) (by decide : 11≤13) (fun _ fit=>seat94_11 fit))

theorem finish94_67 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_33m.w) (add45 (x,4) row94_33m.q) (x,4) := by
  simpa [row94_33m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,2,8⟩) g (by decide) (by decide : 11≤13) (fun _ fit=>seat94_11 fit))

theorem finish94_68 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_34.w) (add45 (x,4) row94_34.q) (x,4) := by
  simpa [row94_34,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_58 fit))

theorem finish94_69 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_34m.w) (add45 (x,4) row94_34m.q) (x,4) := by
  simpa [row94_34m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_58 fit))

theorem finish94_70 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_35.w) (add45 (x,4) row94_35.q) (x,4) := by
  simpa [row94_35,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 11≤15) (fun _ fit=>seat93_247 fit))

theorem finish94_71 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 15 (add45 (x,4) row94_35m.w) (add45 (x,4) row94_35m.q) (x,4) := by
  simpa [row94_35m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,5,8⟩) g (by decide) (by decide : 11≤15) (fun _ fit=>seat93_247 fit))

theorem finish94_72 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_36.w) (add45 (x,4) row94_36.q) (x,4) := by
  simpa [row94_36,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_277 fit))

theorem finish94_73 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_36m.w) (add45 (x,4) row94_36m.q) (x,4) := by
  simpa [row94_36m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,5,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat93_277 fit))

theorem finish94_74 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_37.w) (add45 (x,4) row94_37.q) (x,4) := by
  simpa [row94_37,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat93_1607 fit))

theorem finish94_75 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_37m.w) (add45 (x,4) row94_37m.q) (x,4) := by
  simpa [row94_37m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat93_1607 fit))

theorem finish94_76 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_38.w) (add45 (x,4) row94_38.q) (x,4) := by
  simpa [row94_38,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_45 fit))

theorem finish94_77 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_38m.w) (add45 (x,4) row94_38m.q) (x,4) := by
  simpa [row94_38m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_45 fit))

theorem finish94_78 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_39.w) (add45 (x,4) row94_39.q) (x,4) := by
  simpa [row94_39,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,6,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_215 fit))

theorem finish94_79 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_39m.w) (add45 (x,4) row94_39m.q) (x,4) := by
  simpa [row94_39m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,6,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_215 fit))

theorem finish94_80 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_40.w) (add45 (x,4) row94_40.q) (x,4) := by
  simpa [row94_40,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_210 fit))

theorem finish94_81 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_40m.w) (add45 (x,4) row94_40m.q) (x,4) := by
  simpa [row94_40m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_210 fit))

theorem finish94_82 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_41.w) (add45 (x,4) row94_41.q) (x,4) := by
  simpa [row94_41,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_216 fit))

theorem finish94_83 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_41m.w) (add45 (x,4) row94_41m.q) (x,4) := by
  simpa [row94_41m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-7,5,7⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat92_216 fit))

theorem finish94_84 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_42.w) (add45 (x,4) row94_42.q) (x,4) := by
  simpa [row94_42,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-8,7,12⟩) g (by decide) (by decide : 12≤16) (fun _ fit=>seat94_59 fit))

theorem finish94_85 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_42m.w) (add45 (x,4) row94_42m.q) (x,4) := by
  simpa [row94_42m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-8,7,12⟩) g (by decide) (by decide : 12≤16) (fun _ fit=>seat94_59 fit))

theorem finish94_86 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_43.w) (add45 (x,4) row94_43.q) (x,4) := by
  simpa [row94_43,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_60 fit))

theorem finish94_87 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_43m.w) (add45 (x,4) row94_43m.q) (x,4) := by
  simpa [row94_43m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_60 fit))

theorem finish94_88 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_44.w) (add45 (x,4) row94_44.q) (x,4) := by
  simpa [row94_44,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_50 fit))

theorem finish94_89 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_44m.w) (add45 (x,4) row94_44m.q) (x,4) := by
  simpa [row94_44m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_50 fit))

theorem finish94_90 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_45.w) (add45 (x,4) row94_45.q) (x,4) := by
  simpa [row94_45,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,2,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_61 fit))

theorem finish94_91 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_45m.w) (add45 (x,4) row94_45m.q) (x,4) := by
  simpa [row94_45m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,2,6⟩) g (by decide) (by decide : 9≤12) (fun _ fit=>seat94_61 fit))

theorem finish94_92 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_46.w) (add45 (x,4) row94_46.q) (x,4) := by
  simpa [row94_46,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-8,8,13⟩) g (by decide) (by decide : 13≤16) (fun _ fit=>seat94_62 fit))

theorem finish94_93 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 16 (add45 (x,4) row94_46m.w) (add45 (x,4) row94_46m.q) (x,4) := by
  simpa [row94_46m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-8,8,13⟩) g (by decide) (by decide : 13≤16) (fun _ fit=>seat94_62 fit))

theorem finish94_94 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_47.w) (add45 (x,4) row94_47.q) (x,4) := by
  simpa [row94_47,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_63 fit))

theorem finish94_95 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_47m.w) (add45 (x,4) row94_47m.q) (x,4) := by
  simpa [row94_47m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_63 fit))

theorem finish94_96 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_48.w) (add45 (x,4) row94_48.q) (x,4) := by
  simpa [row94_48,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,6,11⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_22 fit))

theorem finish94_97 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 14 (add45 (x,4) row94_48m.w) (add45 (x,4) row94_48m.q) (x,4) := by
  simpa [row94_48m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,6,11⟩) g (by decide) (by decide : 11≤14) (fun _ fit=>seat94_22 fit))

theorem finish94_98 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_49.w) (add45 (x,4) row94_49.q) (x,4) := by
  simpa [row94_49,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_64 fit))

theorem finish94_99 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_49m.w) (add45 (x,4) row94_49m.q) (x,4) := by
  simpa [row94_49m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_64 fit))

theorem finish94_100 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_50.w) (add45 (x,4) row94_50.q) (x,4) := by
  simpa [row94_50,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_65 fit))

theorem finish94_101 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_50m.w) (add45 (x,4) row94_50m.q) (x,4) := by
  simpa [row94_50m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-5,3,8⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat94_65 fit))

theorem finish94_102 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_51.w) (add45 (x,4) row94_51.q) (x,4) := by
  simpa [row94_51,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,4,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_35 fit))

theorem finish94_103 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 13 (add45 (x,4) row94_51m.w) (add45 (x,4) row94_51m.q) (x,4) := by
  simpa [row94_51m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,4,6⟩) g (by decide) (by decide : 10≤13) (fun _ fit=>seat94_35 fit))

theorem finish94_104 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_52.w) (add45 (x,4) row94_52.q) (x,4) := by
  simpa [row94_52,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=false)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_264 fit))

theorem finish94_105 {n : ℕ} {x : ℤ} (g : Room91 n x ⟨-13,13,13⟩) :
    Win n 12 (add45 (x,4) row94_52m.w) (add45 (x,4) row94_52m.q) (x,4) := by
  simpa [row94_52m,add45,place91,tr,Int.add_comm] using (link91 (d:=0) (m:=true)
    (c:=⟨-6,3,7⟩) g (by decide) (by decide : 10≤12) (fun _ fit=>seat92_264 fit))

theorem guideFinish94 {n j : ℕ} {s : P45} {b : Guide94} (mem : b∈book94)
    (base : s.2=4) (room : wide94 n j margin94 s) (clock : 12+b.p≤(j:ℤ)) :
    Win n j (add45 s b.w) (add45 s b.q) s := by
  rcases s with ⟨x,y⟩
  change y=4 at base
  subst y
  have fit : Room91 n x ⟨-13,13,13⟩ := by
    simp [Room91,wide94,margin94] at room ⊢
    omega
  simp only [book94,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact liftBudget (finish94_0 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_1 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_2 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_3 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_4 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_5 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_6 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_7 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_8 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_9 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_10 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_11 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_12 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_13 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_14 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_15 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_16 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_17 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_18 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_19 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_20 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_21 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_22 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_23 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_24 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_25 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_26 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_27 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_28 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_29 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_30 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_31 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_32 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_33 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_34 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_35 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_36 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_37 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_38 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_39 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_40 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_41 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_42 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_43 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_44 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_45 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_46 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_47 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_48 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_49 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_50 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_51 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_52 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_53 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_54 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_55 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_56 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_57 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_58 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_59 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_60 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_61 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_62 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_63 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_64 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_65 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_66 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_67 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_68 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_69 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_70 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_71 fit) (by change (12+3:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_72 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_73 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_74 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_75 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_76 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_77 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_78 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_79 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_80 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_81 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_82 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_83 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_84 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_85 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_86 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_87 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_88 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_89 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_90 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_91 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_92 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_93 fit) (by change (12+4:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_94 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_95 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_96 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_97 fit) (by change (12+2:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_98 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_99 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_100 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_101 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_102 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_103 fit) (by change (12+1:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_104 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)
  · exact liftBudget (finish94_105 fit) (by change (12+0:ℤ)≤(j:ℤ) at clock; omega)

#print axioms guideFinish94

end OMA.S_oeis_a225551.SolUpper94
