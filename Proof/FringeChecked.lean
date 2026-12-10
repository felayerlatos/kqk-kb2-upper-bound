import FringePart0
import FringePart640
import FringePart1280
import FringePart1920
import FringePart2560
import FringePart3200
import FringePart3840
import FringePart4480
import FringePart5120
import FringePart5760
import FringePart6400
import FringePart7040
import FringePart7680
import FringePart8320
import FringePart8960
import FringePart9600
import FringePart10240
import FringePart10880
import FringePart11520
import FringePart12160
import FringePart12800
import FringePart13440
import FringePart14080
import FringePart14720
import FringePart15360
import FringePart16000
import FringePart16640
import FringePart17280
import FringePart17920
import FringePart18560
import FringePart19200
import FringePart19840
import FringePart20480
import FringePart21120
import FringePart21760
import FringePart22400
import FringePart23040
import FringePart23680
import FringePart24320
import FringePart24960
import FringePart25600
import FringePart26240
import FringePart26880
import FringePart27520
import FringePart28160
import FringePart28800
import FringePart29440
import FringePart30080
import FringePart30720
import FringePart31360
import FringePart32000
import FringePart32640
import FringePart33280
namespace OMA.S_oeis_a225551.CornerFringe
open TimedHandoff
set_option maxHeartbeats 0
set_option maxRecDepth 120000
theorem checked : ∀ i < count, leafOK row count i=true := by
  have h : Valid 0 count := (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges block0 (joinRanges block640 block1280)) (joinRanges block1920 (joinRanges block2560 block3200))) (joinRanges (joinRanges block3840 (joinRanges block4480 block5120)) (joinRanges (joinRanges block5760 block6400) (joinRanges block7040 block7680)))) (joinRanges (joinRanges (joinRanges block8320 (joinRanges block8960 block9600)) (joinRanges block10240 (joinRanges block10880 block11520))) (joinRanges (joinRanges block12160 (joinRanges block12800 block13440)) (joinRanges (joinRanges block14080 block14720) (joinRanges block15360 block16000))))) (joinRanges (joinRanges (joinRanges (joinRanges block16640 (joinRanges block17280 block17920)) (joinRanges block18560 (joinRanges block19200 block19840))) (joinRanges (joinRanges block20480 (joinRanges block21120 block21760)) (joinRanges (joinRanges block22400 block23040) (joinRanges block23680 block24320)))) (joinRanges (joinRanges (joinRanges block24960 (joinRanges block25600 block26240)) (joinRanges (joinRanges block26880 block27520) (joinRanges block28160 block28800))) (joinRanges (joinRanges block29440 (joinRanges block30080 block30720)) (joinRanges (joinRanges block31360 block32000) (joinRanges block32640 block33280))))))
  intro i hi;exact h i (by omega) hi
theorem control {n : ℕ} (space : 7 < n) : Win n 3 (4,3) (3,3) (4,1) := by
  exact bottom row count checked 3 33861 (by decide) (by decide) (by change 7 < n ∧ 3 < n; omega)
def rootId (s e : ℕ) : ℕ := let k := 2*(s-5)+e
  (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 770 else (if k < 2 then 906 else 1562)) else (if k < 4 then 1681 else (if k < 5 then 2633 else 2723))) else (if k < 9 then (if k < 7 then 4041 else (if k < 8 then 4172 else 6133)) else (if k < 10 then 6198 else (if k < 11 then 8560 else 8899)))) else (if k < 18 then (if k < 15 then (if k < 13 then 12513 else (if k < 14 then 12570 else 17242)) else (if k < 16 then 17307 else (if k < 17 then 22164 else 22236))) else (if k < 21 then (if k < 19 then 26465 else (if k < 20 then 26525 else 30085)) else (if k < 22 then 30543 else (if k < 23 then 33691 else 33852)))))
def minimumC (s e : ℕ) : ℕ := let k := 2*(s-5)+e
  (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 7 else (if k < 2 then 7 else 8)) else (if k < 4 then 8 else (if k < 5 then 9 else 9))) else (if k < 9 then (if k < 7 then 10 else (if k < 8 then 9 else 11)) else (if k < 10 then 11 else (if k < 11 then 12 else 11)))) else (if k < 18 then (if k < 15 then (if k < 13 then 13 else (if k < 14 then 12 else 14)) else (if k < 16 then 14 else (if k < 17 then 15 else 15))) else (if k < 21 then (if k < 19 then 16 else (if k < 20 then 16 else 18)) else (if k < 22 then 17 else (if k < 23 then 19 else 18)))))
def Entry (s e : ℕ) : Prop :=
  let i := rootId s e
  let x : ℤ := (s:ℤ)-e
  let y : ℤ := (s:ℤ)+1
  i < count ∧ (row i).w=(x-2,y) ∧ (row i).q=(x-1,y-2) ∧ (row i).b=(x,y) ∧
  (row i).south < minimumC s e+s ∧ (row i).west < minimumC s e+s ∧
  (row i).d ≤ 3*minimumC s e+e-2 ∧ minimumC s e ≤ 19
instance {s e} : Decidable (Entry s e) := by unfold Entry;infer_instance
theorem entries {s e : ℕ} (domain : 5 ≤ s ∧ s ≤ 16 ∧ e ≤ 1) : Entry s e := by
  obtain ⟨lo,hi,he⟩ := domain
  interval_cases s <;> interval_cases e <;> decide +kernel
end OMA.S_oeis_a225551.CornerFringe
