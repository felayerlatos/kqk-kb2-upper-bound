import RightAffine
import RecoveryFloorBook
import RightLowMixed

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

def clBook : ByteArray := (include_str "close-book.txt").toUTF8
def clHeads : ByteArray := (include_str "close-head.txt").toUTF8
def clSize : ℕ := clBook.size/48
def clRows : ReadFloor := fun i=>
  let q := fun j=>digit110 clBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit clBook (48*i+14),
    fun j=>trit clBook (48*i+17+3*j)⟩


def clIx (h j c : ℤ) : ℕ :=
  trit clHeads (3*(((h-1).toNat*4+(j+2).toNat)*9+(c-1).toNat))

def closeCovered (h j c : ℤ) : Prop := 3≤h ∨ j=0 ∨ c≤3 ∧ j≤0

instance (h j c : ℤ) : Decidable (closeCovered h j c) := by unfold closeCovered;infer_instance

def clGood (i : ℕ) (g j p c L budget : ℤ) : Prop :=
  let r := clRows i
  0<i ∧ i<clSize ∧ r.w=(j,g) ∧ r.q=(c,p) ∧ (c=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤budget

instance (i : ℕ) (g j p c L B : ℤ) : Decidable (clGood i g j p c L B) := by
  unfold clGood;infer_instance


def clGrid : Bool :=
  ([1,2,3,4]:List ℤ).all fun h=>([-2,-1,0,1]:List ℤ).all fun j=>
    ([1,2,3,4,5,6,7,8,9]:List ℤ).all fun c=>
      decide (c≠h → closeCovered h j c → clGood (clIx h j c) (h+1) j h c 16 (2*h-1))

def clGraph : Bool := (List.range clSize).all fun i=>proofRightAffine clRows clSize (clRows i)

theorem clGridOK : clGrid=true := by native_decide
theorem clGraphOK : clGraph=true := by native_decide

attribute [local irreducible] clRows clIx clSize clBook clHeads

theorem clUse {i n k : ℕ} {x y g j p c a L C : ℤ}
    (large : 75≤n) (room : L≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n)
    (select : clGood i g j p a L C) (cash : 2*y+C≤(k:ℤ)) (cap : k≤n-3)
    (extend : 0≤c-a ∧ (a≠10 → c-a=0)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let r := clRows i
  change 0<i ∧ i<clSize ∧ r.w=(j,g) ∧ r.q=(a,p) ∧ (a=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤C at select
  obtain ⟨_,idx,W,Q,tag,L0,E,Y,S,K⟩:=select
  have hb : 2*y+(clRows i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have R : rightAffineRoom n x y r := by unfold rightAffineRoom;omega
  have all : ∀ k<clSize, proofRightAffine clRows clSize (clRows k)=true :=
    fun i h=>List.all_eq_true.mp clGraphOK i (List.mem_range.mpr h)
  have h := rightAffineTransfer clRows clSize all k (i:=i) (x:=x) (y:=y)
    (z:=c-a) idx hb cap R extend.1 (fun no=>extend.2 (fun eq=>no (tag eq)))
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-a),r.q.2)) (shift110 x y zero110) at h
  rw [W,Q] at h
  simpa using h



theorem rightClosePay {n k : ℕ} {x y h j c : ℤ} (large : 75≤n)
    (room : (16:ℤ)≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n) (jj : -2≤j ∧ j≤1)
    (H : 1≤h ∧ h≤4) (cc : 1≤c ∧ c≤9) (diag : c≠h) (covered : closeCovered h j c)
    (cash : 2*y+2*h-1≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  have J : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have F : h∈([1,2,3,4]:List ℤ) := by simp;omega
  have C : c∈([1,2,3,4,5,6,7,8,9]:List ℤ) := by simp;omega
  have h0 := clGridOK
  unfold clGrid at h0
  have A := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    h0 h F) j J) c C)) diag covered
  exact clUse (c:=c) large room A (by omega) cap (by omega)

theorem rightLowCloseBoard75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y) (C : (t:ℤ)+2-x<10)
    (H : (t:ℤ)-2-y≤4) (A : closeCovered ((t:ℤ)-2-y) (i-x) ((t:ℤ)+2-x)) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  have X := frame.2.1
  have Y := frame.2.2.1
  have D := frame.2.2.2
  have win := rightClosePay (n:=board98 t) (k:=arriveClock109 t 4) (x:=x) (y:=y)
    (h:=(t:ℤ)-2-y) (j:=i-x) (c:=(t:ℤ)+2-x)
    (by simp [board98];omega) (by simp [board98];omega) (by omega) (by omega) (by omega)
    (by omega) A (by simp [arriveClock109];omega) (by simp [board98,arriveClock109];omega)
  convert win using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega

def rightTwoSmallPorts75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    (t:ℤ)-2-y≤4 →
    (x≤15 ∨ (t:ℤ)-2-y≤2 ∧ i≠x ∧ 4≤(t:ℤ)+2-x ∧ (t:ℤ)+2-x<10) →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootFromSmallPorts75 {t : ℕ} (big : 38≤t) (P : rightTwoSmallPorts75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  refine rightRootFirstFourOnly75 big ?_
  intro i x y W lo hi cap frame X Y H
  by_cases nearWest : x≤15
  · exact P i x y W lo hi cap frame X Y H (Or.inl nearWest)
  by_cases far : 10≤(t:ℤ)+2-x
  · exact rightLowFarBoard75 big W lo hi frame (by omega) far H
  by_cases known : closeCovered ((t:ℤ)-2-y) (i-x) ((t:ℤ)+2-x)
  · exact rightLowCloseBoard75 big W lo hi frame (by omega) H known
  unfold closeCovered at known
  exact P i x y W lo hi cap frame X Y H (Or.inr (by omega))

#print axioms rightRootFromSmallPorts75
#print axioms rightLowCloseBoard75
end OMA.S_oeis_a225551.NearWestRecovery
