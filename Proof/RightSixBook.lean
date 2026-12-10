import RightAffine
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

def rxBook : ByteArray := (include_str "six-book.txt").toUTF8
def rxHeads : ByteArray := (include_str "six-head.txt").toUTF8
def rxSize : ℕ := rxBook.size/48
def rxRows : ReadFloor := fun i=>
  let q := fun j=>digit110 rxBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit rxBook (48*i+14),
    fun j=>trit rxBook (48*i+17+3*j)⟩


def rxIx (j : ℤ) : ℕ :=
  trit rxHeads (3*(j+2).toNat)

def rxGood (i : ℕ) (g j p c L budget : ℤ) : Prop :=
  let r := rxRows i
  0<i ∧ i<rxSize ∧ r.w=(j,g) ∧ r.q=(c,p) ∧ (c=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤budget

instance (i : ℕ) (g j p c L B : ℤ) : Decidable (rxGood i g j p c L B) := by
  unfold rxGood;infer_instance


def rxGrid : Bool :=
  ([-2,-1,0,1]:List ℤ).all fun j=>decide (rxGood (rxIx j) 7 j 6 10 16 11)

def rxGraph : Bool := (List.range rxSize).all fun i=>proofRightAffine rxRows rxSize (rxRows i)

theorem rxGridOK : rxGrid=true := by native_decide
theorem rxGraphOK : rxGraph=true := by native_decide

attribute [local irreducible] rxRows rxIx rxSize rxBook rxHeads

theorem rxUse {i n k : ℕ} {x y g j p c a L C : ℤ}
    (large : 75≤n) (room : L≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n)
    (select : rxGood i g j p a L C) (cash : 2*y+C≤(k:ℤ)) (cap : k≤n-3)
    (extend : 0≤c-a ∧ (a≠10 → c-a=0)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let r := rxRows i
  change 0<i ∧ i<rxSize ∧ r.w=(j,g) ∧ r.q=(a,p) ∧ (a=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤C at select
  obtain ⟨_,idx,W,Q,tag,L0,E,Y,S,K⟩:=select
  have hb : 2*y+(rxRows i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have R : rightAffineRoom n x y r := by unfold rightAffineRoom;omega
  have all : ∀ k<rxSize, proofRightAffine rxRows rxSize (rxRows k)=true :=
    fun i h=>List.all_eq_true.mp rxGraphOK i (List.mem_range.mpr h)
  have h := rightAffineTransfer rxRows rxSize all k (i:=i) (x:=x) (y:=y)
    (z:=c-a) idx hb cap R extend.1 (fun no=>extend.2 (fun eq=>no (tag eq)))
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-a),r.q.2)) (shift110 x y zero110) at h
  rw [W,Q] at h
  simpa using h


theorem rightSixFar {n k : ℕ} {x y j c : ℤ} (large : 75≤n)
    (room : (16:ℤ)≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n) (jj : -2≤j ∧ j≤1)
    (cc : 10≤c) (cash : 2*y+11≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,7)) (shift110 x y (c,6)) (shift110 x y zero110) := by
  have J : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have h := rxGridOK
  unfold rxGrid at h
  have A := of_decide_eq_true (List.all_eq_true.mp h j J)
  exact rxUse (c:=c) large room A cash cap (by omega)

#print axioms rightSixFar
end OMA.S_oeis_a225551.NearWestRecovery
