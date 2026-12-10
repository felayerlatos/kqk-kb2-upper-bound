import RightAffine
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

def rsBook : ByteArray := (include_str "seven-book.txt").toUTF8
def rsHeads : ByteArray := (include_str "seven-head.txt").toUTF8
def rsSize : ℕ := rsBook.size/48
def rsRows : ReadFloor := fun i=>
  let q := fun j=>digit110 rsBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit rsBook (48*i+14),
    fun j=>trit rsBook (48*i+17+3*j)⟩


def rsIx (j p c : ℤ) : ℕ :=
  trit rsHeads (3*(((j+3).toNat*2+(p+3).toNat)*10+(c-1).toNat))

def rsGood (i : ℕ) (g j p c L budget : ℤ) : Prop :=
  let r := rsRows i
  0<i ∧ i<rsSize ∧ r.w=(j,g) ∧ r.q=(c,p) ∧ (c=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤budget

instance (i : ℕ) (g j p c L B : ℤ) : Decidable (rsGood i g j p c L B) := by
  unfold rsGood;infer_instance


def rsGrid : Bool :=
  ([-3,-2,-1,0,1,2,3]:List ℤ).all fun j=>
    ([-3,-2]:List ℤ).all fun p=>([1,2,3,4,5,6,7,8,9,10]:List ℤ).all fun c=>
      decide (c≠-p → rsGood (rsIx j p c) 7 j p c 15 10)

def rsGraph : Bool := (List.range rsSize).all fun i=>proofRightAffine rsRows rsSize (rsRows i)

theorem rsGridOK : rsGrid=true := by native_decide
theorem rsGraphOK : rsGraph=true := by native_decide

attribute [local irreducible] rsRows rsIx rsSize rsBook rsHeads

theorem rsUse {i n k : ℕ} {x y g j p c a L C : ℤ}
    (large : 75≤n) (room : L≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n)
    (select : rsGood i g j p a L C) (cash : 2*y+C≤(k:ℤ)) (cap : k≤n-3)
    (extend : 0≤c-a ∧ (a≠10 → c-a=0)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let r := rsRows i
  change 0<i ∧ i<rsSize ∧ r.w=(j,g) ∧ r.q=(a,p) ∧ (a=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤C at select
  obtain ⟨_,idx,W,Q,tag,L0,E,Y,S,K⟩:=select
  have hb : 2*y+(rsRows i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have R : rightAffineRoom n x y r := by unfold rightAffineRoom;omega
  have all : ∀ k<rsSize, proofRightAffine rsRows rsSize (rsRows k)=true :=
    fun i h=>List.all_eq_true.mp rsGraphOK i (List.mem_range.mpr h)
  have h := rightAffineTransfer rsRows rsSize all k (i:=i) (x:=x) (y:=y)
    (z:=c-a) idx hb cap R extend.1 (fun no=>extend.2 (fun eq=>no (tag eq)))
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-a),r.q.2)) (shift110 x y zero110) at h
  rw [W,Q] at h
  simpa using h


theorem rightPayTen {n k : ℕ} {x y j p c : ℤ} (large : 75≤n)
    (room : (15:ℤ)≤x ∧ x+16≤n ∧ 16≤y ∧ y+16≤n) (jj : -3≤j ∧ j≤3)
    (pp : -3≤p ∧ p≤-2) (cc : 1≤c) (nodiag : c≠-p)
    (cash : 2*y+10≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,7)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let a := min c 10
  have J : j∈([-3,-2,-1,0,1,2,3]:List ℤ) := by simp;omega
  have P : p∈([-3,-2]:List ℤ) := by simp;omega
  have A : a∈([1,2,3,4,5,6,7,8,9,10]:List ℤ) := by simp [a];omega
  have h := rsGridOK
  unfold rsGrid at h
  have N0 : a≠-p := by dsimp [a];omega
  have g := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h j J) p P) a A)) N0
  exact rsUse (c:=c) large room g (by omega) cap (by dsimp [a];omega)

#print axioms rightPayTen
end OMA.S_oeis_a225551.NearWestRecovery
