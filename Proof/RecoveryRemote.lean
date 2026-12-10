import RecoveryAffine
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def remoteBook : ByteArray := (include_str "remote-book.txt").toUTF8
def remoteHead : ByteArray := (include_str "remote-head.txt").toUTF8
def remoteN : ℕ := remoteBook.size/48
def remoteRead : ReadFloor := fun i=>
  let q := fun j=>digit110 remoteBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit remoteBook (48*i+14),
    fun j=>trit remoteBook (48*i+17+3*j)⟩

def remoteIx (g j p : ℤ) : ℕ :=
  trit remoteHead (3*(((g-5).toNat*7+(j+3).toNat)*3+(p+3).toNat))

def remoteCheckGraph : Bool :=
  (List.range remoteN).all fun i=>proofAffine remoteRead remoteN (remoteRead i)

def remoteCheckHead : Bool :=
  ([5,6,7]:List ℤ).all fun g=>([-3,-2,-1,0,1,2,3]:List ℤ).all fun j=>
    ([-3,-2,-1]:List ℤ).all fun p=>
      let i := remoteIx g j p
      let r := remoteRead i
      decide ((g=5 → p≠-1) →
        (0<i ∧ i<remoteN ∧ r.tag=1 ∧ r.w=(j,g) ∧ r.q=(10,p) ∧
          r.west≤10 ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤2*g-2))

theorem remoteHeadsValid : remoteCheckHead=true := by native_decide
theorem remoteGraphValid : remoteCheckGraph=true := by native_decide

attribute [local irreducible] remoteN remoteRead remoteIx remoteBook remoteHead

theorem remoteApply {n k : ℕ} {x y j g c p : ℤ}
    (large : 75≤n) (room : 10≤x ∧ 16≤y ∧ x+16≤n ∧ y+16≤n)
    (jj : -3≤j ∧ j≤3) (gg : 5≤g ∧ g≤7) (cc : 10≤c) (pp : -3≤p ∧ p≤-1)
    (needed : g=5 → p≠-1) (cash : 2*(y+g)-2≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let i := remoteIx g j p
  let r := remoteRead i
  have G : g∈([5,6,7]:List ℤ) := by simp;omega
  have J : j∈([-3,-2,-1,0,1,2,3]:List ℤ) := by simp;omega
  have P0 : p∈([-3,-2,-1]:List ℤ) := by simp;omega
  have H := remoteHeadsValid
  unfold remoteCheckHead at H
  have work := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp H g G) j J) p P0)) needed
  change 0<i ∧ i<remoteN ∧ r.tag=1 ∧ r.w=(j,g) ∧ r.q=(10,p) ∧
      r.west≤10 ∧ r.east≤16 ∧ r.y≤16 ∧ r.south≤16 ∧ (r.rank:ℤ)≤2*g-2 at work
  obtain ⟨_,I,tag,W,Q,L,R,N,S,K⟩:=work
  have all : ∀ i<remoteN, proofAffine remoteRead remoteN (remoteRead i)=true :=
    fun i h=>List.all_eq_true.mp remoteGraphValid i (List.mem_range.mpr h)
  have B : affineRoom n x y r := by unfold affineRoom;omega
  have haveCash : 2*y+(remoteRead i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have V := affineTransfer remoteRead remoteN all k (i:=i) (x:=x) (y:=y)
    (z:=c-10) I haveCash cap B (by omega) (fun no=>False.elim (no tag))
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-10),r.q.2)) (shift110 x y zero110) at V
  rw [W,Q] at V
  simpa using V

#print axioms remoteApply
end OMA.S_oeis_a225551.NearWestRecovery
