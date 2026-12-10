import RightAffine
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

def rtBook : ByteArray := (include_str "rapid-book.txt").toUTF8
def rtHeads : ByteArray := (include_str "rapid-head.txt").toUTF8
def rtSize : ℕ := rtBook.size/48
def rtRows : ReadFloor := fun i=>
  let q := fun j=>digit110 rtBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit rtBook (48*i+14),
    fun j=>trit rtBook (48*i+17+3*j)⟩

def rtIx (g j p c : ℤ) : ℕ :=
  trit rtHeads (3*((((g-6).toNat*7+(j+3).toNat)*5+(p+5).toNat)*10+(c-1).toNat))

def rtSp (j : ℤ) : ℕ := trit rtHeads (3*(700+(j+3).toNat))
def rtWest (j : ℤ) : ℤ := if -1≤j then 13 else 14

def rtGood (i : ℕ) (g j p c L budget : ℤ) : Prop :=
  let r := rtRows i
  0<i ∧ i<rtSize ∧ r.w=(j,g) ∧ r.q=(c,p) ∧ (c=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤14 ∧ r.south≤14 ∧ (r.rank:ℤ)≤budget

instance (i : ℕ) (g j p c L B : ℤ) : Decidable (rtGood i g j p c L B) := by
  unfold rtGood;infer_instance

def rtGrid : Bool :=
  ([6,7]:List ℤ).all fun g=>([-3,-2,-1,0,1,2,3]:List ℤ).all fun j=>
    ([-5,-4,-3,-2,-1]:List ℤ).all fun p=>([1,2,3,4,5,6,7,8,9,10]:List ℤ).all fun c=>
      decide (c≠-p → rtGood (rtIx g j p c) g j p c (rtWest j) (2*g-3))

def rtExtras : Bool :=
  ([-3,-2,-1,0,1,2,3]:List ℤ).all fun j=>decide (rtGood (rtSp j) 7 j (-4) 10 13 12)

def rtGraph : Bool := (List.range rtSize).all fun i=>proofRightAffine rtRows rtSize (rtRows i)

theorem rtGridOK : rtGrid=true := by native_decide
theorem rtExtrasOK : rtExtras=true := by native_decide
theorem rtGraphOK : rtGraph=true := by native_decide

attribute [local irreducible] rtRows rtIx rtSize rtSp rtBook rtHeads

theorem rtUse {i n k : ℕ} {x y g j p c a L C : ℤ}
    (large : 75≤n) (room : L≤x ∧ x+16≤n ∧ 14≤y ∧ y+14≤n)
    (select : rtGood i g j p a L C) (cash : 2*y+C≤(k:ℤ)) (cap : k≤n-3)
    (extend : 0≤c-a ∧ (a≠10 → c-a=0)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let r := rtRows i
  change 0<i ∧ i<rtSize ∧ r.w=(j,g) ∧ r.q=(a,p) ∧ (a=10 → r.tag=1) ∧
    r.west≤L ∧ r.east≤16 ∧ r.y≤14 ∧ r.south≤14 ∧ (r.rank:ℤ)≤C at select
  obtain ⟨_,idx,W,Q,tag,L0,E,Y,S,K⟩:=select
  have hb : 2*y+(rtRows i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have R : rightAffineRoom n x y r := by unfold rightAffineRoom;omega
  have all : ∀ k<rtSize, proofRightAffine rtRows rtSize (rtRows k)=true :=
    fun i h=>List.all_eq_true.mp rtGraphOK i (List.mem_range.mpr h)
  have h := rightAffineTransfer rtRows rtSize all k (i:=i) (x:=x) (y:=y)
    (z:=c-a) idx hb cap R extend.1 (fun no=>extend.2 (fun eq=>no (tag eq)))
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-a),r.q.2)) (shift110 x y zero110) at h
  rw [W,Q] at h
  simpa using h

theorem rightRapid {n k : ℕ} {x y g j p c : ℤ} (large : 75≤n)
    (room : rtWest j≤x ∧ x+16≤n ∧ 14≤y ∧ y+14≤n) (gg : 6≤g ∧ g≤7)
    (jj : -3≤j ∧ j≤3) (pp : -5≤p ∧ p≤-1) (cc : 1≤c) (nodiag : c≠-p)
    (cash : 2*(y+g)-3≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let a := min c 10
  have G : g∈([6,7]:List ℤ) := by simp;omega
  have J : j∈([-3,-2,-1,0,1,2,3]:List ℤ) := by simp;omega
  have P : p∈([-5,-4,-3,-2,-1]:List ℤ) := by simp;omega
  have A : a∈([1,2,3,4,5,6,7,8,9,10]:List ℤ) := by simp [a];omega
  have h := rtGridOK
  unfold rtGrid at h
  have N0 : a≠-p := by dsimp [a];omega
  have g := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h g G) j J) p P) a A)) N0
  exact rtUse (c:=c) large room g (by omega) cap (by dsimp [a];omega)

theorem rightRapidException {n k : ℕ} {x y j c : ℤ} (large : 75≤n)
    (room : (13:ℤ)≤x ∧ x+16≤n ∧ 14≤y ∧ y+14≤n) (jj : -3≤j ∧ j≤3) (cc : 10≤c)
    (cash : 2*y+12≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,7)) (shift110 x y (c,-4)) (shift110 x y zero110) := by
  have J : j∈([-3,-2,-1,0,1,2,3]:List ℤ) := by simp;omega
  have h := rtExtrasOK
  unfold rtExtras at h
  have g := of_decide_eq_true (List.all_eq_true.mp h j J)
  exact rtUse (c:=c) large room g cash cap (by omega)

#print axioms rightRapid
#print axioms rightRapidException
end OMA.S_oeis_a225551.NearWestRecovery
