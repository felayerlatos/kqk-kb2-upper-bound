import RightAffine
import RightWest
import RightApproach
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 22000000

def rrBook : ByteArray := (include_str "roof-book.txt").toUTF8
def rrHeads : ByteArray := (include_str "roof-head.txt").toUTF8
def rrN : ℕ := rrBook.size/48
def rrRows : ReadFloor := fun i=>
  let q := fun j=>digit110 rrBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit rrBook (48*i+14),
    fun j=>trit rrBook (48*i+17+3*j)⟩

def rrIx (h j c : ℤ) : ℕ :=
  trit rrHeads (3*(((h-1).toNat*4+(j+2).toNat)*10+(c-1).toNat))

def rrGood (h j c : ℤ) : Prop :=
  let i := rrIx h j c
  let r := rrRows i
  0<i ∧ i<rrN ∧ r.w=(j,h+1) ∧ r.q=(c,h) ∧ (c=10 → r.tag=1) ∧
    r.west≤16 ∧ r.east≤16 ∧ r.y≤17 ∧ r.south≤17 ∧ (r.rank:ℤ)≤2*h-1

instance (h j c : ℤ) : Decidable (rrGood h j c) := by unfold rrGood;infer_instance

def rrAudit : Bool :=
  (List.range rrN).all fun i=>proofRightAffine rrRows rrN (rrRows i)

def rrSelected : Bool :=
  ([5,6]:List ℤ).all fun h=>([-2,-1,0,1]:List ℤ).all fun j=>
    ([1,2,3,4,5,6,7,8,9,10]:List ℤ).all fun c=>
      decide (c≠h → (h=5 ∨ c<10) → rrGood h j c)

theorem rrAuditValid : rrAudit=true := by native_decide
theorem rrSelectedValid : rrSelected=true := by native_decide

attribute [local irreducible] rrN rrRows rrIx rrBook rrHeads

theorem roofApply {n k : ℕ} {x y h j c : ℤ}
    (big : 75≤n) (room : 16≤x ∧ x+16≤n ∧ 17≤y ∧ y+17≤n)
    (jj : -2≤j ∧ j≤1) (hh : h=5 ∨ h=6 ∧ c<10) (cc : 1≤c) (diag : c≠h)
    (cap : k≤n-3) (pay : 2*y+2*h-1≤(k:ℤ)) :
    Win n k (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  let a := min c 10
  let i := rrIx h j a
  let r := rrRows i
  have H : h∈([5,6]:List ℤ) := by simp;omega
  have J : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have C : a∈([1,2,3,4,5,6,7,8,9,10]:List ℤ) := by simp [a];omega
  have D := rrSelectedValid
  unfold rrSelected at D
  have g := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp D h H) j J) a C)) (by dsimp [a];omega) (by dsimp [a];omega)
  change 0<i ∧ i<rrN ∧ r.w=(j,h+1) ∧ r.q=(a,h) ∧ (a=10 → r.tag=1) ∧
    r.west≤16 ∧ r.east≤16 ∧ r.y≤17 ∧ r.south≤17 ∧ (r.rank:ℤ)≤2*h-1 at g
  obtain ⟨_,I,W,Q,tag,L,E,Y,S,K⟩:=g
  have all : ∀ i<rrN, proofRightAffine rrRows rrN (rrRows i)=true :=
    fun i b=>List.all_eq_true.mp rrAuditValid i (List.mem_range.mpr b)
  have R : rightAffineRoom n x y r := by unfold rightAffineRoom;omega
  have bank : 2*y+(rrRows i).rank≤(k:ℤ) := by change 2*y+(r.rank:ℤ)≤(k:ℤ);omega
  have z0 : r.tag≠1 → c-a=0 := by
    intro no
    have ne : a≠10 := fun eq=>no (tag eq)
    dsimp [a] at *;omega
  have T := rightAffineTransfer rrRows rrN all k (i:=i) (x:=x) (y:=y)
    (z:=c-a) I bank cap R (by dsimp [a];omega) z0
  change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+(c-a),r.q.2)) (shift110 x y zero110) at T
  rw [W,Q] at T
  simpa using T

theorem rightWestBoard {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (pos : 1≤x ∧ x≤18) (low : x+14≤y) (depth : 5≤(t:ℤ)-2-y) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have w : OnBoard (board98 t) (x+(i-x),s+1) := by
    have e : (x+(i-x),s+1)=(i,(t:ℤ)-1) := by simp [s,Prod.ext_iff];omega
    rwa [e]
  have f := rightShortWest (n:=board98 t) (s:=s) (x:=x) (y:=y) (j:=i-x)
    (by simp [s,board98];omega) (by dsimp [s];omega) low depth pos.1 pos.2
    (by omega) w
  convert f using 1 <;> simp [s,arriveClock109,Prod.ext_iff] <;> omega

theorem rightRoofKnown75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (row : (t:ℤ)-2-y=5 ∨ (t:ℤ)-2-y=6 ∧ (x≤15 ∨ (t:ℤ)+2-x<10))
    (pos : 1≤x) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  by_cases e : 16≤x
  · have inside := frame.2.1
    have angle := frame.2.2.2
    have f := roofApply (n:=board98 t) (k:=arriveClock109 t 4)
      (h:=(t:ℤ)-2-y) (c:=(t:ℤ)+2-x) (j:=i-x) (x:=x) (y:=y)
      (by simp [board98];omega) (by simp [board98];omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simp [board98,arriveClock109];omega) (by simp [arriveClock109];omega)
    convert f using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega
  · exact rightWestBoard big on lo hi ⟨pos,by omega⟩ (by omega) (by omega)

theorem rightWholeFifth75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (row : (t:ℤ)-2-y=5) (pos : 1≤x) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) :=
  rightRoofKnown75 big on lo hi frame (Or.inl row) pos

#print axioms rightWholeFifth75
#print axioms rightRoofKnown75
end OMA.S_oeis_a225551.NearWestRecovery
