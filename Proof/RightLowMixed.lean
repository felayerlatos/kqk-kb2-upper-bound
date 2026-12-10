import RightSix
import RightAffine
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

def mxBook : ByteArray := (include_str "mixed-book.txt").toUTF8
def mxHeads : ByteArray := (include_str "mixed-head.txt").toUTF8
def mxN : ℕ := mxBook.size/48
def mxRead : ReadFloor := fun i=>
  let q := fun j=>digit110 mxBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit mxBook (48*i+14),
    fun j=>trit mxBook (48*i+17+3*j)⟩

def mxIx (h j : ℤ) (d : P) : ℕ :=
  trit mxHeads (3*(((h-1).toNat*4+(j+2).toNat)*9+slot110 d))

def mxLink (h j : ℤ) (d : P) : Prop :=
  let w : P := (j,h+1)
  let q : P := (-7,h)
  let a := mxIx h j d
  let i := a/2
  let r := mxRead i
  0<i ∧ i<mxN ∧ r.east≤16 ∧ r.south≤16 ∧
    if a%2=0 then
      r.w=minus110 w d ∧ r.q=minus110 q d ∧ r.west≤15 ∧ r.y≤16 ∧ (r.rank:ℤ)+2*d.2≤2*h-2
    else
      r.w=(minus110 w d).swap ∧ r.q=(minus110 q d).swap ∧ r.west≤16 ∧ r.y≤15 ∧ (r.rank:ℤ)+2*d.1≤10

instance (h j : ℤ) (d : P) : Decidable (mxLink h j d) := by unfold mxLink;infer_instance

def mxProof (h j : ℤ) : Bool :=
  modAfterCheck (j,h+1) (-7,h) (fun d=>decide (mxLink h j d))

def mxGrid : Bool :=
  ([1,2,3,4]:List ℤ).all fun h=>([-2,-1,0,1]:List ℤ).all fun j=>mxProof h j

def mxGraph : Bool := (List.range mxN).all fun i=>proofRightAffine mxRead mxN (mxRead i)

theorem mxGridOK : mxGrid=true := by native_decide
theorem mxGraphOK : mxGraph=true := by native_decide

attribute [local irreducible] mxN mxRead mxIx mxBook mxHeads

theorem mixedDeepEnough {n k : ℕ} {x y h j c : ℤ}
    (large : 75≤n) (room : 16≤x ∧ x+17≤n ∧ 17≤y ∧ y+17≤n)
    (H : 1≤h ∧ h≤4) (J : -2≤j ∧ j≤1) (C : 10≤c)
    (budgetN : 2*y+2*h-1≤(k:ℤ)) (budgetW : 2*x+11≤(k:ℤ)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  have ht : h∈([1,2,3,4]:List ℤ) := by simp;omega
  have jt : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have chk : mxProof h j=true := List.all_eq_true.mp (List.all_eq_true.mp mxGridOK h ht) j jt
  have all : ∀ k<mxN, proofRightAffine mxRead mxN (mxRead k)=true :=
    fun i h=>List.all_eq_true.mp mxGraphOK i (List.mem_range.mpr h)
  have Q : OnBoard n (shift110 x y (-7,h)) := by simp [shift110,OnBoard];omega
  have M := rightFloorAcross (c:=c) (p:=h) (f:=-7) (w:=(j,h+1)) Q
    (by simp;omega) (by simp;omega) (by omega)
  have R : modRoom n 0 x y := by simp [modRoom];omega
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,M,modAfterSound R chk ?_⟩
    intro d mem ok
    have D := modBounds mem
    have test := of_decide_eq_true ok
    let a := mxIx h j d
    let i := a/2
    let r := mxRead i
    change 0<i ∧ i<mxN ∧ r.east≤16 ∧ r.south≤16 ∧
      (if a%2=0 then
        r.w=minus110 (j,h+1) d ∧ r.q=minus110 (-7,h) d ∧ r.west≤15 ∧ r.y≤16 ∧ (r.rank:ℤ)+2*d.2≤2*h-2
       else
        r.w=(minus110 (j,h+1) d).swap ∧ r.q=(minus110 (-7,h) d).swap ∧ r.west≤16 ∧ r.y≤15 ∧ (r.rank:ℤ)+2*d.1≤10) at test
    obtain ⟨_,I,E,S,link⟩ := test
    by_cases axis : a%2=0
    · simp only [if_pos axis] at link
      obtain ⟨W,Q,L,N,B⟩:=link
      have cover : rightAffineRoom n (x+d.1) (y+d.2) r := by unfold rightAffineRoom;omega
      have bank : 2*(y+d.2)+(mxRead i).rank≤(k:ℤ) := by change 2*(y+d.2)+(r.rank:ℤ)≤(k:ℤ);omega
      have result := rightAffineTransfer mxRead mxN all k (i:=i) (x:=x+d.1) (y:=y+d.2)
        (z:=0) I bank (by omega) cover (by omega) (fun _=>rfl)
      change Win n k (shift110 (x+d.1) (y+d.2) r.w)
        (shift110 (x+d.1) (y+d.2) (r.q.1+0,r.q.2)) (shift110 (x+d.1) (y+d.2) zero110) at result
      simp only [add_zero,Prod.mk.eta] at result
      rw [W,Q,linkShift110,linkShift110] at result
      convert result using 1 <;> simp [shift110,zero110]
    · simp only [if_neg axis] at link
      obtain ⟨W,Q,L,N,B⟩:=link
      have cover : rightAffineRoom n (y+d.2) (x+d.1) r := by unfold rightAffineRoom;omega
      have bank : 2*(x+d.1)+(mxRead i).rank≤(k:ℤ) := by change 2*(x+d.1)+(r.rank:ℤ)≤(k:ℤ);omega
      have result := rightAffineTransfer mxRead mxN all k (i:=i) (x:=y+d.2) (y:=x+d.1)
        (z:=0) I bank (by omega) cover (by omega) (fun _=>rfl)
      change Win n k (shift110 (y+d.2) (x+d.1) r.w)
        (shift110 (y+d.2) (x+d.1) (r.q.1+0,r.q.2)) (shift110 (y+d.2) (x+d.1) zero110) at result
      simp only [add_zero,Prod.mk.eta] at result
      rw [W,Q] at result
      have F := swapWin result
      convert F using 1 <;> simp [Prod.swap,shift110,minus110,zero110] <;> omega

theorem rightLowFarBoard75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (X : 16≤x) (C : 10≤(t:ℤ)+2-x) (H : (t:ℤ)-2-y≤4) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  have y0 := frame.2.2.1
  have win := mixedDeepEnough (n:=board98 t) (k:=arriveClock109 t 4) (x:=x) (y:=y)
    (h:=(t:ℤ)-2-y) (j:=i-x) (c:=(t:ℤ)+2-x)
    (by simp [board98];omega) (by simp [board98];omega) (by omega) (by omega) C
    (by simp [arriveClock109];omega) (by simp [arriveClock109];omega) (by simp [arriveClock109,board98];omega)
  convert win using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega

#print axioms rightLowFarBoard75
end OMA.S_oeis_a225551.NearWestRecovery
