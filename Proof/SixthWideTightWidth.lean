import SixthWideShallow

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial NearWestRecovery
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def newMixedTightLink (h j : ℤ) (d : P) : Prop :=
  mxLink h j d ∧ (mxIx h j d % 2 = 1 → (((mxRead (mxIx h j d / 2)).rank:ℕ):ℤ)+2*d.1≤8)

instance (h j : ℤ) (d : P) : Decidable (newMixedTightLink h j d) := by
  unfold newMixedTightLink
  infer_instance

def newMixedTightProof (h j : ℤ) : Bool :=
  modAfterCheck (j,h+1) (-7,h) (fun d=>decide (newMixedTightLink h j d))

def newMixedTightGrid : Bool :=
  ([1,2,3,4]:List ℤ).all fun h=>([-2,-1,0,1]:List ℤ).all fun j=>
    decide (h≤2 ∧ j=-2) || newMixedTightProof h j

theorem newMixedTightGridOK : newMixedTightGrid=true := by native_decide

theorem mixedPayNine {n k : ℕ} {x y h j c : ℤ}
    (large : 75≤n) (room : 16≤x ∧ x+17≤n ∧ 17≤y ∧ y+17≤n)
    (H : 1≤h ∧ h≤4) (J : -2≤j ∧ j≤1) (C : 10≤c)
    (budgetN : 2*y+2*h-1≤(k:ℤ)) (budgetW : 2*x+9≤(k:ℤ)) (notTight : ¬(h≤2 ∧ j=-2)) (cap : k≤n-3) :
    Win n k (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  have ht : h∈([1,2,3,4]:List ℤ) := by simp;omega
  have jt : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have grid := newMixedTightGridOK
  unfold newMixedTightGrid at grid
  have a := List.all_eq_true.mp (List.all_eq_true.mp grid h ht) j jt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  have chk : newMixedTightProof h j=true := a.resolve_left notTight
  unfold newMixedTightProof at chk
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
    have price := (of_decide_eq_true ok : newMixedTightLink h j d).2
    have test := (of_decide_eq_true ok : newMixedTightLink h j d).1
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
    · have pay := price (by omega : mxIx h j d % 2 = 1)
      simp only [if_neg axis] at link
      obtain ⟨W,Q,L,N,B⟩:=link
      have cover : rightAffineRoom n (y+d.2) (x+d.1) r := by unfold rightAffineRoom;omega
      have P : (r.rank:ℤ)+2*d.1≤8 := pay
      have bank : 2*(x+d.1)+(mxRead i).rank≤(k:ℤ) := by change 2*(x+d.1)+(r.rank:ℤ)≤(k:ℤ);omega
      have result := rightAffineTransfer mxRead mxN all k (i:=i) (x:=y+d.2) (y:=x+d.1)
        (z:=0) I bank (by omega) cover (by omega) (fun _=>rfl)
      change Win n k (shift110 (y+d.2) (x+d.1) r.w)
        (shift110 (y+d.2) (x+d.1) (r.q.1+0,r.q.2)) (shift110 (y+d.2) (x+d.1) zero110) at result
      simp only [add_zero,Prod.mk.eta] at result
      rw [W,Q] at result
      have F := swapWin result
      convert F using 1 <;> simp [Prod.swap,shift110,minus110,zero110] <;> omega


theorem wideFiveTightWidth75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (lo : x-2≤i) (hi : i≤x+1)
    (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y)
    (C : (t:ℤ)+3-x=10) (H : (t:ℤ)-2-y≤4)
    (notTight : ¬((t:ℤ)-2-y≤2 ∧ i-x=-2)) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  let h := (t:ℤ)-2-y
  let j := i-x
  have Y := B.2.2.1
  have V := mixedPayNine (n:=board98 t) (k:=2*t-5) (x:=x) (y:=y) (h:=h) (j:=j) (c:=10)
    (by simp [board98];omega) (by simp [board98];omega) ⟨by dsimp [h];omega,H⟩
    (by dsimp [j];omega) (by omega) (by dsimp [h];omega) (by omega) notTight (by simp [board98];omega)
  convert V using 1 <;> simp [shift110,zero110,h,j,Prod.ext_iff] <;> omega

#print axioms newMixedTightGridOK
#print axioms wideFiveTightWidth75
end OMA.S_oeis_a225551.SixthRecovery
