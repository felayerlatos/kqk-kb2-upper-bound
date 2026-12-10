import RightLowClose
import RecoveryFloorBook

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
open EdgeBridge (After atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 29000000

def smBook : ByteArray := (include_str "west-small-book.txt").toUTF8
def smHeads : ByteArray := (include_str "west-small-head.txt").toUTF8
def smN : ℕ := smBook.size/48
def smRead : ReadFloor := fun i=>
  let q := fun j=>digit110 smBook (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit smBook (48*i+14),
    fun j=>trit smBook (48*i+17+3*j)⟩

def smIx (x h j : ℤ) : ℕ := 28*(((x-1).toNat*4+(h-1).toNat)*4+(j+2).toNat)
def smDest (x h j : ℤ) : ℤ := (digit110 smHeads (smIx x h j):ℤ)-12
def smEdge (x h j : ℤ) (d : P) : ℕ :=
  trit smHeads (smIx x h j+1+3*slot110 d.swap)

def smLink (x h j : ℤ) (d : P) : Prop :=
  let w : P := (j,h+1)
  let q : P := (smDest x h j,h)
  let i := smEdge x h j d
  let r := smRead i
  0<i ∧ i<smN ∧ r.y=x+d.1 ∧ r.east≤25 ∧ r.south≤25 ∧ r.west≤25 ∧ r.rank≤70 ∧
    r.w=(minus110 w d).swap ∧ r.q=(minus110 q d).swap

instance (x h j : ℤ) (d : P) : Decidable (smLink x h j d) := by unfold smLink;infer_instance

def smOne (x h j : ℤ) : Bool :=
  decide (0≤x+smDest x h j ∧ smDest x h j≤8) &&
  modAfterCheck (j,h+1) (smDest x h j,h) (fun d=>decide (smLink x h j d))

def smGrid : Bool :=
  (List.range 15).all fun x=>([1,2,3,4]:List ℤ).all fun h=>
    ([-2,-1,0,1]:List ℤ).all fun j=>
      let a : ℤ := (x:ℤ)+1
      decide (a+j<0) || smOne a h j

def smGraph : Bool := (List.range smN).all fun i=>proofFloor smRead smN (smRead i)

theorem smGridOK : smGrid=true := by native_decide
theorem smGraphOK : smGraph=true := by native_decide

attribute [local irreducible] smN smRead smIx smDest smEdge smBook smHeads

theorem trueWestSmallPay {n k : ℕ} {x y h j c : ℤ}
    (large : 75≤n) (X : 1≤x ∧ x≤15) (Y : 26≤y ∧ y+26≤n)
    (H : 1≤h ∧ h≤4) (J : -2≤j ∧ j≤1) (W0 : 0≤x+j) (C : 10≤c)
    (cash : 71≤k) (cap : k≤n-3) :
    Win n k (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  let xx := (x-1).toNat
  have xx0 : xx∈List.range 15 := by simp [xx];omega
  have H0 : h∈([1,2,3,4]:List ℤ) := by simp;omega
  have J0 : j∈([-2,-1,0,1]:List ℤ) := by simp;omega
  have grid := smGridOK
  unfold smGrid at grid
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp grid xx xx0) h H0) j J0
  have xx1 : (xx:ℤ)+1=x := by dsimp [xx];omega
  simp only [xx1,Bool.or_eq_true,decide_eq_true_eq] at g
  have pass := g.resolve_left (by omega)
  let dest : ℤ := smDest x h j
  let w : P := (j,h+1)
  let q : P := (dest,h)
  change (decide (0≤x+dest ∧ dest≤8) &&
    modAfterCheck w q (fun d=>decide (smLink x h j d)))=true at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  have V : OnBoard n (shift110 x y q) := by simp [q,shift110,OnBoard];omega
  have M := rightFloorAcross (c:=c) (p:=h) (f:=dest) (w:=w) V
    (by dsimp [w];omega) (by dsimp [w];omega) (by omega)
  have m (d : P) := modMenuProof (n:=n) (x:=x) (y:=y) (u:=w) (v:=q) (z:=d)
    (by omega) (by omega) (by omega)
  have all : ∀ i<smN, proofFloor smRead smN (smRead i)=true :=
    fun i h=>List.all_eq_true.mp smGraphOK i (List.mem_range.mpr h)
  have after := pass.2
  simp only [modAfterCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at after
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,M,?_,?_⟩
    · rcases after.1 with a|b
      · exact Or.inl (attackShift110.mp a)
      · obtain ⟨z,p⟩ := List.exists_mem_of_ne_nil _ (by simpa using b)
        exact Or.inr ⟨shift110 x y z,(m z).mp p⟩
    · intro f fm
      obtain ⟨d,rfl⟩ := unshift110 x y f
      have d0 := (m d).mpr fm
      have d1 := modBounds d0
      have A := List.all_eq_true.mp after.2 d d0
      simp only [Bool.and_eq_true,decide_eq_true_eq] at A
      refine ⟨fun e=>A.1 (shiftInj110.mp e),?_⟩
      let i := smEdge x h j d
      let r := smRead i
      have edge := A.2
      change 0<i ∧ i<smN ∧ r.y=x+d.1 ∧ r.east≤25 ∧ r.south≤25 ∧ r.west≤25 ∧ r.rank≤70 ∧
        r.w=(minus110 w d).swap ∧ r.q=(minus110 q d).swap at edge
      obtain ⟨_,I,R,E,S,L,K,W,Q⟩:=edge
      have B : floorRoom n (y+d.2) r := by unfold floorRoom;omega
      have bank : (smRead i).rank≤k := by change r.rank≤k;omega
      have win := floorTransfer smRead smN all k (i:=i) (x:=y+d.2) (z:=0)
        I bank (by omega) B (by omega) (fun _=>rfl)
      change Win n k (shift110 (y+d.2) r.y r.w)
        (shift110 (y+d.2) r.y (r.q.1+0,r.q.2)) (shift110 (y+d.2) r.y zero110) at win
      simp only [add_zero,Prod.mk.eta] at win
      rw [R,W,Q] at win
      have v := swapWin win
      convert v using 1 <;> simp [Prod.swap,shift110,minus110,zero110,w,q,dest,Prod.ext_iff] <;> omega

theorem rightLowSmallWest75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (X : 1≤x ∧ x≤15) (H : (t:ℤ)-2-y≤4) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  have ht := frame.2.2.1
  have iw := on.1
  have win := trueWestSmallPay (n:=board98 t) (k:=arriveClock109 t 4) (x:=x) (y:=y)
    (h:=(t:ℤ)-2-y) (j:=i-x) (c:=(t:ℤ)+2-x)
    (by simp [board98];omega) X (by simp [board98];omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [arriveClock109];omega) (by simp [arriveClock109,board98];omega)
  convert win using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega

def rightNearQueenOnly75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    (t:ℤ)-2-y≤2 → i≠x → 4≤(t:ℤ)+2-x → (t:ℤ)+2-x<10 →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootNearQueenOnly75 {t : ℕ} (big : 38≤t) (P : rightNearQueenOnly75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  apply rightRootFromSmallPorts75 big
  intro i x y W lo hi cap frame X Y h z
  rcases z with a|⟨a,b,c,d⟩
  · exact rightLowSmallWest75 big W lo hi frame ⟨X,a⟩ h
  · exact P i x y W lo hi cap frame X Y a b c d

#print axioms rightRootNearQueenOnly75
#print axioms rightLowSmallWest75
end OMA.S_oeis_a225551.NearWestRecovery
