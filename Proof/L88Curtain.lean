import L88Clock

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
  SolLower69 SolLower81 SolLower84 SolLower86 SolLower87
open private kingWalk86 from L86Mouth
open private legalOff57 from L57Vane
open private apart41 changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000

/-- A normal-price departure from the fixed southern mouth ray. -/
def readySite88 (e : ℤ) (w b : P45) : Prop :=
  -1≤b.2 ∨ farK68 w b ∨ (w=shortWhite86 e ∧ b=shortBlack86 e)

instance (e : ℤ) (w b : P45) : Decidable (readySite88 e w b) := by
  unfold readySite88 farK68
  infer_instance

def southStep88 (w : P45) (i : ℤ) : P45 := (w.1+i,w.2-1)
def southOffsets88 : List ℤ := [-1,0,1]

/-- Complete movement check on just the normalized rows from
height +2 to -5. There is no clipping of remote Queen rays and no
assumption that White moves straight down rather than diagonally. -/
def cross88 (e : ℤ) : ℕ → P45 → P45 → Bool
  | 0,w,b => decide (readySite88 e w b ∧ w.2≤ -5)
  | d+1,w,b =>
    decide (readySite88 e w b) && southOffsets88.all (fun i =>
      let u := southStep88 w i
      if u=shapeQ81 ∨ close57 u b then true
      else (OldShelf86 e).any (fun f =>
        decide (KAdj b f ∧ ¬close57 f u) && cross88 e d u f))

def crossing88 (e : ℤ) (w b : P45) : Prop :=
  b∈OldShelf86 e ∧ (w.2≤ -5 ∨ ∃ d,cross88 e d w b=true)

theorem startCross88 {e : ℤ} (sign : e= -1 ∨ e=1) : crossing88 e (0,2) (e,-1) := by
  rcases sign with rfl|rfl <;> exact ⟨by decide,Or.inr ⟨7,by decide⟩⟩

theorem crossedMove88 {e : ℤ} {d : ℕ} {w b : P45}
    (h : cross88 e (d+1) w b=true) {i : ℤ} (hi : i∈southOffsets88)
    (dif : southStep88 w i≠shapeQ81) (far : ¬close57 (southStep88 w i) b) :
    ∃ f, f∈OldShelf86 e ∧ KAdj b f ∧ ¬close57 f (southStep88 w i) ∧
      cross88 e d (southStep88 w i) f=true := by
  have hs := (Bool.and_eq_true_iff.mp h).2
  have C := List.all_eq_true.mp hs i hi
  simp only [dif,far,or_false,if_false] at C
  obtain ⟨f,mem,ok⟩ := List.any_eq_true.mp C
  obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨f,mem,(of_decide_eq_true a).1,(of_decide_eq_true a).2,t⟩

local macro "g88c" : tactic =>
  `(tactic| (simp [Mouth81,Room81,Window81,OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,
    shapeQ81,add45,sub45,sideDist42,floors45,width45,farK68,DefenseLine,Stock68,dec68,
    shortWhite86,shortBlack86,southStep88,OldShelf86] at * <;> omega))

theorem belowCross88 {e : ℤ} {w b : P45} (mem : b∈OldShelf86 e) (low : w.2≤ -5) :
    readySite88 e w b := by
  right
  left
  simp [OldShelf86] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> g88c

theorem readyAtCross88 {n r : ℕ} {O w b : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1)
    (cell : crossing88 e w b)
    (st : Start n (add45 O w) (add45 O shapeQ81) (add45 O b)) :
    ReadyOrd86 n F (add45 O w) (add45 O shapeQ81) (add45 O b) := by
  obtain ⟨place,h⟩ := cell
  have r : readySite88 e w b := by
    rcases h with low|⟨d,checked⟩
    · exact belowCross88 place low
    · cases d with
      | zero => exact (of_decide_eq_true checked).1
      | succ _ => exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  rcases r with warm|wide|⟨rfl,rfl⟩
  · have stocks : Stock68 n F (add45 O b) := by
      intro t
      simp [OldShelf86] at place
      rcases place with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases sign with rfl|rfl <;> cases t <;> g88c
    exact mouthStockOrd86 pos room stocks (apartStart84 st)
  · by_cases warm : -1≤b.2
    · have stocks : Stock68 n F (add45 O b) := by
        intro t
        simp [OldShelf86] at place
        rcases place with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases sign with rfl|rfl <;> cases t <;> g88c
      exact mouthStockOrd86 pos room stocks (apartStart84 st)
    · have split : b=(2*e,-2) ∨ b=(e,-2) := by
        simp [OldShelf86] at place
        rcases place with rfl|rfl|rfl|rfl|rfl|rfl <;> (first | (left;rfl) | (right;rfl) | g88c)
      rcases split with rfl|rfl
      · exact mouthFarOrd86 (i:=2) pos room sign (Or.inr rfl) (by g88c)
      · have sep : farK68 (add45 O w) (add45 O ((1:ℤ)*e,-2)) := by g88c
        simpa using mouthFarOrd86 (i:=1) (q:=add45 O shapeQ81) pos room sign (Or.inl rfl) sep
  · exact fun k Q mv=>mouthNearMount86 pos room sign mv

theorem curtainShelf88 {e : ℤ} (sign : e= -1 ∨ e=1) :
    Static61 shapeQ81 (OldShelf86 e) := by
  rcases sign with rfl|rfl <;> exact reserveCertified69 (by decide)

theorem curtainReply88 {n r : ℕ} {O b U f : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1)
    (mem : f∈OldShelf86 e) (hop : KAdj b f) (apart : ¬close57 f (sub45 O U)) :
    BMove n U (add45 O shapeQ81) (add45 O b) (add45 O f) ∧
      add45 O f≠add45 O shapeQ81 := by
  have fit : inside86 f := by
    simp [OldShelf86] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases sign with rfl|rfl <;> decide
  have h := mouthTranslate86 pos room fit hop apart ((curtainShelf88 sign).1 f mem)
  rwa [addSub61] at h

def SouthAnswer88 (n k : ℕ) (F : R45) (O b U : P45) (e : ℤ) : Prop :=
  ∃ f : P45, BMove n U (add45 O shapeQ81) (add45 O b) (add45 O f) ∧
    add45 O f≠add45 O shapeQ81 ∧ crossing88 e (sub45 O U) f ∧
    Keep45 n (floors45 n F) (add45 O shapeQ81) k U (add45 O f)

theorem selectedSouthKing88 {n r k : ℕ} {O w b U : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1)
    (cell : crossing88 e w b)
    (mv : WMove n (add45 O w) (add45 O shapeQ81) (add45 O b) U (add45 O shapeQ81))
    (pr : U.2+1=(add45 O w).2) : SouthAnswer88 n k F O b U e := by
  obtain ⟨place,h⟩ := cell
  have step := kingWalk86 mv
  have lowCase (low : w.2≤ -5) : SouthAnswer88 n k F O b U e := by
    obtain ⟨a,ha,_,_,hop,_,_⟩ := (curtainShelf88 sign).2 b place
    have far : ¬close57 a (sub45 O U) := by
      simp [OldShelf86] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> g88c
    have r := curtainReply88 pos room sign ha hop far
    exact ⟨a,r.1,r.2,⟨ha,Or.inl (by g88c)⟩,shortShelfKeep86 room sign ha⟩
  rcases h with low|⟨d,checked⟩
  · exact lowCase low
  cases d with
  | zero => exact lowCase (of_decide_eq_true checked).2
  | succ d =>
    have i : (sub45 O U).1-w.1∈southOffsets88 := by
      simp [southOffsets88]
      g88c
    have shift : southStep88 w ((sub45 O U).1-w.1)=sub45 O U := by g88c
    have hi : sub45 O U≠shapeQ81 ∧ ¬close57 (sub45 O U) b := by
      rcases mv with km|qm
      · have no := km.2.2.2.1
        have away := apart41 km.2.2.2.2.1 km.2.2.2.2.2
        g88c
      · exact (changed41 qm.2.2.2.2 rfl).elim
    obtain ⟨f,mem,hop,apart,next⟩ := crossedMove88 checked i (by rw [shift];exact hi.1) (by rw [shift];exact hi.2)
    rw [shift] at apart next
    have r := curtainReply88 pos room sign mem hop apart
    exact ⟨f,r.1,r.2,⟨mem,Or.inr ⟨d,next⟩⟩,shortShelfKeep86 room sign mem⟩

#print axioms startCross88
#print axioms readyAtCross88
#print axioms selectedSouthKing88
end OMA.S_oeis_a225551.SolLower88
