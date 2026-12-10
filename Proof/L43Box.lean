import L43Band

namespace OMA.S_oeis_a225551.SolLower43
open KnightRun Shared SolLower1 SolLower10 SolLower14 SolLower15 SolLower38 SolLower41 SolLower42
open private apart41 changed41 from L41Rebate
open private applyQuietQueen42 from L42Turn
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def Box43 (L : ℤ) (B : P41) : Prop :=
  L+3≤B.1 ∧ B.1≤L+4 ∧ L+1≤B.2 ∧ B.2≤L+2

local macro "geoBox43" : tactic =>
  `(tactic| (simp [Box43,Edge,OnBoard,KAdj,Apart,Free,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

theorem boxFree43 {L : ℤ} {B : P41} (big : 6≤L)
    (box : Box43 L B) : Free (qw42 L) B := by geoBox43

theorem boxEdge43 {n : ℕ} {L : ℤ} {B : P41} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (box : Box43 L B) : Edge n (L-4) B := by geoBox43

theorem boxKing43 {n : ℕ} {L : ℤ} {U B : P41} (board : (n:ℤ)=2*L+1)
    (big : 6≤L) (box : Box43 L B) (sep : Apart U B) :
    ∃ f, BMove n U (qw42 L) B f ∧ f≠qw42 L ∧ Box43 L f := by
  have cells : ∃ f, Box43 L f ∧ KAdj B f ∧ Apart U f := by
    by_cases out : U.1<L+3 ∨ L+4<U.1
    · refine ⟨(if U.1<L+3 then L+4 else L+3,2*L+3-B.2),?_⟩
      split <;> geoBox43
    · refine ⟨(2*L+7-B.1,if U.2<L+1 then L+2 else L+1),?_⟩
      split <;> geoBox43
  obtain ⟨f,cell,adj,away⟩ := cells
  exact ⟨f,⟨by geoBox43,adj,by geoBox43,by geoBox43,
    Or.inr (centre_not_attacked (boxFree43 big cell))⟩,by geoBox43,cell⟩

def Travel43 (L : ℤ) (j : ℕ) (w : P41) : Prop :=
  L-(j:ℤ)≤w.1 ∧ w.1≤L+(j:ℤ) ∧ L-(j:ℤ)≤w.2 ∧ w.2≤L+(j:ℤ)

structure BoxCut43 (n H T : ℕ) (L : ℤ) where
  j : ℕ
  k : ℕ
  last : Bool
  w : P41
  b : P41
  time : j+k=T
  path : Before42 n H (cw42 L) (2,0) (outer38 L) j 1 0 last w (qw42 L) b
  travel : Travel43 L j w
  cell : Box43 L b
  st : Start n w (qw42 L) b
  win : Win n k w (qw42 L) b
  reason : j=H+2 ∨ (j≤H+1 ∧ ∃ Q, WMove n w (qw42 L) b w Q ∧ Q≠qw42 L ∧
      (Attacked w Q b ∨ ∃ f, BMove n w Q b f) ∧
      ∃ t, k=t+1 ∧ ∀ f, BMove n w Q b f → f≠Q ∧ Win n t w Q f)

private theorem boxRunAux43 {n H k j : ℕ} {L : ℤ} {w b : P41} {last : Bool}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (path : Before42 n H (cw42 L) (2,0) (outer38 L) j 1 0 last w (qw42 L) b)
    (cap : j≤H+2) (travel : Travel43 L j w) (cell : Box43 L b)
    (st : Start n w (qw42 L) b) (win : Win n k w (qw42 L) b) :
    Nonempty (BoxCut43 n H (j+k) L) := by
  induction k generalizing j w b last with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases breach : j=H+2
    · exact ⟨⟨j,k+1,last,w,b,rfl,path,travel,cell,st,win,Or.inl breach⟩⟩
    obtain ⟨U,Q,v,live,all⟩ := win
    rcases v with km|qm
    · have eq := km.1; subst Q
      have mv : WMove n w (qw42 L) b U (qw42 L) := Or.inl km
      have adj := km.2.2.1
      obtain ⟨f,rep,nc,newCell⟩ := boxKing43 board big cell
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      have moved := path.king (by omega) mv rep nc
      have journey : Travel43 L (j+1) U := by
        simp [KAdj,abs_le,Travel43] at travel adj ⊢
        omega
      have next := ih moved (by omega) journey newCell (stepStart st mv rep nc) (all f rep).2
      have tok : (j+1)+k=j+(k+1) := by omega
      exact tok ▸ next
    · have eq := qm.1; subst U
      have nextQ := changed41 qm.2.2.2.2
      exact ⟨⟨j,k+1,last,w,b,rfl,path,travel,cell,st,⟨w,Q,Or.inr qm,live,all⟩,
        Or.inr ⟨by omega,Q,Or.inr qm,nextQ,live,k,rfl,all⟩⟩⟩

/-- Start the box phase with the original Q(L+2,0) answer.
In a King run the box policy does not need to know the later compass
direction. It exits only on first excess or on a genuine new Queen. -/
theorem boxRun43 {n H k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n k (cw42 L) (qw42 L) (bs42 L)) :
    Nonempty (BoxCut43 n H k L) := by
  have rep : BMove n (cw42 L) (qw42 L) (outer38 L) (bs42 L) :=
    ⟨by geoBox43,by geoBox43,by geoBox43,by geoBox43,
      Or.inr (centre_not_attacked (by geoBox43))⟩
  have original : Start n (cw42 L) (2,0) (outer38 L) :=
    ⟨by geoBox43,by geoBox43,by geoBox43,by geoBox43,by geoBox43,by geoBox43,by geoBox43,
      centre_not_attacked (by geoBox43)⟩
  have startQ := applyQuietQueen42 board big
  have hist : Before42 n H (cw42 L) (2,0) (outer38 L) 0 1 0 true
      (cw42 L) (qw42 L) (bs42 L) :=
    Before42.nil.queen (by omega) startQ (by geoBox43) rep (by geoBox43)
  simpa only [Nat.zero_add] using boxRunAux43 board big hist (by omega)
    (by simp [Travel43]) (by geoBox43) (stepStart original startQ rep (by geoBox43)) win

#check boxRun43
#print axioms boxKing43
#print axioms boxRun43
end OMA.S_oeis_a225551.SolLower43
