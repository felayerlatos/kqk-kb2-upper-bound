module
public import L2Gate
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower2
open KnightRun Shared SolLower1
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))

/-- Actual finite history whose earlier White-to-move nodes have king
    distance at least three, in all board directions. -/
inductive BeforeTwo (n : ℕ) : ℕ → SolLower1.Sq → SolLower1.Sq → SolLower1.Sq → SolLower1.Sq → SolLower1.Sq → SolLower1.Sq → Prop
  | here (w q b) : BeforeTwo n 0 w q b w q b
  | step {k w q b W Q B E F G} :
      3≤spread w b → WMove n w q b W Q → BMove n W Q b B → B≠Q →
      BeforeTwo n k W Q B E F G → BeforeTwo n (k+1) w q b E F G

theorem pathEnds {n k : ℕ} {w q b W Q B : SolLower1.Sq} (t : BeforeTwo n k w q b W Q B)
    (valid : Start n w q b) : Start n W Q B := by
  induction t with
  | here => exact valid
  | step _ m r no _ ih => exact ih (stepStart valid m r no)

private def beat (s r : ℕ) : SolLower1.Sq :=
  if r%2=0 then tr s 4 5 else tr s 5 5
private def whiteAt (s r : ℕ) : SolLower1.Sq :=
  ((s:ℤ)+3-(r:ℤ),(s:ℤ)+3-(r:ℤ))

private theorem gapFromRank {w b : SolLower1.Sq} (h : w.2+3≤b.2) : 3≤spread w b := by
  have f : 3≤|b.2-w.2| := by rw [abs_of_nonneg (by omega)];omega
  exact le_trans f (le_max_right _ _)

private theorem quietTail (s r : ℕ) (time : r≤s+2) :
    BeforeTwo (2*s+9) r (whiteAt s r) (Qc s) (beat s r) (Wc s) (Qc s) (Bc s) := by
  induction r with
  | zero =>
    simp [whiteAt,beat,tr]
    exact .here _ _ _
  | succ r ih =>
    have gap : 3≤spread (whiteAt s (r+1)) (beat s (r+1)) := by
      apply gapFromRank
      unfold beat
      split <;> dsimp [whiteAt,tr] <;> omega
    have mv : WMove (2*s+9) (whiteAt s (r+1)) (Qc s) (beat s (r+1)) (whiteAt s r) (Qc s) := by
      unfold beat
      split <;> left <;> simp [whiteAt,tr,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
    have rep : BMove (2*s+9) (whiteAt s r) (Qc s) (beat s (r+1)) (beat s r) := by
      by_cases e : r%2=0
      · have m : (r+1)%2≠0 := by omega
        simp only [beat,m,e,if_true,if_false]
        exact ⟨by geo,by geo,by simp [whiteAt,tr,Prod.ext_iff] <;> omega,by simp [whiteAt,tr,Prod.ext_iff,KAdj,abs_le] <;> omega,
          Or.inr (centre_not_attacked (by geo))⟩
      · have m : (r+1)%2=0 := by omega
        simp only [beat,m,e,if_true,if_false]
        exact ⟨by geo,by geo,by simp [whiteAt,tr,Prod.ext_iff] <;> omega,by simp [whiteAt,tr,Prod.ext_iff,KAdj,abs_le] <;> omega,
          Or.inr (centre_not_attacked (by geo))⟩
    have nc : beat s r≠Qc s := by unfold beat;split <;> geo
    exact .step gap mv rep nc (ih (by omega))

private def firstB (s : ℕ) : SolLower1.Sq :=
  if s=0 then tr s 5 5
  else if s%2=0 then tr s 4 4 else tr s 4 5

private theorem firstKing (s : ℕ) :
    BeforeTwo (2*s+9) (s+3) (0,0) (Qc s) (firstB s) (Wc s) (Qc s) (Bc s) := by
  have aft : whiteAt s (s+2)=(1,1) := by
    unfold whiteAt
    apply Prod.ext <;> dsimp <;> omega
  have gap : 3≤spread (0,0) (firstB s) := by
    apply gapFromRank
    unfold firstB
    split
    · dsimp [tr];omega
    · split <;> dsimp [tr] <;> omega
  have mv : WMove (2*s+9) (0,0) (Qc s) (firstB s) (1,1) (Qc s) := by
    unfold firstB
    split
    · left;geo
    · split <;> left <;> geo
  have turn : BMove (2*s+9) (1,1) (Qc s) (firstB s) (beat s (s+2)) := by
    by_cases zero : s=0
    · subst s
      simp only [firstB,beat,show (0:ℕ)=0 by decide,if_true,show ((0:ℕ)+2)%2=0 by decide]
      exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    by_cases e : s%2=0
    · have t : (s+2)%2=0 := by omega
      simp only [firstB,beat,zero,e,t,if_true,if_false]
      exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    · have t : (s+2)%2≠0 := by omega
      simp only [firstB,beat,zero,e,t,if_true,if_false]
      exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
  have nc : beat s (s+2)≠Qc s := by unfold beat;split <;> geo
  have rest := quietTail s (s+2) (by omega)
  rw [aft] at rest
  exact .step gap mv turn nc rest

/-- The family is an actual first two-square contact from the standard
    odd diagonal root, by a playable history (not forced arrival). -/
theorem firstContact (s : ℕ) :
    BeforeTwo (2*s+9) (s+3+(if s=0 then 0 else 1)) (0,0) (1,0) (tr s 5 5)
      (Wc s) (Qc s) (Bc s) ∧
    Start (2*s+9) (Wc s) (Qc s) (Bc s) ∧ spread (Wc s) (Bc s)=2 := by
  have trace : BeforeTwo (2*s+9) (s+3+(if s=0 then 0 else 1)) (0,0) (1,0) (tr s 5 5)
      (Wc s) (Qc s) (Bc s) := by
    have path := firstKing s
    by_cases zero : s=0
    · subst s
      simpa [Qc,firstB,tr] using path
    · have mv : WMove (2*s+9) (0,0) (1,0) (tr s 5 5) (0,0) (Qc s) := by
        right
        refine ⟨rfl,by geo,by geo,by geo,(1,1),by decide,s,by omega,
          by apply Prod.ext <;> dsimp [tr] <;> omega,?_⟩
        intro j low hi
        geo
      have rep : BMove (2*s+9) (0,0) (Qc s) (tr s 5 5) (firstB s) := by
        simp only [firstB,zero,if_false]
        split <;> exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
      have no : firstB s≠Qc s := by
        simp only [firstB,zero,if_false]
        split <;> geo
      have point := BeforeTwo.step (gapFromRank (by dsimp [tr];omega)) mv rep no path
      simpa [zero] using point
  have initial : Start (2*s+9) (0,0) (1,0) (tr s 5 5) := by
    exact ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩
  have dist : spread (Wc s) (Bc s)=2 := by
    unfold spread
    dsimp [tr]
    rw [show (s:ℤ)+4-((s:ℤ)+3)=1 by omega,show (s:ℤ)+5-((s:ℤ)+3)=2 by omega]
    decide
  exact ⟨trace,pathEnds trace initial,dist⟩

/-- The old contact estimate survives without any high-band hit.
    The old odd-cap theorem is linked through its unchanged interface. -/
theorem quietContactBill (s k : ℕ) (prior : OddCapAt (s+4))
    (win : Win (2*s+9) k (Wc s) (Qc s) (Bc s)) :
    3*(s:ℤ)+4≤2*(k:ℤ) := by
  have eq : 2*(s+4)+1=2*s+9 := by omega
  have st := (firstContact s).2.1
  have eW : Edge (2*s+9) ((s:ℤ)+3) (Wc s) := by
    unfold Edge
    dsimp [tr]
    omega
  have eB : Edge (2*s+9) ((s:ℤ)+3) (Bc s) := by
    unfold Edge
    dsimp [tr]
    omega
  have sep : Apart (Wc s) (Bc s) := by dsimp [Apart,tr];omega
  have old := prior (k:=k) (e:=(s:ℤ)+3) (g:=(s:ℤ)+3) (w:=Wc s) (q:=Qc s) (b:=Bc s)
  rw [eq] at old
  obtain ⟨_,qo,bo,_,qb,_,_,safe⟩ := st
  have r := old (by omega) eW eB bo qo qb sep safe win
  rw [min_eq_left (by omega : (s:ℤ)+3≤((s+4:ℕ):ℤ)-1)] at r
  omega

#print axioms firstContact
#print axioms quietContactBill
end OMA.S_oeis_a225551.SolLower2
