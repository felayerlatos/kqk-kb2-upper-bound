import L50Meter

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Actual unblocked southeast ray, independent of board length. -/
theorem fallRay50 {w q f : P45} (east : q.1<f.1) (on : f.1+f.2=q.1+q.2)
    (off : w.1+w.2≠q.1+q.2) : Attacked w q f := by
  let t := (f.1-q.1).toNat
  have len : (t:ℤ)=f.1-q.1 := by dsimp [t]; omega
  refine ⟨(1,-1),by decide,t,by omega,?_,?_⟩
  · simp [Prod.ext_iff,len] <;> omega
  · intro i _ _ hit
    have h := congrArg Prod.fst hit
    have j := congrArg Prod.snd hit
    simp at h j
    exact off (by omega)

def longQ50 (L : ℤ) : P45 := loc45 L 1 1
def nose50 (L x : ℤ) : P45 := loc45 L x (1-x)
def muzzle50 (L x : ℤ) : P45 := loc45 L (x-2) (1-x)

local macro "rayGeo50" : tactic =>
  `(tactic| (simp [nose50,muzzle50,longQ50,loc45,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- King's proximity removes the three west seats; the long queen
ray removes north and east. Neither face can be saved by a joint
reply although each one can be saved individually. -/
theorem crossTable50 {n : ℕ} {L x : ℤ} (board : (n:ℤ)=2*L+1)
    (xlo : 4≤x) (room : x+2≤L) (f : P45) :
    BMove n (muzzle50 L x) (longQ50 L) (nose50 L x) f ↔
    f=loc45 L x (-x) ∨ f=loc45 L (x+1) (-x) ∨ f=loc45 L (x+1) (2-x) := by
  constructor
  · intro rep
    have hop := rep.2.1
    have gap := rep.2.2.2.1
    have wCol : L+x≤f.1 := by
      by_contra! h
      exact gap (by rayGeo50)
    have cap : f≠longQ50 L := by rayGeo50
    have free := rep.2.2.2.2.resolve_left cap
    have off : f.1+f.2≠2*L+2 := by
      intro sum
      exact free (fallRay50 (by rayGeo50) (by rayGeo50) (by rayGeo50))
    rayGeo50
  · intro opts
    rcases opts with h|h|h <;> subst f <;>
      exact ⟨by rayGeo50,by rayGeo50,by rayGeo50,by rayGeo50,
        Or.inr (centre_not_attacked (by rayGeo50))⟩

#print axioms fallRay50
#print axioms crossTable50
end OMA.S_oeis_a225551.SolLower50
