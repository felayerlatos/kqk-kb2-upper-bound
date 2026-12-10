import U105Join
import U105LowWest

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolUpper98 SolUpper100
set_option maxHeartbeats 7600000

/-- Precisely the unresolved high receiver, with the two true West
bands and the already verified local ports removed. -/
def highMissing105 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
    sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y →
    (t:ℤ)-4≤y → ¬closedAt105 ((t:ℤ)-2) i x y →
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y)

/-- Residual after one depth-scaled drop, a horizontal recut and
discharge of every arrival on the real West edge. -/
def deepMissing105 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) →
    3≤c → c<(board98 t:ℤ) → 1≤c-f → c-f≤4 → |j-f|≤3 →
    sw100 (board98 t) c (y+2) f g → f≠0 →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

/-- Combined root interface only. Neither residual is asserted
by the prefix, the tablebase probes, or the real-edge certificates. -/
theorem rootWestSplit105 {t : ℕ} (big : 16≤t)
    (high : highMissing105 t) (deep : deepMissing105 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine rootLeftWithResidual105 big ?_
  intro i x y wo near band gap
  by_cases cy : (t:ℤ)-4≤y
  · exact high i x y wo near band cy gap
  · let s : ℤ := (t:ℤ)-2
    have size : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
    have yt : 0≤y := band.1.2.2.1
    have nz : y≠0 := fun e=>gap (Or.inl e)
    have small : 1≤y ∧ y≤s-3 := by dsimp [s];omega
    have h1 : s+1=(t:ℤ)-1 := by dsimp [s];omega
    have q1 : s+3=(t:ℤ)+1 := by dsimp [s];omega
    have clock : (2*s).toNat=2*t-4 := by dsimp [s];omega
    have win := dropRecutNotWest105 (s:=s) (i:=i) (x:=x) (y:=y)
      size (by rwa [h1]) near (by rwa [q1]) small (by
        intro j c f g jw cl ch fl fh lag nb nz edge
        exact deep y small.1 (by dsimp [s] at small;omega) j c f g jw cl ch fl fh lag nb nz
          (by dsimp [s] at edge ⊢;omega))
    simpa only [h1,q1,clock] using win

#print axioms rootWestSplit105
end OMA.S_oeis_a225551.SolUpper105
