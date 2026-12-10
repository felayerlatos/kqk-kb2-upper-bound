import U111Packed
import U111Left
import U106HighClosure

namespace OMA.S_oeis_a225551.SolUpper111
open KnightRun Shared SolUpper98 SolUpper100 SolUpper104 SolUpper105 SolUpper106 SolUpper107 SolUpper108 SolUpper109 SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 12000000

def axisReady111 (n k : ℕ) (w q b : P) : Prop :=
  75≤n ∧ k≤n-3 ∧ 7≤b.1 ∧ b.1≤(n:ℤ)-8 ∧ 7≤b.2 ∧
  ∃ i<NAxis111, w=shift110 b.1 b.2 (axisRows111 i).r.w ∧
    q=shift110 b.1 b.2 (axisRows111 i).r.q ∧ 2*b.2+((axisRows111 i).r.rank:ℤ)≤(k:ℤ)+6

theorem axisReadyWin111 {n k : ℕ} {w q b : P} (r : axisReady111 n k w q b) : Win n k w q b := by
  obtain ⟨n0,k0,x0,x1,y0,i,hi,ww,qq,bill⟩ := r
  obtain ⟨x,y⟩ := b
  rw [ww,qq]
  exact axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111 verifiedAxis111 verifiedAxisTail111
    n0 k (i:=i) hi k0 x0 x1 y0 bill

theorem leftLipWin111 {s : ℕ} (big : 36≤s) :
    Win (2*s+3) (2*s-3) ((s:ℤ),(s:ℤ)) ((s:ℤ)+2,(s:ℤ)-1) ((s:ℤ),(s:ℤ)-2) := by
  obtain ⟨row,_,_⟩ := verifiedAxisStarts111
  obtain ⟨i,w,q,h⟩ := row
  apply axisReadyWin111
  refine ⟨by omega,by omega,by dsimp;omega,by dsimp;omega,by dsimp;omega,lipIndex111,i,?_,?_,?_⟩
  · simp [w,shift110]
  · simp [q,shift110]
    omega
  · simp [h]
    omega

theorem leftLipParentWin111 {s : ℕ} (big : 36≤s) :
    Win (2*s+3) (2*s-2) ((s:ℤ),(s:ℤ)) ((s:ℤ)+3,(s:ℤ)-1) ((s:ℤ),(s:ℤ)-3) := by
  obtain ⟨_,row,_⟩ := verifiedAxisStarts111
  obtain ⟨i,w,q,h⟩ := row
  apply axisReadyWin111
  refine ⟨by omega,by omega,by dsimp;omega,by dsimp;omega,by dsimp;omega,parentIndex111,i,?_,?_,?_⟩
  · simp [w,shift110]
  · simp [q,shift110]
    omega
  · simp [h]
    omega

/-- The entire central third row, not just the named reachable
seat. This replaces the long-drop and refit plan before paying
either of its queen turns. The original bank is exactly 2t−4. -/
theorem thirdRowCenter111 {t : ℕ} (big : 38≤t) {i x : ℤ}
    (near : |i-x|≤1) (f : (t:ℤ)-4≤x)
    (box : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x ((t:ℤ)-5)) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-5) := by
  let j := i-x
  let c := (t:ℤ)+1-x
  have k0 : 1≤c ∧ c≤5 ∧ c≠3 := by
    obtain ⟨_,lo,_,off⟩ := box
    dsimp [c]
    omega
  have Mj : j∈([-1,0,1]:List ℤ) := by
    simp [abs_le] at near
    simp [j];omega
  have Mc : c∈([1,2,4,5]:List ℤ) := by simp;omega
  obtain ⟨ix,ww,qq,rank⟩ := verifiedPre111 Mj Mc
  apply axisReadyWin111
  refine ⟨by simp [board98];omega,by simp [board98];omega,?_,?_,?_,idPre111 j c,ix,?_,?_,?_⟩
  · dsimp;omega
  · simp [board98];dsimp [c] at k0;omega
  · dsimp;omega
  · simp [ww,shift110,j];omega
  · simp [qq,shift110,c,Prod.ext_iff];omega
  · simp only [Prod.snd]
    omega

/-- This alternative root splice directly discharges the older
high and true-edge receivers plus the new central third row.
The last callback is at the *pre*-recut bank, not after extra time. -/
def leftBeforeRecutRemainder111 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
    sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y →
    ¬ closedAt105 ((t:ℤ)-2) i x y → y<(t:ℤ)-4 →
    ¬ (38≤t ∧ y=(t:ℤ)-5 ∧ (t:ℤ)-4≤x) →
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y)

theorem leftWithEarlyCenter111 {t : ℕ} (big : 16≤t) (rest : leftBeforeRecutRemainder111 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply rootLeftWithResidual105 big
  intro i x y w near box old
  by_cases high : (t:ℤ)-4≤y
  · exact highMissingClosed106 big i x y w near box high old
  by_cases go : 38≤t ∧ y=(t:ℤ)-5 ∧ (t:ℤ)-4≤x
  · obtain ⟨lt,rfl,f⟩ := go
    exact thirdRowCenter111 lt near f box
  · exact rest i x y w near box old (by omega) go

#print axioms axisReadyWin111
#print axioms leftLipWin111
#print axioms leftLipParentWin111
#print axioms thirdRowCenter111
#print axioms leftWithEarlyCenter111
end OMA.S_oeis_a225551.SolUpper111
