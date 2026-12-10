import SixthWideSeam
import SixthWideTightWidth

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper110 NearWestRecovery
set_option maxHeartbeats 32000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- A finite near-queen residual after the widened receiving corridor. -/
def wideFiveSeamShape (h c j : ℤ) : Prop :=
  (2≤h ∧ h≤6 ∧ c=1 ∧ j=-3) ∨
  (1≤h ∧ h≤2 ∧ 4≤c ∧ c≤9 ∧ (j=-1 ∨ j=1) ∧ j≤c-4)

def wideFiveFiniteOnly75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    min ((t:ℤ)-1) (x-1)≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y →
    wideFiveSeamShape ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x) →
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y)

theorem wideFiveTailIfFinite75 {t : ℕ} (big : 38≤t) (remain : wideFiveFiniteOnly75 t) :
    wideFiveTail75 t := by
  intro i x y W lo hi cap B
  let s : ℤ := (t:ℤ)-2
  let h := s-y
  let c := s+5-x
  let j := i-x
  have cEq : c=((t:ℤ)+3-x) := by dsimp [c,s];omega
  have Bd : (board98 t:ℤ)=2*s+3 := by simp [board98,s];omega
  have boxS : 36≤s := by dsimp [s];omega
  have W' : OnBoard (board98 t) (i,s+1) := by
    have A : s+1=(t:ℤ)-1 := by dsimp [s];omega
    rwa [A]
  have loExact : 3≤c → -1≤j := by
    intro C
    have E : x-1≤(t:ℤ)-1 := by dsimp [c,s] at C;omega
    rw [min_eq_right E] at lo
    dsimp [j]
    omega
  have X := B.1.1
  have Y := B.1.2.2.1
  have ct : 1≤c := by have a:=B.2.1;dsimp [s,c];omega
  have hh : 1≤h := by have a:=B.2.2.1;dsimp [s,h];omega
  have nd : c≠h := by have a:=B.2.2.2;dsimp [s,c,h];omega
  have east : x≤s+4 := by dsimp [c] at ct;omega
  have lag := wideFiveLag lo cap B
  have lag' : x-2≤i ∨ (x=s+4 ∧ i=s+1) := by dsimp [s] at *;omega
  by_cases yy : y=0
  · subst y
    have z := wideFiveNorthEdge (p:=5) (⟨by omega,Bd,rfl⟩ : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ (5:ℤ)=5)
      W' ⟨by omega,hi⟩ ⟨X,by omega⟩
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases xx : x=0
  · subst x
    have z := wideFiveWestEdge (p:=5) (⟨by omega,Bd,rfl⟩ : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ (5:ℤ)=5)
      ⟨W.1,by omega⟩ ⟨Y,by dsimp [h] at hh;omega⟩
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  have X1 : 1≤x := by omega
  have Y1 : 1≤y := by omega
  have W0 : OnBoard (board98 t) (x+j,s+1) := by simpa [j] using W'
  by_cases corner : x≤8 ∧ 8≤h
  · have z := wideFiveCorner Bd boxS Y1 corner.2 X1 corner.1 ⟨by dsimp [j] at *;omega,by dsimp [j];omega⟩ W0
    convert z using 1 <;> simp [s,j,Prod.ext_iff] <;> omega
  by_cases west : x≤18 ∧ x+14≤y ∧ 5≤h
  · have z := wideFiveWestMarch Bd boxS west.2.1 west.2.2 X1 west.1
      ⟨by dsimp [j] at *;omega,by dsimp [j];omega⟩ W0
    convert z using 1 <;> simp [s,j,Prod.ext_iff] <;> omega
  by_cases edge : c=1 ∧ h≤6
  · have j0 : j=-3 := by
      have E : x=s+4 := by dsimp [c] at *;omega
      rw [min_def] at lo
      split at lo <;> dsimp [s,j] at * <;> omega
    exact remain i x y W lo hi cap B (Or.inl ⟨by omega,edge.2,(by rw [←cEq];exact edge.1),j0⟩)
  by_cases small : h≤4
  · have C2 : 2≤c := by omega
    have lo2 : x-2≤i := by dsimp [c] at *;omega
    by_cases medium : c=10
    · have L := loExact (by omega)
      exact wideFiveTightWidth75 big lo2 hi B (by rw [←cEq];exact medium) small (by dsimp [j] at L;omega)
    by_cases cheap : 11≤c ∨ c≤9 ∧ closeCovered h j c
    · exact wideFiveLow75 big W lo2 hi B X1 small (by rw [←cEq];exact cheap)
    have L := loExact (by unfold closeCovered at cheap;omega)
    apply remain i x y W lo hi cap B
    unfold wideFiveSeamShape
    unfold closeCovered at cheap
    dsimp [s,h,c,j] at *
    omega
  by_cases roof : h≤6
  · have C2 : 2≤c := by omega
    have lo2 : x-2≤i := by dsimp [c] at *;omega
    have x16 : 16≤x := by dsimp [h] at *;omega
    exact wideFiveRoof75 big lo2 hi B x16 (by omega)
  by_cases seven : h=7
  · have x16 : 16≤x := by dsimp [h] at *;omega
    have z := wideFiveSevenCut Bd boxS seven x16 east (by dsimp [h] at *;omega) lag' hi W'
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases band : h≤11
  · have x12 : 12≤x := by dsimp [h] at *;omega
    have z := wideFiveBandDropNear Bd boxS ⟨by omega,band⟩ x12 east (by dsimp [h] at *;omega) lag' hi W'
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases seam : x=s+4 ∧ y=1
  · have Ii : i=s+1 := by
      rw [min_def] at lo
      split at lo <;> dsimp [s] at * <;> omega
    have z := wideFiveLastSeamAtOne Bd boxS
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  have wd : 9≤x ∧ (10≤x ∨ 14≤s-y) := by dsimp [h] at *;omega
  have z := wideFiveDeepDropNear Bd boxS (by omega) wd east Y1 (by omega) lag' hi W'
  convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega

theorem namedCentreIfWideFinite75 {t : ℕ} (big : 38≤t) (remain : wideFiveFiniteOnly75 t) :
    Win (board98 t) (3*t-4) (0,0) (1,0) ((t:ℤ),(t:ℤ)) := by
  have a := lastSeatIfWideFive75 big (wideFiveTailIfFinite75 big remain)
  -- The final standard root assembly is supplied separately in SixthCut.
  rw [show 3*t-4=(3*t-5)+1 by omega]
  obtain ⟨A,B,C,D,E⟩ := OMA.S_oeis_a225551.FifthRecovery.firstFiveReplies75 big
  refine ⟨(1,1),(1,0),Or.inl ?_,Or.inr ⟨_,A.1⟩,?_⟩
  · simp [OnBoard,KAdj,board98,abs_le,Prod.ext_iff];omega
  · intro f m
    let g : SolLower45.P45 := (f.1-(t:ℤ),f.2-(t:ℤ))
    have eq : at98 t g=f := by simp [at98,SolLower45.add45,g,Prod.ext_iff]
    have H := (SolUpper97.rootFirstBlack97 (by omega) (by simp [board98];omega)).1 m
    change g∈SolUpper97.rootFirstOffsets97 at H
    rw [←eq]
    simp only [SolUpper97.rootFirstOffsets97,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with z|z|z|z|z|z <;> rw [z]
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,A.2⟩
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,B.2⟩
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,D.2⟩
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,E.2⟩
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,C.2⟩
    · exact ⟨by simp [at98,SolLower45.add45,Prod.ext_iff];omega,lastReplyIfSeat75 big a⟩

#print axioms wideFiveTailIfFinite75
#print axioms namedCentreIfWideFinite75
end OMA.S_oeis_a225551.SixthRecovery
