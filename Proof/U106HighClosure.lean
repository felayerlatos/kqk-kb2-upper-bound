import U106HighPorts
import U106HighShore
import U105Root

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper98 SolUpper100 SolUpper102 SolUpper105
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false

/-- The tight central lip. The added king cover costs one turn, so the
four receivers are verified at 2s−1, not at their former 2s budget. -/
theorem highKingCover106 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s).toNat (s+1,s+1) (s+3,s) (s,s-1) := by
  have h : Win n ((2*s-1).toNat+1) (add45 (s,s-1) (1,2)) (add45 (s,s-1) (3,1)) (s,s-1) := by
    refine stepBridge102 (z:=(s,s-1)) (w:=(1,2)) (q:=(3,1))
      (u:=(0,2)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega)
      (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f ff
    have e : replies94 (0,2) (3,1)=[(1,0),(-1,0),(0,-1),(-1,-1)] := by decide
    rw [e] at ff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ff
    rcases ff with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert hubHigh106_3 size board using 1 <;> simp [add45,Prod.ext_iff] <;> omega
    · refine ⟨by decide,?_⟩
      convert hubHigh106_1 size board using 1 <;> simp [add45,Prod.ext_iff] <;> omega
    · refine ⟨by decide,?_⟩
      convert hubHigh106_2 size board using 1 <;> simp [add45,Prod.ext_iff] <;> omega
    · refine ⟨by decide,?_⟩
      convert hubHigh106_0 size board using 1 <;> simp [add45,Prod.ext_iff] <;> omega
  convert h using 1 <;> simp [add45,Prod.ext_iff] <;> omega

theorem centralHighNine106 {n : ℕ} {s i x y : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3)
    (near : |i-x|≤1)
    (menu : (x=s-2 ∧ y=s-1) ∨ (x=s-3 ∧ y=s-2) ∨ (x=s-2 ∧ y=s-2)) :
    Win n (2*s).toNat (i,s+1) (s+3,s) (x,y) := by
  have I : i=x-1 ∨ i=x ∨ i=x+1 := by simp [abs_le] at near;omega
  rcases menu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases I with rfl|rfl|rfl
  · convert hubHigh106_4 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_5 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_6 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_7 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_8 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_9 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_10 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_11 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert hubHigh106_12 size board using 1 <;> simp [Prod.ext_iff] <;> omega

/-- Covers both high rows and every lateral lag. The old West bands
and centre seats are preserved; only formerly open states enter
the new branches. -/
theorem highMissingClosed106 {t : ℕ} (big : 16≤t) :
    highMissing105 t := by
  intro i x y w close band high gap
  let s : ℤ := (t:ℤ)-2
  have size : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
  have e1 : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have e2 : s+3=(t:ℤ)+1 := by dsimp [s];omega
  have e3 : (2*s).toNat=2*t-4 := by dsimp [s];omega
  rw [←e1,←e2,←e3]
  change ¬ closedAt105 s i x y at gap
  obtain ⟨pos,bx,by_,diag⟩ := band
  have col : 1≤x ∧ x≤s+2 := by
    have a:=pos.1
    have b : x≠0 := fun e=>gap (Or.inr (Or.inl e))
    dsimp [s]
    omega
  have row : y=s-1 ∨ y=s-2 := by dsimp [s];omega
  have lag : -1≤i-x ∧ i-x≤1 := by simpa only [abs_le] using close
  by_cases strip : x≤8
  · have r : s-y=1 ∨ s-y=2 := by omega
    have z := highShore106 (s:=s) (r:=s-y) (d:=i-x) size r ⟨col.1,strip⟩ lag
    convert z using 1 <;> simp [Prod.ext_iff] <;> omega
  have notCentre : ¬ centreMenu105 (x-s) (y-s) (i-x) :=
    fun z=>gap (Or.inr (Or.inr (Or.inl z)))
  rcases row with ey|ey
  · have lo : s-2≤x := by
      by_contra! no
      exact gap (Or.inr (Or.inr (Or.inr (Or.inl ⟨ey,by omega,by omega⟩))))
    have c : x=s-2 ∨ x=s-1 ∨ x=s ∨ x=s+1 := by dsimp [s] at ey ⊢;omega
    rcases c with a|a|a|a
    · exact centralHighNine106 size.1 size.2 close (Or.inl ⟨a,ey⟩)
    · exfalso;apply notCentre
      simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega
    · have I : i=s+1 := by
        by_contra! no
        apply notCentre
        simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega
      simpa [a,ey,I] using highKingCover106 size.1 size.2
    · exfalso;apply notCentre
      simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega
  · have lo : s-3≤x := by
      by_contra! no
      exact gap (Or.inr (Or.inr (Or.inr (Or.inr ⟨ey,by omega,by omega⟩))))
    have c : x=s-3 ∨ x=s-2 ∨ x=s-1 ∨ x=s ∨ x=s+2 := by dsimp [s] at ey ⊢;omega
    rcases c with a|a|a|a|a
    · exact centralHighNine106 size.1 size.2 close (Or.inr (Or.inl ⟨a,ey⟩))
    · exact centralHighNine106 size.1 size.2 close (Or.inr (Or.inr ⟨a,ey⟩))
    · exfalso;apply notCentre
      simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega
    · exfalso;apply notCentre
      simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega
    · exfalso;apply notCentre
      simp [centreMenu105,a,ey,Prod.ext_iff] <;> omega

#print axioms highKingCover106
#print axioms centralHighNine106
#print axioms highMissingClosed106
end OMA.S_oeis_a225551.SolUpper106
