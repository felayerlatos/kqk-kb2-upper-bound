import L40Geometry

namespace OMA.S_oeis_a225551.SolLower40
open KnightRun Shared SolLower39

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def meter40 (n : ℕ) (u v : ℤ) : ℤ :=
  3*rim40 n-6-(2*u+v)

local macro "geo40" : tactic =>
  `(tactic| (simp [Copy40,meter40,rim40,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- One unit of fuel for the present White move. The budget reserved
for the rail is at least n+1 regardless of the last choice of Black. -/
theorem copyWins40 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (fuel : ℕ) {u v : ℤ} {q : Pt40} (pos : Copy40 n L u v)
    (clock : meter40 n u v≤(fuel:ℤ))
    (first : WMove n (0,0) q (u+1,v+2) (0,0) (u,v)) :
    Win n (n+1+fuel) (0,0) q (u+1,v+2) := by
  induction fuel generalizing u v q with
  | zero => geo40
  | succ fuel ih =>
    have tailBudget : n+1≤n+1+fuel := Nat.le_add_right _ _
    have spec (F : Pt40) := menu40 (F:=F) big pos
    refine ⟨_,_,first,Or.inr ⟨(u+2,v+3),(spec (u+2,v+3)).mpr (Or.inr (Or.inl rfl))⟩,?_⟩
    intro F reply
    rcases (spec F).mp reply with rfl|rfl|rfl
    · refine ⟨by geo40,?_⟩
      by_cases atTop : v+3=rim40 n
      · exact liftBudget (north40 board big pos atTop (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+1,v+3) (0,0) (u,v+1) := by
          simpa using one40 (n:=n) (u:=u) (v:=v) (x:=u+1) (y:=v+3)
            (c:=0) (d:=1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u) (v:=v+1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)
    · refine ⟨by geo40,?_⟩
      by_cases atTop : v+3=rim40 n
      · exact liftBudget (north40 board big pos atTop (by geo40)) tailBudget
      by_cases atEast : u+2=rim40 n
      · exact liftBudget (east40 board big pos atEast (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+2,v+3) (0,0) (u+1,v+1) :=
          one40 (c:=1) (d:=1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u+1) (v:=v+1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)
    · refine ⟨by geo40,?_⟩
      by_cases atEast : u+2=rim40 n
      · exact liftBudget (east40 board big pos atEast (by geo40)) tailBudget
      · have mv : WMove n (0,0) (u,v) (u+2,v+1) (0,0) (u+1,v-1) := by
          simpa [sub_eq_add_neg] using one40 (n:=n) (u:=u) (v:=v) (x:=u+2) (y:=v+1)
            (c:=1) (d:= -1) (by decide) (by geo40) (by geo40) (by geo40)
        have next := ih (u:=u+1) (v:=v-1) (by geo40) (by geo40)
          (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
        convert next using 1 <;> (simp [Prod.ext_iff] <;> omega)

theorem firstCopy40 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    WMove n (0,0) (1,0) (L+1,L+1) (0,0) (L,L-1) := by
  refine Or.inr ⟨rfl,by geo40,by geo40,by geo40,(1,1),by decide,(L-1).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff] <;> omega
  · intro j lo hi stop
    simp [Prod.ext_iff] at stop
    omega

theorem rootWinL40 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    Win n (5*L-3).toNat (0,0) (1,0) (L+1,L+1) := by
  have mv := firstCopy40 board big
  have win := copyWins40 board big (3*L-5).toNat (u:=L) (v:=L-1)
    (by geo40) (by geo40) (by convert mv using 1 <;> (simp [Prod.ext_iff] <;> omega))
  have ek : n+1+(3*L-5).toNat=(5*L-3).toNat := by omega
  have ep : ((L+1),(L-1)+2)=(L+1,L+1) := by
    apply Prod.ext <;> dsimp <;> omega
  simpa only [ek,ep] using win

/-- A finite forced-mate witness under the original Win rules.
No minimax optimality is asserted for this upper bound. -/
theorem rootWin40 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    Win n (5*(n/2)-3) (0,0) (1,0) (fixedBlack39 n) := by
  have w := rootWinL40 (n:=n) (L:=((n/2:ℕ):ℤ)) (by omega) (by omega)
  convert w using 1 <;> omega

#check rootWin40
#print axioms copyWins40
#print axioms rootWin40
end OMA.S_oeis_a225551.SolLower40
