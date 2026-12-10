import L56Repeat

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
open private sealSouth52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

local macro "geo56" : tactic =>
  `(tactic| (simp [chaseW55,sb52,loc45,Upper56,ClearRank56,excess56,DefenseLine,KAdj,OnBoard,
    Prod.ext_iff,abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem mixedOnlySouth56 {n g k : ℕ} {L c : ℤ} {w q : P45}
    (bd : (n:ℤ)=2*L+1) (_wide : (g:ℤ)+10≤L)
    (xmax : c≤ -1) (clk : (k:ℤ)≤L-(g:ℤ)-3)
    (west : (k:ℤ)+1<sideDist42 n .west w) :
    SoleSouth52 n k w q (sb52 L g (c,0)) := by
  intro a h
  obtain ⟨b,u⟩ := h.1
  cases a with
  | south => rfl
  | east | west | north => exfalso;geo56

/-- The single centered King step blocks both forward diagonals.
A flat east transfer leaves the King exactly one useful South
reply, and the next black step gets the missing north rank. -/
private theorem centerAfterThree56 {n g j : ℕ} {L c : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (budget : (j:ℤ)=L-(g:ℤ)-5)
    (st : Start n (sb52 L g (c,2)) (sb52 L g (c+2,3)) (sb52 L g (c+1,0)))
    (only : SoleSouth52 n (j+1) (sb52 L g (c,2)) (sb52 L g (c+2,3)) (sb52 L g (c+1,0))) :
    ¬Win n (j+1) (sb52 L g (c,2)) (sb52 L g (c+2,3)) (sb52 L g (c+1,0)) := by
  have nn : 2≤n := by omega
  apply tightSouth53 nn st only (by geo56) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  obtain ⟨_,hop,_,sep⟩ := kingAhead53 m (by intro e;rw [e] at d;geo56)
  have x : U.1=(sb52 L g (c-1,1)).1 := by geo56
  have rep : BMove n U (sb52 L g (c+2,3)) (sb52 L g (c+1,0)) (sb52 L g (c+1,1)) :=
    ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩
  exact southCut53 nn st only m rep (Or.inl (by geo56))

/-- A quota finish for the post-switch horizontal shape
(queen two files to the East at relative rank 3). The proof
covers the next Queen as well as all next King moves. -/
theorem highThree56 {n g k : ℕ} {L c : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (clk : (k:ℤ)≤L-(g:ℤ)-3) (high : Upper56 L g w)
    (west : (k:ℤ)+1<sideDist42 n .west w)
    (st : Start n w (sb52 L g (c+2,3)) (sb52 L g (c,0))) :
    ¬Win n k w (sb52 L g (c+2,3)) (sb52 L g (c,0)) := by
  have nn : 2≤n := by omega
  have only := mixedOnlySouth56 (c:=c) (q:=sb52 L g (c+2,3)) bd wide xmax clk west
  by_cases late : (k:ℤ)+1<sideDist42 n .south w
  · exact sealSouth52 nn st only (Or.inr late)
  have eqk : (k:ℤ)=L-(g:ℤ)-3 := by geo56
  let j := k-2
  have e : k=j+2 := by dsimp [j];omega
  have eqj : (j:ℤ)=L-(g:ℤ)-5 := by dsimp [j];omega
  rw [e] at only ⊢
  apply tightSouth53 (k:=j+1) nn st only (by geo56) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  have y : sideDist42 n .south U=(j:ℤ)+2 := by omega
  by_cases right : (sb52 L g (c+1,2)).1≤U.1
  · have rep : BMove n U (sb52 L g (c+2,3)) (sb52 L g (c,0)) (sb52 L g (c-1,1)) :=
      ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩
    exact southCut53 nn st only m rep (Or.inl (by geo56))
  by_cases left : U.1≤(sb52 L g (c-1,2)).1
  · have rep : BMove n U (sb52 L g (c+2,3)) (sb52 L g (c,0)) (sb52 L g (c+1,1)) :=
      ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩
    exact southCut53 nn st only m rep (Or.inl (by geo56))
  have u : U=sb52 L g (c,2) := by geo56
  rw [u] at m ⊢
  have rep : BMove n (sb52 L g (c,2)) (sb52 L g (c+2,3)) (sb52 L g (c,0)) (sb52 L g (c+1,0)) :=
    ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩
  exact southTail53 st only m rep (centerAfterThree56 bd wide xmin xmax eqj)

/-- The second-seal shape needs one more geometric input:
the King remains high and at least two files to the East
of the recovered seat. There is then a single northwest
answer to any on-schedule South approach. -/
theorem highTwo56 {n g k : ℕ} {L c : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (clk : (k:ℤ)≤L-(g:ℤ)-3) (high : Upper56 L g w)
    (gap : (sb52 L g (c+2,0)).1≤w.1) (west : (k:ℤ)+1<sideDist42 n .west w)
    (st : Start n w (sb52 L g (c+1,2)) (sb52 L g (c,0))) :
    ¬Win n k w (sb52 L g (c+1,2)) (sb52 L g (c,0)) := by
  have nn : 2≤n := by omega
  have only := mixedOnlySouth56 (c:=c) (q:=sb52 L g (c+1,2)) bd wide xmax clk west
  by_cases late : (k:ℤ)+1<sideDist42 n .south w
  · exact sealSouth52 nn st only (Or.inr late)
  have eqk : (k:ℤ)=L-(g:ℤ)-3 := by geo56
  let j := k-1
  have e : k=j+1 := by dsimp [j];omega
  have eqj : (j:ℤ)=L-(g:ℤ)-4 := by dsimp [j];omega
  rw [e] at only ⊢
  apply tightSouth53 nn st only (by geo56) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  obtain ⟨_,hop,_,_⟩ := kingAhead53 m (by intro o;rw [o] at d;geo56)
  have rep : BMove n U (sb52 L g (c+1,2)) (sb52 L g (c,0)) (sb52 L g (c-1,1)) :=
    ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩
  exact southCut53 nn st only m rep (Or.inl (by geo56))

#print axioms highThree56
#print axioms highTwo56
end OMA.S_oeis_a225551.SolLower56

