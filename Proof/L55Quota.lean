import L55Chase

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
open private sealSouth52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

def Tall55 (z : ℤ) : Prop := z≤ -3 ∨ 3≤z

local macro "geo55" : tactic =>
  `(tactic| (simp [chaseW55,chaseB55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem lineSouth55 {n g j : ℕ} {L c z : ℤ} {w : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (tall : Tall55 z) (eqj : (j:ℤ)=L-(g:ℤ)-5)
    (d : sideDist42 n .south w=(j:ℤ)+2)
    (st : Start n w (sb52 L g (c+1,z)) (sb52 L g (c-1,0)))
    (only : SoleSouth52 n (j+1) w (sb52 L g (c+1,z)) (sb52 L g (c-1,0))) :
    ¬Win n (j+1) w (sb52 L g (c+1,z)) (sb52 L g (c-1,0)) := by
  have nn : 2≤n := by omega
  apply tightSouth53 nn st only d (by simp [Edge,sb52,loc45];omega)
  intro U m y
  obtain ⟨_,_,_,sep⟩ := kingAhead53 m (by intro e;rw [e] at y;omega)
  unfold Tall55 at tall
  by_cases left : U.1≤(sb52 L g (c-3,1)).1
  · have r : BMove n U (sb52 L g (c+1,z)) (sb52 L g (c-1,0)) (sb52 L g (c,1)) :=
      ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩
    exact southCut53 nn st only m r (Or.inl (by geo55))
  have right : (sb52 L g (c+1,1)).1≤U.1 := by geo55
  by_cases ray : ¬DefenseLine (sb52 L g (c+1,z)) (sb52 L g (c-1,1))
  · have rep : BMove n U (sb52 L g (c+1,z)) (sb52 L g (c-1,0)) (sb52 L g (c-1,1)) :=
      ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked ray)⟩
    exact southCut53 nn st only m rep (Or.inl (by geo55))
  have rep : BMove n U (sb52 L g (c+1,z)) (sb52 L g (c-1,0)) (sb52 L g (c-2,1)) :=
    ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩
  exact southCut53 nn st only m rep (Or.inl (by geo55))

/-- Whichever west file was selected, a tall queen offset
and the actual South preparation deadline close every
subsequent White move. The geometrically possible West
attack is excluded using White's still-unmoved high King. -/
theorem westQuota55 {n g k : ℕ} {L c z : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (tall : Tall55 z) (clk : (k:ℤ)≤L-(g:ℤ)-3)
    (st : Start n (chaseW55 L g) (sb52 L g (c+1,z)) (sb52 L g (c,0))) :
    ¬Win n k (chaseW55 L g) (sb52 L g (c+1,z)) (sb52 L g (c,0)) := by
  have nn : 2≤n := by omega
  have only : SoleSouth52 n k (chaseW55 L g) (sb52 L g (c+1,z)) (sb52 L g (c,0)) := by
    intro a can
    obtain ⟨d,w⟩ := can.1
    cases a with
    | south => rfl
    | east | west | north => exfalso;geo55
  by_cases late : (k:ℤ)+1<sideDist42 n .south (chaseW55 L g)
  · exact sealSouth52 nn st only (Or.inr late)
  have eqk : (k:ℤ)=L-(g:ℤ)-3 := by geo55
  let j := k-2
  have k2 : k=j+2 := by dsimp [j];omega
  have eqj : (j:ℤ)=L-(g:ℤ)-5 := by dsimp [j];omega
  rw [k2] at only ⊢
  apply tightSouth53 (k:=j+1) nn st only (by geo55) (by simp [Edge,sb52,loc45];omega)
  intro U m d
  unfold Tall55 at tall
  have rep : BMove n U (sb52 L g (c+1,z)) (sb52 L g (c,0)) (sb52 L g (c-1,0)) :=
    ⟨by geo55,by geo55,by geo55,by geo55,Or.inr (centre_not_attacked (by geo55))⟩
  exact southTail53 st only m rep (lineSouth55 bd wide xmin xmax tall eqj (by omega))

theorem rootSealQuota55 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l)
    {q0 : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q0) {z : ℤ} (tall : Tall55 z)
    (path : FileChase55 (2*l+1) (l:ℤ) g (sb52 (l:ℤ) g q0) (l-g-9)
      (sb52 (l:ℤ) g (1-((l-g-9:ℕ):ℤ),z))) :
    let L : ℤ := l
    let t := l-g-9
    let k := l-g-3
    let Q := sb52 L g (1-(t:ℤ),z)
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+4) (7+t)
      (chaseW55 L g) Q (chaseB55 L g t) ∧
    (((l+g+4:ℕ):ℤ)+7+(t:ℤ)+(k:ℤ)=3*L-(g:ℤ)-1) ∧
    ¬Win (2*l+1) k (chaseW55 L g) Q (chaseB55 L g t) := by
  dsimp only
  obtain ⟨root,st⟩ := rootSealing55 l g (l-g-9) even pos wide (by omega) card path
  refine ⟨root,by omega,?_⟩
  have e : (1-((l-g-9:ℕ):ℤ),z)=(-((l-g-9:ℕ):ℤ)+1,z) := by apply Prod.ext <;> omega
  rw [e] at st ⊢
  exact westQuota55 (by omega) (by omega) (by omega) (by omega) tall (by omega) st

#print axioms westQuota55
#print axioms rootSealQuota55
end OMA.S_oeis_a225551.SolLower55
