import L56Quota

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
open private queenChanges55 from L55Chase
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

local macro "geo56" : tactic =>
  `(tactic| (simp [chaseW55,chaseB55,sb52,loc45,Upper56,ClearRank56,excess56,DefenseLine,KAdj,
    LiftBand56,Tall55,OnBoard,Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

private theorem liftVariant56 {n g : ℕ} {L c z d : ℤ} {U : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (d0 : 0≤d) (d1 : d≤1)
    (rank : ClearRank56 L g U) (band : LiftBand56 z)
    (extra : d=1 → Tall55 z) :
    BMove n U (sb52 L g (c+1,z)) (sb52 L g (c,-1)) (sb52 L g (c-d,0)) := by
  have e : d=0 ∨ d=1 := by omega
  rcases e with z0|z1
  · subst d
    simpa only [sub_zero] using liftAfterKing56 bd wide xmin xmax rank band
  · subst d
    have tall := extra rfl
    exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (by geo56))⟩

/-- Reuse the certified queen-only retreat until the last seal.
The low answer does not depend on the first King move; only
the recovery is applied after seeing that King move. -/
theorem rootLastSealLift56 (l g t : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l)
    (room : t+2≤l-g) (time : t≤2*(l-g)-14)
    {q0 old : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q0)
    (path : FileChase55 (2*l+1) (l:ℤ) g (sb52 (l:ℤ) g q0) t old)
    {z d : ℤ} (d0 : 0≤d) (d1 : d≤1) (band : LiftBand56 z) (extra : d=1 → Tall55 z)
    {U : P45} :
    let L : ℤ := l
    let n := 2*l+1
    let c := -(t:ℤ)-1
    let W := chaseW55 L g
    let Q := sb52 L g (c+1,z)
    let low := sb52 L g (c,-1)
    let F := sb52 L g (c-d,0)
    let k := 2*(l-g)-14-t
    WMove n W old (chaseB55 L g t) W Q →
    U≠W → WMove n W Q low U Q →
    BMove n W Q (chaseB55 L g t) low ∧ BMove n U Q low F ∧
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+5) (8+t) U Q F ∧
    Start n U Q F ∧
    (((l+g+5:ℕ):ℤ)+(8:ℤ)+(t:ℤ)+(k:ℤ)=3*L-(g:ℤ)-1) := by
  dsimp only
  intro last diff step
  let L : ℤ := l
  let c : ℤ := -(t:ℤ)-1
  let Q := sb52 L g (c+1,z)
  let W := chaseW55 L g
  have bd : ((2*l+1:ℕ):ℤ)=2*L+1 := by dsimp [L]
  have wi : (g:ℤ)+10≤L := by dsimp [L];omega
  have lo : -(L-(g:ℤ))≤c := by dsimp [L,c];omega
  have hi : c≤ -1 := by dsimp [c];omega
  have high : Upper56 L g W := by dsimp [W];geo56
  obtain ⟨root,st⟩ := rootSealing55 l g t even pos wide (by omega) card path
  have rewriteB : chaseB55 L g t=sb52 L g (c+1,0) := by dsimp [c];geo56
  have lowR : BMove (2*l+1) W Q (chaseB55 L g t) (sb52 L g (c,-1)) := by
    rw [rewriteB]
    exact lowerSeat56 bd wi lo hi high band
  have nc : sb52 L g (c,-1)≠Q := by dsimp [Q];geo56
  have diffQ : Q≠old := by
    rcases last with king|queen
    · exact (king.2.2.1.1 rfl).elim
    · exact queenChanges55 queen.2.2.2.2
  have rank := switchRank56 high diff step
  have upR := liftVariant56 bd wi lo hi d0 d1 rank band extra
  have nc2 : sb52 L g (c-d,0)≠Q := by dsimp [Q];geo56
  have a := (root.queen last diffQ lowR nc).king step upR nc2
  have j : l+g+4+1=l+g+5 := by omega
  have qn : 7+t+1=8+t := by omega
  rw [j,qn] at a
  exact ⟨lowR,upR,a,stepStart (stepStart st last lowR nc) step upR nc2,by omega⟩

/-- The actual high King switches satisfying the two budget
interfaces have a no-short-mate root certificate, independent
of the tested widths. The cold samples with surplus above
this interface are not claimed by this theorem. -/
theorem afterRootLiftHigh56 {l g t : ℕ} {U : P45} {z d : ℤ}
    (wide : g+10≤l) (room : t+2≤l-g)
    (d0 : 0≤d) (d1 : d≤1)
    (clk : ((2*(l-g)-14-t:ℕ):ℤ)≤(l:ℤ)-(g:ℤ)-3) :
    let L : ℤ := l
    let n := 2*l+1
    let c := -(t:ℤ)-1
    let k := 2*(l-g)-14-t
    let Q := sb52 L g (c+1,z)
    let F := sb52 L g (c-d,0)
    WMove n (chaseW55 L g) Q (sb52 L g (c,-1)) U Q →
    U≠chaseW55 L g → Upper56 L g U →
    ((d=1 ∧ z=3) ∨ (d=0 ∧ z=2 ∧ (sb52 L g (c+2,0)).1≤U.1)) →
    Start n U Q F →
    ¬Win n k U Q F := by
  dsimp only
  intro m diff high geom st
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have wi : (g:ℤ)+10≤(l:ℤ) := by omega
  have hop := (kingAhead53 m diff).2.1
  have west : ((2*(l-g)-14-t:ℕ):ℤ)+1<sideDist42 (2*l+1) .west U := by geo56
  rcases geom with ⟨dx,zx⟩|⟨dx,zx,gap⟩
  · subst d
    subst z
    have shift : (-((t:ℤ))-1-1)+2=-(t:ℤ)-1+1 := by omega
    have ns : Start (2*l+1) U (sb52 (l:ℤ) g ((-(t:ℤ)-1-1)+2,3)) (sb52 (l:ℤ) g (-(t:ℤ)-1-1,0)) := by
      simpa only [shift] using st
    have v := highThree56 (c:=-(t:ℤ)-1-1) bd wi (by omega) (by omega) clk high west ns
    simpa only [shift] using v
  · subst d
    subst z
    have ns : Start (2*l+1) U (sb52 (l:ℤ) g (-(t:ℤ)-1+1,2)) (sb52 (l:ℤ) g (-(t:ℤ)-1,0)) := by
      simpa only [sub_zero] using st
    have v := highTwo56 (c:=-(t:ℤ)-1) bd wi (by omega) (by omega) clk high gap west ns
    simpa only [sub_zero] using v

#print axioms rootLastSealLift56
#print axioms afterRootLiftHigh56
end OMA.S_oeis_a225551.SolLower56

