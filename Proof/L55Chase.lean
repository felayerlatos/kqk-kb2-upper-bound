import L55West

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

def chaseW55 (L : ℤ) (g : ℕ) : P45 := sb52 L g (-1,3)
def chaseB55 (L : ℤ) (g : ℕ) (t : ℕ) : P45 := sb52 L g (-(t:ℤ),0)

local macro "geo55" : tactic =>
  `(tactic| (simp [chaseW55,chaseB55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
     abs_le,sideDist42,Eligible42] at * <;> omega))

/-- All legal far queen placements on a currently occupied
file, while the White King stays put. This is a class of
White moves, not one chosen sequence of queen heights. -/
inductive FileChase55 (n : ℕ) (L : ℤ) (g : ℕ) (q0 : P45) : ℕ → P45 → Prop
  | nil : FileChase55 n L g q0 0 q0
  | chaseStep {t old z} : FileChase55 n L g q0 t old → AboveOrBelow55 z →
      WMove n (chaseW55 L g) old (chaseB55 L g t) (chaseW55 L g) (sb52 L g (-(t:ℤ),z)) →
      FileChase55 n L g q0 (t+1) (sb52 L g (-(t:ℤ),z))

theorem addSeal55 {n g t : ℕ} {L : ℤ} {q0 old Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (room : (t:ℤ)≤L-(g:ℤ))
    (path : FileChase55 n L g q0 t old)
    (m : WMove n (chaseW55 L g) old (chaseB55 L g t) (chaseW55 L g) Q)
    (a : DefenseLine Q (chaseB55 L g t))
    (b : DefenseLine Q (sb52 L g (-(t:ℤ),1))) :
    BMove n (chaseW55 L g) Q (chaseB55 L g t) Q ∨
      (BMove n (chaseW55 L g) Q (chaseB55 L g t) (chaseB55 L g (t+1)) ∧
        FileChase55 n L g q0 (t+1) Q) := by
  rcases m with king|queen
  · exact (king.2.2.1.1 rfl).elim
  rcases answerTwin55 bd wide (by omega : -(L-(g:ℤ))≤ -(t:ℤ)) (by omega : -(t:ℤ)≤0)
      queen.2.1 queen.2.2.2.1 a b with cap|⟨z,q,band,rep⟩
  · exact Or.inl cap
  · right
    have step : (-(t:ℤ)-1, (0:ℤ))=(-((t+1:ℕ):ℤ),0) := by
      apply Prod.ext <;> omega
    unfold chaseB55
    rw [←step]
    refine ⟨rep,?_⟩
    rw [q] at queen ⊢
    exact path.chaseStep band (Or.inr queen)

private theorem queenChanges55 {blk : P45 → Prop} {q Q : P45} (r : Reach blk q Q) : Q≠q := by
  obtain ⟨d,hd,k,hk,e,_⟩ := r
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at e ⊢ <;> omega

theorem chaseActual55 {n g j a t : ℕ} {L : ℤ} {q0 q A Q C : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L) (room : (t:ℤ)≤L-(g:ℤ))
    (line : RootLine38 n A Q C j a (chaseW55 L g) q0 (chaseB55 L g 0))
    (st : Start n (chaseW55 L g) q0 (chaseB55 L g 0))
    (path : FileChase55 n L g q0 t q) :
    RootLine38 n A Q C j (a+t) (chaseW55 L g) q (chaseB55 L g t) ∧
    Start n (chaseW55 L g) q (chaseB55 L g t) := by
  induction path with
  | nil => exact ⟨line,st⟩
  | @chaseStep t old z prev band m ih =>
    obtain ⟨pl,ps⟩ := ih (by omega)
    obtain ⟨rep,nc,_,_,_⟩ := westSeats55 bd wide
      (by omega : -(L-(g:ℤ))≤ -(t:ℤ)) (by omega : -(t:ℤ)≤0)
      (h:=0) (by decide) (by decide) band
    have step : chaseB55 L g (t+1)=sb52 L g (-(t:ℤ)-1,0) := by geo55
    have diff : sb52 L g (-(t:ℤ),z)≠old := by
      rcases m with king|qm
      · exact (king.2.2.1.1 rfl).elim
      · exact queenChanges55 qm.2.2.2.2
    rw [step]
    exact ⟨pl.queen m diff rep nc,stepStart ps m rep nc⟩

theorem rootSealing55 (l g t : ℕ) (even : l%2=0) (pos : 1≤g)
    (wide : g+10≤l) (room : t≤l-g) {q0 q : P45}
    (card : RailCard54 ((l:ℤ)-(g:ℤ)) q0)
    (path : FileChase55 (2*l+1) (l:ℤ) g (sb52 (l:ℤ) g q0) t q) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+g+4) (7+t)
      (chaseW55 (l:ℤ) g) q (chaseB55 (l:ℤ) g t) ∧
    Start (2*l+1) (chaseW55 (l:ℤ) g) q (chaseB55 (l:ℤ) g t) := by
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  obtain ⟨root,st,_⟩ := rootHighRail54 l g even pos (by omega) card 0
  dsimp [phase54] at root st
  exact chaseActual55 bd (by omega) (by omega) root st path

/-- By this many re-sealings the raw South distance uses the
whole clock. West cannot be a substitute: the White King
has not approached it while spending all these queen moves. -/
theorem chaseDepth55 {n g k t : ℕ} {L : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (clk : (k:ℤ)≤L-(g:ℤ)-5)
    (st : Start n (chaseW55 L g) q (chaseB55 L g t)) :
    ¬Win n k (chaseW55 L g) q (chaseB55 L g t) := by
  intro win
  obtain ⟨a,can⟩ := hasFace52 (by omega : 2≤n) st win
  obtain ⟨bx,wx⟩ := can.1
  cases a <;> geo55

theorem rootSealDepth55 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l)
    {q0 q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q0)
    (path : FileChase55 (2*l+1) (l:ℤ) g (sb52 (l:ℤ) g q0) (l-g-7) q) :
    let L : ℤ := l
    let t := l-g-7
    let k := l-g-5
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+4) (7+t)
      (chaseW55 L g) q (chaseB55 L g t) ∧
    (((l+g+4:ℕ):ℤ)+7+(t:ℤ)+(k:ℤ)=3*L-(g:ℤ)-1) ∧
    ¬Win (2*l+1) k (chaseW55 L g) q (chaseB55 L g t) := by
  dsimp only
  obtain ⟨root,st⟩ := rootSealing55 l g (l-g-7) even pos wide (by omega) card path
  exact ⟨root,by omega,chaseDepth55 (by omega) (by omega) (by omega) st⟩

#print axioms addSeal55
#print axioms chaseActual55
#print axioms rootSealDepth55
end OMA.S_oeis_a225551.SolLower55
