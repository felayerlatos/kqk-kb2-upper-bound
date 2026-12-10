import L54Entry

namespace OMA.S_oeis_a225551.SolLower54
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

local macro "geo54" : tactic =>
  `(tactic| (simp [sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

def phase54 (j : ℕ) : ℤ := if j%2=0 then 1 else 0

theorem phaseRange54 (j : ℕ) : 0≤phase54 j ∧ phase54 j≤1 := by
  unfold phase54
  split <;> omega

theorem phaseNext54 (j : ℕ) : phase54 (j+1)=1-phase54 j := by
  unfold phase54
  split <;> split <;> omega

private theorem newQueen54 {blk : P45 → Prop} {q Q : P45} (r : Reach blk q Q) : Q≠q := by
  obtain ⟨d,hd,k,hk,e,_⟩ := r
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at e ⊢ <;> omega

/-- A legal neutral reply extends the actual named history, even
if White moved the queen to another square keeping the clearances. -/
theorem appendNeutral54 {n g j z : ℕ} {L h : ℤ} {A P C w q U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+9≤L)
    (h0 : 0≤h) (h1 : h≤1)
    (root : RootLine38 n A P C j z w q (sb52 L g (0,h)))
    (m : WMove n w q (sb52 L g (0,h)) U Q)
    (clr : RailClear54 L g Q) (guard : RailGuard54 L g U) :
    ∃ J Z, J+Z=j+z+1 ∧ RootLine38 n A P C J Z U Q (sb52 L g (0,1-h)) := by
  obtain ⟨r,nc⟩ := neutralRail54 bd wide h0 h1 clr guard
  rcases m with king|queen
  · have eq := king.1
    subst Q
    exact ⟨j+1,z,by omega,root.king (Or.inl king) r nc⟩
  · have eq := queen.1
    subst U
    exact ⟨j,z+1,by omega,root.queen (Or.inr queen) (newQueen54 queen.2.2.2.2) r nc⟩

/-- Canonical witness: White alternates two west squares while
Black alternates two file squares. Useful for checking
that the delayed guard is a real root-clock instance. -/
theorem rootWaitRail54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) (j : ℕ) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+g+3+j) 7
      (sb52 (l:ℤ) g (-2,3-phase54 j)) (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,phase54 j)) := by
  induction j with
  | zero => simpa [phase54] using rootRailCard54 l g even pos wide card
  | succ j ih =>
    have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
    have ⟨lo,hi⟩ := phaseRange54 j
    let h := phase54 j
    have h0 : 0≤h := lo
    have h1 : h≤1 := hi
    have qq : q.1= -1 := by rcases card with a|a|a <;> rw [a]
    have m : WMove (2*l+1) (sb52 (l:ℤ) g (-2,3-h)) (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,h))
        (sb52 (l:ℤ) g (-2,3-(1-h))) (sb52 (l:ℤ) g q) :=
      Or.inl ⟨rfl,by geo54,by geo54,by geo54,by geo54,by geo54⟩
    have clr := (cardClear54 (L:=(l:ℤ)) (g:=g) (by omega) card).1
    have guard : RailGuard54 (l:ℤ) g (sb52 (l:ℤ) g (-2,3-(1-h))) := Or.inl (by geo54)
    obtain ⟨r,nc⟩ := neutralRail54 bd (by omega) h0 h1 clr guard
    have next := ih.king m r nc
    rw [phaseNext54]
    exact next

theorem rootHighRail54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) (j : ℕ) :
    let L : ℤ := l
    let n := 2*l+1
    let W := sb52 L g (-1,3)
    let Q := sb52 L g q
    let B := sb52 L g (0,1-phase54 j)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+4+j) 7 W Q B ∧
    Start n W Q B ∧
    ∀ k : ℕ, (k:ℤ)≤L-(g:ℤ)-3 → ¬Win n k W Q B := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have wid : (g:ℤ)+9≤(l:ℤ) := by omega
  have ⟨lo,hi⟩ := phaseRange54 j
  let h := phase54 j
  have h0 : 0≤h := lo
  have h1 : h≤1 := hi
  have qp : q.1= -1 ∧ q.2≠3 := by rcases card with t|t|t <;> rw [t] <;> geo54
  have m : WMove (2*l+1) (sb52 (l:ℤ) g (-2,3-h)) (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,h))
      (sb52 (l:ℤ) g (-1,3)) (sb52 (l:ℤ) g q) :=
    Or.inl ⟨rfl,by geo54,by geo54,by geo54,by geo54,by geo54⟩
  obtain ⟨clr,hclr⟩ := cardClear54 wid card
  have guard : RailGuard54 (l:ℤ) g (sb52 (l:ℤ) g (-1,3)) := Or.inr (Or.inr (Or.inr le_rfl))
  obtain ⟨r,nc⟩ := neutralRail54 bd wid h0 h1 clr guard
  have root := (rootWaitRail54 l g even pos wide card j).king m r nc
  have shift : l+g+3+j+1=l+g+4+j := by omega
  have atQ : OnBoard (2*l+1) (sb52 (l:ℤ) g q) := by rcases card with e|e|e <;> rw [e] <;> geo54
  have off : ¬DefenseLine (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,1-h)) := by
    have parity : 1-h=0 ∨ 1-h=1 := by omega
    rcases parity with e|e
    · rw [e];exact clr.1
    · rw [e];exact clr.2
  have st : Start (2*l+1) (sb52 (l:ℤ) g (-1,3)) (sb52 (l:ℤ) g q) (sb52 (l:ℤ) g (0,1-h)) :=
    ⟨by geo54,atQ,r.1,by geo54,nc.symm,by geo54,by geo54,centre_not_attacked off⟩
  refine ⟨by simpa only [shift] using root,st,?_⟩
  intro k shorter
  exact relayHigh54 bd wid (by omega) (by omega) shorter le_rfl hclr st

/-- Spending r-9 neutral rounds after the first queen card
leaves exactly the true East distance upon the high king step.
Even and odd phases use the same closed interface. -/
theorem rootTimedRelay54 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+9≤l)
    {q : P45} (card : RailCard54 ((l:ℤ)-(g:ℤ)) q) :
    let L : ℤ := l
    let n := 2*l+1
    let j := l-g-9
    let k := l-g-3
    let W := sb52 L g (-1,3)
    let Q := sb52 L g q
    let B := sb52 L g (0,1-phase54 j)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+4+j) 7 W Q B ∧
    (((l+g+4+j:ℕ):ℤ)+7+(k:ℤ)=3*L-(g:ℤ)-1) ∧ ¬Win n k W Q B := by
  dsimp only
  obtain ⟨root,_,tail⟩ := rootHighRail54 l g even pos wide card (l-g-9)
  exact ⟨root,by omega,tail _ (by omega)⟩

#print axioms appendNeutral54
#print axioms rootWaitRail54
#print axioms rootHighRail54
#print axioms rootTimedRelay54
end OMA.S_oeis_a225551.SolLower54
