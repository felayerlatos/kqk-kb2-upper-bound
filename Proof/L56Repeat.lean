import L56Canon

namespace OMA.S_oeis_a225551.SolLower56
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55
open private sbLine52 from L52Break
open private queenChanges55 from L55Chase
open private sameFile52 from L52Face
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1050000

def SealAir56 (L : ℤ) (g : ℕ) (c : ℤ) (w : P45) : Prop :=
  Upper56 L g w ∨ w.1≤(sb52 L g (c-3,0)).1 ∨ (sb52 L g (c+3,0)).1≤w.1

def RepeatTrap56 (c : ℤ) (q : P45) : Prop :=
  q=(c,1) ∨ q=(c+1,-2) ∨ q=(c+3,0)

local macro "geo56" : tactic =>
  `(tactic| (simp [chaseW55,sb52,loc45,SealAir56,Upper56,ClearRank56,excess56,DefenseLine,KAdj,OnBoard,
    Prod.ext_iff,abs_le,sideDist42] at * <;> omega))

/-- The rank-zero recovery survives a subsequent queen reseal
if the King still leaves the capture ring clear. Or, on the
far same-file landings, the West branch is available even
without the stronger capture guard. -/
theorem replyToReseal56 {n g : ℕ} {L c k : ℤ} {w Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (rank : ClearRank56 L g w) (air : SealAir56 L g c w)
    (onQ : OnBoard n Q) (notB : Q≠sb52 L g (c,0))
    (a : DefenseLine Q (sb52 L g (c,0))) (b : DefenseLine Q (sb52 L g (c,1))) :
    BMove n w Q (sb52 L g (c,0)) Q ∨
      (BMove n w Q (sb52 L g (c,0)) (sb52 L g (c-1,0)) ∧
        excess56 n .east (k-1) (sb52 L g (c-1,0))=excess56 n .east k (sb52 L g (c,0))-2 ∧
        excess56 n .south (k-1) (sb52 L g (c-1,0))=excess56 n .south k (sb52 L g (c,0))-1) := by
  let q := coord53 L g Q
  have atQ : sb52 L g q=Q := coordPlace53 L g Q
  have ra := (sbLine52 L g q (c,0)).1 (by rw [atQ];exact a)
  have rb := (sbLine52 L g q (c,1)).1 (by rw [atQ];exact b)
  have occ : q≠(c,0) := by intro e;exact notB (by rw [←atQ,e])
  have nd {p : P45} (h : ¬DefenseLine q p) : ¬DefenseLine Q (sb52 L g p) := by
    rw [←atQ,sbLine52]
    exact h
  rcases localBoth55 ra rb with x|close
  · by_cases far : 2≤q.2 ∨ q.2≤-2
    · have of : ¬DefenseLine q (c-1,0) := by geo56
      have rep : BMove n w Q (sb52 L g (c,0)) (sb52 L g (c-1,0)) :=
        ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked (nd of))⟩
      exact Or.inr ⟨rep,by geo56,by geo56⟩
    · rw [←atQ] at onQ ⊢
      exact Or.inl ⟨onQ,by geo56,by geo56,by geo56,Or.inl rfl⟩
  · rw [←atQ] at onQ ⊢
    exact Or.inl ⟨onQ,by geo56,by geo56,by geo56,Or.inl rfl⟩

private theorem tangents56 {c : ℤ} {q : P45}
    (origin : DefenseLine (c+1,2) q)
    (l : DefenseLine q (c-1,0)) (r : DefenseLine q (c+1,0)) :
    RepeatTrap56 c q ∨ q=(c-1,0) ∨ q=(c+1,0) ∨ q=(c+1,2) ∨ q=(c-1,2) := by
  unfold RepeatTrap56
  geo56

private theorem notAcross56 {g : ℕ} {L c : ℤ}
    (r : Reach (fun x=>x=sb52 L g (c,2) ∨ x=sb52 L g (c,0))
      (sb52 L g (c+1,2)) (sb52 L g (c-1,2))) : False := by
  obtain ⟨d,hd,k,lo,e,guard⟩ := r
  have z : d=(-1,0) := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with t|t|t|t|t|t|t|t <;> rw [t] at e ⊢ <;> geo56
  rw [z] at e guard
  have step : k=2 := by geo56
  exact guard 1 (by decide) (by omega) (Or.inl (by geo56))

private theorem hitWest56 (L : ℤ) (g : ℕ) (c : ℤ) :
    Attacked (sb52 L g (c,2)) (sb52 L g (c+1,-2)) (sb52 L g (c-1,0)) := by
  refine ⟨(-1,1),by decide,2,by decide,by geo56,?_⟩
  intro i lo hi clash
  geo56

private theorem nearOne56 {n g : ℕ} {L c : ℤ} {q : P45}
    (m : WMove n (sb52 L g (c,2)) (sb52 L g (c+1,2)) (sb52 L g (c,0)) (sb52 L g (c,2)) q) :
    Reach (fun x=>x=sb52 L g (c,2) ∨ x=sb52 L g (c,0)) (sb52 L g (c+1,2)) q ∧ OnBoard n q := by
  rcases m with a|b
  · exact (a.2.2.1.1 rfl).elim
  · exact ⟨b.2.2.2.2,b.2.1⟩

/-- After the central contact and recovery, the next Queen
switch can force a South debit. These are exactly the three
legal White queen moves which do it, not a search-window list. -/
theorem protectedTriple56 {n g : ℕ} {L c : ℤ} {Q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (m : WMove n (sb52 L g (c,2)) (sb52 L g (c+1,2)) (sb52 L g (c,0)) (sb52 L g (c,2)) Q) :
    (∀ f, BMove n (sb52 L g (c,2)) Q (sb52 L g (c,0)) f → f.2<(sb52 L g (c,0)).2) ↔
      RepeatTrap56 c (coord53 L g Q) := by
  obtain ⟨reach,on⟩ := nearOne56 m
  let q := coord53 L g Q
  have atQ : sb52 L g q=Q := coordPlace53 L g Q
  have origin := (sbLine52 L g (c+1,2) q).1 (by rw [atQ];exact reachLine51 reach)
  constructor
  · intro all
    have west : DefenseLine q (c-1,0) := Classical.byContradiction fun off=>by
      have f := centre_not_attacked (w:=sb52 L g (c,2)) (q:=Q) (b:=sb52 L g (c-1,0))
        (by rw [←atQ,sbLine52];exact off)
      have rep : BMove n (sb52 L g (c,2)) Q (sb52 L g (c,0)) (sb52 L g (c-1,0)) :=
        ⟨by geo56,by geo56,by geo56,by geo56,Or.inr f⟩
      have s := all _ rep
      geo56
    have east : DefenseLine q (c+1,0) := Classical.byContradiction fun off=>by
      have f := centre_not_attacked (w:=sb52 L g (c,2)) (q:=Q) (b:=sb52 L g (c+1,0))
        (by rw [←atQ,sbLine52];exact off)
      have rep : BMove n (sb52 L g (c,2)) Q (sb52 L g (c,0)) (sb52 L g (c+1,0)) :=
        ⟨by geo56,by geo56,by geo56,by geo56,Or.inr f⟩
      have s := all _ rep
      geo56
    rcases tangents56 origin west east with ans|e|e|e|e
    · exact ans
    · have slot : Q=sb52 L g (c-1,0) := atQ.symm.trans (congrArg (sb52 L g) e)
      have rep : BMove n (sb52 L g (c,2)) Q (sb52 L g (c,0)) Q := by
        rw [slot]
        exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inl rfl⟩
      have down := all Q rep
      geo56
    · have slot : Q=sb52 L g (c+1,0) := atQ.symm.trans (congrArg (sb52 L g) e)
      have rep : BMove n (sb52 L g (c,2)) Q (sb52 L g (c,0)) Q := by
        rw [slot]
        exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inl rfl⟩
      have down := all Q rep
      geo56
    · exact (queenChanges55 reach (by rw [←atQ,e])).elim
    · have qp : Q=sb52 L g (c-1,2) := atQ.symm.trans (congrArg (sb52 L g) e)
      exact (notAcross56 (g:=g) (L:=L) (c:=c) (by rw [←qp];exact reach)).elim
  · intro ans f rep
    have hop := rep.2.1
    have sep := rep.2.2.2.1
    by_contra! no
    have y : f.2=(sb52 L g (c,0)).2 := by
      by_contra! high
      exact sep (by geo56)
    have x : f=sb52 L g (c-1,0) ∨ f=sb52 L g (c+1,0) := by geo56
    rcases ans with e|e|e
    · have pos : Q=sb52 L g (c,1) := atQ.symm.trans (congrArg (sb52 L g) e)
      have ne : f≠Q := by geo56
      have hit : Attacked (sb52 L g (c,2)) Q f := by
        rw [pos]
        rcases x with h|h <;> rw [h] <;> exact nearQueen46 (by geo56)
      exact (rep.2.2.2.2.resolve_left ne) hit
    · have pos : Q=sb52 L g (c+1,-2) := atQ.symm.trans (congrArg (sb52 L g) e)
      have ne : f≠Q := by geo56
      have hit : Attacked (sb52 L g (c,2)) Q f := by
        rw [pos]
        rcases x with h|h <;> rw [h]
        · exact hitWest56 L g c
        · exact sameFile52 (by geo56) (by geo56) (by geo56)
      exact (rep.2.2.2.2.resolve_left ne) hit
    · have pos : Q=sb52 L g (c+3,0) := atQ.symm.trans (congrArg (sb52 L g) e)
      have ne : f≠Q := by rcases x with h|h <;> geo56
      exact (rep.2.2.2.2.resolve_left ne) (sameRow49 ne.symm (by geo56) (by geo56))

/-- The three obstructions are actual legal queen moves on
the contact geometry, not spurious ray intersections. A
west-down reply remains legal for all three. -/
theorem tripleActual56 {n g : ℕ} {L c : ℤ} {q : P45}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (xmin : -(L-(g:ℤ))≤c) (xmax : c≤ -1)
    (trap : RepeatTrap56 c q) :
    let W := sb52 L g (c,2)
    let B := sb52 L g (c,0)
    let Q := sb52 L g q
    WMove n W (sb52 L g (c+1,2)) B W Q ∧
    BMove n W Q B (sb52 L g (c-1,-1)) := by
  dsimp only
  refine ⟨?_,?_⟩
  · rcases trap with a|a|a <;> subst q
    · right
      refine ⟨rfl,by geo56,by geo56,by geo56,(-1,-1),by decide,1,by decide,by geo56,?_⟩
      intro i lo hi eq
      omega
    · right
      refine ⟨rfl,by geo56,by geo56,by geo56,(0,-1),by decide,4,by decide,by geo56,?_⟩
      intro i lo hi eq
      rcases eq with e|e <;> geo56
    · right
      refine ⟨rfl,by geo56,by geo56,by geo56,(1,-1),by decide,2,by decide,by geo56,?_⟩
      intro i lo hi eq
      rcases eq with e|e <;> geo56
  · have off : ¬DefenseLine (sb52 L g q) (sb52 L g (c-1,-1)) := by
      rcases trap with a|a|a <;> rw [a] <;> geo56
    exact ⟨by geo56,by geo56,by geo56,by geo56,Or.inr (centre_not_attacked off)⟩

#print axioms tripleActual56

#print axioms replyToReseal56
#print axioms protectedTriple56
end OMA.S_oeis_a225551.SolLower56

