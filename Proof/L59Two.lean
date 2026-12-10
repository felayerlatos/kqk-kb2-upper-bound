import L59Ray

namespace OMA.S_oeis_a225551.SolLower59
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57 SolLower58
open private sameRow49 from L49Gate
open private sameFile52 from L52Face
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1250000

local macro "geo59" : tactic =>
  `(tactic| (simp [sb52,loc45,OnBoard,KAdj,DefenseLine,Edge,sideDist42,Face52,Eligible42,
    Prod.ext_iff,abs_le,spread,max_le_iff] at * <;> omega))

/-- A depth-two classification. The White preparation can
be a King move or a Queen move. Every Black reply must be
checked for a White win, with capture and stalemate kept
out of the win condition. -/
theorem twoMate59 {n : ℕ} {w q b : P45} (nn : 2≤n) (st : Start n w q b) :
    Win n 2 w q b ↔ ∃ U Q, WMove n w q b U Q ∧
      (MatePlaced59 n U Q b ∨
      ((∃ f, BMove n U Q b f) ∧
        ∀ f, BMove n U Q b f → f≠Q ∧ ∃ R, WMove n U Q f U R ∧ MatePlaced59 n U R f)) := by
  constructor
  · rintro ⟨U,Q,m,live,all⟩
    refine ⟨U,Q,m,?_⟩
    by_cases any : ∃ f, BMove n U Q b f
    · right
      refine ⟨any,fun f r=>?_⟩
      obtain ⟨nc,h⟩ := all f r
      exact ⟨nc,(oneMate59 nn (stepStart st m r nc)).1 h⟩
    · exact Or.inl ⟨live.resolve_right any,any⟩
  · rintro ⟨U,Q,m,last|⟨any,tail⟩⟩
    · exact ⟨U,Q,m,Or.inl last.1,fun f r=>(last.2 ⟨f,r⟩).elim⟩
    · refine ⟨U,Q,m,Or.inr any,fun f r=>?_⟩
      obtain ⟨nc,win⟩ := tail f r
      exact ⟨nc,(oneMate59 nn (stepStart st m r nc)).2 win⟩

/-- One actual reply after every continuing first White move
at the tight noncorner predecessor. Any Queen preparation
spends the only royal approach turn. A King moving South
forces at worst the skew terminal with an unreachable Queen. -/
theorem southTwoFork59 {n : ℕ} {x : ℤ} (nn : 4≤n) (left : 3≤x) (right : x+2<(n:ℤ))
    (st : Start n (x-1,3) (x-2,3) (x,0)) :
    ¬Win n 2 (x-1,3) (x-2,3) (x,0) := by
  have only : ∀ a, Face52 n 2 (x-1,3) (x-2,3) (x,0) a → a=.south := by
    intro a ha
    cases a <;> geo59
  intro win
  obtain ⟨U,Q,m,alt⟩ := (twoMate59 (by omega : 2≤n) st).1 win
  rcases alt with h|⟨any,all⟩
  · have mate : Win n 1 (x-1,3) (x-2,3) (x,0) :=
      ⟨U,Q,m,Or.inl h.1,fun f r=>(h.2 ⟨f,r⟩).elim⟩
    obtain ⟨s,edge⟩ := hasFace52 (by omega : 2≤n) st mate
    have hS := only s (faceMono52 (by decide : (1:ℕ)≤2) edge)
    subst s
    geo59
  · have cannot (f : P45) (r : BMove n U Q (x,0) f)
      (block : ¬Face52 n 1 U Q f .south) : False := by
      obtain ⟨ne,tail⟩ := all f r
      have next := stepStart st m r ne
      have win1 := (oneMate59 (by omega : 2≤n) next).2 tail
      obtain ⟨s,face⟩ := hasFace52 (by omega : 2≤n) next win1
      have hS := only s (faceBack52 m r face)
      subst s
      exact block face
    by_cases advance : U.2<3
    · have diff : U≠(x-1,3) := by intro e;rw [e] at advance;simp at advance
      obtain ⟨hq,hop,_,_⟩ := kingAhead53 m diff
      have uy : U.2=2 := by geo59
      subst Q
      by_cases track : U.1=x
      · have uf : U=(x,2) := Prod.ext track uy
        subst U
        let f : P45 := (x-1,0)
        have r : BMove n (x,2) (x-2,3) (x,0) f :=
          ⟨by dsimp [f];geo59,by dsimp [f];geo59,by dsimp [f];geo59,
            by dsimp [f];geo59,Or.inr (centre_not_attacked (by dsimp [f];geo59))⟩
        obtain ⟨nc,tail⟩ := all f r
        have next := stepStart st m r nc
        have ub : x-1+1=x := by omega
        have qb : x-1-1=x-2 := by omega
        have out := mirroredNoLine59 (n:=n) (x:=x-1) (s:=1) (by omega) (by omega)
          (by omega) (Or.inr rfl) (by simpa [ub,qb,f] using next)
        exact out (by
          simpa [ub,qb,f] using ((oneMate59 (by omega : 2≤n) next).2 tail))
      · let f : P45 := (x+1,1)
        have r : BMove n U (x-2,3) (x,0) f :=
          ⟨by dsimp [f];geo59,by dsimp [f];geo59,by dsimp [f];geo59,
            by dsimp [f];geo59,Or.inr (centre_not_attacked (by dsimp [f];geo59))⟩
        exact cannot f r (by dsimp [f];geo59)
    · obtain ⟨f,r⟩ := any
      exact cannot f r (by geo59)

/-- A different real clock changes the answer for the same
skew layout. Moving the Queen *away* by one preserves the
file cover and forces Black onto the White King's file.
The second move mates. In particular, no current mating
ray is not a two-turn no-mate invariant. -/
theorem mirroredQueenTempo59 {n : ℕ} {x s : ℤ} (nn : 5≤n) (left : 2≤x)
    (right : x+2<(n:ℤ)) (sg : s= -1 ∨ s=1) :
    Win n 2 (x+s,2) (x-s,3) (x,0) := by
  let w : P45 := (x+s,2)
  let Q : P45 := (x-s,4)
  let b : P45 := (x,0)
  let F : P45 := (x+s,0)
  let R : P45 := (x-s,0)
  have first : WMove n w (x-s,3) b w Q := by
    dsimp [w,Q,b]
    refine Or.inr ⟨rfl,by rcases sg with rfl|rfl <;> geo59,by geo59,by geo59,
      (0,1),by decide,1,by decide,by geo59,?_⟩
    intro i a h e
    omega
  have rep : BMove n w Q b F := by
    dsimp [w,Q,b,F]
    rcases sg with rfl|rfl <;>
      exact ⟨by geo59,by geo59,by geo59,by geo59,Or.inr (centre_not_attacked (by geo59))⟩
  refine ⟨w,Q,first,Or.inr ⟨F,rep⟩,?_⟩
  intro f rr
  have fx : f=F := by
    have bo := rr.1
    have hop := rr.2.1
    have sep := rr.2.2.2.1
    have ne : f≠Q := by dsimp [Q,b] at *;geo59
    have off := rr.2.2.2.2.resolve_left ne
    have noFile : f.1≠Q.1 := by
      intro ff
      exact off (sameFile52 ne.symm ff.symm (by dsimp [Q,w];rcases sg with rfl|rfl <;> geo59))
    have row : f.2=0 := by
      by_contra! h
      exact sep (by dsimp [b,F,Q,w] at *;rcases sg with rfl|rfl <;> geo59)
    dsimp [b,F,Q] at *
    rcases sg with rfl|rfl <;> geo59
  subst f
  refine ⟨by dsimp [F,Q];geo59,?_⟩
  have last : WMove n w Q F w R := by
    dsimp [w,Q,F,R]
    refine Or.inr ⟨rfl,by rcases sg with rfl|rfl <;> geo59,by geo59,
      by rcases sg with rfl|rfl <;> geo59,(0,-1),by decide,4,by decide,by geo59,?_⟩
    intro i lo hi e
    rcases e with e|e <;> rcases sg with rfl|rfl <;> geo59
  have ck : Attacked w R F :=
    sameRow49 (by dsimp [R,F];rcases sg with rfl|rfl <;> geo59) rfl (by dsimp [w,R];geo59)
  refine ⟨w,R,last,Or.inl ck,?_⟩
  intro f rr
  have bo := rr.1
  have hop := rr.2.1
  have sep := rr.2.2.2.1
  have ne : f≠R := by dsimp [R,F] at *;rcases sg with rfl|rfl <;> geo59
  have y : f.2=0 := by
    by_contra! h
    exact sep (by dsimp [F,w] at *;geo59)
  exact (rr.2.2.2.2.resolve_left ne (sameRow49 ne.symm y.symm (by dsimp [R,w];geo59))).elim

#print axioms twoMate59
#print axioms southTwoFork59
#print axioms mirroredQueenTempo59
end OMA.S_oeis_a225551.SolLower59

