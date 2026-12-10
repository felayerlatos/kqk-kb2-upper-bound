import L60Outer

namespace OMA.S_oeis_a225551.SolLower60
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57 SolLower58 SolLower59
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1450000

def LowWest60 (x y : ℤ) (f : P45) : Prop :=
  f=(x-1,y-1) ∨ f=(x-1,y) ∨ f=(x,y-1)

local macro "geo60" : tactic =>
  `(tactic| (simp [LowWest60,sb52,loc45,OnBoard,KAdj,DefenseLine,work58,
    sideDist42,Face52,Eligible42,Prod.ext_iff,abs_le] at * <;> omega))

private theorem triangleWest60 {x y : ℤ} {Q : P45}
    (origin : DefenseLine (x+1,y+3) Q) :
    ∃ f, LowWest60 x y f ∧ ¬DefenseLine Q f := by
  by_contra! h
  have a := h (x-1,y-1) (Or.inl rfl)
  have b := h (x-1,y) (Or.inr (Or.inl rfl))
  have c := h (x,y-1) (Or.inr (Or.inr rfl))
  geo60

/-- At the unique matching-file exception of afterOuterFollow,
a Queen relocation from her actual previous square cannot
cover all three remaining west seats. Any King continuation
has an explicit west-file answer, North if White goes South,
so this second round needs no extra South debit. -/
theorem matchWest60 {n : ℕ} {x y k : ℤ} {U Q : P45}
    (lo : OnBoard n (x-1,y-1)) (hi : OnBoard n (x,y+1))
    (m : WMove n (x-1,y+2) (x+1,y+3) (x,y) U Q) :
    ∃ f, BMove n U Q (x,y) f ∧ f.1≤x ∧
      work58 n k .south U f≥work58 n (k+1) .south (x-1,y+2) (x,y) := by
  rcases m with king|queen
  · have e := king.1
    have hop := king.2.2.1
    have sep := king.2.2.2.2.2
    subst Q
    by_cases south : U.2<y+2
    · have hy : U.2=y+1 := by geo60
      have hx : U.1=x-2 := by
        by_contra! fail
        exact sep (by geo60)
      let f : P45 := (x,y+1)
      have r : BMove n U (x+1,y+3) (x,y) f := by
        dsimp [f]
        exact ⟨hi,by geo60,by geo60,by geo60,Or.inr (centre_not_attacked (by geo60))⟩
      exact ⟨f,r,by dsimp [f];geo60,by dsimp [f];geo60⟩
    · let f : P45 := (x-1,y-1)
      have r : BMove n U (x+1,y+3) (x,y) f := by
        dsimp [f]
        exact ⟨lo,by geo60,by geo60,by geo60,Or.inr (centre_not_attacked (by geo60))⟩
      exact ⟨f,r,by dsimp [f];geo60,by dsimp [f];geo60⟩
  · have e := queen.1
    subst U
    obtain ⟨f,h,off⟩ := triangleWest60 (reachLine51 queen.2.2.2.2)
    have rep : BMove n (x-1,y+2) Q (x,y) f :=
      ⟨by geo60,by geo60,by geo60,by geo60,Or.inr (centre_not_attacked off)⟩
    exact ⟨f,rep,by geo60,by geo60⟩

theorem afterMatchSouth60 {n g k : ℕ} {L : ℤ} {U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L)
    (under : L-(g:ℤ)≤19) (left : L-(g:ℤ)≤2*(g:ℤ)+16)
    (time : (k:ℤ)+1=2*(L-(g:ℤ))-18)
    (m : WMove n (sb52 L g (-4,0)) (sb52 L g (-2,1)) (sb52 L g (-3,-2)) U Q) :
    ∃ f, BMove n U Q (sb52 L g (-3,-2)) f ∧ SoleSouth52 n k U Q f ∧
      (5:ℤ)≤work58 n k .south U f := by
  let b := sb52 L g (-3,-2)
  let x := b.1
  let y := b.2
  have eqB : sb52 L g (-3,-2)=(x,y) := rfl
  have eqW : sb52 L g (-4,0)=(x-1,y+2) := by dsimp [x,y,b];geo60
  have eqQ : sb52 L g (-2,1)=(x+1,y+3) := by dsimp [x,y,b];geo60
  have lo : OnBoard n (x-1,y-1) := by dsimp [x,y,b];geo60
  have hi : OnBoard n (x,y+1) := by dsimp [x,y,b];geo60
  have m' : WMove n (x-1,y+2) (x+1,y+3) (x,y) U Q := by simpa only [←eqB,←eqW,←eqQ] using m
  obtain ⟨f,rep,xf,work⟩ := matchWest60 (k:=(k:ℤ)) lo hi m'
  rw [←eqB] at rep
  have y1 : (5:ℤ)≤work58 n k .south U f := by
    rw [←eqW,←eqB] at work
    geo60
  refine ⟨f,rep,?_,y1⟩
  intro a live
  have prev := faceBack52 m rep live
  have c1 := live.1.1
  have c2 := prev.1.1
  dsimp [x,b] at xf
  cases a <;> geo60

/-- Composes the first-follow root interface with the unique
exception. This is a candidate-set transition, not a claim
that every South-only successor is already no-win. -/
theorem outerSouthWithinTwo60 {n g k : ℕ} {L : ℤ} {U Q : P45}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L)
    (under : L-(g:ℤ)≤19) (left : L-(g:ℤ)≤2*(g:ℤ)+16)
    (time : (k:ℤ)+2=2*(L-(g:ℤ))-17)
    (m : WMove n (sb52 L g (-3,1)) (sb52 L g (-2,1)) (sb52 L g (-4,-2)) U Q) :
    ∃ f, BMove n U Q (sb52 L g (-4,-2)) f ∧
      ((5:ℤ)≤work58 n (k+1:ℕ) .south U f) ∧
      (f=Q ∨ SoleSouth52 n (k+1) U Q f ∨
       ∀ V P, WMove n U Q f V P →
        ∃ z, BMove n V P f z ∧ SoleSouth52 n k V P z ∧ (5:ℤ)≤work58 n k .south V z) := by
  obtain ⟨f,rep,work,typ⟩ := afterOuterFollow60 (k:=k+1) bd wi under left (by omega) m
  refine ⟨f,rep,work,?_⟩
  rcases typ with only|⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inl only)
  · exact Or.inr (Or.inr (fun V P move=>afterMatchSouth60 bd wi under left (by omega) move))

#print axioms matchWest60
#print axioms afterMatchSouth60
#print axioms outerSouthWithinTwo60
end OMA.S_oeis_a225551.SolLower60
