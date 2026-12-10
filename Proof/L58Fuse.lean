import L58Work

namespace OMA.S_oeis_a225551.SolLower58
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57
open private insideReply52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

local macro "geo58" : tactic =>
  `(tactic| (simp [sb52,loc45,payLane57,cell57,work58,sideDist42,Face52,Eligible42,
    DefenseLine,KAdj,Edge,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- Same geometry at every translated site. At an East white
deadline, reaching East and going South on the same white turn
are mutually exclusive. One reply retires East *and* preserves
South work. All legal live White moves are covered, including
any Queen relocation. Faces already eliminated stay eliminated
by faceBack52. -/
theorem tightEastFuse58 {n k : ℕ} {x y : ℤ} {q U Q : P45}
    (outer : OnBoard n (x+3,y-2)) (inside : Edge n 1 (x+2,y-2))
    (offWest : ¬DefenseLine q (x+1,y-2)) (offEast : ¬DefenseLine q (x+3,y-2))
    (east : sideDist42 n .east (x,y)=(k:ℤ)+2)
    (st : Start n (x,y) q (x+2,y-2))
    (m : WMove n (x,y) q (x+2,y-2) U Q)
    (live : Attacked U Q (x+2,y-2) ∨ ∃ f, BMove n U Q (x+2,y-2) f) :
    ∃ f, BMove n U Q (x+2,y-2) f ∧
      (f=Q ∨ ¬Face52 n k U Q f .east ∧
        work58 n (k:ℤ) .south U f≥work58 n ((k:ℤ)+1) .south (x,y) (x+2,y-2)) := by
  have wOn := st.1
  by_cases go : x<U.1
  · have diff : U≠(x,y) := by intro e;rw [e] at go;simp at go
    obtain ⟨qq,hop,_,sep⟩ := kingAhead53 m diff
    have fx : U.1=x+1 := by geo58
    have low : y≤U.2 := by
      by_contra! down
      exact sep (by geo58)
    rw [qq] at *
    let f : P45 := (x+1,y-2)
    have br : BMove n U q (x+2,y-2) f := by
      dsimp [f]
      exact ⟨by geo58,by geo58,by geo58,by geo58,Or.inr (centre_not_attacked offWest)⟩
    exact ⟨f,br,Or.inr ⟨by dsimp [f];geo58,by dsimp [f];geo58⟩⟩
  · by_cases south : U.2<y
    · have diff : U≠(x,y) := by intro e;rw [e] at south;simp at south
      obtain ⟨qq,hop,_,_⟩ := kingAhead53 m diff
      have hy : U.2=y-1 := by geo58
      rw [qq] at *
      let f : P45 := (x+3,y-2)
      have br : BMove n U q (x+2,y-2) f := by
        dsimp [f]
        exact ⟨outer,by geo58,by geo58,by geo58,Or.inr (centre_not_attacked offEast)⟩
      exact ⟨f,br,Or.inr ⟨by dsimp [f];geo58,by dsimp [f];geo58⟩⟩
    · obtain ⟨f,r⟩ := insideReply52 st m inside live
      have d := (abs_le.mp (kingSide42 (n:=n) .south r.2.1)).2
      exact ⟨f,r,Or.inr ⟨by geo58,by geo58⟩⟩

/-- This chosen King move and flat reply are legal at the
common incoming state without looking ahead or using a
boundary. They arrive at the geometric Fuse shape. -/
theorem reachFuse58 {n g : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wi : (g:ℤ)+13≤L) :
    let w := sb52 L g (-4,0)
    let u := sb52 L g (-3,0)
    let q := sb52 L g (-4,-1)
    let b := sb52 L g (-2,-2)
    let f := sb52 L g (-1,-2)
    WMove n w q b u q ∧ BMove n u q b f ∧ f≠q := by
  dsimp only
  exact ⟨Or.inl ⟨rfl,by geo58,by geo58,by geo58,by geo58,by geo58⟩,
    ⟨by geo58,by geo58,by geo58,by geo58,Or.inr (centre_not_attacked (by geo58))⟩,by geo58⟩

/-- The homologous root line meeting a tight East turn. The
fuse credit is earned from the root clock, not from an
additional assumption of the local calculation. -/
theorem rootFuse58 (l g : ℕ) (even : l%2=0) (gp : 1≤g) (sz : l=g+19) :
    let L : ℤ := l
    let n := 2*l+1
    let w := sb52 L g (-3,0)
    let q := sb52 L g (-4,-1)
    let b := sb52 L g (-1,-2)
    RootLine38 n (0,0) (1,0) (orig38 L) (l+g+8) 11 w q b ∧ Start n w q b ∧
    (((l+g+19:ℕ):ℤ)+18=3*L-(g:ℤ)-1) ∧
    (∀ U Q, WMove n w q b U Q → (Attacked U Q b ∨ ∃ f, BMove n U Q b f) →
      ∃ f, BMove n U Q b f ∧
        (f=Q ∨ ¬Face52 n 17 U Q f .east ∧
          work58 n 18 .south w b≤work58 n 17 .south U f)) := by
  dsimp only
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have wi : (g:ℤ)+13≤(l:ℤ) := by omega
  obtain ⟨line,st,_,_⟩ := rootRecover57 l g even gp (by omega) (s:= -1) (Or.inl rfl)
  have clean : payLane57 (sb52 (l:ℤ) g (-2+2*(-1:ℤ),-1)) (-(-1:ℤ)) 0=
      sb52 (l:ℤ) g (-2,-2) := by geo58
  rw [clean] at line st
  obtain ⟨move,r,nq⟩ := reachFuse58 (g:=g) bd wi
  have new := line.king move r nq
  have ss := stepStart st move r nq
  refine ⟨new,ss,by omega,?_⟩
  let w := sb52 (l:ℤ) g (-3,0)
  let x:=w.1
  let y:=w.2
  change ∀ U Q, WMove (2*l+1) w _ _ U Q → _ at *
  have qE : sb52 (l:ℤ) g (-4,-1)=(x-1,y-1) := by dsimp [x,y,w];geo58
  have bE : sb52 (l:ℤ) g (-1,-2)=(x+2,y-2) := by dsimp [x,y,w];geo58
  have wE : w=(x,y) := rfl
  have wEq : sb52 (l:ℤ) g (-3,0)=(x,y) := rfl
  rw [qE,bE,wEq] at ss
  rw [qE,bE,show w=(x,y) from rfl]
  intro U Q h live
  have on : OnBoard (2*l+1) (x+3,y-2) := by dsimp [x,y,w];geo58
  have inn : Edge (2*l+1) 1 (x+2,y-2) := by dsimp [x,y,w];geo58
  have cl : sideDist42 (2*l+1) .east (x,y)=(17:ℤ)+2 := by dsimp [x,y,w];geo58
  have offW : ¬DefenseLine (x-1,y-1) (x+1,y-2) := by geo58
  have offE : ¬DefenseLine (x-1,y-1) (x+3,y-2) := by geo58
  exact tightEastFuse58 (k:=17) on inn offW offE cl ss h live

#print axioms tightEastFuse58
#print axioms rootFuse58
end OMA.S_oeis_a225551.SolLower58

