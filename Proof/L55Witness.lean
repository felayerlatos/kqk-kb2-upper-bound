import L55First
import L55Counter
import L55Bottom

namespace OMA.S_oeis_a225551.SolLower55
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

def canonQ55 (t : ℕ) : P45 :=
  if t=0 then (-1,4) else (1-(t:ℤ),if t=2 then 2 else 3)

local macro "geo55" : tactic =>
  `(tactic| (simp [canonQ55,chaseW55,chaseB55,sb52,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
    abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem moveBy55 {n : ℕ} {w old b q d : P45}
    (on : OnBoard n q) (nw : q≠w) (nb : q≠b) (dr : d∈dirs)
    (a : q=(old.1+d.1,old.2+d.2)) : WMove n w old b w q := by
  right
  refine ⟨rfl,on,nw,nb,d,dr,1,by decide,by simpa using a,?_⟩
  intro i lo hi hit
  omega

private theorem canonNext55 (t : ℕ) :
    canonQ55 (t+1)=(-(t:ℤ),if t=1 then 2 else 3) := by
  have no : t+1≠0 := by omega
  have iff : t+1=2 ↔ t=1 := by omega
  simp [canonQ55,no,iff]

private theorem canonMove55 {n g t : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (room : ((t+1:ℕ):ℤ)≤L-(g:ℤ)-7) :
    WMove n (chaseW55 L g) (sb52 L g (canonQ55 t)) (chaseB55 L g t)
      (chaseW55 L g) (sb52 L g (canonQ55 (t+1))) := by
  rw [canonNext55]
  by_cases zero : t=0
  · subst t
    exact moveBy55 (d:=(1,-1)) (by geo55) (by geo55) (by geo55) (by decide) (by geo55)
  by_cases one : t=1
  · subst t
    exact moveBy55 (d:=(-1,-1)) (by geo55) (by geo55) (by geo55) (by decide) (by geo55)
  by_cases two : t=2
  · subst t
    exact moveBy55 (d:=(-1,1)) (by geo55) (by geo55) (by geo55) (by decide) (by geo55)
  have q : canonQ55 t=(1-(t:ℤ),3) := by simp [canonQ55,zero,two]
  rw [q,if_neg one]
  exact moveBy55 (d:=(-1,0)) (by geo55) (by geo55) (by geo55) (by decide) (by geo55)

/-- A real re-sealing line of any length up to the raw depth
exit. Its second landing is below the high White King rather
than pretending the King does not block the file. -/
theorem canonChase55 {n g : ℕ} {L : ℤ} (t : ℕ)
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L) (room : (t:ℤ)≤L-(g:ℤ)-7) :
    FileChase55 n L g (sb52 L g (-1,4)) t (sb52 L g (canonQ55 t)) := by
  induction t with
  | zero =>
    simpa [canonQ55] using
      (FileChase55.nil : FileChase55 n L g (sb52 L g (-1,4)) 0 (sb52 L g (-1,4)))
  | succ t ih =>
    have move := canonMove55 bd wide room
    have band : AboveOrBelow55 (if t=1 then 2 else 3) := by
      unfold AboveOrBelow55
      split <;> omega
    rw [canonNext55] at move ⊢
    exact (ih (by omega)).chaseStep band move

theorem rootCanon55 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (wide : g+10≤l) :
    let t := l-g-7
    let k := l-g-5
    let L : ℤ := l
    let V := sb52 L g (canonQ55 t)
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 L) (l+g+4) (7+t)
      (chaseW55 L g) V (chaseB55 L g t) ∧
    (((l+g+4:ℕ):ℤ)+7+(t:ℤ)+(k:ℤ)=3*L-(g:ℤ)-1) ∧
    ¬Win (2*l+1) k (chaseW55 L g) V (chaseB55 L g t) := by
  dsimp only
  have card : RailCard54 ((l:ℤ)-(g:ℤ)) (-1,4) := Or.inr (Or.inl rfl)
  have path := canonChase55 (l-g-7) (n:=2*l+1) (g:=g) (L:=(l:ℤ)) (by omega) (by omega) (by omega)
  exact rootSealDepth55 l g even pos wide card path

/-- Switching away from the chase need not delay the king:
this common diagonal is legal even after a lengthy queen line. -/
theorem diagonalExit55 {n g t : ℕ} {L : ℤ}
    (bd : (n:ℤ)=2*L+1) (wide : (g:ℤ)+10≤L)
    (pos : 1≤t) (room : (t:ℤ)≤L-(g:ℤ)-7) :
    let W := chaseW55 L g
    let Q := sb52 L g (canonQ55 t)
    let U := sb52 L g (0,2)
    WMove n W Q (chaseB55 L g t) U Q ∧
    sideDist42 n .east U+1=sideDist42 n .east W ∧
    sideDist42 n .south U+1=sideDist42 n .south W := by
  dsimp only
  by_cases one : t=1
  · subst t
    exact ⟨Or.inl ⟨rfl,by geo55,by geo55,by geo55,by geo55,by geo55⟩,by geo55,by geo55⟩
  · have two : 2≤t := by omega
    have nt : t≠0 := by omega
    have hx : (canonQ55 t).1=1-(t:ℤ) := by simp [canonQ55,nt]
    have neq : sb52 L g (0,2)≠sb52 L g (canonQ55 t) := by
      intro e
      have he := congrArg Prod.fst e
      simp [sb52,loc45,hx] at he
      omega
    exact ⟨Or.inl ⟨rfl,by geo55,by geo55,neq,by geo55,by geo55⟩,by geo55,by geo55⟩

#print axioms diagonalExit55

#print axioms canonChase55
#print axioms rootCanon55
end OMA.S_oeis_a225551.SolLower55
