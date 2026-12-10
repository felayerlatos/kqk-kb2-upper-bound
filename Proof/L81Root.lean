import L81Double
import L81Repeat

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev O81 (l : ℕ) := loc72 l beforeB81

local macro "root81" : tactic =>
  `(tactic| (simp [O81,Mouth81,loc72,pt71,orig38,diagC69,add45,shapeQ81,paidTwice81,paid81,
    uf71,frame172,frame072,dec68,book172,bump68,delay72,Prod.ext_iff,OnBoard] at * <;> omega))

/-- Every legal reply at the second actual charge enters the
recursive obstruction. Room grows linearly with the number of
charges, not with a lookup table of widths. -/
theorem rootedPump81 {l r k : ℕ} {f : P45}
    (room : 12≤l) (thick : 2*r+11≤l) (clock : 8*r+1≤k)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+7) 4
      (loc72 l beforeW81) (loc72 l newQ81) f ∧
    FeeGame81 (2*l+1) (frame072 l) book172 r k 3 2 (paidTwice81 l) (loc72 l beforeW81) (loc72 l newQ81) f ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (paidTwice81 l)) (loc72 l newQ81) k (loc72 l beforeW81) f := by
  have actual := twoFees81 room rep
  have h : Mouth81 (2*l+1) r (O81 l) (paidTwice81 l) := by
    refine ⟨by root81,by root81,by root81,by root81,?_⟩
    intro s
    cases s <;> root81
  have w : add45 (O81 l) (0,2)=loc72 l beforeW81 := by root81
  have q : add45 (O81 l) shapeQ81=loc72 l newQ81 := by root81
  refine ⟨actual.1,?_⟩
  rcases finalMenu81 rep with m|m
  · have eq : add45 (O81 l) (-1,-1)=f := by rw [m]; root81
    have out := repeatMouth81 (e:= -1) (Or.inl rfl) h actual.2.2.1 actual.2.2.2 clock
    have keep := mouthHold81 (k:=k) (w:=loc72 l beforeW81) (e:= -1) h (Or.inl rfl)
    rw [w,q,eq] at out
    rw [q,eq] at keep
    exact ⟨out,keep⟩
  · have eq : add45 (O81 l) (1,-1)=f := by rw [m]; root81
    have out := repeatMouth81 (e:=1) (Or.inr rfl) h actual.2.2.1 actual.2.2.2 clock
    have keep := mouthHold81 (k:=k) (w:=loc72 l beforeW81) (e:=1) h (Or.inr rfl)
    rw [w,q,eq] at out
    rw [q,eq] at keep
    exact ⟨out,keep⟩

/-- The first thin cut is attained at the last extra fee:
after i blocks its southern floor is 2*(r-i)+1. -/
theorem thinLadder81 {r i : ℕ} (h : i≤r) :
    (2*(r:ℤ)+11)-10-2*(i:ℤ)=2*((r-i:ℕ):ℤ)+1 ∧
    (i<r → 3≤(2*(r:ℤ)+11)-10-2*(i:ℤ)) := by omega

/-- A legal original-root continuation under the allowed-price
contract, with the original clock retained. The growth persists
at a genuinely thin cut, not just in an interior prefix. -/
theorem rootedThinPump81 {r k : ℕ} (pos : 1≤r) (clock : 8*r+1≤k) :
    let l := 2*r+11
    ∃ (j rem : ℕ) (w q b : P45) (F : R45),
      RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+6+j) (4+r) w q b ∧
      l+10+j+r+rem=l+10+k ∧ 1≤rem ∧
      Bill68 (frame072 l) F book172 (3+r) (2+r) ∧ F .south=1 ∧
      floors45 (2*l+1) F b ∧
      4*((2+r:ℕ):ℤ)-3*((3+r:ℕ):ℤ)=(r:ℤ)-1 := by
  dsimp only
  let l := 2*r+11
  have room : 12≤l := by dsimp [l]; omega
  have th : 2*r+11≤l := le_rfl
  have r0 := reply71 (l:=l) (x:=(-3)) (y:=(-6)) (a:=(-3)) (b:=(-7)) (c:=(-3)) (d:=(-8)) (e:=(-4)) (f:=(-9))
    (by root81) (by decide) (by decide) (by decide)
  have rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) (loc72 l firstLeft81) := by
    simpa [loc72,diagC69,add45,pt71] using r0.1
  obtain ⟨pre,go,held⟩ := rootedPump81 room th clock rep
  obtain ⟨j,T,w,q,b,F,done,rem,line,bill,keep⟩ := go.actual held
  have play := joinTrace70 pre line
  have del : delay72 l=0 := by
    have odd : l%2=1 := by dsimp [l]; omega
    simp [delay72,odd]
  have sum : l-1+delay72 l+7+j=l+6+j := by rw [del]; omega
  have floor := bill.2.2.2 .south
  refine ⟨j,T,w,q,b,F,?_,by omega,rem,bill,?_,keepAt45 keep,by omega⟩
  · simpa only [sum] using play
  · dsimp [l] at floor
    root81

theorem notUniformAfterAnchor81 (C : ℕ) :
    ∃ (r l : ℕ), l=2*r+11 ∧
      (∃ (j rem : ℕ) (w q b : P45) (F : R45),
      RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+6+j) (4+r) w q b ∧
      Bill68 (frame072 l) F book172 (3+r) (2+r) ∧ F .south=1 ∧
      floors45 (2*l+1) F b ∧
      l+10+j+r+rem=l+10+(8*r+1) ∧ 1≤rem ∧
      (C:ℤ)<4*((2+r:ℕ):ℤ)-3*((3+r:ℕ):ℤ)) := by
  let r := C+2
  obtain ⟨j,k,w,q,b,F,line,t,rem,bill,thin,phys,debt⟩ := rootedThinPump81 (r:=r) (k:=8*r+1) (by dsimp [r]; omega) le_rfl
  exact ⟨r,2*r+11,rfl,j,k,w,q,b,F,line,bill,thin,phys,t,rem,by dsimp [r] at *; omega⟩

#print axioms rootedPump81
#print axioms thinLadder81
#print axioms rootedThinPump81
#print axioms notUniformAfterAnchor81
end OMA.S_oeis_a225551.SolLower81
