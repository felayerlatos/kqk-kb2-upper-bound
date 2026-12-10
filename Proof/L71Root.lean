import L71Cycle
import L69Origin

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
set_option linter.unnecessarySeqFocus false

local macro "num71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,Edge,Cap38,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))
local macro "stock71" : tactic =>
  `(tactic| (simp [stockIff71,floor71] <;> omega))

/-- This opening is the d=c=2 branch of allQueenSeeds38. During
the alternating approach all earlier White King totals are still
in modeWide; the first contact is precisely after l-1 King turns. -/
theorem contactNE71 {l : ℕ} (size : 8≤l) (odd : l%2=1) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1) 1 (cyW71 l) (cyQ71 l) (cyB71 l) ∧
    Pair38 (2*l+1) (2*(l:ℤ)+2) ((l:ℤ)+2) (cyQ71 l) (cyB71 l) ∧
    ¬modeWide38 l 2 (cyW71 l) (cyB71 l) ∧
    (∀ i : ℕ, i+1<l → modeWide38 l 2 ((i:ℤ),(i:ℤ)) (pt71 l 2 0)) := by
  have lead := nePrefix69 (l:=l) (i:=l-5) size (by omega)
  have par : (l-5)%2=0 := by omega
  have err : ((l-5:ℕ):ℤ)=(l:ℤ)-5 := by omega
  have h0 : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-5) 1
      (pt71 l (-5) (-5)) (pt71 l 3 2) (pt71 l 2 0) := by
    simpa [pt71,err,diagC69,oldQ69,neSeat69,par,add45,sub_eq_add_neg] using lead
  have m1 := kMove71 (l:=l) (x:=(-5)) (y:=(-5)) (u:=(-4)) (v:=(-4)) (a:=(3)) (b:=(2)) (c:=(2)) (d:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have r1 := reply71 (l:=l) (x:=(-4)) (y:=(-4)) (a:=(3)) (b:=(2)) (c:=(2)) (d:=(0)) (e:=(1)) (f:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have h1 := h0.king m1 r1.1 r1.2
  have m2 := kMove71 (l:=l) (x:=(-4)) (y:=(-4)) (u:=(-3)) (v:=(-3)) (a:=(3)) (b:=(2)) (c:=(1)) (d:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have r2 := reply71 (l:=l) (x:=(-3)) (y:=(-3)) (a:=(3)) (b:=(2)) (c:=(1)) (d:=(1)) (e:=(2)) (f:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have h2 := h1.king m2 r2.1 r2.2
  have m3 := kMove71 (l:=l) (x:=(-3)) (y:=(-3)) (u:=(-2)) (v:=(-2)) (a:=(3)) (b:=(2)) (c:=(2)) (d:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have r3 := reply71 (l:=l) (x:=(-2)) (y:=(-2)) (a:=(3)) (b:=(2)) (c:=(2)) (d:=(0)) (e:=(1)) (f:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have h3 := h2.king m3 r3.1 r3.2
  have m4 := kMove71 (l:=l) (x:=(-2)) (y:=(-2)) (u:=(-1)) (v:=(-1)) (a:=(3)) (b:=(2)) (c:=(1)) (d:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have r4 := reply71 (l:=l) (x:=(-1)) (y:=(-1)) (a:=(3)) (b:=(2)) (c:=(1)) (d:=(1)) (e:=(2)) (f:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have h4 := h3.king m4 r4.1 r4.2
  have index : l-5+1+1+1+1=l-1 := by omega
  refine ⟨by simpa only [index] using h4,?_,?_,?_⟩
  · refine ⟨pt71 l 1 1,by num71,by num71,by num71,by num71,by num71,by num71,by num71,by num71⟩
  · unfold modeWide38 Far38
    num71
  · intro i hi
    apply Or.inl
    omega

def setupBox71 : List P45 := [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]

theorem setupHold71 {l k : ℕ} {w spot : P45} (size : 8≤l) (mem : spot∈setupBox71) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-5)))
      (pt71 l 8 2) k w (pt71 l (2+spot.1) spot.2) := by
  have base := reserveCertified69 (by decide : reserveCheck69 (6,2) setupBox71=true)
  have fit (a : P45) (ha : a∈setupBox71) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-5)) (add45 (pt71 l 2 0) a) := by
    simp [setupBox71] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num71
  have h := keepTranslated71 (k:=k) (O:=pt71 l 2 0) (w:=w) (by intro s; num71) base fit mem
  simpa [pt71,add45,add_assoc] using h

/-- Same uniform initial floor l-4 as rootBankClock68 at the NE
contact, then one ordinary Queen move and four King moves. -/
theorem prepareEast71 {l : ℕ} (size : 8≤l) : EastRun71 l 0 := by
  have h0 : Audit71 (2*l+1) ((l:ℤ)-4) (cyW71 l) (cyQ71 l) (cyB71 l) 0 0 0 true
      (cyW71 l) (cyQ71 l) (cyB71 l) := by
    apply Audit71.nil
    · stock71
    · intro k
      have eq : floor71 ((l:ℤ)-4) 0 0 = fun _ => (l:ℤ)-2-2 := by
        funext s
        simp [floor71,uf71]
        omega
      rw [eq]
      apply initialKeep68 (g:=(l:ℤ)-2) (k:=k) <;> (first | num71 | omega)
  have deep0 : 2≤(l:ℤ)-4-((0:ℕ):ℤ)-((0:ℕ):ℤ) := by omega
  have deep1 : 2≤(l:ℤ)-4-((1:ℕ):ℤ)-((0:ℕ):ℤ) := by omega
  have frame : floor71 ((l:ℤ)-4) 1 0 = uf71 ((l:ℤ)-5) := by
    unfold floor71
    congr 1
    omega
  have move : WMove (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) (cyW71 l) (pt71 l 8 2) := by
    refine Or.inr ⟨rfl,by num71,by num71,by num71,(1,0),by decide,5,by decide,by num71,?_⟩
    intro j _ _ h
    rcases h with h|h <;> num71
  have rQ := reply71 (l:=l) (x:=(-1)) (y:=(-1)) (a:=8) (b:=2) (c:=2) (d:=0) (e:=3) (f:=0)
    (by num71) (by decide) (by decide) (by decide)
  have qstep := h0.normal deep0 move (by num71) rQ.1 rQ.2 (by stock71) (by
    intro k
    rw [frame]
    exact setupHold71 (k:=k) size (w:=cyW71 l) (spot:=(1,0)) (by decide))
  have m1 := kMove71 (l:=l) (x:=(-1)) (y:=(-1)) (u:=(0)) (v:=(-1)) (a:=(8)) (b:=(2)) (c:=(3)) (d:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have r1 := reply71 (l:=l) (x:=(0)) (y:=(-1)) (a:=(8)) (b:=(2)) (c:=(3)) (d:=(0)) (e:=(4)) (f:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have h1 := qstep.king (next:=true) deep1 m1 r1.1 r1.2 (by stock71) (by
    intro k
    rw [frame]
    exact setupHold71 (k:=k) size (w:=(pt71 l (0) (-1))) (spot:=(2,0)) (by decide))
  have m2 := kMove71 (l:=l) (x:=(0)) (y:=(-1)) (u:=(1)) (v:=(-1)) (a:=(8)) (b:=(2)) (c:=(4)) (d:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have r2 := reply71 (l:=l) (x:=(1)) (y:=(-1)) (a:=(8)) (b:=(2)) (c:=(4)) (d:=(0)) (e:=(5)) (f:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have h2 := h1.king (next:=false) deep1 m2 r2.1 r2.2 (by stock71) (by
    intro k
    rw [frame]
    exact setupHold71 (k:=k) size (w:=(pt71 l (1) (-1))) (spot:=(3,0)) (by decide))
  have m3 := kMove71 (l:=l) (x:=(1)) (y:=(-1)) (u:=(2)) (v:=(-1)) (a:=(8)) (b:=(2)) (c:=(5)) (d:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have r3 := reply71 (l:=l) (x:=(2)) (y:=(-1)) (a:=(8)) (b:=(2)) (c:=(5)) (d:=(0)) (e:=(5)) (f:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have h3 := h2.king (next:=false) deep1 m3 r3.1 r3.2 (by stock71) (by
    intro k
    rw [frame]
    exact setupHold71 (k:=k) size (w:=(pt71 l (2) (-1))) (spot:=(3,1)) (by decide))
  have m4 := kMove71 (l:=l) (x:=(2)) (y:=(-1)) (u:=(3)) (v:=(-1)) (a:=(8)) (b:=(2)) (c:=(5)) (d:=(1))
    (by num71) (by decide) (by decide) (by decide)
  have r4 := reply71 (l:=l) (x:=(3)) (y:=(-1)) (a:=(8)) (b:=(2)) (c:=(5)) (d:=(1)) (e:=(5)) (f:=(0))
    (by num71) (by decide) (by decide) (by decide)
  have h4 := h3.king (next:=false) deep1 m4 r4.1 r4.2 (by stock71) (by
    intro k
    rw [frame]
    exact setupHold71 (k:=k) size (w:=(pt71 l (3) (-1))) (spot:=(3,0)) (by decide))
  exact h4

theorem rootedRepeat71 {l r : ℕ} (space : 2*r+8≤l) (odd : l%2=1) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1) 1 (cyW71 l) (cyQ71 l) (cyB71 l) ∧
    EastRun71 l r ∧ 4*(r:ℤ)-3*((1+r:ℕ):ℤ)=(r:ℤ)-3 :=
  ⟨(contactNE71 (by omega) odd).1, unpairedPrefix71 space (prepareEast71 (by omega))⟩

#print axioms contactNE71
#print axioms prepareEast71
#print axioms rootedRepeat71
end OMA.S_oeis_a225551.SolLower71