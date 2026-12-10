import L71Audit

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
set_option linter.unnecessarySeqFocus false

def cx71 (i : ℕ) : ℤ := 5+2*(i:ℤ)
abbrev cyW71 (l : ℕ) := pt71 l (-1) (-1)
abbrev cyQ71 (l : ℕ) := pt71 l 3 2
abbrev cyB71 (l : ℕ) := pt71 l 2 0

abbrev EastRun71 (l i : ℕ) :=
  Audit71 (2*l+1) ((l:ℤ)-4) (cyW71 l) (cyQ71 l) (cyB71 l) (4+2*i) (1+i) i false
    (pt71 l (cx71 i-2) (-1)) (pt71 l (cx71 i+3) 2) (pt71 l (cx71 i) 0)

local macro "num71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))

local macro "stock71" : tactic =>
  `(tactic| (simp [stockIff71,floor71] <;> omega))

def pairBox71 : List P45 := [(1,0),(1,1),(2,0),(2,1)]

theorem cyclePane71 {l k : ℕ} {x y t : ℤ} {w : P45}
    (x0 : 5≤x) (xL : x+5≤(l:ℤ)) (here : (y,t)∈pairBox71) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-x-2)))
      (pt71 l (x+5) 2) k w (pt71 l (x+y) t) := by
  have check := reserveCertified69 (by decide : reserveCheck69 (5,2) pairBox71=true)
  have fits (a : P45) (ha : a∈pairBox71) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-x-2)) (add45 (pt71 l x 0) a) := by
    simp [pairBox71] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num71
  have keep := keepTranslated71 (k:=k) (O:=pt71 l x 0) (w:=w) (by intro s; num71) check fits here
  simpa [pt71,add45,add_assoc] using keep

/-- A genuine old-policy transition P,K,K. Its last black square is
two files farther east. No ordinary Queen event is created. -/
theorem eastCycle71 {l i : ℕ} (space : 2*(i+1)+8≤l) (prev : EastRun71 l i) :
    EastRun71 l (i+1) := by
  let x := cx71 i
  change Audit71 (2*l+1) ((l:ℤ)-4) (cyW71 l) (cyQ71 l) (cyB71 l) (4+2*i) (1+i) i false
    (pt71 l (x-2) (-1)) (pt71 l (x+3) 2) (pt71 l x 0) at prev
  have xe : x=5+2*(i:ℤ) := rfl
  have sz : x+5≤(l:ℤ) := by omega
  have d : 2≤(l:ℤ)-4-((1+i:ℕ):ℤ)-(i:ℤ) := by omega
  have d' : 2≤(l:ℤ)-4-((1+i+1:ℕ):ℤ)-((i+1:ℕ):ℤ) := by omega
  have frame : floor71 ((l:ℤ)-4) (1+i+1) (i+1)=uf71 ((l:ℤ)-x-2) := by
    unfold floor71
    congr 1
    omega
  have guard : Fee71 (2*l+1) (floor71 ((l:ℤ)-4) (1+i) i) (pt71 l (x-2) (-1)) (pt71 l (x+5) 2) (pt71 l x 0) := by
    refine ⟨by num71,by num71,noShield71 (y:=2) (by decide),by num71⟩
  have queen : WMove (2*l+1) (pt71 l (x-2) (-1)) (pt71 l (x+3) 2) (pt71 l x 0)
      (pt71 l (x-2) (-1)) (pt71 l (x+5) 2) := by
    refine Or.inr ⟨rfl,by num71,by num71,by num71,(1,0),by decide,2,by decide,by num71,?_⟩
    intro j _ _ h
    rcases h with h|h <;> num71
  have r := reply71 (l:=l) (x:=x-2) (y:=(-1)) (a:=x+5) (b:=2) (c:=x) (d:=0) (e:=x+1) (f:=1)
    (by num71) (by num71) (by num71) (by num71)
  have Qstep := prev.paid d guard queen (by num71) r.1 r.2 (by rw [frame]; stock71) (by
    intro k
    rw [frame]
    exact cyclePane71 (by omega) sz (by decide : ((1,1):P45)∈pairBox71))
  have m1 := kMove71 (l:=l) (x:=x-2) (y:=(-1)) (u:=x-1) (v:=(-1)) (a:=x+5) (b:=2) (c:=x+1) (d:=1)
    (by num71) (by num71) (by num71) (by num71)
  have r1 := reply71 (l:=l) (x:=x-1) (y:=(-1)) (a:=x+5) (b:=2) (c:=x+1) (d:=1) (e:=x+2) (f:=1)
    (by num71) (by num71) (by num71) (by num71)
  have K1 := Qstep.king (next:=false) d' m1 r1.1 r1.2 (by rw [frame]; stock71) (by
    intro k
    rw [frame]
    exact cyclePane71 (by omega) sz (by decide : ((2,1):P45)∈pairBox71))
  have m2 := kMove71 (l:=l) (x:=x-1) (y:=(-1)) (u:=x) (v:=(-1)) (a:=x+5) (b:=2) (c:=x+2) (d:=1)
    (by num71) (by num71) (by num71) (by num71)
  have r2 := reply71 (l:=l) (x:=x) (y:=(-1)) (a:=x+5) (b:=2) (c:=x+2) (d:=1) (e:=x+2) (f:=0)
    (by num71) (by num71) (by num71) (by num71)
  have K2 := K1.king (next:=false) d' m2 r2.1 r2.2 (by rw [frame]; stock71) (by
    intro k
    rw [frame]
    exact cyclePane71 (by omega) sz (by decide : ((2,0):P45)∈pairBox71))
  have next : cx71 (i+1)=x+2 := by simp [cx71,x]; omega
  have wk : x+2-2=x := by omega
  have q : x+2+3=x+5 := by omega
  have j : 4+2*(i+1)=4+2*i+1+1 := by omega
  change Audit71 (2*l+1) ((l:ℤ)-4) (cyW71 l) (cyQ71 l) (cyB71 l) (4+2*(i+1)) (1+(i+1)) (i+1) false
    (pt71 l (cx71 (i+1)-2) (-1)) (pt71 l (cx71 (i+1)+3) 2) (pt71 l (cx71 (i+1)) 0)
  rw [next,wk,q,j]
  exact K2

theorem eastRepeat71 {l r : ℕ} (space : 2*r+8≤l) (start : EastRun71 l 0) :
    EastRun71 l r := by
  induction r with
  | zero => exact start
  | succ i ih => exact eastCycle71 space (ih (by omega))

/-- No constant overhead can give the rate on all checked choices
that start with this one bank entrance. This is a bad choice
within the old selector, not a forcing claim for White. -/
theorem unpairedPrefix71 {r l : ℕ} (space : 2*r+8≤l) (start : EastRun71 l 0) :
    EastRun71 l r ∧ 4*(r:ℤ)-3*((1+r:ℕ):ℤ)=(r:ℤ)-3 := by
  exact ⟨eastRepeat71 space start,by omega⟩

#print axioms eastCycle71
#print axioms eastRepeat71
#print axioms unpairedPrefix71
end OMA.S_oeis_a225551.SolLower71