import L71Screen

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
open private prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false

local macro "num71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,Edge,Cap38,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))

structure RootDonor71 (l T : ℕ) where
  j : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  actual : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+j) 3 w q b
  clock : l-1+j+3+k=l+1+T
  bill : Bill68 (uf71 ((l:ℤ)-4)) (dec68 (uf71 ((l:ℤ)-5)) none) (fun _ => 0) 2 0
  warm : Warm70 (2*l+1) k (dec68 (uf71 ((l:ℤ)-5)) none) w q b
  start : Start (2*l+1) w q b
  win : Win (2*l+1) k w q b

/-- From the fixed root along the named NE approach, after White
plays the specified first postcontact Queen, all subsequent White
choices are covered up to the *next* actual Queen. Two normal Queen
turns are recorded, with the original clock and no added P. -/
theorem interceptRoot71 {l T : ℕ} (size : 8≤l) (odd : l%2=1)
    (all : ∀ f, BMove (2*l+1) (cyW71 l) (pt71 l 8 2) (cyB71 l) f →
      f≠pt71 l 8 2 ∧ Win (2*l+1) T (cyW71 l) (pt71 l 8 2) f) :
    Nonempty (RootDonor71 l T) := by
  have path := (contactNE71 size odd).1
  have orig : Start (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) := by
    have h : ¬DefenseLine (1,0) (orig38 (l:ℤ)) := by simp [DefenseLine]; omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked h⟩ <;>
      simp [OnBoard,orig38,KAdj,abs_le,Prod.ext_iff] <;> omega
  have st := prefixStart68 orig path
  have m : WMove (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) (cyW71 l) (pt71 l 8 2) := by
    refine Or.inr ⟨rfl,by num71,by num71,by num71,(1,0),by decide,5,by decide,by num71,?_⟩
    intro j _ _ h
    rcases h with h|h <;> num71
  have rep := reply71 (l:=l) (x:=(-1)) (y:=(-1)) (a:=8) (b:=2) (c:=2) (d:=0) (e:=3) (f:=0)
    (by num71) (by decide) (by decide) (by decide)
  obtain ⟨nc,tail⟩ := all _ rep.1
  obtain ⟨done⟩ := beyondCold71 size (stepStart st m rep.1 nc) tail
  have qstep := path.queen m (by num71) rep.1 nc
  have final := joinTrace70 qstep done.line
  have clk := done.time
  exact ⟨⟨done.j,done.k,done.w,done.q,done.b,final,by omega,done.bill,done.warm,done.start,done.win⟩⟩

#print axioms interceptRoot71
end OMA.S_oeis_a225551.SolLower71