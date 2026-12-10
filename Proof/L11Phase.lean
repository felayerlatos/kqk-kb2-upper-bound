module
public import L11Mount
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

local macro "geo" : tactic =>
  `(tactic| (simp [west,south,coreFrame,Frame4.identity,Frame4.transpose,
    N,tr,Edge,OnBoard,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

private theorem symmAdj {a b : P} (h : KAdj a b) : KAdj b a := by
  simp [KAdj,Prod.ext_iff,abs_le] at h ⊢
  omega

private theorem transposeEdge {s : ℕ} {m : ℤ} {b : P} (h : Edge (N s) m b) :
    Edge (N s) m ((west s).toFun b) := ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

private theorem transposeOff {s : ℕ} {q b : P} (h : ¬DefenseLine q b) :
    SolLower10.Free ((west s).toFun q) ((west s).toFun b) := by
  intro e
  simp [west,Frame4.transpose,DefenseLine] at e
  unfold DefenseLine at h
  omega

private theorem bankCredit {s l J Z : ℕ} {W Q B : P}
    (p : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l J Z W Q B) :
    0≤pathDebt (center s) W J := by
  have z : pathDebt (center s) (W0 s) 2=0 := by rw [shiftedDebt]; decide
  have inc := (paidLineCredits p).2
  omega

def Remounted (s J : ℕ) (W Q f : P) : Prop :=
  ∃ G : Frame4 (N s), ∃ H m : ℤ, (s:ℤ)-2≤m ∧ m≤(s:ℤ)-1 ∧ Fence s G H 0 m J 3 W Q f

/-- Every legal King step after a selected low-seat reset either
    alternates the structured pair or remounts at bounded unpaid
    depth. This uses the actual previous PaidLine, no post-response
    premise when choosing the next response. -/
theorem alignedKing {s l j : ℕ} {w Q b a W : P}
    (big : 2≤s) (seats : Aligned s Q b a) (prev : (s:ℤ)+2≤w.1)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 3 w Q b)
    (st : Start (N s) w Q b) (mv : WMove (N s) w Q b W Q) :
    ∃ f, BMove (N s) W Q b f ∧
      (((s:ℤ)+2≤W.1 ∧ ∃ peer, Aligned s Q f peer) ∨ f=Q ∨ Remounted s (j+1) W Q f) := by
  obtain ⟨eb,ea,fb,fa,adj,rb,ra,kind⟩:=seats
  have onA : OnBoard (N s) a := by
    unfold Edge at ea
    unfold OnBoard
    omega
  have km := (sameQueenKing mv).1
  have book := bankCredit hist
  have bound := spreadStep (A:=center s) km
  have credit : 0≤pathDebt (center s) W (j+1) := by unfold pathDebt at *;omega
  by_cases stays : (s:ℤ)+2≤W.1
  · exact ⟨a,replyOffRay onA adj (by geo) fa,
      Or.inl ⟨stays,b,ea,eb,fa,fb,symmAdj adj,ra,rb,
        kind.imp Eq.symm And.symm⟩⟩
  · have xW : W.1=(s:ℤ)+1 := by
      simp [KAdj,abs_le] at km
      omega
    by_cases paid : 1≤pathDebt (center s) W (j+1)
    · have bill : Bill s (j+1) 3 W 0 ((s:ℤ)-1-1) := by unfold Bill;omega
      obtain ⟨f,r,capture|⟨ax,gate⟩⟩ := hinge st mv eb (by omega) (by unfold N;omega) bill
      · exact ⟨f,r,Or.inr (Or.inl capture)⟩
      · exact ⟨f,r,Or.inr (Or.inr ⟨coreFrame (N s) ax,_,(s:ℤ)-1-1,by omega,by omega,gate⟩)⟩
    · have exactDebt : pathDebt (center s) W (j+1)=0 := by omega
      have old := bankTravel hist
      have edge := spreadStep (A:=W0 s) km
      have travel : spread (W0 s) W≤((j+1:ℕ):ℤ)-2 := by omega
      simp [spread,max_le_iff,abs_le,tr,xW] at travel
      have horiz : |W.1-((s:ℤ)+4)|=3 := by
        rw [xW,show ((s:ℤ)+1)-((s:ℤ)+4)= -3 by omega]
        decide
      have hits : (j:ℤ)+1=max 3 |W.2-((s:ℤ)+4)| := by
        unfold pathDebt at exactDebt
        simp only [spread,center,tr,Prod.fst,Prod.snd,horiz,Nat.cast_add,Nat.cast_one] at exactDebt
        omega
      have yW : (s:ℤ)+8≤W.2 := by
        have maxR : 3≤|W.2-((s:ℤ)+4)| := by
          by_contra conflict
          have c : |W.2-((s:ℤ)+4)|≤3 := by omega
          rw [max_eq_left c] at hits
          omega
        rw [max_eq_right maxR] at hits
        by_cases n : 0≤W.2-((s:ℤ)+4)
        · rw [abs_of_nonneg n] at hits
          omega
        · rw [abs_of_nonpos (by omega)] at hits
          omega
      rcases kind with equal|⟨yB,yA⟩
      · by_cases right : b.1=(s:ℤ)
        · let k : ℤ := b.2-(s:ℤ)
          have qb : b=place s (0,k) := by simp [k,tr,Prod.ext_iff,right]
          have rows : 0≤k ∧ k≤9 := by simp [k,Edge,N] at eb ⊢;omega
          have sm := mv
          have off := fb
          rw [qb] at sm off
          obtain ⟨f,r,g⟩ := columnZeroBreach (s:=s) (J:=j+1) (by omega) rows off sm xW yW credit
          rw [←qb] at r
          exact ⟨f,r,Or.inr (Or.inr ⟨south s,_,(s:ℤ)-1,by omega,by omega,g⟩)⟩
        · have leftB : b.1=(s:ℤ)-1 := by omega
          have leftA : a.1=(s:ℤ)-1 := by omega
          have g : Pair (N s) ((s:ℤ)-1) ((s:ℤ)-1) ((west s).toFun Q) ((west s).toFun b) :=
            ⟨(west s).toFun a,transposeEdge eb,by geo,transposeOff fb,
              (transAdj ..).mpr adj,transposeEdge ea,by geo,transposeOff fa⟩
          obtain ⟨f,r,endGate⟩ := columnMinusOneBreach (by omega) g (by omega) credit
          exact ⟨f,r,Or.inr (Or.inr ⟨west s,_,(s:ℤ)-1,by omega,by omega,endGate⟩)⟩
      · have p : Pair (N s) ((s:ℤ)-1) ((s:ℤ)+6) Q a :=
          ⟨b,ea,yA,fa,symmAdj adj,eb,yB,fb⟩
        have endGate : Fence s (south s) ((s:ℤ)+6) 0 ((s:ℤ)-1) (j+1) 3 W Q a := by
          exact ⟨by omega,by omega,p,yW,by omega⟩
        exact ⟨a,replyOffRay onA adj (by geo) fa,
          Or.inr (Or.inr ⟨south s,_,(s:ℤ)-1,by omega,by omega,endGate⟩)⟩

/-- Also cover every legal queen move from the live positive-reserve
    band. The renewed pair need no longer have the Aligned shape. -/
theorem alignedQueen {s l j : ℕ} {w q Q b a : P}
    (big : 2≤s) (p : Aligned s q b a)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 3 w q b)
    (st : Start (N s) w q b) (move : WMove (N s) w q b w Q) :
    ∃ f, BMove (N s) w Q b f ∧ (f=Q ∨ ∃ ax : Axis4,
      Fence s (coreFrame (N s) ax) ((coreFrame (N s) ax).toFun b).2 0
        ((s:ℤ)-1-1) j 4 w Q f) := by
  have balance := bankCredit hist
  apply hinge st move p.deepB (by omega) (by unfold N;omega)
  unfold Bill
  omega

#print axioms alignedKing
#print axioms alignedQueen
end OMA.S_oeis_a225551.SolLower11
