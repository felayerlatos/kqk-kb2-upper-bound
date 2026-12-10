import L46Rail

namespace OMA.S_oeis_a225551.SolLower46
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44 SolLower45
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

structure Join46 (n K : ℕ) (L : ℤ) where
  j : ℕ
  z : ℕ
  adjQ : ℕ
  heads : ℕ
  k : ℕ
  last : Bool
  w : P45
  q : P45
  b : P45
  F : R45
  repairs : R45
  a : Side42
  path : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z adjQ last w q b
  time : j+z+k=K
  count : adjQ+heads=z
  separated : heads≤j+bit41 last
  formula : ∀ s, F s=max 0 (L-5-(z:ℤ)-repairs s)
  debit : ∀ s, 0≤repairs s ∧ repairs s≤(heads:ℤ)
  atSeat : floors45 n F b
  st : Start n w q b
  tail : Win n k w q b
  can : Eligible42 n k w b a
  branch : F a≤1 ∨ ∃ v, target46 v=a ∧ Only46 n k w b a ∧
    (k:ℤ)+2≤(view46 n v w).2 ∧ (view46 n v b).2≤1
  bill : 2*L-3+(j:ℤ)+sideDist42 n a w≤L+4+(K:ℤ)+repairs a

private theorem clipDown46 {n : ℕ} {F : R45} {b : P45}
    (good : ∀ s, 0≤F s) (wide : width45 n F) :
    width45 n (clipQueen45 n F b) := by
  have g (s : Side42) : clipQueen45 n F b s≤F s := by
    have up := (repairRange45 n F b s).1
    unfold clipQueen45 afterQueen45
    exact max_le (good s) (by omega)
  have w := g .west
  have e := g .east
  have s := g .south
  have r := g .north
  unfold width45 at wide ⊢
  omega

private theorem clipBook46 (f old loss : ℤ) (eq : f=max 0 old) (ge : 0≤loss) :
    max 0 (f-1-loss)=max 0 (old-1-loss) := by
  rw [eq]
  by_cases h : 0≤old
  · rw [max_eq_right h]
  · have h0 : old≤0 := by omega
    rw [max_eq_left h0,max_eq_left (by omega : 0-1-loss≤0),
      max_eq_left (by omega : old-1-loss≤0)]

private theorem joinedWalk46 {n K j z d h k : ℕ} {L δ : ℤ} {w q b : P45}
    {F R : R45} {last : Bool}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (plus : 0<δ) (short : L+4+(K:ℤ)≤3*L-4-δ)
    (p : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last w q b)
    (time : j+z+k=K) (count : d+h=z) (rank : h≤j+bit41 last)
    (formula : ∀ s, F s=max 0 (L-5-(z:ℤ)-R s))
    (debit : ∀ s, 0≤R s ∧ R s≤(h:ℤ))
    (room : width45 n F) (fresh : last=true → ∀ s, F s+1≤sideDist42 n s b)
    (hold : Keep45 n (floors45 n F) q k w b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (Join46 n K L) := by
  induction k generalizing j z d h w q b F R last with
  | zero => exact False.elim win
  | succ k ih =>
    have nn : 2≤n := by omega
    have on := keepAt45 hold
    have raw (s : Side42) : L-5-(z:ℤ)-R s≤F s := by
      rw [formula s]
      exact le_max_right _ _
    let done (a : Side42) (can : Eligible42 n (k+1) w b a)
        (mode : F a≤1 ∨ ∃ v, target46 v=a ∧ Only46 n (k+1) w b a ∧
          ((k+1:ℕ):ℤ)+2≤(view46 n v w).2 ∧ (view46 n v b).2≤1)
        (bill : 2*L-3+(j:ℤ)+sideDist42 n a w≤L+4+(K:ℤ)+R a) :
        Nonempty (Join46 n K L) :=
      ⟨⟨j,z,d,h,k+1,last,w,q,b,F,R,a,p,time,count,rank,formula,debit,on,st,win,can,mode,bill⟩⟩
    by_cases actualThin : ∃ a, Eligible42 n (k+1) w b a ∧ F a≤1
    · obtain ⟨a,can,floor⟩ := actualThin
      have here := raw a
      have approach := can.2
      exact done a can (Or.inl floor) (by omega)
    have active (a : Side42) (can : Eligible42 n (k+1) w b a) : 2≤F a := by
      by_contra! out
      exact actualThin ⟨a,can,by omega⟩
    by_cases near : ∃ r, sideDist42 n r b≤1
    · obtain ⟨r,lip⟩ := near
      have f : F r≤1 := le_trans (on r) lip
      have gone : ¬Eligible42 n (k+1) w b r := by
        intro can
        have z := active r can
        omega
      obtain ⟨a,can⟩ := hasEligible42 nn st win
      have aStock := on a
      have aFloor := active a can
      have kRoom : 2≤k+1 := by have z := can.1; omega
      obtain ⟨ret,oppDead⟩ := retiredNear46 kRoom st.1 lip gone
      obtain ⟨v,rv,av⟩ := chooseView46 (r:=r) (a:=a)
        (fun ea => gone (by simpa only [ea] using can))
        (fun ea => oppDead (by simpa only [ea] using can))
      have cap (s : Side42) (e : Eligible42 n (k+1) w b s) : sideDist42 n s w≤L-δ := by
        have wlim := e.2
        have db := (debit r).2
        have nlim := raw r
        have headsNat : h≤j+1 := by
          have bit : bit41 last≤1 := by cases last <;> decide
          omega
        omega
      have only : Only46 n (k+1) w b a := by
        intro s hs
        rcases sidesView46 v s with es|es|es|es
        · exact (gone (by simpa only [es,rv] using hs)).elim
        · exact (oppDead (by simpa only [es,rv] using hs)).elim
        · exact es.trans av
        · have h1 := cap a can
          have h2 : sideDist42 n (opposite46 a) w≤L-δ := by simpa only [es,av] using cap s hs
          have eq := oppDepth46 n a w
          omega
      have far : ((k+1:ℕ):ℤ)+2≤(view46 n v w).2 := by simpa only [viewY46,rv] using ret
      have wall : (view46 n v b).2≤1 := by simpa only [viewY46,rv] using lip
      have limit := wallBill46 (v:=v) (m:=F a) nn st win
        (by simpa only [av] using only) far wall (by simpa only [av] using aStock)
      have bill : F a+sideDist42 n a w-2≤((k+1:ℕ):ℤ) := by simpa only [av] using limit
      have debt := raw a
      exact done a can (Or.inr ⟨v,av,only,far,wall⟩) (by omega)
    have real : ∀ s, 2≤sideDist42 n s b := by
      intro s
      by_contra! h
      exact near ⟨s,by omega⟩
    have nonneg : ∀ s, 0≤F s := by
      intro s
      rw [formula s]
      exact le_max_left _ _
    obtain ⟨U,Q,law,_,responses⟩ := win
    rcases law with km|qm
    · have eq := km.1; subst Q
      have mv : WMove n w q b U q := Or.inl km
      obtain ⟨B,r,stay⟩ := keepKing45 hold km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := responses B r
      have rnk : h≤j+1+bit41 false := by cases last <;> simp [bit41] at rank ⊢ <;> omega
      exact ih (p.king mv r noc) (by omega) count rnk formula debit room (by simp)
        (stay.resolve_left noc) (stepStart st mv r noc) tail
    · have eq := qm.1; subst U
      have mv : WMove n w q b w Q := Or.inr qm
      obtain ⟨B,r,stay⟩ := clippedFrame45 nonneg room on real qm.2.2.2.1
        (apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1)
      obtain ⟨noc,tail⟩ := responses B r
      have kept := stay.resolve_left noc
      let R' : R45 := fun s=>R s+repair45 n F b s
      have next (s : Side42) :
          clipQueen45 n F b s=max 0 (L-5-((z+1:ℕ):ℤ)-R' s) := by
        calc
          _ = max 0 ((L-5-(z:ℤ)-R s)-1-repair45 n F b s) :=
            clipBook46 _ _ _ (formula s) (repairRange45 n F b s).1
          _ = _ := by simp [R']; congr 1; omega
      have cost (s : Side42) : 0≤R' s ∧ R' s≤((h+head45 last:ℕ):ℤ) := by
        have old := debit s
        have eps := repairRange45 n F b s
        cases last
        · simp [head45,R']; omega
        · have no := noRepair45 (fresh rfl s)
          simpa [head45,R',no] using old
      have rnk : h+head45 last≤j+bit41 true := by
        cases last <;> simp [head45,bit41] at rank ⊢ <;> omega
      have counting : d+bit41 last+(h+head45 last)=z+1 := by have no := bitHead45 last; omega
      exact ih (p.queen mv (changed41 qm.2.2.2.2) r noc) (by omega) counting rnk next cost
        (clipDown46 nonneg room) (fun _ => kept.2) kept.1 (stepStart st mv r noc) tail

/-- Continue the early rectangle through every thin but retired
promise, until it either thins on a live face or meets the real
0/1 rail. The rail case uses no future Queen-block debits. -/
theorem rootJoin46 {n K : ℕ} {L δ : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (plus : 0<δ) (short : L+4+(K:ℤ)≤3*L-4-δ)
    (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    Nonempty (Join46 n K L) := by
  have st : Start n (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by
    have sep : ¬DefenseLine (checkQ43 L) (westSeat43 L) := by simp [DefenseLine] <;> omega
    exact ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
      by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,abs_le,Prod.ext_iff],centre_not_attacked sep⟩
  exact joinedWalk46 (h:=0) (F:=fun _=>L-5) (R:=fun _=>0) board big plus short
    (Tape41.nil : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 0 0 0 false
      (lowWhite43 L) (checkQ43 L) (westSeat43 L))
    (by simp) (by simp) (by simp) (by intro s; simp [max_eq_right (by omega : 0≤L-5)])
    (by simp) (by simp [width45]; omega) (by simp)
    (fiveFrame45 board big namedFive44.1) st win

theorem rootSectorBill46 {n K : ℕ} {L : ℤ} (t : Join46 n K L) :
    0≤kingCredit45 n (lowWhite43 L) t.w t.j t.a ∧
    3*L-4+kingCredit45 n (lowWhite43 L) t.w t.j t.a+
        (sideDist42 n t.a (lowWhite43 L)-(L-1))≤L+4+(K:ℤ)+t.repairs t.a ∧
    3*L-4≤L+4+(K:ℤ)+(t.heads:ℤ) +
       (L-1-sideDist42 n t.a (lowWhite43 L)) := by
  obtain ⟨_,S,R,_,_,r⟩ := sideCounts42 t.path t.a
  have travel : 0≤kingCredit45 n (lowWhite43 L) t.w t.j t.a := by
    unfold kingCredit45
    omega
  have debt := (t.debit t.a).2
  have bill := t.bill
  refine ⟨travel,?_,?_⟩
  · unfold kingCredit45; omega
  · unfold kingCredit45 at travel; omega

#print axioms rootJoin46
#print axioms rootSectorBill46
end OMA.S_oeis_a225551.SolLower46
