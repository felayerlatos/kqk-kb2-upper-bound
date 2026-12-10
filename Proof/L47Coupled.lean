import L47Meter

namespace OMA.S_oeis_a225551.SolLower47
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44 SolLower45 SolLower46
open private apart41 changed41 from L41Rebate
open private clipDown46 clipBook46 from L46Join
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def initial47 (n : ℕ) (L : ℤ) (s : Side42) : ℤ :=
  sideDist42 n s (westSeat43 L)-(L-5)

structure Coupled47 (n K : ℕ) (L : ℤ) where
  cut : Join46 n K L
  D : R45
  P : R45
  history : List Round47
  tags : Tags47 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) cut.path history D P
  book : Book47 (initial47 n L cut.a) (cut.F cut.a) (sideDist42 n cut.a cut.b)
    (cut.repairs cut.a) (D cut.a) (P cut.a)

private theorem coupledWalk47 {n K j z d h k : ℕ} {L δ : ℤ} {w q b : P45}
    {F R D P : R45} {last : Bool} {hist : List Round47}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (plus : 0<δ) (short : L+4+(K:ℤ)≤3*L-4-δ)
    (p : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last w q b)
    (tag : Tags47 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) p hist D P)
    (bank : ∀ s, Eligible42 n k w b s →
      Book47 (initial47 n L s) (F s) (sideDist42 n s b) (R s) (D s) (P s))
    (time : j+z+k=K) (count : d+h=z) (rank : h≤j+bit41 last)
    (formula : ∀ s, F s=max 0 (L-5-(z:ℤ)-R s))
    (debit : ∀ s, 0≤R s ∧ R s≤(h:ℤ))
    (room : width45 n F) (fresh : last=true → ∀ s, F s+1≤sideDist42 n s b)
    (hold : Keep45 n (floors45 n F) q k w b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (Coupled47 n K L) := by
  induction k generalizing j z d h w q b F R D P last hist with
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
        Nonempty (Coupled47 n K L) :=
      ⟨⟨⟨j,z,d,h,k+1,last,w,q,b,F,R,a,p,time,count,rank,formula,debit,on,st,win,can,mode,bill⟩,
        D,P,hist,tag,bank a can⟩⟩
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
      have nextBook (s : Side42) (can : Eligible42 n k U B s) :
          Book47 (initial47 n L s) (F s) (sideDist42 n s B) (R s)
            (D s+whiteCost47 n s w U) (P s+jointStep47 n s w U b B) :=
        kingBook47 mv r (bank s (eligibleBack42 mv r can))
      exact ih (p.king mv r noc) (Tags47.king (mv:=mv) (r:=r) (noc:=noc) tag) nextBook (by omega) count rnk formula debit room
        (by simp) (stay.resolve_left noc) (stepStart st mv r noc) tail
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
      have nextBook (s : Side42) (can : Eligible42 n k w B s) :
          Book47 (initial47 n L s) (clipQueen45 n F b s) (sideDist42 n s B) (R' s) (D s) (P s) := by
        have old := eligibleBack42 mv r can
        exact queenBook47 (on s) (active s old) r (bank s old)
      exact ih (p.queen mv (changed41 qm.2.2.2.2) r noc) (Tags47.queen (mv:=mv) (change:=changed41 qm.2.2.2.2) (r:=r) (noc:=noc) tag) nextBook
        (by omega) counting rnk next cost (clipDown46 nonneg room) (fun _ => kept.2) kept.1
        (stepStart st mv r noc) tail

/-- Continue the early rectangle through every thin but retired
promise, until it either thins on a live face or meets the real
0/1 rail. The rail case uses no future Queen-block debits. -/
theorem rootCoupled47 {n K : ℕ} {L δ : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (plus : 0<δ) (short : L+4+(K:ℤ)≤3*L-4-δ)
    (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    Nonempty (Coupled47 n K L) := by
  have st : Start n (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by
    have sep : ¬DefenseLine (checkQ43 L) (westSeat43 L) := by simp [DefenseLine] <;> omega
    exact ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
      by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,abs_le,Prod.ext_iff],centre_not_attacked sep⟩
  exact coupledWalk47 (h:=0) (F:=fun _=>L-5) (R:=fun _=>0) (D:=fun _=>0) (P:=fun _=>0)
    board big plus short
    (Tape41.nil : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 0 0 0 false
      (lowWhite43 L) (checkQ43 L) (westSeat43 L)) Tags47.nil
    (by intro s _; exact ⟨by simp [initial47],Or.inl rfl⟩)
    (by simp) (by simp) (by simp) (by intro s; simp [max_eq_right (by omega : 0≤L-5)])
    (by simp) (by simp [width45]; omega) (by simp)
    (fiveFrame45 board big namedFive44.1) st win

theorem bonus47 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (a : Side42) :
    0≤sideDist42 n a (lowWhite43 L)-(L-1) ∧
    4≤initial47 n L a+sideDist42 n a (lowWhite43 L)-(L-1) := by
  cases a <;> simp [initial47,sideDist42] <;> omega

/-- Exact active-face invoice, with joint forward King rounds in
place of the previous coarse count of separated Queen blocks.
It uses the same reply as the rectangle and the same wall lemma. -/
theorem rootJointBill47 {n K : ℕ} {L δ : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (plus : 0<δ) (short : L+4+(K:ℤ)≤3*L-4-δ)
    (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    ∃ c : Coupled47 n K L, 0<c.cut.repairs c.cut.a ∧
      3*L-5+initial47 n L c.cut.a+
        (sideDist42 n c.cut.a (lowWhite43 L)-(L-1))≤
        L+4+(K:ℤ)+c.P c.cut.a ∧
      3*L-1≤L+4+(K:ℤ)+c.P c.cut.a := by
  obtain ⟨c⟩ := rootCoupled47 board big plus short win
  have all := rootSectorBill46 c.cut
  have f := taggedCost47 c.tags c.cut.a
  have debit := (c.cut.debit c.cut.a).1
  have gain := bonus47 board c.cut.a
  have mustPay : 0<c.cut.repairs c.cut.a := by omega
  have account : c.cut.repairs c.cut.a+initial47 n L c.cut.a≤
      1+c.D c.cut.a+c.P c.cut.a := c.book.last.resolve_left (by omega)
  exact ⟨c,mustPay,by omega,by omega⟩

#print axioms rootCoupled47
#print axioms rootJointBill47
end OMA.S_oeis_a225551.SolLower47
