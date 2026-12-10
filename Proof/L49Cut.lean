import L49Lead

namespace OMA.S_oeis_a225551.SolLower49
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower48
open private changed41 from L41Rebate
open private mateEdge from L6Ledger
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev ReplyPolicy49 := ℕ → ℕ → P45 → P45 → P45 → P45 → P45 → P45 → Prop

/-- The policy only owes a choice on an interior continuation of the
given short Win. It sees the actual White move, not its next move. -/
def Ready49 (n K : ℕ) (R : ReplyPolicy49) : Prop :=
  ∀ {j z k : ℕ} {w q b U V : P45}, j+z+(k+1)=K →
    Start n w q b → WMove n w q b U V →
    (∀ a, 2≤sideDist42 n a b) →
    (∀ f, BMove n U V b f → f≠V ∧ Win n k U V f) →
    (∃ f, BMove n U V b f) →
    ∃ f, BMove n U V b f ∧ R j z w q b U V f

/-- Every proper predecessor is still outside all physical strips.
The policy relation records each actual selected reply, so a bound
on this trace need not combine moves from different defences. -/
inductive RealTape49 (n : ℕ) (R : ReplyPolicy49) (A H C : P45) :
    ℕ → ℕ → ℕ → Bool → P45 → P45 → P45 → Prop
  | nil : RealTape49 n R A H C 0 0 0 false A H C
  | king {j z d : ℕ} {last : Bool} {w q b U f : P45} :
      RealTape49 n R A H C j z d last w q b →
      (∀ a, 2≤sideDist42 n a b) → R j z w q b U q f →
      WMove n w q b U q → BMove n U q b f → f≠q →
      RealTape49 n R A H C (j+1) z d false U q f
  | queen {j z d : ℕ} {last : Bool} {w q b V f : P45} :
      RealTape49 n R A H C j z d last w q b →
      (∀ a, 2≤sideDist42 n a b) → R j z w q b w V f →
      WMove n w q b w V → V≠q → BMove n w V b f → f≠V →
      RealTape49 n R A H C j (z+1) (d+bit41 last) true w V f

theorem RealTape49.tape {n j z d : ℕ} {R : ReplyPolicy49} {A H C w q b : P45} {last : Bool}
    (p : RealTape49 n R A H C j z d last w q b) : Tape41 n A H C j z d last w q b := by
  induction p with
  | nil => exact Tape41.nil
  | king _ _ _ mv rep noc ih => exact ih.king mv rep noc
  | queen _ _ _ mv ch rep noc ih => exact ih.queen mv ch rep noc

structure RealCut49 (n K : ℕ) (R : ReplyPolicy49) (A H C : P45) where
  j : ℕ
  z : ℕ
  d : ℕ
  k : ℕ
  last : Bool
  w : P45
  q : P45
  b : P45
  path : RealTape49 n R A H C j z d last w q b
  time : j+z+k=K
  st : Start n w q b
  tail : Win n k w q b
  near : ∃ r, sideDist42 n r b≤1

private theorem runReal49 {n K j z d k : ℕ} {R : ReplyPolicy49} {A H C w q b : P45} {last : Bool}
    (ready : Ready49 n K R) (p : RealTape49 n R A H C j z d last w q b)
    (time : j+z+k=K) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (RealCut49 n K R A H C) := by
  induction k generalizing j z d last w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases hit : ∃ r, sideDist42 n r b≤1
    · exact ⟨⟨j,z,d,k+1,last,w,q,b,p,time,st,win,hit⟩⟩
    push Not at hit
    have geo (r : Side42) : 2≤sideDist42 n r b := by have a := hit r; omega
    obtain ⟨U,V,mv,live,all⟩ := win
    have existsRep : ∃ f, BMove n U V b f := by
      by_contra! no
      have no' : ¬∃ f, BMove n U V b f := fun ⟨f,h⟩=>no f h
      have edge := mateEdge st mv (live.resolve_right no') no'
      have board := st.2.2.1
      have c : b.1=0 ∨ b.1=(n:ℤ)-1 ∨ b.2=0 ∨ b.2=(n:ℤ)-1 := by
        simp [Edge,OnBoard] at edge board
        omega
      rcases c with c|c|c|c
      · have h := geo .west; simp [sideDist42,c] at h
      · have h := geo .east; simp [sideDist42,c] at h
      · have h := geo .south; simp [sideDist42,c] at h
      · have h := geo .north; simp [sideDist42,c] at h
    obtain ⟨f,rep,chosen⟩ := ready time st mv geo all existsRep
    obtain ⟨noc,tail⟩ := all f rep
    have st' := stepStart st mv rep noc
    rcases mv with km|qm
    · have eq := km.1
      subst V
      exact ih (p.king geo chosen (Or.inl km) rep noc) (by omega) st' tail
    · have eq := qm.1
      subst U
      exact ih (p.queen geo chosen (Or.inr qm) (changed41 qm.2.2.2.2) rep noc) (by omega) st' tail

theorem firstReal49 {n K : ℕ} {R : ReplyPolicy49} {A H C : P45}
    (ready : Ready49 n K R) (st : Start n A H C) (win : Win n K A H C) :
    Nonempty (RealCut49 n K R A H C) :=
  runReal49 ready RealTape49.nil (by simp) st win

/-- At the first physical strip, a live strip face pays by approach
alone. If every nearby face is retired, the arrival time rules out
two opposite perpendicular faces and the surviving face pays the
true rail bill. Neither branch needs a declared frame floor. -/
theorem realCutBill49 {n K : ℕ} {L : ℤ} {R : ReplyPolicy49}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (short : L+4+(K:ℤ)<3*L-1)
    (c : RealCut49 n K R (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    ∃ a, Eligible42 n c.k c.w c.b a ∧
      3*L+eastWestOffset49 a≤L+4+(K:ℤ)+
        lead49 n a (lowWhite43 L) (westSeat43 L) c.w c.b (c.j+c.z) := by
  have nn : 2≤n := by omega
  suffices bill : ∃ a, Eligible42 n c.k c.w c.b a ∧ sumDepth49 n a c.w c.b-2≤(c.k:ℤ) by
    obtain ⟨a,e,b⟩ := bill
    have h := settleLead49 (A:=lowWhite43 L) (C:=westSeat43 L) c.time b
    rw [namedSum49 board] at h
    exact ⟨a,e,by omega⟩
  by_cases live : ∃ a, sideDist42 n a c.b≤1 ∧ Eligible42 n c.k c.w c.b a
  · obtain ⟨a,small,can⟩ := live
    exact ⟨a,can,by have ws := can.2; unfold sumDepth49; omega⟩
  obtain ⟨r,near⟩ := c.near
  have dead (s : Side42) (a : sideDist42 n s c.b≤1) : ¬Eligible42 n c.k c.w c.b s :=
    fun h=>live ⟨s,a,h⟩
  obtain ⟨a,can⟩ := hasEligible42 nn c.st c.tail
  have atLeast : 2≤c.k := by
    by_contra! h
    have x := can.1
    exact dead a (by omega) can
  obtain ⟨gap,opp⟩ := retiredNear46 atLeast c.st.1 near (dead r near)
  have prior (s : Side42) : L-3≤sideDist42 n s (westSeat43 L) := by
    cases s <;> simp [sideDist42] <;> omega
  have walk := tapeBlackDepth49 c.path.tape r
  have te := c.time
  have cap : (c.k:ℤ)+1<L := by have h := prior r; omega
  obtain ⟨v,y,x⟩ := chooseView46 (r:=r) (a:=a)
    (fun eq=>dead r near (by simpa only [eq] using can))
    (fun eq=>opp (by simpa only [eq] using can))
  have only : Only46 n c.k c.w c.b (target46 v) := by
    intro s can'
    rcases sidesView46 v s with es|es|es|es
    · exact (dead r near (by simpa only [es,y] using can')).elim
    · exact (opp (by simpa only [es,y] using can')).elim
    · exact es
    · have first := can.2
      have other := can'.2
      rw [es,x,oppDepth46] at other
      omega
  have lim := wallBill46 (m:=sideDist42 n (target46 v) c.b) nn c.st c.tail only
    (by simpa only [viewY46,y] using gap) (by simpa only [viewY46,y] using near) (le_refl _)
  exact ⟨a,can,by simpa only [sumDepth49,add_comm,x] using lim⟩

theorem namedFirstReal49 {n K : ℕ} {L : ℤ} {R : ReplyPolicy49}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (short : L+4+(K:ℤ)<3*L-1)
    (ready : Ready49 n K R) (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    ∃ c : RealCut49 n K R (lowWhite43 L) (checkQ43 L) (westSeat43 L),
      ∃ a, Eligible42 n c.k c.w c.b a ∧
        3*L+eastWestOffset49 a≤L+4+(K:ℤ)+
          lead49 n a (lowWhite43 L) (westSeat43 L) c.w c.b (c.j+c.z) := by
  have st : Start n (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by
    have sep : ¬DefenseLine (checkQ43 L) (westSeat43 L) := by simp [DefenseLine] <;> omega
    exact ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
      by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,abs_le,Prod.ext_iff],centre_not_attacked sep⟩
  obtain ⟨cut⟩ := firstReal49 ready st win
  exact ⟨cut,realCutBill49 board big short cut⟩


/-- To raise the named-root slope it now suffices to bound signed
joint progress at first physical contact, on one admissible strategy.
No virtual thin-floor stop remains in the hypotheses. -/
theorem namedLeadCriterion49 {n K : ℕ} {L goal : ℤ} {R : ReplyPolicy49}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (goalCap : goal≤3*L-1)
    (ready : Ready49 n K R)
    (meter : ∀ (c : RealCut49 n K R (lowWhite43 L) (checkQ43 L) (westSeat43 L)) (a : Side42),
      Eligible42 n c.k c.w c.b a →
      goal+lead49 n a (lowWhite43 L) (westSeat43 L) c.w c.b (c.j+c.z)≤
        3*L+eastWestOffset49 a)
    (win : Win n K (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    goal≤L+4+(K:ℤ) := by
  by_contra! fast
  obtain ⟨c,a,can,bill⟩ := namedFirstReal49 board big (by omega) ready win
  have h := meter c a can
  omega

#print axioms RealTape49.tape
#print axioms firstReal49
#print axioms realCutBill49
#print axioms namedFirstReal49
#print axioms namedLeadCriterion49
end OMA.S_oeis_a225551.SolLower49
