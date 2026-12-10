module
public import L10Splice
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geoc" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,
    coreFrame,DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff]
    <;> omega))

private theorem nOff {s : ℕ} {p f : Pt} (good : ¬DefenseLine p f) :
    Free ((north s).toFun (place s p)) ((north s).toFun (place s f)) := by
  intro line
  simp [north,coreFrame,Frame4.mirror,Frame4.chain,Frame4.transpose,
    DeepArrival.FileMirror.rot,tr,N,DefenseLine] at line
  unfold DefenseLine at good
  omega

private theorem sOff {s : ℕ} {p f : Pt} (good : ¬DefenseLine p f) :
    Free ((south s).toFun (place s p)) ((south s).toFun (place s f)) := by
  simpa [south,coreFrame,Frame4.identity,Free] using (liftOff (s:=s) good)

/-- Recover the original ray and its single northwest obstruction. -/
private theorem rayAtBank {s : ℕ} {p : Pt}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    DefenseLine (4,5) p ∧ p≠(1,8) := by
  rcases m with ⟨_,_,a,_⟩|⟨_,_,_,_,r⟩
  · exact (a.1 rfl).elim
  · constructor
    · obtain ⟨d,hd,j,_,eq,_⟩:=r
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [DefenseLine,tr,Prod.ext_iff] at eq ⊢ <;> omega
    · rintro rfl
      obtain ⟨d,hd,j,_,eq,clear⟩:=r
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [tr,Prod.ext_iff] at eq <;> try omega
      exact clear 1 (by decide) (by omega) (Or.inl (by geoc))

private theorem offThreeUp {p : Pt} {k : ℤ}
    (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (a : DefenseLine p (0,k+2)) (b : DefenseLine p (1,k+2)) (c : DefenseLine p (1,k+1)) :
    p=(1,k+3) := by
  simp [DefenseLine,Prod.ext_iff] at *
  by_cases hx : p.1=1 <;> omega

private theorem safeSouth {s j : ℕ} {p V a : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (safe : ¬DefenseLine p a)
    (_x : V.1=(s:ℤ)+1) (y : (s:ℤ)+k+2≤V.2)
    (credit : 0≤pathDebt (center s) V j) (which : a=(0,k-1) ∨ a=(1,k-1) ∨ a=(1,k)) :
    BMove (N s) V (place s p) (place s (0,k)) (place s a) ∧
      Fence s (south s) ((s:ℤ)+k) 0 (s:ℤ) j 2 V (place s p) (place s a) := by
  unfold ShortRow at rows
  rcases which with rfl|rfl|rfl <;> exact
    ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff safe),
      ⟨by omega,by omega,⟨(south s).toFun (place s (0,k)),by geoc,by geoc,sOff safe,
        by geoc,by geoc,by geoc,sOff lo⟩,by geoc,by omega⟩⟩

private theorem safeNorth {s j : ℕ} {p V a : Pt} {k m : ℤ}
    (rows : ShortRow k) (big : 1≤s) (hi : ¬DefenseLine p (0,k+1)) (safe : ¬DefenseLine p a)
    (_x : V.1=(s:ℤ)+1) (y : V.2≤(s:ℤ)+k-1)
    (floor : 0≤m) (layer : m≤(s:ℤ) ∧ m≤(s:ℤ)+6-k)
    (credit : (s:ℤ)-m≤pathDebt (center s) V j)
    (which : a=(0,k+2) ∨ a=(1,k+2) ∨ a=(1,k+1)) :
    BMove (N s) V (place s p) (place s (0,k+1)) (place s a) ∧
      Fence s (north s) ((s:ℤ)+7-k) 0 m j 2 V (place s p) (place s a) := by
  unfold ShortRow at rows
  rcases which with rfl|rfl|rfl <;> exact
    ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff safe),
      ⟨floor,by omega,⟨(north s).toFun (place s (0,k+1)),by geoc,by geoc,nOff safe,
        by geoc,by geoc,by geoc,nOff hi⟩,by geoc,by omega⟩⟩

/-- Consecutive King moves after the direct short mount, on the
    fixed queen. The time envelope and the actual seat parity are
    essential for the two possible one-layer turns. -/
def ShortCycle (s t : ℕ) (k : ℤ) (w b : Pt) : Prop :=
  (s:ℤ)+2≤w.1 ∧ (s:ℤ)+3-(t:ℤ)≤w.1 ∧ w.2≤(s:ℤ)+6+(t:ℤ) ∧
    0≤pathDebt (center s) w (t+2) ∧
    b=place s (0,if t%2=0 then k+1 else k)

theorem shortCycleEntry (s : ℕ) (k : ℤ) :
    ShortCycle s 0 k (W0 s) (place s (0,k+1)) := by
  refine ⟨by geoc,by geoc,by geoc,?_,by simp⟩
  change 0≤pathDebt (center s) (W0 s) 2
  rw [shiftedDebt]
  decide

def Turned (s j : ℕ) (w q b : Pt) : Prop :=
  ∃ F : Frame4 (N s), ∃ H m : ℤ, (s:ℤ)-1≤m ∧ m≤(s:ℤ) ∧ Fence s F H 0 m j 2 w q b

private theorem keepNorth {s j : ℕ} {p V : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (y : V.2≤(s:ℤ)+k-2) (credit : 0≤pathDebt (center s) V j) :
    BMove (N s) V (place s p) (place s (0,k)) (place s (0,k+1)) ∧
      Turned s j V (place s p) (place s (0,k+1)) := by
  unfold ShortRow at rows
  exact ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff hi),
    north s,(s:ℤ)+8-k,(s:ℤ),by omega,by omega,
      ⟨by omega,by omega,⟨(north s).toFun (place s (0,k)),
        by geoc,by geoc,nOff hi,by geoc,by geoc,by geoc,nOff lo⟩,by geoc,by omega⟩⟩

private theorem backNorth {s j : ℕ} {p V : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (y : V.2≤(s:ℤ)+k-2) (credit : 0≤pathDebt (center s) V j) :
    BMove (N s) V (place s p) (place s (0,k+1)) (place s (0,k)) ∧
      Turned s j V (place s p) (place s (0,k)) := by
  unfold ShortRow at rows
  exact ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff lo),
    north s,(s:ℤ)+8-k,(s:ℤ),by omega,by omega,
      ⟨by omega,by omega,⟨(north s).toFun (place s (0,k+1)),
        by geoc,by geoc,nOff lo,by geoc,by geoc,by geoc,nOff hi⟩,by geoc,by omega⟩⟩

private theorem keepSouth {s j : ℕ} {p V : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (y : (s:ℤ)+k+3≤V.2) (credit : 0≤pathDebt (center s) V j) :
    BMove (N s) V (place s p) (place s (0,k+1)) (place s (0,k)) ∧
      Turned s j V (place s p) (place s (0,k)) := by
  unfold ShortRow at rows
  exact ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff lo),
    south s,(s:ℤ)+k+1,(s:ℤ),by omega,by omega,
      ⟨by omega,by omega,⟨(south s).toFun (place s (0,k+1)),
        by geoc,by geoc,sOff lo,by geoc,by geoc,by geoc,sOff hi⟩,by geoc,by omega⟩⟩

private theorem backSouth {s j : ℕ} {p V : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (y : (s:ℤ)+k+3≤V.2) (credit : 0≤pathDebt (center s) V j) :
    BMove (N s) V (place s p) (place s (0,k)) (place s (0,k+1)) ∧
      Turned s j V (place s p) (place s (0,k+1)) := by
  unfold ShortRow at rows
  exact ⟨replyOffRay (by geoc) (by geoc) (by geoc) (liftOff hi),
    south s,(s:ℤ)+k+1,(s:ℤ),by omega,by omega,
      ⟨by omega,by omega,⟨(south s).toFun (place s (0,k)),
        by geoc,by geoc,sOff hi,by geoc,by geoc,by geoc,sOff lo⟩,by geoc,by omega⟩⟩

/-- Any delay at the direct short pair, then all fixed-queen king
    departures to the two perpendicular sides. A zero reserve for
    s=0 is already settled before this lemma is needed. -/
theorem shortCycleStep {s t : ℕ} {p w b V : Pt} {k : ℤ}
    (big : 1≤s) (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p))
    (h : ShortCycle s t k w b) (move : WMove (N s) w (place s p) b V (place s p)) :
    ∃ f, BMove (N s) V (place s p) b f ∧
      (ShortCycle s (t+1) k V f ∨ Turned s (t+3) V (place s p) f) := by
  have ks := rows
  unfold ShortRow at ks
  obtain ⟨wx,lower,upper,bank,seat⟩:=h
  obtain ⟨adj,_,no⟩:=sameQueenKing move
  have bounds := adj.2
  simp only [abs_le] at bounds
  have xlo : (s:ℤ)+3-((t:ℤ)+1)≤V.1 := by omega
  have yhi : V.2≤(s:ℤ)+6+((t:ℤ)+1) := by omega
  have credit : 0≤pathDebt (center s) V (t+3) := by
    have step := spreadStep (A:=center s) adj
    unfold pathDebt at *
    omega
  obtain ⟨ray,blocked⟩:=rayAtBank qm
  by_cases parity : t%2=0
  · simp only [parity,if_true] at seat
    subst b
    by_cases stay : (s:ℤ)+2≤V.1
    · have odd : ¬(t+1)%2=0 := by omega
      refine ⟨place s (0,k),replyOffRay (by geoc) (by geoc) (by geoc) (liftOff lo),
        Or.inl ⟨stay,by push_cast; exact xlo,by push_cast; exact yhi,?_,by simp [odd]⟩⟩
      simpa [Nat.add_assoc] using credit
    · have x : V.1=(s:ℤ)+1 := by omega
      have side : V.2≤(s:ℤ)+k-1 ∨ (s:ℤ)+k+3≤V.2 := by
        simp [KAdj,abs_le,Prod.ext_iff,tr,x] at no
        omega
      rcases side with down|up
      · by_cases easy : V.2≤(s:ℤ)+k-2
        · obtain ⟨r,g⟩:=backNorth rows lo hi easy credit
          exact ⟨_,r,Or.inr g⟩
        · have forbid : p≠(1,k+3) := by
            intro eq
            subst p
            rcases ks with rfl|rfl|rfl
            · exact blocked rfl
            · exact (by simp [DefenseLine] : ¬DefenseLine (4,5) (1,9)) ray
            · exact (by simp [DefenseLine] : ¬DefenseLine (4,5) (1,10)) ray
          have free : ∃ a : Pt, ¬DefenseLine p a ∧ (a=(0,k+2) ∨ a=(1,k+2) ∨ a=(1,k+1)) := by
            by_cases A : DefenseLine p (0,k+2)
            · by_cases B : DefenseLine p (1,k+2)
              · by_cases C : DefenseLine p (1,k+1)
                · exact (forbid (offThreeUp lo hi A B C)).elim
                · exact ⟨_,C,Or.inr (Or.inr rfl)⟩
              · exact ⟨_,B,Or.inr (Or.inl rfl)⟩
            · exact ⟨_,A,Or.inl rfl⟩
          obtain ⟨a,off,shape⟩:=free
          by_cases upperRow : k=7
          · have y : V.2=(s:ℤ)+6 := by omega
            have plus : 1≤pathDebt (center s) V (t+3) := by
              have dist : spread (center s) V=3 := by
                simp [spread,center,tr,x,y] <;> decide
              unfold pathDebt
              omega
            obtain ⟨r,g⟩:=safeNorth (j:=t+3) rows big hi off x down (m:=(s:ℤ)-1)
              (by omega) (by omega) (by omega) shape
            exact ⟨_,r,Or.inr ⟨north s,(s:ℤ)+7-k,(s:ℤ)-1,by omega,by omega,g⟩⟩
          · obtain ⟨r,g⟩:=safeNorth (j:=t+3) rows big hi off x down (m:=(s:ℤ))
              (by omega) (by omega) (by omega) shape
            exact ⟨_,r,Or.inr ⟨north s,(s:ℤ)+7-k,(s:ℤ),by omega,by omega,g⟩⟩
      · obtain ⟨r,g⟩:=keepSouth rows lo hi up credit
        exact ⟨_,r,Or.inr g⟩
  · simp only [parity,if_false] at seat
    subst b
    by_cases stay : (s:ℤ)+2≤V.1
    · have even : (t+1)%2=0 := by omega
      refine ⟨place s (0,k+1),replyOffRay (by geoc) (by geoc) (by geoc) (liftOff hi),
        Or.inl ⟨stay,by push_cast; exact xlo,by push_cast; exact yhi,?_,by simp [even]⟩⟩
      simpa [Nat.add_assoc] using credit
    · have x : V.1=(s:ℤ)+1 := by omega
      have side : V.2≤(s:ℤ)+k-2 ∨ (s:ℤ)+k+2≤V.2 := by
        simp [KAdj,abs_le,Prod.ext_iff,tr,x] at no
        omega
      rcases side with down|up
      · obtain ⟨r,g⟩:=keepNorth rows lo hi down credit
        exact ⟨_,r,Or.inr g⟩
      · by_cases easy : (s:ℤ)+k+3≤V.2
        · obtain ⟨r,g⟩:=backSouth rows lo hi easy credit
          exact ⟨_,r,Or.inr g⟩
        · by_cases bad : p=(1,k-2)
          · subst p
            have rk : k=7 := by
              simp [DefenseLine] at ray
              omega
            subst k
            have split : V=PSplit s := by simp [tr,Prod.ext_iff]; omega
            subst V
            have ⟨r,g⟩:=paidBreachRepair big (t:=t) (by omega) (by simp [tr] at yhi; omega)
            exact ⟨_,r,Or.inr ⟨south s,_,_,by omega,by omega,g⟩⟩
          · have free : ∃ a : Pt, ¬DefenseLine p a ∧ (a=(0,k-1) ∨ a=(1,k-1) ∨ a=(1,k)) := by
              by_cases A : DefenseLine p (0,k-1)
              · by_cases B : DefenseLine p (1,k-1)
                · by_cases C : DefenseLine p (1,k)
                  · exact (bad (offThree lo hi A B C)).elim
                  · exact ⟨_,C,Or.inr (Or.inr rfl)⟩
                · exact ⟨_,B,Or.inr (Or.inl rfl)⟩
              · exact ⟨_,A,Or.inl rfl⟩
            obtain ⟨a,off,shape⟩:=free
            obtain ⟨r,g⟩:=safeSouth rows lo off x up credit shape
            exact ⟨_,r,Or.inr ⟨south s,_,_,by omega,by omega,g⟩⟩

#print axioms shortCycleEntry
#print axioms shortCycleStep
end OMA.S_oeis_a225551.SolLower10
