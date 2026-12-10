import L44Ledger

namespace OMA.S_oeis_a225551.SolLower44
open KnightRun Shared SolLower1 SolLower15 SolLower41 SolLower42 SolLower43
open private apart41 edgeMono41 from L41Rebate
open private holdDepth41 from L41Rhythm
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev Vector44 := Side42 → ℤ

def ApproachV44 (n k : ℕ) (e : Vector44) (w b : P41) : Prop :=
  ∀ s, Eligible42 n k w b s → e s≤sideDist42 n s w

def ReturnV44 (n k : ℕ) (C : ℤ) (f : Vector44) (w b : P41) : Prop :=
  ∀ s, Eligible42 n k w b s → f s≤returnDist43 n C s w

def decV44 (e : Vector44) : Vector44 := fun s => e s-1

private theorem approachKing44 {n k : ℕ} {e : Vector44} {w q b U B : P41}
    (a : ApproachV44 n (k+1) e w b) (m : WMove n w q b U q) (r : BMove n U q b B) :
    ApproachV44 n k (decV44 e) U B := by
  intro s can
  have old := a s (eligibleBack42 m r can)
  have step := whiteSide42 s m
  simp [decV44]
  omega

private theorem approachQueen44 {n k : ℕ} {e : Vector44} {w q b Q B : P41}
    (a : ApproachV44 n (k+1) e w b) (m : WMove n w q b w Q) (r : BMove n w Q b B) :
    ApproachV44 n k e w B :=
  fun s can => a s (eligibleBack42 m r can)

private theorem returnKing44 {n k : ℕ} {C : ℤ} {f : Vector44} {w q b U B : P41}
    (a : ReturnV44 n (k+1) C f w b) (adj : KAdj w U) (m : WMove n w q b U q)
    (r : BMove n U q b B) : ReturnV44 n k C (decV44 f) U B := by
  intro s can
  have old := a s (eligibleBack42 m r can)
  cases s <;> simp [returnDist43,KAdj,abs_le,decV44] at adj old ⊢ <;> omega

private theorem returnQueen44 {n k : ℕ} {C : ℤ} {f : Vector44} {w q b Q B : P41}
    (a : ReturnV44 n (k+1) C f w b) (m : WMove n w q b w Q) (r : BMove n w Q b B) :
    ReturnV44 n k C f w B :=
  fun s can => a s (eligibleBack42 m r can)

private theorem returnCross44 {n k : ℕ} {C : ℤ} {f : Vector44} {w b : P41}
    (h : diag w≤C+2) (a : ReturnV44 n k C f w b) : ApproachV44 n k f w b := by
  intro s can
  have v := a s can
  cases s <;> simp [returnDist43,sideDist42,diag] at v h ⊢ <;> omega

private theorem vecHeld44 {n k : ℕ} {e : Vector44} {m : ℤ} {w q b : P41}
    (nn : 5≤n) (fit : 2*m+2≤(n:ℤ)) (nnm : 0≤m)
    (ap : ApproachV44 n k e w b) (st : Start n w q b)
    (held : Hold41 n m q k w b) (win : Win n k w q b) :
    ∃ s, Eligible42 n k w b s ∧ 2*e s+m-3≤2*(k:ℤ) := by
  induction k generalizing e m w q b with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases thin : m≤1
    · obtain ⟨s,can⟩ := hasEligible42 (by omega) st win
      have wbound := ap s can
      have due := can.2
      exact ⟨s,can,by omega⟩
    obtain ⟨U,Q,mv,_,all⟩ := win
    rcases mv with km|qm
    · have same := km.1
      subst Q
      have mO : WMove n w q b U q := Or.inl km
      obtain ⟨B,r,state⟩ := held.2 U km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all B r
      obtain ⟨s,can,db⟩ := ih fit nnm (approachKing44 ap mO r) (stepStart st mO r noc)
        (state.resolve_left noc) tail
      have db' : 2*(e s-1)+m-3≤2*(k:ℤ) := db
      exact ⟨s,eligibleBack42 mO r can,by omega⟩
    · have same := qm.1
      subst U
      have mO : WMove n w q b w Q := Or.inr qm
      obtain ⟨B,r,state⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (m:=m-2) (w:=w) (q:=Q) (b:=b) k (by omega) (by omega)
        (by simpa using held.1) qm.2.2.2.1 (apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1)
      obtain ⟨noc,tail⟩ := all B r
      obtain ⟨s,can,db⟩ := ih (by omega) (by omega) (approachQueen44 ap mO r)
        (stepStart st mO r noc) (state.resolve_left noc) tail
      exact ⟨s,eligibleBack42 mO r can,by omega⟩

theorem vecInterior44 {n k : ℕ} {e : Vector44} {g : ℤ} {w q b : P41}
    (nn : 5≤n) (fit : 2*g+2≤(n:ℤ)) (a : ApproachV44 n k e w b)
    (ed : Edge n g b) (st : Start n w q b) (win : Win n k w q b) :
    ∃ s, Eligible42 n k w b s ∧ 2*e s+g-5≤2*(k:ℤ) := by
  by_cases shallow : g≤1
  · obtain ⟨s,can⟩ := hasEligible42 (by omega) st win
    have wbound := a s can
    have due := can.2
    exact ⟨s,can,by omega⟩
  have stock : Edge n (g-2) b := edgeMono41 ed (by omega)
  have hold : Hold41 n (g-2) q k w b := by
    cases k with
    | zero => exact stock
    | succ k =>
      refine ⟨stock,?_⟩
      intro U _ _ gap
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo k (by omega) (by omega)
        (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using ed)
        st.2.2.2.2.1 gap
  obtain ⟨s,can,db⟩ := vecHeld44 nn (by omega) (by omega) a st hold win
  exact ⟨s,can,by omega⟩

/-- Unlike minimizing each profile before the move, the two disjuncts
carry the SAME edge on the same actual defended continuation. -/
theorem vecGate44 {n k : ℕ} {C m : ℤ} {e f : Vector44} {w q b : P41}
    (nn : 5≤n) (nonneg : 0≤m) (pair : DiagPair n m C q b)
    (gap : C+3≤diag w) (ap : ApproachV44 n k e w b) (ret : ReturnV44 n k C f w b)
    (st : Start n w q b) (win : Win n k w q b) :
    ∃ s, Eligible42 n k w b s ∧
      (e s+m-2≤(k:ℤ) ∨ 2*f s+m-7≤2*(k:ℤ)) := by
  induction k generalizing e f m w q b with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases thin : m≤1
    · obtain ⟨s,can⟩ := hasEligible42 (by omega) st win
      have was := ap s can
      have atTime := can.2
      exact ⟨s,can,Or.inl (by omega)⟩
    obtain ⟨U,Q,v,_,all⟩ := win
    rcases v with king|queen
    · have same := king.1; subst Q
      have mv : WMove n w q b U q := Or.inl king
      have adj := king.2.2.1
      by_cases stay : C+3≤diag U
      · obtain ⟨B,r,noc,next⟩ := diagWalk nonneg stay pair
        obtain ⟨s,ca,aa|ff⟩ := ih nonneg next stay (approachKing44 ap mv r)
          (returnKing44 ret adj mv r) (stepStart st mv r noc) (all B r).2
        · have a : e s-1+m-2≤(k:ℤ) := aa
          exact ⟨s,eligibleBack42 mv r ca,Or.inl (by omega)⟩
        · have a : 2*(f s-1)+m-7≤2*(k:ℤ) := ff
          exact ⟨s,eligibleBack42 mv r ca,Or.inr (by omega)⟩
      have room := diagRoom pair
      have deep := pair.choose_spec.1.1
      obtain ⟨B,r,ok⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (m:=m-2) (w:=U) (q:=q) (b:=b) k (by omega) (by omega)
        (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using deep)
        st.2.2.2.2.1 (apart41 king.2.2.2.2.1 king.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all B r
      obtain ⟨s,ca,bill⟩ := vecInterior44 nn (by omega : 2*(m-2)+2≤(n:ℤ))
        (returnCross44 (by omega : diag U≤C+2) (returnKing44 ret adj mv r))
        (holdDepth41 (ok.resolve_left noc)) (stepStart st mv r noc) tail
      have bb : 2*(f s-1)+(m-2)-5≤2*(k:ℤ) := bill
      exact ⟨s,eligibleBack42 mv r ca,Or.inr (by omega)⟩
    · have same := queen.1; subst U
      have mv : WMove n w q b w Q := Or.inr queen
      obtain ⟨B,r,ans⟩ := diagQueen (by omega : 1≤m) pair gap queen.2.1 queen.2.2.2.1
      obtain ⟨noc,tail⟩ := all B r
      obtain ⟨s,ca,bill⟩ := ih (by omega : 0≤m-1) (ans.resolve_left noc).2 gap
        (approachQueen44 ap mv r) (returnQueen44 ret mv r) (stepStart st mv r noc) tail
      rcases bill with a|a
      · exact ⟨s,eligibleBack42 mv r ca,Or.inl (by omega)⟩
      · exact ⟨s,eligibleBack42 mv r ca,Or.inr (by omega)⟩

/-- Place the exact two local directional distances back on an
absolute, already-spent root clock. No resetting of the prefix. -/
theorem fullVectorGate44 {n k : ℕ} {C m t : ℤ} {w q b : P41}
    (nn : 5≤n) (nonneg : 0≤m) (pair : DiagPair n m C q b)
    (gap : C+3≤diag w) (st : Start n w q b) (win : Win n k w q b) :
    ∃ s, Eligible42 n k w b s ∧
      (paid44 n t w s+m-2≤t+(k:ℤ) ∨
        2*(t+returnDist43 n C s w)+m-7≤2*(t+(k:ℤ))) := by
  obtain ⟨s,ca,a|a⟩ := vecGate44 (e:=fun s=>sideDist42 n s w) (f:=fun s=>returnDist43 n C s w)
    nn nonneg pair gap (fun _ _ => le_refl _) (fun _ _ => le_refl _) st win
  · exact ⟨s,ca,Or.inl (by unfold paid44; omega)⟩
  · exact ⟨s,ca,Or.inr (by omega)⟩

#check fullVectorGate44
#print axioms vecInterior44
#print axioms vecGate44
#print axioms fullVectorGate44
end OMA.S_oeis_a225551.SolLower44
