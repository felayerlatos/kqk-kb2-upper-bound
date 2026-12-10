import L75Spare

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower74 SolLower75
open private knightMenu74 from L74Tiles
open private apart41 changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

local macro "geo74" : tactic =>
  `(tactic| (simp [pairPoint74,hot74,frame74,uf71,cold74,knight74,clean74,sideDist42,add45,sub45,
    KAdj,Apart,DefenseLine,OnBoard,abs_le,Prod.ext_iff] at * <;> omega))

/-- Score one already gives the two low-side squares needed by
a knight shelf. This is a margin condition, not a new search. -/
theorem warmInner76 {n k : ℕ} {L d h : ℤ} {w q b : P45}
    (board : (n:ℤ)=2*L+1) (dd : 1≤d) (depth : 1≤L-h)
    (seat : pairPoint74 L d h b) (off : ¬DefenseLine q b) (good : ¬cold74 L h q b) :
    Keep45 n (floors45 n (hot74 L h)) q k w b := by
  have off' : ¬DefenseLine (sub45 b q) (0,0) := by geo74
  by_cases nk : knight74 (sub45 b q)
  · rcases knightMenu74 nk with e|e|e|e|e|e|e|e
    · apply staticHot74 (R:=[(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,-1),(1,1),(1,-1),(2,1),(2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,1),(-1,-1),(-1,1),(-2,-1),(-2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,-1),(-1,1),(-1,-1),(-2,1),(-2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(1,0),(-1,1),(1,1),(-1,2),(0,2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(-1,0),(1,1),(-1,1),(1,2),(0,2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(1,0),(-1,-1),(1,-1),(-1,-2),(0,-2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(-1,0),(1,-1),(-1,-1),(1,-2),(0,-2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74

  · obtain ⟨x,y,xt,yt,clean⟩ := cleanSquare74 off' nk
    apply staticHot74 (R:=square74 x y) depth (squareStatic74 xt yt off' clean) ?_ (by simp [square74])
    intro p hp s
    simp [square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> rcases xt with rfl|rfl <;> rcases yt with rfl|rfl <;> cases s <;> geo74

theorem hotCrossReply76 {n k : ℕ} {L d h : ℤ} {w U q b : P45}
    (board : (n:ℤ)=2*L+1) (dd : 1≤d) (depth : 1≤L-h)
    (prior : w.1+w.2+5≤2*L+d) (walk : KAdj w U) (diff : U≠q) (apart : Apart U b)
    (pair : Pair38 n (2*L+d) (L+h) q b) :
    ∃ f, BMove n U q b f ∧ (f=q ∨ Keep45 n (floors45 n (hot74 L h)) q k U f) := by
  obtain ⟨v,hv,adj,offB,offV,sumB,sumV,capB,capV⟩ := pair
  have bP := pairPointFrom74 sumB capB
  have vP := pairPointFrom74 sumV capV
  by_cases c : cold74 L h q v
  · have good := (coldPartner74 bP adj offB c).2
    exact keepKing45 (warmInner76 board dd depth bP offB good) walk diff apart
  · exact ⟨v,(alternate74 prior walk hv adj offV vP).1,
      Or.inr (warmInner76 board dd depth vP offV c)⟩

local macro "rootgeo74" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,outer38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74] at * <;> omega))

/-- Once the first early Queen is played, retain its count for
every later reset or the actual first threshold crossing. -/
theorem followThreshold76 {n j z k : ℕ} {L d c t : ℤ} {A Q B w q b : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (dd : 1≤d)
    (lead : A.1≤t ∧ A.2≤t)
    (hist : LowLine74 n L d A Q B j z w q b)
    (hb : OnBoard n b)
    (pair : Pair38 n (2*L+d) (L+(c+(z:ℤ))) q b)
    (win : Win n k w q b) :
    3*L-c-3-t≤((j+z+k:ℕ):ℤ) ∨ ∃ x : EarlyCut74 n L d c A Q B (j+z+k), z≤x.z := by
  induction k generalizing j z w q b with
  | zero => exact win.elim
  | succ k ih =>
    have low : below74 L d w := lowAt74 hist
    by_cases high : High38 n b
    · have caps := rootLineCaps38 (forgetLow74 hist)
      have wc : w.1≤t+(j:ℤ) ∧ w.2≤t+(j:ℤ) := by omega
      have pp : Pair38 n (2*L+d) (L+c+(z:ℤ)) q b := by simpa [add_assoc] using pair
      obtain ⟨a1,b1⟩ := highCredit38 (highWallLinked39 n) board big wc high hb pp win
      exact Or.inl (by omega)
    obtain ⟨U,V,mv,_,all⟩ := win
    rcases mv with king|queen
    · have eq := king.1
      subst V
      have mv : WMove n w q b U q := Or.inl king
      have walk := king.2.2.1
      by_cases remain : below74 L d U
      · obtain ⟨f,rep,nq,next⟩ := keepPairKing74 (h:=c+(z:ℤ)) low walk hb pair
        have h := ih (hist.king mv rep nq remain) rep.1 next (all f rep).2
        have time : j+1+z+k=j+z+(k+1) := by omega
        exact time ▸ h
      · right
        by_cases deep : 4≤L-c-(z:ℤ)
        · have sep := apart41 king.2.2.2.2.1 king.2.2.2.2.2
          obtain ⟨f,rep,held⟩ := hotCrossReply76 (k:=k) (h:=c+(z:ℤ)) board dd (by omega)
            low walk king.2.2.2.1 sep pair
          obtain ⟨nq,tail⟩ := all f rep
          exact ⟨⟨j,z,k,w,b,U,q,f,hist,pair,mv,rep,nq,by omega,remain,
            fun _ => held.resolve_left nq,tail⟩,le_rfl⟩
        · obtain ⟨f,rep,nq,_⟩ := keepPairKing74 (h:=c+(z:ℤ)) low walk hb pair
          exact ⟨⟨j,z,k,w,b,U,q,f,hist,pair,mv,rep,nq,by omega,remain,
            fun h => (deep h).elim,(all f rep).2⟩,le_rfl⟩
    · have eq := queen.1
      subst U
      obtain ⟨_,_,_,_,_,D,_,cap,_⟩ := pair
      have bx : 1≤b.1 ∧ b.1+1<n := by
        have nx : b.1≠(n:ℤ)-1 := fun h => high (Or.inl h)
        exact by rootgeo74
      have byy : 1≤b.2 ∧ b.2+1<n := by
        have ny : b.2≠(n:ℤ)-1 := fun h => high (Or.inr h)
        exact by rootgeo74
      obtain take|⟨f,rep,p⟩ := pairReset38 queen.2.1 queen.2.2.2.1 bx byy cap D (Or.inl low)
      · exact ((all _ take).1 rfl).elim
      · obtain ⟨nq,tail⟩ := all f rep
        have next : Pair38 n (2*L+d) (L+(c+((z+1:ℕ):ℤ))) V f := by
          simpa [add_assoc] using p
        have h := ih (hist.queen (Or.inr queen) (changed41 queen.2.2.2.2) rep nq)
          rep.1 next tail
        rcases h with h|⟨x,hx⟩
        · exact Or.inl (by omega)
        · have time : j+(z+1)+k=j+z+(k+1) := by omega
          exact time ▸ Or.inr ⟨x,by omega⟩

#print axioms warmInner76
#print axioms hotCrossReply76
#print axioms followThreshold76
end OMA.S_oeis_a225551.SolLower76
