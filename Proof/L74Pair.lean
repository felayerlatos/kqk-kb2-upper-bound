import L74Tiles

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo74" : tactic =>
  `(tactic| (simp [pairPoint74,hot74,frame74,uf71,cold74,knight74,clean74,sideDist42,add45,sub45,
    KAdj,Apart,DefenseLine,OnBoard,abs_le,Prod.ext_iff] at * <;> omega))

/-- If the reserved partner is the cold knight seat, the CURRENT
seat is on the same capped line, one unit farther from the
Queen in the long direction. In particular its own Queen offset
is never a knight offset, so it has the warm 2×2 already. -/
theorem coldPartner74 {L d h : ℤ} {q b v : P45}
    (bb : pairPoint74 L d h b) (adj : KAdj b v)
    (off : ¬DefenseLine q b) (cold : cold74 L h q v) :
    ¬knight74 (sub45 b q) ∧ ¬cold74 L h q b := by
  rcases cold with ⟨_,_,r|r⟩|⟨_,_,r|r⟩ <;> geo74

/-- The old alternating reply. When White starts below the sum
threshold, even the step that crosses it cannot make v illegal. -/
theorem alternate74 {n : ℕ} {L d h : ℤ} {w U b q v : P45}
    (prior : w.1+w.2+5≤2*L+d) (walk : KAdj w U)
    (hv : OnBoard n v) (adj : KAdj b v) (off : ¬DefenseLine q v)
    (pos : pairPoint74 L d h v) :
    BMove n U q b v ∧ v≠q := by
  obtain ⟨_,ux,uy⟩ := walk
  have ss := pos.2.2
  obtain ⟨ne,far⟩ := separate38 (u:=U) (s:=v) (Or.inl prior)
    (by intro low; simp [abs_le] at ux uy; omega)
    (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
    (by rw [abs_sub_comm]; exact adj.2.1) (by rw [abs_sub_comm]; exact adj.2.2)
  exact ⟨⟨hv,adj,ne,far,Or.inr (centre_not_attacked off)⟩,by
    intro eq
    apply off
    simp [eq,DefenseLine]⟩

theorem pairPointFrom74 {L d h : ℤ} {p : P45}
    (score : 2*L+d≤p.1+p.2) (cap : Cap38 (L+h) p) : pairPoint74 L d h p :=
  ⟨cap.1,cap.2,score⟩

theorem keepPairKing74 {n : ℕ} {L d h : ℤ} {w U q b : P45}
    (prior : w.1+w.2+5≤2*L+d) (walk : KAdj w U)
    (ob : OnBoard n b) (pair : Pair38 n (2*L+d) (L+h) q b) :
    ∃ f, BMove n U q b f ∧ f≠q ∧ Pair38 n (2*L+d) (L+h) q f := by
  obtain ⟨v,hv,adj,offB,offV,sumB,sumV,capB,capV⟩ := pair
  have step := alternate74 prior walk hv adj offV (pairPointFrom74 sumV capV)
  exact ⟨v,step.1,step.2,
    ⟨b,ob,by simpa [KAdj,ne_comm,abs_sub_comm] using adj,offV,offB,sumV,sumB,capV,capB⟩⟩

/-- BEFORE seeing any future White choices, a single Black reply
to the triggering White King step gives all-horizon F+1. The reply
need not lie in the one-layer-narrower precontact pair cap. -/
theorem hotCrossReply74 {n k : ℕ} {L d h : ℤ} {w U q b : P45}
    (board : (n:ℤ)=2*L+1) (dd : 2≤d) (depth : 1≤L-h)
    (prior : w.1+w.2+5≤2*L+d) (walk : KAdj w U) (diff : U≠q) (apart : Apart U b)
    (pair : Pair38 n (2*L+d) (L+h) q b) :
    ∃ f, BMove n U q b f ∧ (f=q ∨ Keep45 n (floors45 n (hot74 L h)) q k U f) := by
  obtain ⟨v,hv,adj,offB,offV,sumB,sumV,capB,capV⟩ := pair
  have bP := pairPointFrom74 sumB capB
  have vP := pairPointFrom74 sumV capV
  by_cases c : cold74 L h q v
  · have good := (coldPartner74 bP adj offB c).2
    exact keepKing45 (warmInner74 board dd depth bP offB good) walk diff apart
  · exact ⟨v,(alternate74 prior walk hv adj offV vP).1,
      Or.inr (warmInner74 board dd depth vP offV c)⟩

#print axioms coldPartner74
#print axioms alternate74
#print axioms keepPairKing74
#print axioms hotCrossReply74
end OMA.S_oeis_a225551.SolLower74
