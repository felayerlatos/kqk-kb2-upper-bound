import L74Pair

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private apart41 changed41 from L41Rebate
open private prefixStart68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def below74 (L d : ℤ) (p : P45) : Prop := p.1+p.2+5≤2*L+d

/-- The prefix does not silently pass through the score-contact
threshold. Every intermediate White King coordinate, including
after a reset of the old pair by a Queen move, is still below it. -/
inductive LowLine74 (n : ℕ) (L d : ℤ) (A Q B : P45) :
    ℕ → ℕ → P45 → P45 → P45 → Prop
  | nil : below74 L d A → LowLine74 n L d A Q B 0 0 A Q B
  | king {j z w q b U f} : LowLine74 n L d A Q B j z w q b →
      WMove n w q b U q → BMove n U q b f → f≠q → below74 L d U →
      LowLine74 n L d A Q B (j+1) z U q f
  | queen {j z w q b V f} : LowLine74 n L d A Q B j z w q b →
      WMove n w q b w V → V≠q → BMove n w V b f → f≠V →
      LowLine74 n L d A Q B j (z+1) w V f

theorem lowAt74 {n j z : ℕ} {L d : ℤ} {A Q B w q b : P45}
    (p : LowLine74 n L d A Q B j z w q b) : below74 L d w := by
  induction p with
  | nil h => exact h
  | king _ _ _ _ low _ => exact low
  | queen _ _ _ _ _ low => exact low

theorem forgetLow74 {n j z : ℕ} {L d : ℤ} {A Q B w q b : P45}
    (p : LowLine74 n L d A Q B j z w q b) : RootLine38 n A Q B j z w q b := by
  induction p with
  | nil _ => exact .nil
  | king _ mv rep nq _ ih => exact ih.king mv rep nq
  | queen _ mv diff rep nq ih => exact ih.queen mv diff rep nq

structure EarlyCut74 (n : ℕ) (L d c : ℤ) (A Q B : P45) (T : ℕ) where
  kingBefore : ℕ
  z : ℕ
  k : ℕ
  oldW : P45
  oldB : P45
  w : P45
  q : P45
  b : P45
  lowPrefix : LowLine74 n L d A Q B kingBefore z oldW q oldB
  oldPair : Pair38 n (2*L+d) (L+(c+(z:ℤ))) q oldB
  cross : WMove n oldW q oldB w q
  reply : BMove n w q oldB b
  noCapture : b≠q
  spent : kingBefore+1+z+k=T
  above : ¬below74 L d w
  hot : 4≤L-c-(z:ℤ) → Keep45 n (floors45 n (hot74 L (c+(z:ℤ)))) q k w b
  tail : Win n k w q b

def EarlyCut74.kingCount {n : ℕ} {L d c : ℤ} {A Q B : P45} {T : ℕ}
    (x : EarlyCut74 n L d c A Q B T) : ℕ := x.kingBefore+1

theorem earlyPath74 {n : ℕ} {L d c : ℤ} {A Q B : P45} {T : ℕ}
    (x : EarlyCut74 n L d c A Q B T) :
    RootLine38 n A Q B x.kingCount x.z x.w x.q x.b :=
  (forgetLow74 x.lowPrefix).king x.cross x.reply x.noCapture

local macro "rootgeo74" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,outer38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74] at * <;> omega))

/-- Play the old pairs only until the first crossing of the White
coordinate-sum threshold. Physical King separation need not be
<4 at that cut. If the next old seat is cold, switch to the other
warm shelf on this very reply, without charging any Queen move. -/
theorem followThreshold74 {n j z k : ℕ} {L d c t : ℤ} {A Q B w q b : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (dd : 2≤d)
    (lead : A.1≤t ∧ A.2≤t)
    (hist : LowLine74 n L d A Q B j z w q b)
    (hb : OnBoard n b)
    (pair : Pair38 n (2*L+d) (L+(c+(z:ℤ))) q b)
    (win : Win n k w q b) :
    3*L-c-3-t≤((j+z+k:ℕ):ℤ) ∨ Nonempty (EarlyCut74 n L d c A Q B (j+z+k)) := by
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
        simpa only [show j+1+z+k=j+z+(k+1) by omega] using h
      · right
        by_cases deep : 4≤L-c-(z:ℤ)
        · have sep := apart41 king.2.2.2.2.1 king.2.2.2.2.2
          obtain ⟨f,rep,held⟩ := hotCrossReply74 (k:=k) (h:=c+(z:ℤ)) board dd (by omega)
            low walk king.2.2.2.1 sep pair
          obtain ⟨nq,tail⟩ := all f rep
          exact ⟨⟨j,z,k,w,b,U,q,f,hist,pair,mv,rep,nq,by omega,remain,
            fun _ => held.resolve_left nq,tail⟩⟩
        · obtain ⟨f,rep,nq,_⟩ := keepPairKing74 (h:=c+(z:ℤ)) low walk hb pair
          exact ⟨⟨j,z,k,w,b,U,q,f,hist,pair,mv,rep,nq,by omega,remain,
            fun h => (deep h).elim,(all f rep).2⟩⟩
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
        simpa only [show j+(z+1)+k=j+z+(k+1) by omega] using h

#print axioms lowAt74
#print axioms earlyPath74
#print axioms followThreshold74
end OMA.S_oeis_a225551.SolLower74
