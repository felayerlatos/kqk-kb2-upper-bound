import L84High
import L83NE

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84
open private prefixStart68 uniform68 from L68Root

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1450000

local macro "g85" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45,Edge] at * <;> omega))

/-- At c=6 the shallow branch is still strong enough for L≥10.
This permits the actual paid Queen reset of a c=5 pair. -/
theorem paidGate85 {l p j k : ℕ} {d c : ℤ} {w q b : P45} (big : 10≤l)
    (dd : 2≤d ∧ d≤4) (cc : 1≤c ∧ c≤6) (_paid : 1≤p)
    (value : 7≤2*d-c+2*(p:ℤ)) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (low : below74 (l:ℤ) d w) (pp : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) q b)
    (st : Start (2*l+1) w q b) (win : Win (2*l+1) k w q b) :
    5*(l:ℤ)-5≤2*((p+j+k:ℕ):ℤ) := by
  have init : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+(c+((0:ℕ):ℤ))) q b := by simpa using pp
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  rcases followThreshold74 (t:=(j:ℤ)) board (by omega) dd.1 cap
    (LowLine74.nil low : LowLine74 (2*l+1) (l:ℤ) d w q b 0 0 w q b) st.2.2.1 init win with wall|out
  · omega
  obtain ⟨x⟩ := out
  have tr := earlyPath74 x
  have caps := rootLineCaps38 tr
  have time := x.spent
  have cross := x.above
  let e : ℤ := 2*(l:ℤ)+d-4-(j:ℤ)-(x.kingCount:ℤ)
  have edge : Edge (2*l+1) e x.w := by g85
  have front : ∀ s, e≤sideDist42 (2*l+1) s x.w := uniform68.mp edge
  have here := prefixStart68 st tr
  by_cases z : 4≤(l:ℤ)-c-(x.z:ℤ)
  · let F := frame74 (l:ℤ) (c+(x.z:ℤ))
    have ff (s : Side42) : F s=(l:ℤ)-c-2-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have eq : hot74 (l:ℤ) (c+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨fin⟩ := fundOne82 (by intro s; rw [ff]; omega)
      (by simp [F,width45,frame74,uf71]; omega) hold here x.tail
    have r := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front (fun s => (ff s).ge)
      fin.cut fin.funded
    dsimp [EarlyCut74.kingCount,e] at r
    omega
  · have r := approachEnd42 (by omega : 2≤2*l+1) here (fun s _ => front s) x.tail
    dsimp [EarlyCut74.kingCount,e] at r
    omega

def Warm85 (l : ℕ) (h : ℤ) (q b : P45) : Prop :=
  ∀ (k : ℕ) (w : P45), Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-h))) q k w b

/-- One of the two alternating seats, not necessarily both, has
a strong static pane for the King crossing. White may change
Queen instead at any earlier time, in which case the actual
additional turn pays the renewed pair. -/
theorem warmGate85 {l p j k : ℕ} {d c h : ℤ} {w q b v : P45} (big : 10≤l)
    (dd : 2≤d ∧ d≤4) (cc : 1≤c ∧ c≤5) (hh : 2≤h ∧ h≤6)
    (quote : 6≤2*d-c+2*(p:ℤ)) (credit : 6≤2*d-h+2*(p:ℤ))
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : below74 (l:ℤ) d w)
    (onV : OnBoard (2*l+1) v) (adj : KAdj b v)
    (offB : ¬DefenseLine q b) (offV : ¬DefenseLine q v)
    (B : pairPoint74 (l:ℤ) d c b) (V : pairPoint74 (l:ℤ) d c v)
    (warm : Warm85 l h q b ∨ Warm85 l h q v)
    (st : Start (2*l+1) w q b) (win : Win (2*l+1) k w q b) :
    5*(l:ℤ)-5≤2*((p+j+k:ℕ):ℤ) := by
  induction k generalizing j w b v with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have walk := K.2.2.1
      have capU : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g85
      by_cases still : below74 (l:ℤ) d U
      · obtain ⟨rr,no⟩ := alternate74 low walk onV adj offV V
        have back : KAdj v b := by simpa [KAdj,abs_sub_comm,ne_comm] using adj
        have h := ih capU still st.2.2.1 back offV offB V B warm.symm
          (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
      · have crossed : 2*(l:ℤ)+(d-4)≤U.1+U.2 := by g85
        have floor : ∃ f, BMove (2*l+1) U q b f ∧ f≠q ∧
            Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-h))) q k U f := by
          rcases warm with old|next
          · have gap : Apart U b := by
              have ne := K.2.2.2.2.1
              have no := K.2.2.2.2.2
              g85
            obtain ⟨f,r,hold⟩ := keepKing45 (old (k+1) w) walk K.2.2.2.1 gap
            have no := (all _ r).1
            exact ⟨f,r,no,hold.resolve_left no⟩
          · obtain ⟨r,no⟩ := alternate74 low walk onV adj offV V
            exact ⟨_,r,no,next k U⟩
        obtain ⟨f,r,no,hold⟩ := floor
        have h := endDepth83 (p:=p) (by omega : 9≤l) hh (by omega : d-4≤0) capU crossed hold
          (stepStart st (Or.inl K) r no) (all _ r).2
        omega
    · have same := qm.1
      subst U
      have bx : 1≤b.1 ∧ b.1+1<2*l+1 := by obtain ⟨x,y,sc⟩ := B; omega
      have byy : 1≤b.2 ∧ b.2+1<2*l+1 := by obtain ⟨x,y,sc⟩ := B; omega
      have cp : Cap38 ((l:ℤ)+c) b := ⟨B.1,B.2.1⟩
      obtain take|⟨f,rep,pair⟩ := pairReset38 qm.2.1 qm.2.2.2.1 bx byy cp B.2.2 (Or.inl low)
      · exact ((all _ take).1 rfl).elim
      · obtain ⟨no,tail⟩ := all f rep
        have pp : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+(c+1)) Q f := by simpa [add_assoc] using pair
        have res := paidGate85 (p:=p+1) big dd (by omega) (by omega) (by omega) cap low pp
          (stepStart st (Or.inr qm) rep no) tail
        omega

#print axioms paidGate85
#print axioms warmGate85
end OMA.S_oeis_a225551.SolLower85

