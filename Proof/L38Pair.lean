module
public import L38Geom
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- A legal line with separately counted, actual King and Queen moves. -/
inductive RootLine38 (n : ℕ) (A P C : Pt) : ℕ → ℕ → Pt → Pt → Pt → Prop
  | nil : RootLine38 n A P C 0 0 A P C
  | king {j z w q b U f} : RootLine38 n A P C j z w q b →
      WMove n w q b U q → BMove n U q b f → f≠q →
      RootLine38 n A P C (j+1) z U q f
  | queen {j z w q b Q f} : RootLine38 n A P C j z w q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      RootLine38 n A P C j (z+1) w Q f

theorem rootLineCaps38 {n j z : ℕ} {A P C w q b : Pt}
    (p : RootLine38 n A P C j z w q b) :
    w.1≤A.1+(j:ℤ) ∧ w.2≤A.2+(j:ℤ) ∧ (z=0 → q=P) := by
  induction p with
  | nil => simp
  | king _ m _ _ ih =>
    have d := ih
    rcases m with k|k
    · have ad := k.2.2.1
      simp [KAdj,abs_le] at ad
      exact ⟨by omega,by omega,ih.2.2⟩
    · obtain ⟨rfl,_,_,_,_⟩ := k
      exact ⟨by omega,by omega,ih.2.2⟩
  | queen _ _ _ _ _ ih => exact ⟨ih.1,ih.2.1,by omega⟩

def modeWide38 (L d : ℤ) (w b : Pt) : Prop :=
  w.1+w.2+5≤2*L+d ∨ Far38 w b
abbrev pairMode38 (L : ℤ) := modeWide38 L 4

private theorem gapAfter38 {n : ℕ} {U Q b f : Pt} (rep : BMove n U Q b f) :
    Apart U f := by
  have ne := rep.2.2.1
  have sep := rep.2.2.2.1
  simp [Apart,KAdj,abs_le,Prod.ext_iff] at *
  omega

private theorem newQueen38 {blk : Pt → Prop} {q Q : Pt} (h : Slide blk q Q) : Q≠q := by
  intro e
  subst Q
  obtain ⟨d,dd,k,kp,eq,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at eq <;> omega

/-- The same reached position, spent moves, and residual Win; no
existential witness from a separately chosen Black line. -/
structure PairExitWide38 (n : ℕ) (L d c : ℤ) (A P C : Pt) (T : ℕ) where
  j : ℕ
  z : ℕ
  k : ℕ
  w : Pt
  q : Pt
  b : Pt
  path : RootLine38 n A P C j z w q b
  time : j+z+k=T
  onB : OnBoard n b
  onQ : OnBoard n q
  gap : Apart w b
  pair : Pair38 n (2*L+d) (L+c+(z:ℤ)) q b
  stop : High38 n b ∨ ¬modeWide38 L d w b
  tail : Win n k w q b

/-- On any proposed winning White strategy, play one real Black reply
after seeing each actual White move, maintaining the same pair and
clock until high edge or contact. A capturable queen already refutes
the proposed Win. -/
theorem followWide38 {n j z k : ℕ} {L d c : ℤ} {A P C w q b : Pt}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (nonneg : 0≤d)
    (hist : RootLine38 n A P C j z w q b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+(z:ℤ)) q b) (win : Win n k w q b) :
    Nonempty (PairExitWide38 n L d c A P C (j+z+k)) := by
  induction k generalizing j z w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases high : High38 n b
    · exact ⟨⟨j,z,k+1,w,q,b,hist,rfl,hb,hq,gap,pair,Or.inl high,win⟩⟩
    by_cases mode : modeWide38 L d w b
    · obtain ⟨v,hv,adj,hbq,hvq,D,Dv,cap,capv⟩ := pair
      obtain ⟨U,Q,mv,_,all⟩ := win
      rcases mv with king|queen
      · have e := king.1
        subst Q
        have walk := king.2.2.1
        have dx := walk.2.1
        have dy := walk.2.2
        obtain ⟨ne,far⟩ := separate38 (u:=U) (s:=v) mode (by
          intro low
          simp only [abs_le] at dx dy
          omega) (by rw [abs_sub_comm]; exact dx) (by rw [abs_sub_comm]; exact dy)
          (by rw [abs_sub_comm]; exact adj.2.1) (by rw [abs_sub_comm]; exact adj.2.2)
        have rep : BMove n U q b v := ⟨hv,adj,ne,far,Or.inr (centre_not_attacked hvq)⟩
        have safe := (all v rep).1
        have hist' := RootLine38.king hist (Or.inl king) rep safe
        have next := ih hist' hv hq (gapAfter38 rep)
          ⟨b,hb,by simpa [KAdj,abs_sub_comm,ne_comm] using adj,hvq,hbq,Dv,D,capv,cap⟩ (all v rep).2
        simpa only [show j+1+z+k=j+z+(k+1) by omega] using next
      · have e := queen.1
        subst U
        have lim := hb
        unfold Cap38 at cap
        unfold High38 at high
        unfold OnBoard at lim
        have bx : 1≤b.1 ∧ b.1+1<n := by
          obtain ⟨x,xh,y,yh⟩ := lim
          have dn : b.1≠(n:ℤ)-1 := fun e => high (Or.inl e)
          omega
        have byy : 1≤b.2 ∧ b.2+1<n := by
          obtain ⟨x,xh,y,yh⟩ := lim
          have dn : b.2≠(n:ℤ)-1 := fun e => high (Or.inr e)
          omega
        obtain hit|⟨s,rep,next⟩ := pairReset38 queen.2.1 queen.2.2.2.1 bx byy cap D mode
        · exact ((all Q hit).1 rfl).elim
        · have nh := newQueen38 queen.2.2.2.2
          have hist' := RootLine38.queen hist (Or.inr queen) nh rep (all s rep).1
          have pp : Pair38 n (2*L+d) (L+c+((z+1:ℕ):ℤ)) Q s := by
            simpa [add_assoc] using next
          have use := ih hist' rep.1 queen.2.1 (gapAfter38 rep) pp (all s rep).2
          simpa only [show j+(z+1)+k=j+z+(k+1) by omega] using use
    · exact ⟨⟨j,z,k+1,w,q,b,hist,rfl,hb,hq,gap,pair,Or.inr mode,win⟩⟩

abbrev PairExit38 (n : ℕ) (L c : ℤ) (A P C : Pt) (T : ℕ) :=
  PairExitWide38 n L 4 c A P C T

theorem followPair38 {n j z k : ℕ} {L c : ℤ} {A P C w q b : Pt}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (hist : RootLine38 n A P C j z w q b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+4) (L+c+(z:ℤ)) q b) (win : Win n k w q b) :
    Nonempty (PairExit38 n L c A P C (j+z+k)) :=
  followWide38 board big (by decide) hist hb hq gap pair win

/-- Contact pays for the *actual* Queen turns already spent; the
symmetric cap is only an upper bound on both Black coordinates. -/
theorem contactWide38 {n k : ℕ} {L d c j z : ℤ} {w q b : Pt}
    (inside : InteriorAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L) (delta : 0≤d ∧ d≤4) (fee : 1≤c+z)
    (capW : w.1≤j ∧ w.2≤j) (kont : ¬modeWide38 L d w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b) (win : Win n k w q b) :
    5*L+2*d-c-13+z≤2*(j+z+(k:ℤ)) := by
  obtain ⟨_,_,_,safe,_,sum,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have weight : 2*L+d-4 ≤ w.1+w.2 := by
    by_contra no
    exact kont (Or.inl (by omega))
  have lo := inside (e:=2*L+d-4-j) (g:=L-c-z) (by omega) (by omega)
    (w:=w) (q:=q) (b:=b) (by unfold Edge;omega) (by unfold Edge;omega)
    hb hq (by rintro rfl;simp [DefenseLine] at safe) gap (centre_not_attacked safe) win
  omega

theorem contactCredit38 {n k : ℕ} {L c j z : ℤ} {w q b : Pt}
    (inside : InteriorAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L) (fee : 1≤c+z)
    (capW : w.1≤j ∧ w.2≤j) (kont : ¬pairMode38 L w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+4) (L+c+z) q b) (win : Win n k w q b) :
    5*L-c-5+z≤2*(j+z+(k:ℤ)) := by
  have h := contactWide38 inside board big (by decide) fee capW kont hb hq gap pair win
  omega

/-- High38 edge is a distinct, near-three-L exit with no assumption
about subsequent Queen play. Pay the old Queen bank and use the
same-axis reserve rather than discarding the edge from the count. -/
theorem highCredit38 {n k : ℕ} {L d c j z : ℤ} {w q b : Pt}
    (wall : HighWallAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (capW : w.1≤j ∧ w.2≤j) (high : High38 n b) (hb : OnBoard n b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b) (win : Win n k w q b) :
    2*L-3≤j+(k:ℤ) ∧ L-c≤z := by
  obtain ⟨v,hv,adj,hbq,hvq,_,_,cap,_⟩ := pair
  have deltas := adj
  simp only [KAdj,abs_le] at deltas
  unfold Cap38 at cap
  have zz : L-c≤z := by rcases high with x|y <;> omega
  refine ⟨?_,zz⟩
  by_contra short
  obtain ⟨xl,xh,yl,yh⟩ := hb
  rcases high with x|y
  · exact wall (l:=((n:ℤ)-3,0)) (by omega) ⟨xl,xh,yl,yh⟩
      (by dsimp;omega) (by dsimp;omega)
      ⟨v,hv,adj,hbq,hvq,⟨by dsimp;omega,yl⟩,⟨by dsimp;omega,hv.2.2.1⟩⟩
      (Or.inl (by dsimp;omega)) win
  · exact wall (l:=(0,(n:ℤ)-3)) (by omega) ⟨xl,xh,yl,yh⟩
      (by dsimp;omega) (by dsimp;omega)
      ⟨v,hv,adj,hbq,hvq,⟨xl,by dsimp;omega⟩,⟨hv.1,by dsimp;omega⟩⟩
      (Or.inr (by dsimp;omega)) win

#print axioms rootLineCaps38
#print axioms followWide38
#print axioms followPair38
#print axioms contactWide38
#print axioms contactCredit38
#print axioms highCredit38
end OMA.S_oeis_a225551.SolLower38
