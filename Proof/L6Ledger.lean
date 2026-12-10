module
public import L6Splice
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem fixedDepth {n k : ℕ} {d : ℤ} {q w b : P4} (h : Fixed n d q k w b) :
    Edge n d b := by cases k with | zero => exact h | succ _ => exact h.1

private theorem paidFloor {s k j z : ℕ} {w q b : P4} (on : OnBoard (2*s+9) b)
    (p : Paid s k j z w q b) :
    ∃ d : ℤ, 0≤d ∧ d≤(s:ℤ)+2 ∧ Edge (2*s+9) d b ∧ (s:ℤ)+2-d≤charge s j z w := by
  obtain ⟨d,lo,hi,funds,h|h⟩ := p
  · subst d
    exact ⟨0,lo,hi,by simpa [Edge,OnBoard] using on,funds⟩
  · exact ⟨d,lo,hi,fixedDepth h,funds⟩

theorem paidDepth {s k j z : ℕ} {w q b : P4} (on : OnBoard (2*s+9) b)
    (p : Paid6 s k j z w q b) : Edge (2*s+9) ((s:ℤ)+2-charge s j z w) b := by
  rcases p.2 with locked|⟨g,money⟩
  · obtain ⟨d,_,_,ed,spend⟩ := paidFloor on locked
    unfold Edge at ed ⊢
    omega
  · unfold Edge at g ⊢
    omega

private theorem payReset {s k j z : ℕ} {w q b W Q : P4} {d : ℤ} (reset : OddResetAt s)
    (st : Start (2*s+9) w q b) (m : WMove (2*s+9) w q b W Q) (lo : 0≤d) (hi : d≤(s:ℤ)+2)
    (ed : Edge (2*s+9) d b) (funds : (s:ℤ)+4-d≤charge s j z W)
    (travel : spread (center s) W≤j) (more : ∃ f, BMove (2*s+9) W Q b f) :
    ∃ f, BMove (2*s+9) W Q b f ∧ (f=Q ∨ Paid6 s k j z W Q f) := by
  by_cases tall : 2≤d
  · obtain ⟨_,_,_,ne,_⟩ := afterPlacement st m
    obtain ⟨f,r,take|h⟩ := reset k tall (by omega) ed ne (legalFar st m)
    · exact ⟨f,r,Or.inl take⟩
    · have paid : Paid s k j z W Q f := ⟨d-2,by omega,by omega,by omega,Or.inr h⟩
      exact ⟨f,r,Or.inr ⟨travel,Or.inl paid⟩⟩
  · obtain ⟨f,r⟩ := more
    have paid : Paid s k j z W Q f := ⟨0,by omega,by omega,by omega,Or.inl rfl⟩
    exact ⟨f,r,Or.inr ⟨travel,Or.inl paid⟩⟩

/-- Fixed-queen replies never debit a second king loss. Starting from
    the optional high mount, consume the old credit on the next real
    move, whether or not that move stays high. -/
theorem paidStep {s k j z : ℕ} {w q b W Q : P4} (reset : OddResetAt s)
    (st : Start (2*s+9) w q b) (p : Paid6 s (k+1) j z w q b)
    (m : WMove (2*s+9) w q b W Q) (more : ∃ f, BMove (2*s+9) W Q b f) :
    ∃ f, BMove (2*s+9) W Q b f ∧
      (f=Q ∨ Paid6 s k (jStep j w W) (zStep z w W) W Q f) := by
  obtain ⟨_,trv,mon⟩ := counterStep (z:=z) p.1 m
  have orig := m
  rcases p.2 with locked|⟨deep,money⟩
  · rcases m with ⟨eq,_,adj,notq,_⟩|⟨eq,_⟩
    · subst Q
      obtain ⟨d,lo,hi,charge0,zero|h⟩ := locked
      · subst d
        obtain ⟨f,r⟩ := more
        have p : Paid s k (jStep j w W) (zStep z w W) W q f :=
          ⟨0,lo,hi,by omega,Or.inl rfl⟩
        exact ⟨f,r,Or.inr ⟨trv,Or.inl p⟩⟩
      · obtain ⟨f,r,take|h⟩ := h.2 W adj notq (legalFar st orig)
        · exact ⟨f,r,Or.inl take⟩
        · have p : Paid s k (jStep j w W) (zStep z w W) W q f :=
            ⟨d,lo,hi,by omega,Or.inr h⟩
          exact ⟨f,r,Or.inr ⟨trv,Or.inl p⟩⟩
    · subst W
      obtain ⟨d,lo,hi,ed,funds⟩ := paidFloor st.2.2.1 locked
      have plus : charge s (jStep j w w) (zStep z w w) w=charge s j z w+2 := by
        simp only [jStep,zStep,if_true,charge]
        omega
      exact payReset reset st orig lo hi ed (by omega) trv more
  · exact payReset reset st orig (d:=(s:ℤ)+2) (by omega) (by omega) deep (by omega) trv more

/-- Real paid branch with counters carried from its first reply. -/
inductive PaidLine (s : ℕ) (J Z : ℕ) (A Q0 O : P4) : ℕ → ℕ → ℕ → P4 → P4 → P4 → Prop
  | nil : PaidLine s J Z A Q0 O 0 J Z A Q0 O
  | step {l j z w q b W Q f} :
      PaidLine s J Z A Q0 O l j z w q b → WMove (2*s+9) w q b W Q →
      BMove (2*s+9) W Q b f → f≠Q →
      PaidLine s J Z A Q0 O (l+1) (jStep j w W) (zStep z w W) W Q f

theorem lineFacts {s l J Z j z : ℕ} {A Q0 O w q b : P4} (p : PaidLine s J Z A Q0 O l j z w q b) :
    j+z=J+Z+l ∧ |b.1-O.1|≤(l:ℤ) := by
  induction p with
  | nil => simp
  | step _ mv r _ ih =>
    have adj := r.2.1
    simp only [abs_le] at ih ⊢
    simp [KAdj,abs_le] at adj
    have count {j z : ℕ} {w W : P4} : jStep j w W+zStep z w W=j+z+1 := by
      by_cases eq : W=w <;> simp [jStep,zStep,eq] <;> omega
    rw [count]
    constructor <;> omega

private theorem mateEdge {n : ℕ} {w q b W Q : P4} (p : Start n w q b) (m : WMove n w q b W Q)
    (check : Attacked W Q b) (none : ¬∃ f, BMove n W Q b f) :
    ¬Edge n 1 b := by
  intro ed
  obtain ⟨_,qo,_,qb,wb,far,_⟩ := afterPlacement p m
  have sep : ¬SolRim20.covers W.1 W.2 b.1 b.2 := by
    simp [KAdj,abs_le,Prod.ext_iff,SolRim20.covers] at wb far ⊢
    omega
  have fit : SolRim20.depth n 1 b := by simpa [Edge,SolRim20.depth] using ed
  exact none (SolRim20.interiorCheckEscape qo qb sep fit check)

structure PaidEnd {s T : ℕ} {B0 : P4} {c : FeeCut s T B0} (p : FeeReply c) where
  l : ℕ
  j : ℕ
  z : ℕ
  w : P4
  q : P4
  b : P4
  W : P4
  Q : P4
  path : PaidLine s c.J c.Z c.W c.Q p.f l j z w q b
  start : Start (2*s+9) w q b
  move : WMove (2*s+9) w q b W Q
  check : Attacked W Q b
  none : ¬∃ f, BMove (2*s+9) W Q b f
  trueEdge : ¬Edge (2*s+9) 1 b
  spent : j+z+1≤T
  travel : spread (center s) w≤j
  depthBill : (s:ℤ)+2≤charge s j z w

private theorem findPaidEnd {s T l j z k : ℕ} {B0 w q b : P4} {c : FeeCut s T B0} {p : FeeReply c}
    (reset : OddResetAt s) (path : PaidLine s c.J c.Z c.W c.Q p.f l j z w q b)
    (st : Start (2*s+9) w q b) (hold : Paid6 s k j z w q b)
    (win : Win (2*s+9) k w q b) (time : j+z+k=T) : Nonempty (PaidEnd p) := by
  induction k generalizing l j z w q b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,live,all⟩ := win
    by_cases more : ∃ f, BMove (2*s+9) W Q b f
    · obtain ⟨f,r,take|tail⟩ := paidStep reset st hold m more
      · exact ((all f r).1 take).elim
      · have nz := (all f r).1
        have dl := (counterStep (z:=z) hold.1 m).1
        exact ih (.step path m r nz) (stepStart st m r nz) tail (all f r).2 (by omega)
    · have ck := live.resolve_right more
      have face := mateEdge st m ck more
      have bill := paidDepth st.2.2.1 hold
      have pay : (s:ℤ)+2≤charge s j z w := by
        by_contra fail
        exact face (by unfold Edge at bill ⊢; omega)
      exact ⟨⟨l,j,z,w,q,b,W,Q,path,st,m,ck,more,face,by omega,hold.1,pay⟩⟩

theorem paidToMate {s T : ℕ} {B0 : P4} {c : FeeCut s T B0}
    (reset : OddResetAt s) (p : FeeReply c) : Nonempty (PaidEnd p) :=
  findPaidEnd reset .nil p.start p.paid p.tail (feeCount c).1

/-- The unconditioned continuation has a movement band, not the extra
    one-column stationary high-band guarantee. -/
theorem terminalFiles {s T : ℕ} {B0 : P4} {c : FeeCut s T B0} {p : FeeReply c}
    (e : PaidEnd p) : (s:ℤ)+1-(e.l:ℤ)≤e.b.1 ∧ e.b.1≤(s:ℤ)+5+(e.l:ℤ) := by
  have box := p.file
  have walk := abs_le.mp (lineFacts e.path).2
  omega

#print axioms paidDepth
#print axioms paidStep
#print axioms paidToMate
#print axioms terminalFiles
end OMA.S_oeis_a225551.SolLower6
