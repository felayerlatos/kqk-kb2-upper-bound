module
public import L3Progress
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower3
open KnightRun Shared SolLower1 SolLower2
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

/-- A genuine forced mate, additionally requiring the two-square
    condition after every white move, INCLUDING the mating move. -/
def LowWin (n : ℕ) : ℕ → Pos → Pos → Pos → Prop
  | 0,_,_,_ => False
  | k+1,w,q,b => ∃ W Q, WMove n w q b W Q ∧ NoHigh W b ∧
      (Attacked W Q b ∨ ∃ f, BMove n W Q b f) ∧
      ∀ f, BMove n W Q b f → f≠Q ∧ LowWin n k W Q f

/-- The same branch is retained all the way to the mating turn. -/
inductive LowPrefix (s : ℕ) (B0 : Pos) : ℕ → ℕ → Pos → Pos → Pos → Prop
  | nil : LowPrefix s B0 0 0 (center s) (checkQ s) B0
  | step {j z w q b W Q f} :
      LowPrefix s B0 j z w q b → WMove (2*s+9) w q b W Q → NoHigh W b →
      BMove (2*s+9) W Q b f → f≠Q →
      LowPrefix s B0 (jStep j w W) (zStep z w W) W Q f

structure End (s : ℕ) (B0 : Pos) (T : ℕ) where
  j : ℕ
  z : ℕ
  w : Pos
  q : Pos
  b : Pos
  W : Pos
  Q : Pos
  hist : LowPrefix s B0 j z w q b
  start : Start (2*s+9) w q b
  lastMove : WMove (2*s+9) w q b W Q
  close : NoHigh W b
  check : Attacked W Q b
  noReply : ¬∃ f, BMove (2*s+9) W Q b f
  budget : jStep j w W+zStep z w W≤T
  travel : spread (center s) W≤jStep j w W
  paid : (s:ℤ)+2≤charge s j z w
  paidAtMate : (s:ℤ)+2≤charge s (jStep j w W) (zStep z w W) W

private theorem mateTrueEdge {n : ℕ} {w q b W Q : Pos} (st : Start n w q b)
    (m : WMove n w q b W Q) (chk : Attacked W Q b) (none : ¬∃ f, BMove n W Q b f) :
    ¬Edge n 1 b := by
  intro ed
  obtain ⟨_,qo,_,qb,wb,far,_⟩ := afterPlacement st m
  have sep : ¬SolRim20.covers W.1 W.2 b.1 b.2 := by
    simp [KAdj,abs_le,Prod.ext_iff,SolRim20.covers] at wb far ⊢
    omega
  have fit : SolRim20.depth n 1 b := by simpa [Edge,SolRim20.depth] using ed
  exact none (SolRim20.interiorCheckEscape qo qb sep fit chk)

private theorem selectEnd {s k j z : ℕ} {B0 w q b : Pos} (reset : OddResetAt s)
    (st : Start (2*s+9) w q b) (p : Meter s k j z w q b)
    (hist : LowPrefix s B0 j z w q b) (h : LowWin (2*s+9) k w q b) :
    Nonempty (End s B0 (j+z+k)) := by
  induction k generalizing j z w q b with
  | zero => exact h.elim
  | succ k ih =>
    obtain ⟨W,Q,m,small,live,all⟩ := h
    by_cases more : ∃ f, BMove (2*s+9) W Q b f
    · obtain ⟨f,r,cap|next⟩ := progressStep reset st p m small more
      · exact ((all f r).1 cap).elim
      · have keep := all f r
        have len := (counterStep (z:=z) p.1 m).1
        have witness := ih (stepStart st m r keep.1) next (.step hist m small r keep.1) keep.2
        rwa [show jStep j w W+zStep z w W+k=j+z+(k+1) by omega] at witness
    · have check := live.resolve_right more
      have ed := mateTrueEdge st m check more
      have spend := edgeCosts st.2.2.1 p ed
      obtain ⟨len,tra,mon⟩ := counterStep (z:=z) p.1 m
      exact ⟨⟨j,z,w,q,b,W,Q,hist,st,m,small,check,more,by omega,tra,spend,by omega⟩⟩

private theorem endTravel {s T : ℕ} {B0 : Pos} (c : End s B0 T) :
    (s:ℤ)+2≤spread (center s) c.W := by
  have ed := mateTrueEdge c.start c.lastMove c.check c.noReply
  have on := c.start.2.2.1
  have close := c.close
  unfold Edge at ed
  unfold OnBoard at on
  unfold NoHigh spread at close
  obtain ⟨hx,hy⟩ := max_le_iff.mp close
  have fx := abs_le.mp hx
  have fy := abs_le.mp hy
  have ax := abs_le.mp (le_max_left |c.W.1-(center s).1| |c.W.2-(center s).2|)
  have ay := abs_le.mp (le_max_right |c.W.1-(center s).1| |c.W.2-(center s).2|)
  change (-spread (center s) c.W≤c.W.1-(center s).1 ∧
    c.W.1-(center s).1≤spread (center s) c.W) at ax
  change (-spread (center s) c.W≤c.W.2-(center s).2 ∧
    c.W.2-(center s).2≤spread (center s) c.W) at ay
  dsimp [tr] at ax ay
  omega

/-- An actual mate on the selected defence pays the depth bill and the
    white king's travel bill on one branch. No mating edge is designated. -/
theorem lowMateBill {s T : ℕ} {B0 : Pos} (reset : OddResetAt s)
    (init : Quiet s 0 (center s) B0)
    (st : Start (2*s+9) (center s) (checkQ s) B0)
    (win : LowWin (2*s+9) T (center s) (checkQ s) B0) :
    ∃ c : End s B0 T,
      let J := jStep c.j c.w c.W
      let Z := zStep c.z c.w c.W
      let P := pathDebt (center s) c.W J
      0≤P ∧ (s:ℤ)+2+P≤(J:ℤ) ∧
      (s:ℤ)+2≤2*(Z:ℤ)+(if 0<P then 2 else 0) ∧
      (s:ℤ)+2≤2*((Z:ℤ)+P) ∧ (3*(s:ℤ)+6≤2*(T:ℤ)) := by
  have origin : Meter s T 0 0 (center s) (checkQ s) B0 := by
    have z : spread (center s) (center s)=0 := by simp [spread]
    exact ⟨by omega,Or.inl ⟨rfl,by simp [pathDebt,z],rfl,init⟩⟩
  have run := selectEnd reset st origin (.nil : LowPrefix s B0 0 0 (center s) (checkQ s) B0) win
  rw [show (0:ℕ)+0+T=T by omega] at run
  obtain ⟨c⟩ := run
  have money := c.paidAtMate
  have charged := charge_le (z:=zStep c.z c.w c.W) c.travel
  have length := c.budget
  have walk := endTravel c
  have travel := c.travel
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · unfold pathDebt
    omega
  · unfold pathDebt
    omega
  · exact money
  · omega
  · unfold pathDebt at charged
    omega


/-- A genuine low-zone win must incur a first debit on the exact quiet
    defence. This part does not invoke the odd-cap reset at all. -/
structure FirstDebit (s : ℕ) (B0 : Pos) (T : ℕ) where
  j : ℕ
  w : Pos
  b : Pos
  W : Pos
  Q : Pos
  hist : LowPrefix s B0 j 0 w (checkQ s) b
  quiet : Quiet s j w b
  exactTravel : spread (center s) w=j
  lastMove : WMove (2*s+9) w (checkQ s) b W Q
  close : NoHigh W b
  debit : 0<zStep 0 w W ∨ 0<pathDebt (center s) W (jStep j w W)
  budget : j+1≤T

private theorem selectDebit {s k j : ℕ} {B0 w b : Pos}
    (st : Start (2*s+9) w (checkQ s) b) (quiet : Quiet s j w b)
    (dist : spread (center s) w=j) (hist : LowPrefix s B0 j 0 w (checkQ s) b)
    (win : LowWin (2*s+9) k w (checkQ s) b) :
    Nonempty (FirstDebit s B0 (j+k)) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,close,_,all⟩ := win
    by_cases king : W=w
    · exact ⟨⟨j,w,b,W,Q,hist,quiet,dist,m,close,Or.inl (by simp [zStep,king]),by omega⟩⟩
    · have same : Q=checkQ s := by
        rcases m with ⟨same,_,_,_,_,_⟩|⟨eq,_,_,_,_⟩
        · exact same
        · exact (king eq).elim
      subst Q
      by_cases free : spread (center s) W=(j:ℤ)+1
      · obtain ⟨f,bm,cap,qu⟩ := quietNext (n:=2*s+9) (by omega) (by omega) quiet m close free
        have h2 : LowPrefix s B0 (j+1) 0 W (checkQ s) f := by
          simpa [jStep,zStep,king] using (LowPrefix.step hist m close bm cap)
        have tail := ih (stepStart st m bm cap) qu (by omega) h2 (all f bm).2
        rwa [show j+1+k=j+(k+1) by omega] at tail
      · have p := (counterStep (z:=0) (show spread (center s) w≤j by omega) m).2.1
        have paid : 0<pathDebt (center s) W (jStep j w W) := by
          simp only [pathDebt,jStep,king,if_false] at p ⊢
          omega
        exact ⟨⟨j,w,b,W,checkQ s,hist,quiet,dist,m,close,Or.inr paid,by omega⟩⟩

theorem firstDebit {s T : ℕ} {B0 : Pos}
    (init : Quiet s 0 (center s) B0)
    (st : Start (2*s+9) (center s) (checkQ s) B0)
    (win : LowWin (2*s+9) T (center s) (checkQ s) B0) :
    Nonempty (FirstDebit s B0 T) := by
  have run := selectDebit st init (by simp [spread]) (.nil : LowPrefix s B0 0 0 (center s) (checkQ s) B0) win
  simpa using run

#print axioms firstDebit
#print axioms lowMateBill
end OMA.S_oeis_a225551.SolLower3
