module
public import L5Geo
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower5
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4
set_option linter.unnecessarySeqFocus false

/-- Real fixed-queen turns, all with exact zero debt and with the same
    defence certificates. No low-band or high-band assumption. -/
inductive FreeLine (s : ℕ) (B0 : P4) : ℕ → P4 → P4 → Prop
  | nil : FreeLine s B0 0 (center s) B0
  | step {j w b W f} :
      FreeLine s B0 j w b → WMove (2*s+9) w (checkQ s) b W (checkQ s) →
      BMove (2*s+9) W (checkQ s) b f → f≠checkQ s → spread (center s) W=(j:ℤ)+1 →
      FreeGuard s (j+1) W f → FreeLine s B0 (j+1) W f

structure FirstEffectiveDebit (s T : ℕ) (B0 : P4) where
  j : ℕ
  w : P4
  b : P4
  W : P4
  Q : P4
  line : FreeLine s B0 j w b
  guards : FreeGuard s j w b
  actual : spread (center s) w=j
  valid : Start (2*s+9) w (checkQ s) b
  depth : Edge (2*s+9) ((s:ℤ)+2) b
  white : WMove (2*s+9) w (checkQ s) b W Q
  nextReply : ∃ f, BMove (2*s+9) W Q b f
  budget : j+1≤T
  debit : (W=w ∧ Q≠checkQ s) ∨ (Q=checkQ s ∧ 0<pathDebt (center s) W (j+1))

private theorem liveFromDepth {s : ℕ} {w q b W Q : P4}
    (st : Start (2*s+9) w q b) (ed : Edge (2*s+9) ((s:ℤ)+2) b)
    (m : WMove (2*s+9) w q b W Q) (live : Attacked W Q b ∨ ∃ f, BMove (2*s+9) W Q b f) :
    ∃ f, BMove (2*s+9) W Q b f := by
  rcases live with check|answer
  · obtain ⟨_,qo,_,qb,wb,far,_⟩ := afterPlacement st m
    have sep : ¬SolRim20.covers W.1 W.2 b.1 b.2 := by
      simp [KAdj,abs_le,Prod.ext_iff,SolRim20.covers] at wb far ⊢
      omega
    have fit : SolRim20.depth (2*s+9) 1 b := by
      unfold Edge at ed
      unfold SolRim20.depth
      omega
    exact SolRim20.interiorCheckEscape qo qb sep fit check
  · exact answer

private theorem seekDebit {s j k : ℕ} {B0 w b : P4}
    (trail : FreeLine s B0 j w b) (g : FreeGuard s j w b) (travel : spread (center s) w=j)
    (st : Start (2*s+9) w (checkQ s) b) (win : Win (2*s+9) k w (checkQ s) b) :
    Nonempty (FirstEffectiveDebit s (j+k) B0) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,live,all⟩ := win
    have ed := (freeGuardDepth (n:=2*s+9) (by omega) g).1
    have reply := liveFromDepth st ed m live
    have orig := m
    rcases m with ⟨eq,_,adj,_⟩ | ⟨eq,_⟩
    · subst Q
      by_cases free : spread (center s) W=(j:ℤ)+1
      · obtain ⟨f,r,cap,next⟩ := freeGuardStep (n:=2*s+9) (by omega) (by omega) g orig free
        have tail := ih (.step trail orig r cap free next) next (by simpa using free)
          (stepStart st orig r cap) (all f r).2
        rwa [show j+1+k=j+(k+1) by omega] at tail
      · have cap := spreadStep (A:=center s) adj
        have cost : 0<pathDebt (center s) W (j+1) := by unfold pathDebt;omega
        exact ⟨⟨j,w,b,W,checkQ s,trail,g,travel,st,ed,orig,reply,by omega,Or.inr ⟨rfl,cost⟩⟩⟩
    · subst W
      have ne : Q≠checkQ s := by
        rintro rfl
        exact (sameQueenKing orig).1.1 rfl
      exact ⟨⟨j,w,b,w,Q,trail,g,travel,st,ed,orig,reply,by omega,Or.inl ⟨rfl,ne⟩⟩⟩

/-- A real winning plan from any central return root must spend its
    first queen move or gain positive debt while Black still has full
    depth. All earlier moves can be defended on one uncharged timeline. -/
theorem beforeAnyLoss {s T : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4)
    (st : Start (2*s+9) (center s) (checkQ s) (tr s i 6))
    (win : Win (2*s+9) T (center s) (checkQ s) (tr s i 6)) :
    Nonempty (FirstEffectiveDebit s T (tr s i 6)) := by
  have p := seekDebit (FreeLine.nil : FreeLine s (tr s i 6) 0 (center s) (tr s i 6))
    (.root lo hi) (by simp [spread]) st win
  simpa using p

#print axioms beforeAnyLoss
end OMA.S_oeis_a225551.SolLower5
