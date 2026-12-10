import L89FirstQ

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower68 SolLower69
  SolLower71 SolLower72 SolLower84 SolLower85 SolLower87 SolLower88
open private apart41 from L41Rebate
open private mateEdge from L6Ledger

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000

/-- A weaker floor on a slower edge need not set the common
threshold. All face tests and the global remount stock apply
to the SAME Black reply. -/
def FaceClock89 (n k : ℕ) (F : R45) (w : P45) : Prop :=
  ∀ s,2*((k:ℤ)-sideDist42 n s w)+3≤F s

theorem faceClockCut89 {n k : ℕ} {F : R45} {w q b : P45} {a : ℤ}
    (bd : 2≤n) (lo : -1≤a) (stock : ∀ s,2*a+2≤F s)
    (room : width45 n F) (clock : ClockSlack88 n k a w b) (faces : FaceClock89 n k F w)
    (kept : Keep45 n (floors45 n F) q k w b) (st : Start n w q b) :
    ¬Win n k w q b := by
  induction k generalizing F w q b a with
  | zero => exact fun h=>h.elim
  | succ k ih =>
    intro win
    obtain ⟨U,Q,m,live,all⟩ := win
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove n w q b U q := Or.inl km
      obtain ⟨f,r,safe⟩ := keepKing45 kept km.2.2.1 km.2.2.2.1 (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      have clk : ClockSlack88 n k a U f := by
        intro s h
        have last := clock s (eligibleBack42 mv r h)
        have move := whiteSide42 s mv
        omega
      have fac : FaceClock89 n k F U := by
        intro s
        have last := faces s
        have move := whiteSide42 s mv
        omega
      obtain ⟨no,tail⟩ := all f r
      exact ih lo stock room clk fac (safe.resolve_left no) (stepStart st mv r no) tail
    · have same := qm.1
      subst U
      have mv : WMove n w q b w Q := Or.inr qm
      have clk {f : P45} (r : BMove n w Q b f) : ClockSlack88 n k (a-1) w f := by
        intro s h
        have t := clock s (eligibleBack42 mv r h)
        omega
      by_cases last : a= -1
      · by_cases ex : ∃ f,BMove n w Q b f
        · obtain ⟨f,rep⟩ := ex
          obtain ⟨no,tail⟩ := all f rep
          apply noLiveNoWin88 bd (stepStart st mv rep no) ?_ tail
          intro s h
          have v := clk rep s h
          unfold Eligible42 at h
          omega
        · have check := live.resolve_right ex
          have wall := mateEdge st mv check ex
          obtain ⟨_,_,near⟩ := realMateGeometry bd st mv check ex
          simp only [spread,max_le_iff,abs_le] at near
          have on := st.2.2.1
          have edge : b.1=0 ∨ b.1=(n:ℤ)-1 ∨ b.2=0 ∨ b.2=(n:ℤ)-1 := by
            simp [Edge,OnBoard] at wall on
            omega
          rcases edge with e|e|e|e
          all_goals
            first
            | have v := faces .west
              have f := keepAt45 kept .west
              simp [Edge,sideDist42] at e v f near
              omega
            | have v := faces .east
              have f := keepAt45 kept .east
              simp [Edge,sideDist42] at e v f near
              omega
            | have v := faces .south
              have f := keepAt45 kept .south
              simp [Edge,sideDist42] at e v f near
              omega
            | have v := faces .north
              have f := keepAt45 kept .north
              simp [Edge,sideDist42] at e v f near
              omega
      · have dep (s : Side42) : 2≤F s := by have h := stock s;omega
        obtain ⟨f,rep,pane⟩ := payStock68 (k:=k) dep room (keepAt45 kept)
          (noBQueen84 mv) (apartStart84 st)
        obtain ⟨no,tail⟩ := all f rep
        have smaller : width45 n (fun s=>F s-2) := widthDown68 room (fun _=>by omega)
        have fc : FaceClock89 n k (fun s=>F s-2) w := by intro s;have h := faces s;change 2*((k:ℤ)-sideDist42 n s w)+3≤F s-2;omega
        exact ih (a:=a-1) (by omega) (fun s=>by have h := stock s;omega) smaller (clk rep) fc
          (pane.resolve_left no).1 (stepStart st mv rep no) tail

#print axioms faceClockCut89
end OMA.S_oeis_a225551.SolLower89
