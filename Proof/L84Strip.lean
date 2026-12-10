import L83DropWest
import L83NE

namespace OMA.S_oeis_a225551.SolLower84
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower82 SolLower83

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1050000

def strip84 (l j : ℕ) (w : P45) : Prop :=
  w.1=(l:ℤ)-2-(j:ℤ) ∧ (l:ℤ)-1-(j:ℤ)≤w.2 ∧ w.2≤(l:ℤ)+1+(j:ℤ)

def edgeW84 (l j : ℕ) : ℤ := (l:ℤ)-2-(j:ℤ)

local macro "g84s" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,strip84,edgeW84,
     Cap38,orig38,width45] at * <;> omega))

theorem stripFront84 {l j : ℕ} {w : P45} (str : strip84 l j w) :
    ∀ s, edgeW84 l j≤sideDist42 (2*l+1) s w := by
  intro s
  cases s <;> g84s

theorem stripAdvance84 {l j : ℕ} {w U : P45}
    (str : strip84 l j w) (step : KAdj w U) (move : U.1=w.1-1) :
    strip84 l (j+1) U := by g84s

theorem offWalk84 {l j : ℕ} {w U : P45}
    (str : strip84 l j w) (step : KAdj w U) (move : U.1≠w.1-1) :
    ∀ s, edgeW84 l j≤sideDist42 (2*l+1) s U := by
  intro s
  cases s <;> g84s

theorem apartStart84 {n : ℕ} {w q b : P45} (st : Start n w q b) : Apart w b := by
  have no := st.2.2.2.2.2.1
  have gap := st.2.2.2.2.2.2.1
  g84s

theorem noBQueen84 {n : ℕ} {w q b Q : P45} (mv : WMove n w q b w Q) : Q≠b :=
  (mv.resolve_left (fun h=>h.2.2.1.1 rfl)).2.2.2.1

/-- A real Queen move is charged only once. The destination may
be defended by capture or by a Keep on the strictly weaker floor. -/
theorem paidMount84 {l j k : ℕ} {h : ℤ} {w q b Q : P45}
    (big : 9≤l) (hs : 2≤h ∧ h≤6) (str : strip84 l j w)
    (st : Start (2*l+1) w q b) (mv : WMove (2*l+1) w q b w Q)
    (mt : Mount68 (2*l+1) k (uf71 ((l:ℤ)-h)) w Q b)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    3*(l:ℤ)-h-5≤2*((j+(k+1):ℕ):ℤ) := by
  obtain ⟨f,r,hold⟩ := mt
  obtain ⟨no,tail⟩ := all f r
  have x := fixedDepth83 (h:=h) big hs (stripFront84 str) (hold.resolve_left no)
    (stepStart st mv r no) tail
  dsimp [edgeW84] at x
  omega

/-- Follow an arbitrary number of actual westward King moves.
All other real White moves must leave by one of the two interfaces.
Only the mobile x budget matters, not the particular diagonal choice. -/
theorem westLoop84 {l j k : ℕ} {h debt : ℤ} {w q b : P45} {seats : P45→Prop}
    (big : 9≤l) (hr : 2≤h ∧ h≤6) (pay : h+5≤debt)
    (hold : ∀ {k : ℕ} {w b : P45}, seats b →
      Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-h))) q k w b)
    (advance : ∀ {j : ℕ} {w b : P45}, strip84 l j w → seats b →
      ∃ f, BMove (2*l+1) w q b f ∧ f≠q ∧ seats f)
    (queen : ∀ {j k : ℕ} {w b Q : P45}, strip84 l j w → seats b →
      Start (2*l+1) w q b → WMove (2*l+1) w q b w Q →
      (∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) →
      3*(l:ℤ)-debt≤2*((j+(k+1):ℕ):ℤ))
    (str : strip84 l j w) (has : seats b) (st : Start (2*l+1) w q b)
    (win : Win (2*l+1) k w q b) :
    3*(l:ℤ)-debt≤2*((j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have hop := K.2.2.1
      by_cases yes : U.1=w.1-1
      · have newStrip := stripAdvance84 str hop yes
        obtain ⟨f,r,no,inF⟩ := advance newStrip has
        have bill := ih newStrip inF (stepStart st (Or.inl K) r no) (all f r).2
        omega
      · have sep : Apart U b := by
          have n := K.2.2.2.2.1
          have close := K.2.2.2.2.2
          g84s
        obtain ⟨f,r,holdAt⟩ := keepKing45 (hold (k:=k+1) (w:=w) has) hop K.2.2.2.1 sep
        obtain ⟨no,tail⟩ := all f r
        have bill := fixedDepth83 big hr (offWalk84 str hop yes) (holdAt.resolve_left no)
          (stepStart st (Or.inl K) r no) tail
        dsimp [edgeW84] at bill
        omega
    · have same := qm.1
      subst U
      exact queen str has st (Or.inr qm) all

#print axioms offWalk84
#print axioms paidMount84
#print axioms westLoop84
end OMA.S_oeis_a225551.SolLower84
