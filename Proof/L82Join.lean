import L81Avoid
import L76Ledger

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower76 SolLower81
open private followBank68 from L68Bank
open private prefixStart68 from L68Root
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g82j" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,abs_le,close57,Apart,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,dec68,frame072,soldW72,soldQ72,soldB72,unsoldB72,
     cyW71,cyB71,cyQ71,farK68,width45,floors45] at * <;> omega))

abbrev plainFrame82 (l : ℕ) := dec68 (frame072 l) none

/-- Continue the original induction, rather than initialise a new
bank with a fresh nominal reserve and zero previous turns. -/
theorem resumeBank82 {n j z p k : ℕ} {A Q0 B0 w q b : P45} {M F R : R45} {h : Bool}
    (line : BankLine68 n A Q0 B0 j z p h w q b)
    (bill : Bill68 M F R z p) (room : width45 n F)
    (hold : Keep45 n (floors45 n F) q k w b)
    (stock : h=true → Stock68 n F b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (BankCut68 n (j+z+k) A Q0 B0 M) :=
  followBank68 line bill (traceTravel76 (bankRoot72 line)) room hold stock st win

/-- This is the same actual Black reply as in the old surcharge
witness. The cold boolean is permitted, and the ordinary bill
nevertheless continues all the way to the first thin cut. -/
theorem settlePlain82 {l k : ℕ} (size : 9≤l)
    (win : Win (2*l+1) k (soldW72 l) (soldQ72 l) (soldB72 l)) :
    Nonempty (BankCut68 (2*l+1) (5+k) (cyW71 l) (cyQ71 l) (cyB71 l) (frame072 l)) := by
  obtain ⟨bill,_,keep,_⟩ := plainSale81 (k:=k) size
  have hist := atSale72 size
  have live := prefixStart68 (rootStart72 size) (bankRoot72 hist)
  have wide : width45 (2*l+1) (plainFrame82 l) := by g82j
  exact resumeBank82 hist bill wide keep (by simp) live win

structure RootSettlement82 (l K : ℕ) where
  cut : BankCut68 (2*l+1) K (cyW71 l) (cyQ71 l) (cyB71 l) (frame072 l)
  trace : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
    (l-1+delay72 l+cut.j) (1+cut.z) cut.w cut.q cut.b
  time : l+delay72 l+cut.j+cut.z+cut.k=l+delay72 l+K
  raw : 8*(l:ℤ)-17+3*(delay72 l:ℤ)≤3*((l+delay72 l+K:ℕ):ℤ)+(cut.p:ℤ)
  quarter : ∀ C : ℤ, 4*(cut.p:ℤ)≤3*(cut.z:ℤ)+C →
    38*(l:ℤ)-74+15*(delay72 l:ℤ)≤15*((l+delay72 l+K:ℕ):ℤ)+C

theorem packSettlement82 {l K : ℕ} (size : 9≤l)
    (cut : BankCut68 (2*l+1) K (cyW71 l) (cyQ71 l) (cyB71 l) (frame072 l)) :
    Nonempty (RootSettlement82 l K) := by
  have e (s : Side42) : (l:ℤ)-1≤sideDist42 (2*l+1) s (cyW71 l) := by cases s <;> g82j
  have b (s : Side42) : (l:ℤ)-4≤frame072 l s := le_rfl
  have n : 2≤2*l+1 := by omega
  have raw := bankClock68 n e b cut
  have endTime := cut.time
  refine ⟨⟨cut,joinTrace70 (rootContact72 size) (bankRoot72 cut.line),by omega,by omega,?_⟩⟩
  intro C share
  have goal := bankQuarter68 n e b cut share
  omega

theorem rootPlainSettlement82 {l k : ℕ} (size : 9≤l)
    (win : Win (2*l+1) k (soldW72 l) (soldQ72 l) (soldB72 l)) :
    Nonempty (RootSettlement82 l (5+k)) := by
  obtain ⟨cut⟩ := settlePlain82 size win
  exact packSettlement82 size cut

theorem launchDebt82 {l : ℕ} (size : 9≤l) :
    OneDebt70 (2*l+1) (frame072 l) .south (unsoldB72 l) ∧
    farK68 (soldW72 l) (unsoldB72 l) := by
  refine ⟨⟨?_,?_⟩,by g82j⟩
  · intro s
    cases s <;> g82j
  · intro s ne
    cases s <;> (first | contradiction | g82j)

/-- Every legal replacement Queen at the old sale predecessor is
handled at the ordinary price or immediately captured. There is
no dependency on the destination of the old surcharge witness. -/
theorem everySaleQueen82 {l k : ℕ} {Q : P45} (size : 9≤l)
    (mv : WMove (2*l+1) (soldW72 l) (cyQ71 l) (unsoldB72 l) (soldW72 l) Q) :
    Mount68 (2*l+1) k (plainFrame82 l) (soldW72 l) Q (unsoldB72 l) := by
  have nq : Q≠unsoldB72 l := by
    rcases mv with K|m
    · exact (K.2.2.1.1 rfl).elim
    · exact m.2.2.2.1
  have d := launchDebt82 size
  exact oneDebtFar73 d.2 (by intro s; g82j) (by g82j) d.1 nq

theorem settleEverySaleQueen82 {l k : ℕ} {Q : P45} (size : 9≤l)
    (mv : WMove (2*l+1) (soldW72 l) (cyQ71 l) (unsoldB72 l) (soldW72 l) Q)
    (all : ∀ f, BMove (2*l+1) (soldW72 l) Q (unsoldB72 l) f →
      f≠Q ∧ Win (2*l+1) k (soldW72 l) Q f) :
    Nonempty (RootSettlement82 l (5+k)) := by
  obtain ⟨f,rep,held⟩ := everySaleQueen82 (k:=k) size mv
  obtain ⟨no,tail⟩ := all f rep
  have eq : Q≠cyQ71 l := by
    rcases mv with K|m
    · exact (K.2.2.1.1 rfl).elim
    · exact changed41 m.2.2.2.2
  have old := preSaleBank72 size
  have path := old.unarmed (Or.inl (launchDebt82 size).2) mv eq rep no
  have live := stepStart (prefixStart68 (rootStart72 size) (bankRoot72 old)) mv rep no
  have bill : Bill68 (frame072 l) (plainFrame82 l) (fun _=>0) 1 0 :=
    billFree68 (by simp [Bill68,total68])
  obtain ⟨cut⟩ := resumeBank82 path bill (by g82j) (held.resolve_left no) (by simp) live tail
  exact packSettlement82 size cut

#print axioms resumeBank82
#print axioms rootPlainSettlement82
#print axioms everySaleQueen82
#print axioms settleEverySaleQueen82
end OMA.S_oeis_a225551.SolLower82
