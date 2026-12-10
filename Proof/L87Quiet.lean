import L87Game
import L86Mouth

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower68 SolLower70
  SolLower73 SolLower82 SolLower84 SolLower86

open private changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

/-- A cold face points AWAY from the fixed White King. It is not
a prediction about the eventual mating edge. -/
def RunStock87 (n : ℕ) (F : R45) (w b : P45) : Prop :=
  Stock68 n F b ∨ ∃ s, OneDebt70 n F s b ∧ sideDist42 n s b+3≤sideDist42 n s w

def EntryStock87 (n : ℕ) (F : R45) (w b : P45) : Prop :=
  Stock68 n F b ∨ ∃ s, OneDebt70 n F s b ∧ sideDist42 n s b+2≤sideDist42 n s w

theorem runStockEntry87 {n : ℕ} {F : R45} {w b : P45} (h : RunStock87 n F w b) :
    EntryStock87 n F w b := by
  rcases h with a|⟨s,d,sep⟩
  · exact Or.inl a
  · exact Or.inr ⟨s,d,by omega⟩

/-- On an ordinary Queen turn all previous buffer surpluses
weakly increase. If the cold face is still cold it advanced
away from White, so a two-square gap has become a far one. -/
theorem ordinaryBacksRun87 {n : ℕ} {F : R45} {w b f : P45}
    (inlet : EntryStock87 n F w b) (hop : KAdj b f)
    (stays : floors45 n (dec68 F none) f) :
    RunStock87 n (dec68 F none) w f := by
  have motion (s : Side42) := (abs_le.mp (kingSide42 (n:=n) s hop)).2
  rcases inlet with stock|⟨a,debt,away⟩
  · left
    intro s
    have old := stock s
    have h := motion s
    simp [dec68]
    omega
  · have rest (s : Side42) (ne : s≠a) : dec68 F none s+1≤sideDist42 n s f := by
      have old := debt.2 s ne
      have h := motion s
      simp [dec68]
      omega
    by_cases warm : dec68 F none a+1≤sideDist42 n a f
    · left
      intro s
      by_cases same : s=a
      · simpa only [same] using warm
      · exact rest s same
    · have old := debt.1 a
      right
      refine ⟨a,⟨stays,rest⟩,?_⟩
      simp [dec68] at warm
      omega

def QuietSeed87 (n : ℕ) (F : R45) (w q b : P45) : Prop :=
  ∀ (k : ℕ) (Q : P45), WMove n w q b w Q →
    BMove n w Q b Q ∨
    ∃ f, BMove n w Q b f ∧ f≠Q ∧ Keep45 n (floors45 n (dec68 F none)) Q k w f ∧
      RunStock87 n (dec68 F none) w f

/-- Bookkeeping may use this new ordinary reply even if the old
hot tag would have called the position near. The geometry, not the
tag, ensures it preserves both Keep and the next Queen interface. -/
theorem ordinarySeeds87 {n : ℕ} {F : R45} {w q b : P45}
    (aux : EntryStock87 n F w b) (ready : ReadyOrd86 n F w q b) :
    QuietSeed87 n F w q b := by
  intro k Q m
  obtain ⟨f,r,kept⟩ := ready k Q m
  rcases kept with rfl|hold
  · exact Or.inl r
  · by_cases no : f≠Q
    · exact Or.inr ⟨f,r,no,hold,ordinaryBacksRun87 aux r.2.1 (keepAt45 hold)⟩
    · have eq : f=Q := by simpa using no
      exact Or.inl (eq ▸ r)

theorem backedOrdinary87 {n : ℕ} {F : R45} {w q b : P45}
    (aux : RunStock87 n F w b) (deep : ∀ s, 2≤F s)
    (room : width45 n F) (st : Start n w q b) :
    QuietSeed87 n F w q b := by
  apply ordinarySeeds87 (runStockEntry87 aux)
  intro k Q m
  rcases aux with stock|⟨s,debt,f⟩
  · have old (s : Side42) : F s≤sideDist42 n s b := by have h := stock s;omega
    obtain ⟨b',rep,kept⟩ := reuseStock68 (k:=k) deep room old (noBQueen84 m) (apartStart84 st) stock
    exact ⟨b',rep,kept.imp id (fun h=>h.1)⟩
  · have far : farK68 w b := by
      cases s <;> simp [sideDist42,farK68] at * <;> omega
    exact oneDebtFar73 far deep room debt (noBQueen84 m)

inductive QuietTrace87 (n : ℕ) (M : R45) (A : Seat87) : ℕ → Seat87 → Prop where
  | nil : QuietTrace87 n M A 0 A
  | step {i : ℕ} {x : Seat87} {Q f : P45} :
      QuietTrace87 n M A i x → Turn87 n M x x.w Q f .ordinary →
      QuietTrace87 n M A (i+1) (after87 x x.w Q f .ordinary)

theorem quietFreeze87 {n i : ℕ} {M : R45} {A x : Seat87}
    (q : QuietTrace87 n M A i x) :
    x.w=A.w ∧ x.j=A.j ∧ x.z=A.z+i ∧ x.p=A.p ∧ x.R=A.R := by
  induction q with
  | nil => simp
  | step q r ih => simp [after87,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2,Nat.add_assoc]

theorem quietAppend87 {n i : ℕ} {M : R45} {A x y : Seat87} {r : Side42 → List Mark86}
    (old : Trace87 n M A x r) (q : QuietTrace87 n M x i y) :
    Trace87 n M A y (fun s=>List.replicate i Mark86.ordinary++r s) := by
  induction q with
  | nil => simpa using old
  | step q h ih =>
    have t := Trace87.step ih h
    simpa only [mark87,List.replicate_succ,List.cons_append] using t

theorem quietGate87 {r : List Mark86} {m : Meter87} (g : GatePath87 r m) (i : ℕ) :
    ∃ f, GatePath87 (List.replicate i Mark86.ordinary++r) f := by
  induction i with
  | zero => exact ⟨m,by simpa using g⟩
  | succ i ih =>
    obtain ⟨f,q⟩ := ih
    cases f with
    | empty =>
      refine ⟨.empty,?_⟩
      simp only [List.replicate_succ,List.cons_append]
      exact .step q (Advance87.before (t:=.ordinary) (by decide))
    | openGap a r =>
      refine ⟨.openGap (a+weight86 .ordinary) r,?_⟩
      simp only [List.replicate_succ,List.cons_append]
      exact .step q (Advance87.grow (t:=.ordinary) (by decide))

structure QuietExit87 (n k : ℕ) (M : R45) (A : Seat87) where
  last : Seat87
  turns : ℕ
  left : ℕ
  trace : QuietTrace87 n M A turns last
  time : turns+left=k
  kept : Keep45 n (floors45 n last.F) last.q left last.w last.b
  bill : Bill68 M last.F last.R last.z last.p
  st : Start n last.w last.q last.b
  win : Win n left last.w last.q last.b
  stock : RunStock87 n last.F last.w last.b
  boundary : (∃ s,last.F s≤1) ∨
    ∃ U, WMove n last.w last.q last.b U last.q ∧ U≠last.w ∧
      ∀ f,BMove n U last.q last.b f → f≠last.q ∧ Win n (left-1) U last.q f

/-- No restriction on the number, direction, or destination of
consecutive White Queen moves. Exit at the first actual King
choice of the proposed Win or at the thin ledger cut. -/
theorem untilKing87 {n k : ℕ} {M : R45} {A : Seat87}
    (room : width45 n A.F) (stock : RunStock87 n A.F A.w A.b)
    (book : Bill68 M A.F A.R A.z A.p) (st : Start n A.w A.q A.b)
    (keep : Keep45 n (floors45 n A.F) A.q k A.w A.b)
    (win : Win n k A.w A.q A.b) : Nonempty (QuietExit87 n k M A) := by
  induction k generalizing A with
  | zero => exact win.elim
  | succ k ih =>
    by_cases thin : ∃ s,A.F s≤1
    · exact ⟨⟨A,0,k+1,.nil,by omega,keep,book,st,win,stock,Or.inl thin⟩⟩
    have dep (s : Side42) : 2≤A.F s := by by_contra! h;exact thin ⟨s,by omega⟩
    have hw := win
    obtain ⟨U,Q,m,_,all⟩ := hw
    rcases m with K|Qm
    · have e := K.1
      subst Q
      exact ⟨⟨A,0,k+1,.nil,by omega,keep,book,st,win,stock,Or.inr ⟨U,Or.inl K,Ne.symm K.2.2.1.1,by simpa using all⟩⟩⟩
    · have e := Qm.1
      subst U
      have m : WMove n A.w A.q A.b A.w Q := Or.inr Qm
      rcases backedOrdinary87 stock dep room st k Q m with take|⟨f,r,no,h,warm⟩
      · exact ((all _ take).1 rfl).elim
      · let x := after87 A A.w Q f .ordinary
        have qt : Turn87 n M A A.w Q f .ordinary := by
          refine ⟨m,r,no,⟨rfl,?_⟩,billFree68 book⟩
          intro same
          subst Q
          exact changed41 Qm.2.2.2.2 rfl
        have wd : width45 n x.F := widthDown68 room (fun s=>by simp [x,after87,dec68])
        obtain ⟨next⟩ := ih wd warm qt.book (stateAfter87 qt st) h (all _ r).2
        have firstTurn : QuietTrace87 n M A 1 x := .step .nil qt
        have cat {y : Seat87} {i : ℕ} (tail : QuietTrace87 n M x i y) :
            QuietTrace87 n M A (1+i) y := by
          induction tail with
          | nil => simpa using firstTurn
          | step a b ih => exact .step ih b
        have htime := next.time
        exact ⟨⟨next.last,1+next.turns,next.left,cat next.trace,by omega,
          next.kept,next.bill,next.st,next.win,next.stock,next.boundary⟩⟩

#print axioms ordinaryBacksRun87
#print axioms backedOrdinary87
#print axioms quietAppend87
#print axioms quietGate87
#print axioms untilKing87
end OMA.S_oeis_a225551.SolLower87
