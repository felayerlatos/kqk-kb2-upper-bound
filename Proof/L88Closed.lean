import L88Curtain

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68 SolLower69
  SolLower71 SolLower72 SolLower81 SolLower84 SolLower86 SolLower87
open private apart41 changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2450000

def nextCheap88 (m : Meter88) (t : Mark86) : Meter88 :=
  match m with
  | .uncharged => .uncharged
  | .active p a => .active p (cap88 (a.val+weight86 t))

theorem tickCheap88 {m : Meter88} {t : Mark86} (h : t≠.paid) :
    tick88 m t=some (nextCheap88 m t) := by
  cases m <;> simp [tick88,nextCheap88,h]

/-- A closed continuation before a verified terminal clock cut.
Each interior node lists EVERY legal White move, and one
chosen Black reply preserving the incoming capped counters.
This particular component spends no four-face debit. -/
def CheapChoices88 (n : ℕ) (M : R45) (k : ℕ) (x : Seat87) (g : Side42 → Meter88)
    (next : Seat87 → (Side42 → Meter88) → Prop) : Prop :=
  ∀ U Q,WMove n x.w x.q x.b U Q →
    BMove n U Q x.b Q ∨
    ∃ (f : P45) (d : Debit87) (g' : Side42 → Meter88),
      d≠.four ∧ Turn87 n M x U Q f d ∧
      Keep45 n (floors45 n (after87 x U Q f d).F) Q k U f ∧
      (∀ s, Eligible42 n k U f s → tick88 (g s) (mark87 n s x U d)=some (g' s)) ∧
      next (after87 x U Q f d) g'

def CheapClosed88 (n : ℕ) (M : R45) : ℕ → Seat87 → (Side42 → Meter88) → Prop
  | 0, _, _ => True
  | k+1,x,g => (¬Win n (k+1) x.w x.q x.b) ∨ CheapChoices88 n M k x g (CheapClosed88 n M k)

theorem CheapClosed88.terminal {n k : ℕ} {M : R45} {x : Seat87} {g : Side42 → Meter88}
    (proof : ¬Win n k x.w x.q x.b) : CheapClosed88 n M k x g := by
  cases k with
  | zero => trivial
  | succ _ => exact Or.inl proof

theorem CheapClosed88.descend {n k : ℕ} {M : R45} {x : Seat87} {g : Side42 → Meter88}
    (proof : CheapChoices88 n M k x g (CheapClosed88 n M k)) : CheapClosed88 n M (k+1) x g :=
  Or.inr proof

theorem CheapClosed88.notWin {n k : ℕ} {M : R45} {x : Seat87} {g : Side42 → Meter88}
    (h : CheapClosed88 n M k x g) : ¬Win n k x.w x.q x.b := by
  induction k generalizing x g with
  | zero => exact fun win=>win.elim
  | succ k ih =>
    rcases h with none|all
    · exact none
    · intro win
      obtain ⟨U,Q,m,_,res⟩ := win
      rcases all U Q m with take|⟨f,d,g',_,move,_,_,tail⟩
      · exact ((res _ take).1 rfl).elim
      · have w := (res _ move.black).2
        have close := ih tail
        cases d <;> exact close w

/-- A different mating edge can remain live. It must start one
clock unit behind the distinguished South edge, and that fact
is monotone on all legal replies. -/
def OtherEdgeSlack88 (n k : ℕ) (a : ℤ) (w b : P45) : Prop :=
  ∀ s, s≠.south → Eligible42 n k w b s → (k:ℤ)≤sideDist42 n s w+(a-1)

theorem afterInterruption88 {n k : ℕ} {F : R45} {w q b : P45} {a : ℤ}
    (board : 2≤n) (low : -1≤a) (depth : ∀ s,2*a+1≤F s)
    (width : width45 n F) (clock : ClockSlack88 n k (a-1) w b)
    (kept : Keep45 n (floors45 n F) q k w b) (st : Start n w q b) :
    ¬Win n k w q b := by
  by_cases cut : a= -1
  · apply noLiveNoWin88 board st
    intro s h
    have v := clock s h
    unfold Eligible42 at h
    omega
  · exact clockSlackCut88 board (by omega) (fun s=>by have d := depth s;omega) width clock kept st

/-- If other sides begin behind the southern clock, stay on the six-seat
Curtain throughout ANY southward King run. At the first
interrupting King or Queen turn, the original time itself
closes the continuation, at one LESS required layer than
clockSlackCut88. No cap resets, even for a Queen ray. -/
theorem closeCurtain88 {n r k j z p : ℕ} {O w b : P45} {F M R : R45} {e a : ℤ}
    (board : 2≤n) (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1)
    (cell : crossing88 e w b) (low : -1≤a) (depth : ∀ s,2*a+2≤F s)
    (other : OtherEdgeSlack88 n k a (add45 O w) (add45 O b))
    (clock : ClockSlack88 n k a (add45 O w) (add45 O b))
    (book : Bill68 M F R z p) (st : Start n (add45 O w) (add45 O shapeQ81) (add45 O b))
    (g : Side42 → Meter88) :
    CheapClosed88 n M k ⟨add45 O w,add45 O shapeQ81,add45 O b,F,R,j,z,p⟩ g := by
  induction k generalizing w b j z p R g with
  | zero => exact .terminal (fun win=>win.elim)
  | succ k ih =>
    apply CheapClosed88.descend
    intro U Q m
    let x : Seat87 := ⟨add45 O w,add45 O shapeQ81,add45 O b,F,R,j,z,p⟩
    change WMove n x.w x.q x.b U Q at m
    have width : width45 n F := by
      simp [Mouth81,width45,sideDist42] at room ⊢ <;> omega
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove n x.w x.q x.b U x.q := Or.inl km
      let gs := fun s=>nextCheap88 (g s) (mark87 n s x U .king)
      have D (s : Side42) : mark87 n s x U .king≠.paid := by
        simp [mark87] <;> split <;> decide
      have check (s : Side42) : tick88 (g s) (mark87 n s x U .king)=some (gs s) :=
        tickCheap88 (D s)
      have neK : Debit87.king≠Debit87.four := by intro eq;cases eq
      by_cases pr : U.2+1=(add45 O w).2
      · obtain ⟨f,rep,noc,child,held⟩ := selectedSouthKing88 (k:=k) pos room sign cell mv pr
        have turn : Turn87 n M x U x.q (add45 O f) .king := ⟨mv,rep,noc,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
        have spin : OtherEdgeSlack88 n k a U (add45 O f) := by
          intro s ne can
          have h := other s ne (eligibleBack42 mv rep can)
          have hop := whiteSide42 s mv
          change sideDist42 n s (add45 O w)-1≤sideDist42 n s U at hop
          omega
        have clk : ClockSlack88 n k a U (add45 O f) := by
          intro s h
          have old := eligibleBack42 mv rep h
          have v := clock s old
          have hop := whiteSide42 s mv
          change sideDist42 n s (add45 O w)-1≤sideDist42 n s U at hop
          omega
        refine Or.inr ⟨add45 O f,.king,gs,neK,turn,held,fun s _=>check s,?_⟩
        have nextStart := stateAfter87 turn st
        have UU : add45 O (sub45 O U)=U := addSub61 O U
        have next := ih (w:=sub45 O U) (b:=f) (j:=j+1) child
          (by simpa only [UU] using spin) (by simpa only [UU] using clk) book (by simpa only [UU,x,after87] using nextStart) gs
        simpa only [UU,x,after87] using next
      · have pane := shortShelfKeep86 (k:=k+1) (w:=x.w) room sign cell.1
        obtain ⟨f,rep,held⟩ := keepKing45 pane km.2.2.1 km.2.2.2.1
          (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
        by_cases no : f=x.q
        · have take : BMove n U x.q x.b x.q := by rwa [no] at rep
          exact Or.inl take
        · have turn : Turn87 n M x U x.q f .king := ⟨mv,rep,no,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
          have cut : ClockSlack88 n k (a-1) U f := by
            intro s h
            have old := eligibleBack42 mv rep h
            by_cases side : s=.south
            · subst s
              have t := clock .south old
              have v := whiteSide42 .south mv
              change sideDist42 n .south (add45 O w)-1≤sideDist42 n .south U at v
              simp [sideDist42] at t v ⊢
              omega
            · have t := other s side old
              have v := whiteSide42 s mv
              change sideDist42 n s (add45 O w)-1≤sideDist42 n s U at v
              omega
          have keep := held.resolve_left no
          have dead := afterInterruption88 board low (fun s=>by have y := depth s;omega)
            width cut keep (stateAfter87 turn st)
          exact Or.inr ⟨f,.king,gs,neK,turn,keep,fun s _=>check s,CheapClosed88.terminal dead⟩
    · have same := qm.1
      subst U
      have mv : WMove n x.w x.q x.b x.w Q := Or.inr qm
      have ready := readyAtCross88 pos room sign cell st
      rcases chooseOrd87 (k:=k) (x:=x) ready book mv with take|⟨f,turn,held⟩
      · exact Or.inl take
      · let gs := fun s=>nextCheap88 (g s) .ordinary
        have cut : ClockSlack88 n k (a-1) x.w f := by
          intro s can
          have t := clock s (eligibleBack42 mv turn.black can)
          change (k:ℤ)≤sideDist42 n s (add45 O w)+(a-1)
          omega
        have nWidth : width45 n (dec68 F none) :=
          widthDown68 width (fun s=>by simp [dec68])
        have dead := afterInterruption88 board low (F:=dec68 F none)
          (fun s=>by have y:=depth s;simp [dec68];omega)
          nWidth cut held (stateAfter87 turn st)
        have checked (s : Side42) : tick88 (g s) (mark87 n s x x.w .ordinary)=some (gs s) :=
          tickCheap88 (m:=g s) (t:=.ordinary) (by decide)
        have neQ : Debit87.ordinary≠Debit87.four := by intro h;cases h
        exact Or.inr ⟨f,.ordinary,gs,neQ,turn,held,fun s _=>checked s,CheapClosed88.terminal dead⟩

#print axioms CheapClosed88.notWin
#print axioms closeCurtain88
end OMA.S_oeis_a225551.SolLower88
