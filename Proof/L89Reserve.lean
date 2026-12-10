import L88Escape
import L88Closed

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68 SolLower84
  SolLower86 SolLower87 SolLower88
open private apart41 changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2500000

theorem keepWeaken89 {n k : ℕ} {F G : R45} {q w b : P45}
    (h : Keep45 n (floors45 n F) q k w b) (le : ∀ s,G s≤F s) :
    Keep45 n (floors45 n G) q k w b := by
  induction k generalizing w b with
  | zero =>
    intro s
    have old := h s
    have less := le s
    omega
  | succ k ih =>
    refine ⟨?_,?_⟩
    · intro s
      have old := keepAt45 h s
      have less := le s
      omega
    · intro U adj nq away
      obtain ⟨f,r,next⟩ := keepKing45 h adj nq away
      exact ⟨f,r,next.imp id ih⟩

/-- Two live finish clocks may have different allowances.
Take their maximum on the SAME receipt; this is not a pair
of separate defensive Black seats. -/
def PairClock89 (n k : ℕ) (x : Seat87) (s t : Side42) (a b : ℤ) : Prop :=
  (Eligible42 n k x.w x.b s → (k:ℤ)≤sideDist42 n s x.w+a) ∧
  (Eligible42 n k x.w x.b t → (k:ℤ)≤sideDist42 n t x.w+b) ∧
  ∀ e,e≠s → e≠t → Eligible42 n k x.w x.b e → (k:ℤ)≤sideDist42 n e x.w+max a b

theorem pairClockCommon89 {n k : ℕ} {x : Seat87} {s t : Side42} {a b : ℤ}
    (p : PairClock89 n k x s t a b) : ClockSlack88 n k (max a b) x.w x.b := by
  intro e ok
  by_cases L : e=s
  · subst e
    have v := p.1 ok
    omega
  · by_cases R : e=t
    · subst e
      have v := p.2.1 ok
      omega
    · exact p.2.2 e L R ok

/-- This is an actual two-layer voucher. Do not apply
clockSlackCut88 directly with F+2: that smaller rectangle
need not have width six. On the first arbitrary Queen use
the held clearance to remount on F, keeping the whole
previous floor as a physical reserve while the book pays
only ordinary price. Kings do not spend the voucher. -/
theorem closeVoucher89 {n k : ℕ} {M : R45} {x : Seat87}
    {a : ℤ} (board : 2≤n) (low : -1≤a)
    (clock : ClockSlack88 n k a x.w x.b)
    (depth : ∀ s,2*a+1≤x.F s) (nonneg : ∀ s,0≤x.F s)
    (room : width45 n x.F) (start : Start n x.w x.q x.b)
    (book : Bill68 M x.F x.R x.z x.p)
    (hold : Keep45 n (floors45 n (fun s=>x.F s+2)) x.q k x.w x.b)
    (g : Side42 → Meter88) : CheapClosed88 n M k x g := by
  induction k generalizing x g with
  | zero => exact .terminal (fun win=>win.elim)
  | succ k ih =>
    apply CheapClosed88.descend
    intro U Q m
    rcases m with km|qm
    · have same := km.1
      subst Q
      have mv : WMove n x.w x.q x.b U x.q := Or.inl km
      obtain ⟨f,r,held⟩ := keepKing45 hold km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      rcases held with eq|kept
      · exact Or.inl (by simpa only [eq] using r)
      · by_cases no : f=x.q
        · exact Or.inl (by simpa only [no] using r)
        · have turn : Turn87 n M x U x.q f .king := ⟨mv,r,no,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
          have cut : ClockSlack88 n k a U f := by
            intro s e
            have t := clock s (eligibleBack42 mv r e)
            have w := whiteSide42 s mv
            omega
          let g' := fun s=>nextCheap88 (g s) (mark87 n s x U .king)
          have step (s : Side42) : tick88 (g s) (mark87 n s x U .king)=some (g' s) := by
            apply tickCheap88
            simp [mark87] <;> split <;> decide
          have neq : Debit87.king≠Debit87.four := by intro h;cases h
          have nominal := keepWeaken89 kept (fun s=>by omega : ∀ s,x.F s≤x.F s+2)
          have next := ih (x:=after87 x U x.q f .king) cut depth nonneg room
            (stateAfter87 turn start) book kept g'
          exact Or.inr ⟨f,.king,g',neq,turn,nominal,fun s _=>step s,next⟩
    · have same := qm.1
      subst U
      have mv : WMove n x.w x.q x.b x.w Q := Or.inr qm
      obtain ⟨f,r,held⟩ := remount45 nonneg room (keepAt45 hold) (noBQueen84 mv) (apartStart84 start)
      rcases held with eq|kept
      · exact Or.inl (by simpa only [eq] using r)
      · by_cases no : f=Q
        · exact Or.inl (by simpa only [no] using r)
        · have diff : Q≠x.q := by
            intro h
            subst Q
            exact changed41 qm.2.2.2.2 rfl
          have turn : Turn87 n M x x.w Q f .ordinary := ⟨mv,r,no,⟨rfl,diff⟩,billFree68 book⟩
          have cut : ClockSlack88 n k (a-1) x.w f := by
            intro s e
            have t := clock s (eligibleBack42 mv r e)
            omega
          have dead := afterInterruption88 board low depth room cut kept (stateAfter87 turn start)
          let g' := fun s=>nextCheap88 (g s) .ordinary
          have step (s : Side42) : tick88 (g s) (mark87 n s x x.w .ordinary)=some (g' s) :=
            tickCheap88 (m:=g s) (t:=.ordinary) (by decide)
          have neq : Debit87.ordinary≠Debit87.four := by intro h;cases h
          have nominal := keepWeaken89 kept
            (fun s=>by simp [dec68] : ∀ s,dec68 x.F none s≤x.F s)
          exact Or.inr ⟨f,.ordinary,g',neq,turn,nominal,fun s _=>step s,CheapClosed88.terminal dead⟩

theorem closePairVoucher89 {n k : ℕ} {M : R45} {x : Seat87}
    {s t : Side42} {a b : ℤ}
    (board : 2≤n) (low : -1≤max a b) (clock : PairClock89 n k x s t a b)
    (depth : ∀ f,2*(max a b)+1≤x.F f)
    (nonneg : ∀ f,0≤x.F f) (room : width45 n x.F)
    (start : Start n x.w x.q x.b) (book : Bill68 M x.F x.R x.z x.p)
    (hold : Keep45 n (floors45 n (fun f=>x.F f+2)) x.q k x.w x.b)
    (g : Side42 → Meter88) : CheapClosed88 n M k x g :=
  closeVoucher89 board low (pairClockCommon89 clock) depth nonneg room start book hold g

theorem chosenCornerPair89 {n k : ℕ} {O : P45} {M : R45} {x : Seat87} {a b : ℤ}
    (board : 2≤n) (low : -1≤max a b)
    (key : x.q=add45 O (-2,1) ∧ x.b=add45 O (1,1))
    (room : CornerRoom88 n O x.F)
    (start : Start n x.w x.q x.b) (book : Bill68 M x.F x.R x.z x.p)
    (W : WMove n x.w x.q x.b (add45 O (-2,0)) x.q)
    (clock : PairClock89 n k (after87 x (add45 O (-2,0)) x.q (add45 O (2,2)) .king)
      .west .south a b) (deep : ∀ f,2*(max a b)+1≤x.F f)
    (g : Side42 → Meter88) :
    let U := add45 O (-2,0)
    let f := add45 O (2,2)
    Turn87 n M x U x.q f .king ∧
    CheapClosed88 n M k (after87 x U x.q f .king) (fun s=>nextCheap88 (g s) (mark87 n s x U .king)) := by
  dsimp only
  obtain ⟨r,nq,held⟩ := avoidBadDouble88 (k:=k) room
  have rep : BMove n (add45 O (-2,0)) x.q x.b (add45 O (2,2)) := by simpa only [key.1,key.2] using r
  have walk : add45 O (-2,0)≠x.w := by
    rcases W with km|qm
    · exact Ne.symm km.2.2.1.1
    · exact (changed41 qm.2.2.2.2 rfl).elim
  have hno : add45 O (2,2)≠x.q := by simpa only [key.1] using nq
  have turn : Turn87 n M x (add45 O (-2,0)) x.q (add45 O (2,2)) .king :=
    ⟨W,rep,hno,⟨rfl,walk⟩,book⟩
  have nn (s : Side42) : 0≤x.F s := by have v := room.2.2.2.2 s;omega
  have width : width45 n x.F := by simp [width45,CornerRoom88] at room ⊢;omega
  exact ⟨turn,closePairVoucher89 board low clock deep nn width (stateAfter87 turn start)
    book (by simpa only [after87,key.1] using held) _⟩

#print axioms keepWeaken89
#print axioms closeVoucher89
#print axioms closePairVoucher89
#print axioms chosenCornerPair89
end OMA.S_oeis_a225551.SolLower89
