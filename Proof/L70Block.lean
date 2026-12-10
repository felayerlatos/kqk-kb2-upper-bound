import L70Kings

namespace OMA.S_oeis_a225551.SolLower70

open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69
open private changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false

def afterQ70 (F : R45) (a : Side42) (paid : Bool) : R45 :=
  dec68 F (if paid then some a else none)

def bumpIf70 (R : R45) (a : Side42) (paid : Bool) : R45 :=
  if paid then bump68 R a else R

theorem queueQueen70 {n k : ℕ} {O w b Q : P45} {s : Side42}
    (room : Room69 n O) (queue : Queue70 s w b)
    (m : WMove n (add45 O w) (add45 O qTwo69) (add45 O b) (add45 O w) Q) :
    ∃ f, BMove n (add45 O w) Q (add45 O b) f ∧
      (f=Q ∨ ∃ paid : Bool, Warm70 n k (afterQ70 (hall70 n O) s paid) (add45 O w) Q f) := by
  by_cases entry : w=(2,0) ∧ b=(-1,1)
  · obtain ⟨rfl,rfl⟩ := entry
    obtain ⟨f,rep,done⟩ := nwImmediateQueen69 (k:=k) room m
    exact ⟨f,rep,done.imp id (fun h => ⟨false,h⟩)⟩
  · rcases m with K|M
    · exact (K.2.2.1.1 rfl).elim
    · obtain ⟨f,rep,done⟩ := payChosen70 (k:=k) (hallDeep70 room) (twoWidth69 n O)
        (queueDebt70 queue) M.2.2.2.1 (queueApart70 queue)
      exact ⟨f,rep,done.imp id (fun h => ⟨true,h⟩)⟩

/-- Closure under every actual White move after a fixed preselection.
A King choice can stay in the same cold queue. A Queen choice either
is capturable or exits warm with ordinary or single preselected cost. -/
theorem queueStep70 {n k : ℕ} {O w b U Q : P45} {s : Side42}
    (room : Room69 n O) (queue : Queue70 s w b)
    (m : WMove n (add45 O w) (add45 O qTwo69) (add45 O b) U Q) :
    ∃ f, BMove n U Q (add45 O b) f ∧
      (f=Q ∨ (Q=add45 O qTwo69 ∧
        (Warm70 n k (hall70 n O) U Q f ∨ ColdAfter70 O s U f)) ∨
        (Q≠add45 O qTwo69 ∧ ∃ paid : Bool, Warm70 n k (afterQ70 (hall70 n O) s paid) U Q f)) := by
  rcases m with K|Qm
  · have eq := K.1
    subst Q
    have away := kingFar61 K.2.2.2.2.1 K.2.2.2.2.2
    obtain ⟨f,rep,h⟩ := queueKing70 (k:=k) room queue K.2.2.1 away
    exact ⟨f,rep,Or.inr (Or.inl ⟨rfl,h⟩)⟩
  · have eq := Qm.1
    subst U
    obtain ⟨f,rep,h⟩ := queueQueen70 (k:=k) room queue (Or.inr Qm)
    exact ⟨f,rep,h.imp id (fun h => Or.inr ⟨changed41 Qm.2.2.2.2,h⟩)⟩

/-- A bound in actual White turns, stopping at the first restored
reserve. There is no ordinary second queen cost after stopping. -/
def ReturnBy70 (n k : ℕ) (a : Side42) (F : R45) : ℕ → P45 → P45 → P45 → Prop
  | 0,w,q,b => Warm70 n k F w q b
  | h+1,w,q,b => Warm70 n k F w q b ∨
      (∀ U Q, WMove n w q b U Q → ∃ f, BMove n U Q b f ∧
        (f=Q ∨ (Q=q ∧ ReturnBy70 n k a F h U Q f) ∨
          (Q≠q ∧ ∃ paid : Bool, Warm70 n k (afterQ70 F a paid) U Q f)))

theorem southChaseOne70 {n k : ℕ} {O : P45} (room : Room69 n O) :
    ReturnBy70 n k .south (hall70 n O) 1 (add45 O (1,1)) (add45 O qTwo69) (add45 O (1,-1)) := by
  apply Or.inr
  intro U Q mv
  rcases mv with K|Qm
  · have eq := K.1
    subst Q
    have away := kingFar61 K.2.2.2.2.1 K.2.2.2.2.2
    obtain ⟨f,rep,full,hold⟩ := kingWouldReturn69 (k:=k) room (Ne.symm K.2.2.1.1) away
    exact ⟨f,rep,Or.inr (Or.inl ⟨rfl,⟨full,hold⟩⟩)⟩
  · have eq := Qm.1
    subst U
    obtain ⟨f,rep,h⟩ := queueQueen70 (k:=k) room Queue70.southChase (Or.inr Qm)
    exact ⟨f,rep,h.imp id (fun h => Or.inr ⟨changed41 Qm.2.2.2.2,h⟩)⟩

/-- With the southern first reply fixed, all legal White sequences
return warm within two White turns (or let Black take the queen).
At most one extra layer is paid, on South. -/
theorem southTwo70 {n k : ℕ} {O : P45} (room : Room69 n O) :
    ReturnBy70 n k .south (hall70 n O) 2 (add45 O (2,0)) (add45 O qTwo69) (add45 O (0,-1)) := by
  apply Or.inr
  intro U Q mv
  rcases mv with K|Qm
  · have eq := K.1
    subst Q
    have away := kingFar61 K.2.2.2.2.1 K.2.2.2.2.2
    obtain ⟨f,rep,h⟩ := southFirstKing70 (k:=k) room K.2.2.1 away
    refine ⟨f,rep,Or.inr (Or.inl ⟨rfl,?_⟩)⟩
    rcases h with warm|⟨rfl,rfl⟩
    · exact Or.inl warm
    · exact southChaseOne70 room
  · have eq := Qm.1
    subst U
    obtain ⟨f,rep,h⟩ := queueQueen70 (k:=k) room Queue70.southEntry (Or.inr Qm)
    exact ⟨f,rep,h.imp id (fun h => Or.inr ⟨changed41 Qm.2.2.2.2,h⟩)⟩

/-- The initial response is chosen from the OLD ledger, before any
subsequent White move. A later Queen payment updates that same bill;
until that payment the counters and all four floors are unchanged. -/
theorem chooseQueue70 {n z p : ℕ} {O : P45} {M R : R45}
    (room : Room69 n O) (bill : Bill68 M (hall70 n O) R z p) :
    ∃ (a : Side42) (b : P45),
      BMove n (add45 O wNew69) (add45 O qTwo69) O (add45 O b) ∧
      Queue70 a wNew69 b ∧
      (∀ paid : Bool, Bill68 M (afterQ70 (hall70 n O) a paid) (bumpIf70 R a paid) (z+1) p) := by
  by_cases low : R .south≤R .west
  · have rep := (allowedLocal69 twoMenu69 (f:=(0,-1)) (by decide) (placed69 room (by decide))).1
    refine ⟨.south,(0,-1),by simpa [add45] using rep,Queue70.southEntry,?_⟩
    intro paid
    cases paid
    · exact billFree68 bill
    · exact billBump68 bill (by decide) low
  · have rep := (allowedLocal69 twoMenu69 (f:=(-1,1)) (by decide) (placed69 room (by decide))).1
    refine ⟨.west,(-1,1),by simpa [add45] using rep,Queue70.westEntry,?_⟩
    intro paid
    cases paid
    · exact billFree68 bill
    · exact billBump68 bill (by decide) (by omega : R .west≤R .south)

#print axioms queueQueen70
#print axioms queueStep70
#print axioms southTwo70
#print axioms chooseQueue70
end OMA.S_oeis_a225551.SolLower70