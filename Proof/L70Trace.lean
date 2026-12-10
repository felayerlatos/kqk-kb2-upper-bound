import L70Block
import L69Origin

namespace OMA.S_oeis_a225551.SolLower70
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower69
set_option linter.unnecessarySeqFocus false

def exitQueens70 (fee : Option Bool) : ℕ :=
  match fee with | none => 0 | some _ => 1

def exitFrame70 (F : R45) (a : Side42) (fee : Option Bool) : R45 :=
  match fee with | none => F | some paid => afterQ70 F a paid

def exitLedger70 (R : R45) (a : Side42) (fee : Option Bool) : R45 :=
  match fee with | none => R | some paid => bumpIf70 R a paid

/-- A physical reentry and the original, unreset bill on one actual
line. A cold King loop spends time; it never spends a new fee. -/
structure QueueExit70 (n T : ℕ) (A P C O : P45) (M R : R45) (Z p : ℕ) (a : Side42) where
  j : ℕ
  k : ℕ
  fee : Option Bool
  w : P45
  q : P45
  b : P45
  trace : RootLine38 n A P C j (exitQueens70 fee) w q b
  time : j+exitQueens70 fee+k=T
  oldBill : Bill68 M (exitFrame70 (hall70 n O) a fee) (exitLedger70 R a fee) (Z+exitQueens70 fee) p
  warm : Warm70 n k (exitFrame70 (hall70 n O) a fee) w q b
  live : Start n w q b
  win : Win n k w q b

private theorem followQueue70 {n j k Z p : ℕ} {A P C O w b : P45} {M R : R45} {a : Side42}
    (room : Room69 n O) (queue : Queue70 a w b)
    (history : RootLine38 n A P C j 0 (add45 O w) (add45 O qTwo69) (add45 O b))
    (bill : Bill68 M (hall70 n O) R Z p)
    (reserved : ∀ paid : Bool, Bill68 M (afterQ70 (hall70 n O) a paid) (bumpIf70 R a paid) (Z+1) p)
    (live : Start n (add45 O w) (add45 O qTwo69) (add45 O b))
    (win : Win n k (add45 O w) (add45 O qTwo69) (add45 O b)) :
    Nonempty (QueueExit70 n (j+k) A P C O M R Z p a) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    obtain ⟨f,rep,h⟩ := queueStep70 (k:=k) room queue m
    obtain ⟨nc,tail⟩ := all f rep
    have start := stepStart live m rep nc
    rcases h.resolve_left nc with ⟨old,ready|cold⟩|⟨new,paid,ready⟩
    · subst Q
      exact ⟨⟨j+1,k,none,U,add45 O qTwo69,f,history.king m rep nc,
        by simp [exitQueens70]; omega,by simpa [exitQueens70,exitFrame70,exitLedger70] using bill,ready,start,tail⟩⟩
    · subst Q
      obtain ⟨v,g,rfl,rfl,next⟩ := cold
      have cont := ih next (history.king m rep nc) start tail
      have htime : j+1+k=j+(k+1) := by omega
      exact htime ▸ cont
    · have holdW : U=add45 O w := by
        rcases m with K|Qm
        · exact (new K.1).elim
        · exact Qm.1
      subst U
      exact ⟨⟨j,k,some paid,add45 O w,Q,f,history.queen m new rep nc,
        by simp [exitQueens70]; omega,reserved paid,ready,start,tail⟩⟩

theorem queueExit70 {n T Z p : ℕ} {O w b : P45} {M R : R45} {a : Side42}
    (room : Room69 n O) (queue : Queue70 a w b)
    (bill : Bill68 M (hall70 n O) R Z p)
    (reserved : ∀ paid : Bool, Bill68 M (afterQ70 (hall70 n O) a paid) (bumpIf70 R a paid) (Z+1) p)
    (live : Start n (add45 O w) (add45 O qTwo69) (add45 O b))
    (win : Win n T (add45 O w) (add45 O qTwo69) (add45 O b)) :
    Nonempty (QueueExit70 n T (add45 O w) (add45 O qTwo69) (add45 O b) O M R Z p a) := by
  simpa only [Nat.zero_add] using
    followQueue70 room queue RootLine38.nil bill reserved live win

/-- Immediately after White's critical K, FIRST select the seat from
the existing bill. All later White choices are handled on that one
line. T is the original remaining clock after the first Black reply. -/
theorem forkExit70 {n T Z p : ℕ} {O : P45} {M R : R45}
    (room : Room69 n O) (bill : Bill68 M (hall70 n O) R Z p)
    (first : Start n (add45 O wOld69) (add45 O qTwo69) O)
    (all : ∀ g, BMove n (add45 O wNew69) (add45 O qTwo69) O g →
      g≠add45 O qTwo69 ∧ Win n T (add45 O wNew69) (add45 O qTwo69) g) :
    ∃ (a : Side42) (g : P45),
      BMove n (add45 O wNew69) (add45 O qTwo69) O g ∧
      Nonempty (QueueExit70 n T (add45 O wNew69) (add45 O qTwo69) g O M R Z p a) := by
  obtain ⟨a,b,rep,queue,reserved⟩ := chooseQueue70 room bill
  have nc := (all _ rep).1
  have live := stepStart first (legalFixtureKing69 room).2 rep nc
  exact ⟨a,_,rep,queueExit70 room queue bill reserved live (all _ rep).2⟩

/-- Append the local output trace to the actual arrival trace.
This is a clock join, not a claim that the old selector always
reaches the local frame or that all later blocks use it again. -/
theorem joinTrace70 {n j z J Z : ℕ} {A P C w q b U Q B : P45}
    (pre : RootLine38 n A P C J Z w q b)
    (localLine : RootLine38 n w q b j z U Q B) :
    RootLine38 n A P C (J+j) (Z+z) U Q B := by
  induction localLine with
  | nil => simpa using pre
  | king _ move rep nc ih => simpa only [Nat.add_assoc] using ih.king move rep nc
  | queen _ move cq rep nc ih => simpa only [Nat.add_assoc] using ih.queen move cq rep nc

/-- After re-entry, an actual further Queen move reuses the warm
lemma with ordinary cost. Old R, Z and P stay in the bill: they
are not initialized again on the returned frame. King moves
already have the quoted Keep continuation. -/
theorem reusableWarmQueen70 {n k Z p : ℕ} {O w Q f : P45} {M R : R45} {a : Side42}
    {fee : Option Bool}
    (_room : Room69 n O) (deep : ∀ s, 2≤exitFrame70 (hall70 n O) a fee s)
    {q : P45}
    (hot : Warm70 n k (exitFrame70 (hall70 n O) a fee) w q f)
    (bill : Bill68 M (exitFrame70 (hall70 n O) a fee) (exitLedger70 R a fee) (Z+exitQueens70 fee) p)
    (different : Q≠f) (apart : Apart w f) :
    ∃ g, BMove n w Q f g ∧
      (g=Q ∨ Warm70 n k (dec68 (exitFrame70 (hall70 n O) a fee) none) w Q g ∧
        Bill68 M (dec68 (exitFrame70 (hall70 n O) a fee) none) (exitLedger70 R a fee) (Z+exitQueens70 fee+1) p) := by
  have width : width45 n (exitFrame70 (hall70 n O) a fee) := by
    apply widthDown68 (twoWidth69 n O)
    intro s
    cases fee with
    | none => exact le_rfl
    | some x =>
      change afterQ70 (hall70 n O) a x s ≤ hall70 n O s
      simp [afterQ70,dec68]
      split <;> omega
  obtain ⟨g,move,hold⟩ := reuseStock68 (k:=k) deep width (keepAt45 hot.2) different apart hot.1
  exact ⟨g,move,hold.imp id (fun h => ⟨⟨h.2,h.1⟩,billFree68 bill⟩)⟩

theorem rootWarmDeep70 {l : ℕ} (size : 8≤l) (a : Side42) (fee : Option Bool) :
    ∀ s, 2≤exitFrame70 (hall70 (2*l+1) (add45 (diagC69 l) (0,-2))) a fee s := by
  intro s
  cases fee with
  | none =>
    cases s <;> simp [exitFrame70,diagC69,frame69,sideDist42,twoMargin69,add45] <;> omega
  | some f =>
    cases s <;> simp [exitFrame70,afterQ70,dec68,diagC69,frame69,sideDist42,twoMargin69,add45] <;>
      (split <;> omega)

#print axioms reusableWarmQueen70
#print axioms rootWarmDeep70

#print axioms queueExit70
#print axioms forkExit70
#print axioms joinTrace70
end OMA.S_oeis_a225551.SolLower70