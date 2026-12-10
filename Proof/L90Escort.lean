import L90Arm

namespace OMA.S_oeis_a225551.SolLower90
open KnightRun Shared SolLower45
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3200000

/-- No side selected in advance: the King can reach its file,
or either coordinate of the moving fence can reach its gate. -/
def Dock90 (I U V : ℤ) (a : Arm90) : Prop := I≤a.i ∨ a.u≤U ∨ a.v≤V

def escortBill90 (I U V : ℤ) (a : Arm90) : ℤ :=
  max 0 (I-a.i)+max 0 (a.u-U)+max 0 (a.v-V)

def EscortReceipt90 (a0 : Arm90) (K k : ℕ) (a : Arm90) : Prop :=
  a.h=a0.h ∧ a0.i≤a.i ∧ a.u≤a0.u ∧ a.v≤a0.v ∧
  a.i-a0.i≤(K:ℤ)-k ∧
  (K:ℤ)-k≤(a.i-a0.i)+(a0.u-a.u)+(a0.v-a.v)

/-- Success retains the actual unused White clock. At a nonterminal
node a distinct legal White move may be selected AFTER the actual
Black response. This is not an existential chess line. -/
def Escort90 (n : ℕ) (goal : ℕ → Arm90 → Prop) : ℕ → Arm90 → Prop
  | 0,a => goal 0 a
  | k+1,a => goal (k+1) a ∨
      (a.fit n ∧ ∀ f,BMove n a.w a.q a.b f → ∃ c, c.b=f ∧
        WMove n a.w a.q f c.w c.q ∧
        (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) ∧
        Escort90 n goal k c)

theorem Escort90.dock {n k : ℕ} {goal : ℕ → Arm90 → Prop} {a : Arm90}
    (h : goal k a) : Escort90 n goal k a := by
  cases k with
  | zero => exact h
  | succ k => exact Or.inl h

theorem Escort90.drive {n k : ℕ} {goal : ℕ → Arm90 → Prop} {a : Arm90}
    (fit : a.fit n)
    (all : ∀ f,BMove n a.w a.q a.b f → ∃ c, c.b=f ∧
        WMove n a.w a.q f c.w c.q ∧
        (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) ∧
        Escort90 n goal k c) : Escort90 n goal (k+1) a := Or.inr ⟨fit,all⟩

theorem escortTail90 {n k : ℕ} {a : Arm90} {goal : ℕ → Arm90 → Prop}
    (s : Escort90 n goal k a) (endOf : ∀ j p,goal j p → After n j p.w p.q p.b) :
    After n k a.w a.q a.b := by
  induction k generalizing a with
  | zero => exact endOf _ _ s
  | succ k ih =>
    rcases s with reach|⟨fit,all⟩
    · exact endOf _ _ reach
    · refine ⟨Or.inr (armedLive90 fit),?_⟩
      intro f move
      obtain ⟨b,atB,wm,_,rest⟩ := all f move
      have tail : After n k b.w b.q f := by simpa only [atB] using ih rest
      have win : Win n (k+1) a.w a.q f := ⟨b.w,b.q,wm,tail⟩
      exact ⟨armedKeepsQueen90 fit move,win⟩

private theorem crossBill90 {I U V : ℤ} {a : Arm90} (before : ¬Dock90 I U V a) :
    escortBill90 I U V a.cross=escortBill90 I U V a-1 := by
  unfold Dock90 at before
  simp [escortBill90,Arm90.cross]
  omega

private theorem copyBill90 {I U V d e : ℤ} {a : Arm90} (before : ¬Dock90 I U V a)
    (step : Back90 a d e) : escortBill90 I U V (a.copy d e)≤escortBill90 I U V a-1 := by
  unfold Dock90 at before
  have v := backCoords90 step
  simp [escortBill90,Arm90.copy]
  omega

private theorem crossCount90 {a0 a : Arm90} {K k : ℕ} (h : EscortReceipt90 a0 K (k+1) a) :
    EscortReceipt90 a0 K k a.cross := by
  simp [EscortReceipt90,Arm90.cross] at h ⊢
  omega

private theorem copyCount90 {a0 a : Arm90} {K k : ℕ} {d e : ℤ}
    (h : EscortReceipt90 a0 K (k+1) a) (w : Back90 a d e) :
    EscortReceipt90 a0 K k (a.copy d e) := by
  have d := backCoords90 w
  simp [EscortReceipt90,Arm90.copy] at h ⊢
  omega

def ReachBank90 (n : ℕ) (a0 : Arm90) (K : ℕ) (I U V : ℤ) (bank : ℕ) (k : ℕ) (a : Arm90) : Prop :=
  a.fit n ∧ Dock90 I U V a ∧ EscortReceipt90 a0 K k a ∧ escortBill90 I U V a+bank≤(k:ℤ)+2

abbrev Reach90 (n : ℕ) (a0 : Arm90) (K : ℕ) (I U V : ℤ) :=
  ReachBank90 n a0 K I U V 0

private theorem escortLoop90 {n K k bank : ℕ} {a0 a : Arm90} {I U V : ℤ}
    (iroom : I<n) (uroom : 3≤U) (vroom : a0.h+5≤V) (fit : a.fit n)
    (clock : escortBill90 I U V a+bank≤(k:ℤ)+2) (history : EscortReceipt90 a0 K k a) :
    Escort90 n (ReachBank90 n a0 K I U V bank) k a := by
  induction k generalizing a with
  | zero =>
    apply Escort90.dock
    refine ⟨fit,?_,history,clock⟩
    by_contra! h
    simp [Dock90,escortBill90] at h clock
    omega
  | succ k ih =>
    by_cases h : Dock90 I U V a
    · exact Escort90.dock ⟨fit,h,history,clock⟩
    · have o := h
      simp only [Dock90,not_or] at o
      refine Escort90.drive fit ?_
      intro f rep
      rcases (armedReplies90 fit).1 rep with eq|⟨d,e,use,eq⟩
      · have room : a.i+1<n := by omega
        obtain ⟨mv,fit'⟩ := kingOnCross90 fit room
        have clk : escortBill90 I U V a.cross+bank≤(k:ℤ)+2 := by
          rw [crossBill90 h]
          omega
        exact ⟨a.cross,eq.symm,by simpa only [eq] using mv,Or.inl rfl,ih fit' clk (crossCount90 history)⟩
      · have u : 4≤a.u := by omega
        have v : a.h+6≤a.v := by have j := history.1;omega
        obtain ⟨mv,fit'⟩ := queenOnBack90 fit use u v
        have clk : escortBill90 I U V (a.copy d e)+bank≤(k:ℤ)+2 := by
          have j := copyBill90 h use
          omega
        exact ⟨a.copy d e,eq.symm,by simpa only [eq] using mv,
          Or.inr ⟨d,e,use,rfl⟩,ih fit' clk (copyCount90 history use)⟩

/-- Parameterized original-clock upper reduction. From an armed
knight-offset seat, each real White turn buys either a unit of King
approach, or a decrease of a true-edge Queen coordinate.
All Black replies are covered before reaching any one gate. -/
theorem escortClock90 {n K : ℕ} {a : Arm90} {I U V : ℤ}
    (iroom : I<n) (uroom : 3≤U) (vroom : a.h+5≤V) (fit : a.fit n)
    (clock : escortBill90 I U V a≤(K:ℤ)+2) :
    Escort90 n (Reach90 n a K I U V) K a :=
  escortLoop90 (K:=K) (a0:=a) (bank:=0) iroom uroom vroom fit (by simpa using clock) (by simp [EscortReceipt90])

theorem escortBank90 {n K bank : ℕ} {a : Arm90} {I U V : ℤ}
    (iroom : I<n) (uroom : 3≤U) (vroom : a.h+5≤V) (fit : a.fit n)
    (clock : escortBill90 I U V a+bank≤(K:ℤ)+2) :
    Escort90 n (ReachBank90 n a K I U V bank) K a :=
  escortLoop90 (K:=K) (a0:=a) iroom uroom vroom fit clock (by simp [EscortReceipt90])

theorem escortToExisting90 {n K : ℕ} {a : Arm90} {I U V : ℤ}
    (iroom : I<n) (uroom : 3≤U) (vroom : a.h+5≤V) (fit : a.fit n)
    (clock : escortBill90 I U V a≤(K:ℤ)+2)
    (receive : ∀ k b,Reach90 n a K I U V k b → After n k b.w b.q b.b) :
    After n K a.w a.q a.b :=
  escortTail90 (escortClock90 iroom uroom vroom fit clock) receive

#print axioms escortTail90
#print axioms escortClock90
#print axioms escortBank90
#print axioms escortToExisting90
end OMA.S_oeis_a225551.SolLower90
