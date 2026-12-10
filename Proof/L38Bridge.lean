module
public import L38Root
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))

/-- Algebraic obstruction to a bounded-length direct bridge. It
charges only one unit of gap reduction on each Queen round. -/
theorem blackLineCaps38 {n j z : ℕ} {A P C w q b : Pt}
    (p : RootLine38 n A P C j z w q b) :
    C.1≤b.1+(j:ℤ)+z ∧ C.2≤b.2+(j:ℤ)+z := by
  induction p with
  | nil => simp
  | king _ _ r _ ih =>
    have h := r.2.1
    simp only [KAdj,abs_le] at h
    exact ⟨by omega,by omega⟩
  | queen _ _ _ r _ ih =>
    have h := r.2.1
    simp only [KAdj,abs_le] at h
    exact ⟨by omega,by omega⟩

theorem bridgeBills38 {n j z : ℕ} {A P C w q b : Pt} {D : ℤ}
    (p : RootLine38 n A P C j z w q b) (short : b.1-w.1≤D) :
    C.1-A.1-D≤2*(j:ℤ)+z := by
  have bHi := (blackLineCaps38 p).1
  have wHi := (rootLineCaps38 p).1
  omega

theorem outerBridgeBills38 {n j z : ℕ} {L : ℤ} {w q b : Pt}
    (p : RootLine38 n (0,0) (2,0) (outer38 L) j z w q b) (short : b.1-w.1≤5) :
    L-3≤2*(j:ℤ)+z := by
  have h := bridgeBills38 p short
  change L+2-0-5≤2*(j:ℤ)+z at h
  omega

abbrev diag38 (j : ℕ) : Pt := ((j:ℤ),(j:ℤ))
def toggle38 (L : ℤ) (j : ℕ) : Pt :=
  if j%2=0 then outer38 L else partner38 L

private theorem toggleCase38 (L : ℤ) (j : ℕ) :
    (toggle38 L j=outer38 L ∧ toggle38 L (j+1)=partner38 L) ∨
    (toggle38 L j=partner38 L ∧ toggle38 L (j+1)=outer38 L) := by
  by_cases e : j%2=0
  · have f : (j+1)%2≠0 := by omega
    exact Or.inl (by simp [toggle38,e,f])
  · have f : (j+1)%2=0 := by omega
    exact Or.inr (by simp [toggle38,e,f])

/-- A real quiet prefix of the selected defence. It is a witness
against identifying the earliest contact with the old BANK entry,
not a claim that White must take this line. -/
theorem quietTrace38 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) (j : ℕ)
    (room : (j:ℤ)≤L) :
    RootLine38 n (0,0) (2,0) (outer38 L) j 0 (diag38 j) (2,0) (toggle38 L j) := by
  induction j with
  | zero => simpa [toggle38,diag38] using
      (RootLine38.nil : RootLine38 n (0,0) (2,0) (outer38 L) 0 0 (0,0) (2,0) (outer38 L))
  | succ j ih =>
    have earlier : (j:ℤ)≤L := by omega
    have hist := ih earlier
    have turn := toggleCase38 L j
    have mv : WMove n (diag38 j) (2,0) (toggle38 L j) (diag38 (j+1)) (2,0) := by
      rcases turn with ⟨old,new⟩|⟨old,new⟩ <;> rw [old] <;>
        exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩
    have rep : BMove n (diag38 (j+1)) (2,0) (toggle38 L j) (toggle38 L (j+1)) := by
      rcases turn with ⟨old,new⟩|⟨old,new⟩ <;> rw [old,new] <;>
        exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    have ne : toggle38 L (j+1)≠(2,0) := by
      rcases turn with ⟨old,new⟩|⟨old,new⟩ <;> rw [new] <;> geo
    exact RootLine38.king hist mv rep ne

theorem quietFirstContact38 (L : ℕ) (big : 4≤L) :
    (∀ j<L, pairMode38 L (diag38 j) (toggle38 L j) ∧ ¬High38 (2*L+1) (toggle38 L j)) ∧
    RootLine38 (2*L+1) (0,0) (2,0) (outer38 L) L 0 (diag38 L) (2,0) (toggle38 L L) ∧
    ¬pairMode38 L (diag38 L) (toggle38 L L) ∧ ¬High38 (2*L+1) (toggle38 L L) := by
  have board : ((2*L+1:ℕ):ℤ)=2*(L:ℤ)+1 := by omega
  refine ⟨?_,quietTrace38 board (by omega) L (by omega),?_,?_⟩
  · intro j lt
    refine ⟨Or.inl (by dsimp;omega),?_⟩
    unfold toggle38 High38
    split <;> dsimp <;> omega
  · unfold pairMode38 modeWide38 Far38 toggle38
    split <;> simp <;> omega
  · unfold toggle38 High38
    split <;> dsimp <;> omega

private theorem anyQueenLine38 {p q : Pt} {blk : Pt → Prop} (m : Slide blk p q) :
    DefenseLine p q := by
  obtain ⟨d,dmem,k,kp,rfl,_⟩ := m
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dmem
  rcases dmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [DefenseLine] <;> omega

def CentralArms38 : List Pt := [(2,1),(2,-1),(-2,1),(-2,-1),(1,2),(1,-2),(-1,2),(-1,-2)]

/-- Even cooperating White cannot reach a rotated/reflected central
check queen in one move from the quiet contact: the required diagonal
offset is odd, whereas Qc1 lies on x-y=2. -/
theorem noCentralSlide38 {n : ℕ} {L : ℤ} {b a : Pt} (big : 5≤L)
    (inArm : a∈CentralArms38) :
    ¬WMove n (L,L) (2,0) b (L,L) (shift38 L a) := by
  intro mv
  have ray : DefenseLine (2,0) (shift38 L a) := by
    rcases mv with king|queen
    · exact (king.2.2.1.1 rfl).elim
    · exact anyQueenLine38 queen.2.2.2.2
  simp [CentralArms38] at inArm
  rcases inArm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> geo

theorem qc1QuietRemaining38 {L : ℕ} (big : 4≤L) :
    (1+L)+(2*L-3)=3*L-2 := by omega

#print axioms blackLineCaps38
#print axioms outerBridgeBills38
#print axioms quietFirstContact38
#print axioms noCentralSlide38
end OMA.S_oeis_a225551.SolLower38
