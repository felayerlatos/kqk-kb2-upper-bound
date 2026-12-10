import ShortSocketBarrier

namespace OMA.S_oeis_a225551.WindowsSol
open KnightRun SocketFrame
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def rootBoard (t : ℕ) : ℕ := 2*t-1
def rootBlack (t : ℕ) (d : P) : P := ((t:ℤ)+d.1,(t:ℤ)+d.2)
def originalFive : List P := [(-1,-1),(-1,0),(-1,1),(0,1),(1,-1)]
def originalAll : List P := originalFive ++ [(1,1)]

private theorem rootLine {f : P → Prop} {q z : P} (h : Reach f q z) :
    AxialLine q z := by
  obtain ⟨d,hd,k,_,e,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [AxialLine,Prod.ext_iff] at e ⊢ <;> omega

theorem namedStartValid {t : ℕ} (big : 38≤t) :
    Start (rootBoard t) (0,0) (1,0) ((t:ℤ),(t:ℤ)) := by
  refine ⟨?_,?_,?_,by decide,?_,?_,?_,?_⟩
  · simp [OnBoard,rootBoard];omega
  · simp [OnBoard,rootBoard];omega
  · simp [OnBoard,rootBoard];omega
  · simp [Prod.ext_iff];omega
  · simp [Prod.ext_iff];omega
  · simp [KAdj,Prod.ext_iff,abs_le];omega
  · intro hit
    have a := rootLine hit
    simp [AxialLine] at a
    omega

private theorem rootAttackFromB1 {u v : ℤ} (positive : 1≤v)
    (line : u-v=1) : Attacked (1,1) (1,0) (u,v) := by
  refine ⟨(1,1),by decide,v.toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff];omega
  · intro j jlo jhi blocked
    simp [Prod.ext_iff] at blocked
    omega

private theorem sixOffsetNumerical {i j : ℤ} :
    (i,j)∈originalAll ↔
        -1≤i ∧ i≤1 ∧ -1≤j ∧ j≤1 ∧ (i≠0 ∨ j≠0) ∧ i-j≠1 := by
  simp only [originalAll,originalFive,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

theorem exactOriginalKb2Menu {t : ℕ} {i j : ℤ} (big : 38≤t) :
    BMove (rootBoard t) (1,1) (1,0) ((t:ℤ),(t:ℤ)) (rootBlack t (i,j)) ↔
      (i,j)∈originalAll := by
  constructor
  · rintro ⟨on,adj,neq,far,cap|ok⟩
    · simp [rootBlack,Prod.ext_iff,KAdj,abs_le] at cap adj
      omega
    · have near := adj
      simp [rootBlack,KAdj,Prod.ext_iff,abs_le] at near
      have cut : i-j≠1 := by
        intro d
        apply ok
        exact rootAttackFromB1 (by simp [rootBlack];omega) (by simp [rootBlack];omega)
      apply sixOffsetNumerical.2
      omega
  · intro list
    have near := sixOffsetNumerical.1 list
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [rootBlack,rootBoard,OnBoard];omega
    · simp [rootBlack,KAdj,Prod.ext_iff,abs_le];omega
    · simp [rootBlack,Prod.ext_iff];omega
    · simp [rootBlack,KAdj,Prod.ext_iff,abs_le];omega
    · intro A
      have a := rootLine A
      simp only [AxialLine,rootBlack,Prod.fst,Prod.snd] at a
      omega

/-- At this interface the White move is specifically Kb2, not an
existentially different first White choice. -/
def OriginalKb2Plan (t : ℕ) : Prop :=
  WMove (rootBoard t) (0,0) (1,0) ((t:ℤ),(t:ℤ)) (1,1) (1,0) ∧
  EdgeBridge.After (rootBoard t) (3*t-5) (1,1) (1,0) ((t:ℤ),(t:ℤ))

def RepliesPaid (t : ℕ) (L : List P) : Prop :=
  ∀ d∈L, Win (rootBoard t) (3*t-5) (1,1) (1,0) (rootBlack t d)

theorem originalKb2IffAllSix {t : ℕ} (big : 38≤t) :
    OriginalKb2Plan t ↔ RepliesPaid t originalAll := by
  constructor
  · intro plan d mem
    rcases d with ⟨i,j⟩
    exact (plan.2.2 _ ((exactOriginalKb2Menu big).2 mem)).2
  · intro all
    refine ⟨Or.inl ⟨rfl,?_,?_,by decide,?_,?_⟩,?_⟩
    · simp [OnBoard,rootBoard];omega
    · simp [KAdj,Prod.ext_iff,abs_le]
    · simp [Prod.ext_iff];omega
    · simp [KAdj,Prod.ext_iff,abs_le];omega
    · refine ⟨Or.inr ⟨_,(exactOriginalKb2Menu (i:=-1) (j:=-1) big).2 (by decide)⟩,?_⟩
      intro z play
      rcases z with ⟨x,y⟩
      let i : ℤ := x-(t:ℤ)
      let j : ℤ := y-(t:ℤ)
      have e : (x,y)=rootBlack t (i,j) := by simp [rootBlack,i,j]
      rw [e] at play ⊢
      have key := (exactOriginalKb2Menu big).1 play
      have bd := sixOffsetNumerical.1 key
      refine ⟨?_,all (i,j) key⟩
      simp [rootBlack,Prod.ext_iff]
      omega

/-- Original budget assembly. The last branch remains a hypothesis.
This does not use the extra-turn theorem as an original-clock proof. -/
theorem namedOriginalIfLast {t : ℕ} (big : 38≤t) (five : RepliesPaid t originalFive)
    (last : Win (rootBoard t) (3*t-5) (1,1) (1,0) (rootBlack t (1,1))) :
    Win (rootBoard t) (3*t-4) (0,0) (1,0) ((t:ℤ),(t:ℤ)) := by
  have full : RepliesPaid t originalAll := by
    intro d h
    simp only [originalAll,List.mem_append,List.mem_singleton] at h
    rcases h with A|rfl
    · exact five d A
    · exact last
  obtain ⟨kb2,answers⟩ := (originalKb2IffAllSix big).2 full
  rw [show 3*t-4=(3*t-5)+1 by omega]
  exact ⟨_,_,kb2,answers⟩

/-- Work already spent is not refunded on the west-axis switch. -/
theorem earliestWestCredit {x z k used deficit need : ℤ}
    (initial : k-2*x = -deficit) (stride : x-used≤z)
    (entry : need≤k-used-2*z) : deficit+need≤used := by omega

#check @namedOriginalIfLast
#print axioms namedStartValid
#print axioms exactOriginalKb2Menu
#print axioms originalKb2IffAllSix
#print axioms namedOriginalIfLast
#print axioms earliestWestCredit
end OMA.S_oeis_a225551.WindowsSol
