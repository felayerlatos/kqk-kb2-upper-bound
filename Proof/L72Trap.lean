import L72Basis
import L69Cert

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unnecessarySeqFocus false

abbrev loc72 (l : ℕ) (p : P45) : P45 := add45 (diagC69 l) p
def challengeQ72 : P45 := (-1,-6)
def challengeW72 : P45 := (-4,-4)
def challengeB72 : P45 := (-3,-6)

def limits72 (p : P45) : Prop := -7≤p.1 ∧ -7≤p.2
instance (p : P45) : Decidable (limits72 p) := by unfold limits72; infer_instance

def zone72 (l : ℕ) (p : P45) : Prop := limits72 (sub45 (diagC69 l) p)

private theorem outside72 {l k : ℕ} {w b : P45} (outside : ¬limits72 b) :
    b≠challengeQ72 ∧ ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l w) (loc72 l b) := by
  refine ⟨fun h => outside (h ▸ (by decide : limits72 challengeQ72)),?_⟩
  intro hold
  have there : zone72 l (loc72 l b) := by
    cases k
    · exact hold
    · exact hold.1
  exact outside (by simpa [zone72,subAdd61] using there)

private theorem forceNode72 {l k : ℕ} {w b u : P45} {rs : List P45}
    (_on : OnBoard (2*l+1) (loc72 l u)) (step : KAdj w u) (diff : u≠challengeQ72)
    (away : ¬close57 u b) (cert : replies69 u challengeQ72 b rs=true)
    (ban : ∀ v∈rs, v≠challengeQ72 ∧ ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l u) (loc72 l v)) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) (k+1) (loc72 l w) (loc72 l b) := by
  intro h
  have aj : KAdj (loc72 l w) (loc72 l u) := by
    simpa [KAdj,add45,abs_le,Prod.ext_iff] using step
  have ne : loc72 l u≠loc72 l challengeQ72 := by
    intro e
    exact diff (by simpa [subAdd61] using congrArg (sub45 (diagC69 l)) e)
  have far : OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart (loc72 l u) (loc72 l b) := by
    simp [OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,close57,abs_le,add45] at away ⊢
    omega
  obtain ⟨f,r,hit|hold⟩ := h.2 (loc72 l u) aj ne far
  · have mem := classifyLocal69 cert r
    have no := (ban _ mem).1
    exact no (by rw [hit,subAdd61])
  · have mem := classifyLocal69 cert r
    change Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l u) f at hold
    exact (ban _ mem).2 (by simpa only [loc72,addSub61] using hold)

private theorem deeperNode72 {l k : ℕ} {w b : P45}
    (ne : b≠challengeQ72)
    (fail : ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l w) (loc72 l b)) :
    b≠challengeQ72 ∧ ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l w) (loc72 l b) := ⟨ne,fail⟩

private theorem loseNode772 {l k : ℕ} (size : 9≤l) (steps : 1≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-6,-8)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-5,-8)) (rs:=[(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl
    · exact outside72 (by decide)

private theorem loseNode672 {l k : ℕ} (size : 9≤l) (steps : 2≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-7)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-8)) (rs:=[(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode772 size (by omega))

private theorem loseNode572 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-6)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-7)) (rs:=[(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode672 size (by omega))

private theorem loseNode472 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-5)) (loc72 l (-6,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-6)) (rs:=[(-7,-8),(-6,-8),(-5,-8),(-5,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode572 size (by omega))

private theorem loseNode372 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-5)) (loc72 l (-7,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-5)) (rs:=[(-8,-8),(-8,-7),(-7,-8),(-6,-8),(-6,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode472 size (by omega))

private theorem loseNode1172 {l k : ℕ} (size : 9≤l) (steps : 2≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-8)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-8)) (rs:=[(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode772 size (by omega))

private theorem loseNode1072 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-7)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-8)) (rs:=[(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1172 size (by omega))

private theorem loseNode972 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-6)) (loc72 l (-6,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-7)) (rs:=[(-6,-8),(-5,-8),(-5,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1072 size (by omega))

private theorem loseNode1372 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-7)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-8)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1172 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode1272 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-6)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-7)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1072 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1372 size (by omega))

private theorem loseNode872 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-5)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-6)) (rs:=[(-6,-8),(-6,-7),(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode972 size (by omega))
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1272 size (by omega))

private theorem loseNode272 {l k : ℕ} (size : 9≤l) (steps : 6≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-6,-5)) (loc72 l (-6,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-5)) (rs:=[(-7,-8),(-7,-7),(-6,-8),(-5,-8),(-5,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode372 size (by omega))
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode872 size (by omega))

private theorem loseNode1772 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-8)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-8)) (rs:=[(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1172 size (by omega))

private theorem loseNode1672 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-7)) (loc72 l (-6,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-8)) (rs:=[(-6,-8),(-5,-8),(-5,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1772 size (by omega))

private theorem loseNode2072 {l k : ℕ} (size : 9≤l) (steps : 2≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-9)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-8)) (rs:=[(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode772 size (by omega))

private theorem loseNode1972 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-8)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-9)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2072 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode1872 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-7)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-8)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1772 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1972 size (by omega))

private theorem loseNode1572 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-6)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-7)) (rs:=[(-6,-8),(-6,-7),(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1672 size (by omega))
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1872 size (by omega))

private theorem loseNode2172 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-6)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-7)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1872 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode1472 {l k : ℕ} (size : 9≤l) (steps : 6≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-6,-5)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-6)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1572 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2172 size (by omega))

private theorem loseNode172 {l k : ℕ} (size : 9≤l) (steps : 7≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-5,-5)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-5)) (rs:=[(-6,-8),(-6,-7),(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode272 size (by omega))
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1472 size (by omega))

private theorem loseNode2572 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-8)) (loc72 l (-6,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-7)) (rs:=[(-6,-8),(-5,-8),(-5,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1072 size (by omega))

private theorem loseNode2772 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-9)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-8)) (rs:=[(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode1172 size (by omega))

private theorem loseNode2872 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-9)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-9)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2072 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode2672 {l k : ℕ} (size : 9≤l) (steps : 4≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-8,-8)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-9)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2772 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2872 size (by omega))

private theorem loseNode2472 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-7)) (loc72 l (-5,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-8)) (rs:=[(-6,-8),(-6,-7),(-5,-8),(-4,-8),(-4,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2572 size (by omega))
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2672 size (by omega))

private theorem loseNode2972 {l k : ℕ} (size : 9≤l) (steps : 5≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-7,-7)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-8,-8)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2672 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode2372 {l k : ℕ} (size : 9≤l) (steps : 6≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-6,-6)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-7,-7)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2472 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2972 size (by omega))

private theorem loseNode2272 {l k : ℕ} (size : 9≤l) (steps : 7≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-5,-5)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-6)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2372 size (by omega))
    · exact outside72 (by decide)

private theorem loseNode072 {l k : ℕ} (size : 9≤l) (steps : 8≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-4,-4)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-5,-5)) (rs:=[(-5,-8),(-5,-7),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode172 size (by omega))
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode2272 size (by omega))

private theorem loseNode3272 {l k : ℕ} (size : 9≤l) (steps : 1≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-6,-6)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-5,-7)) (rs:=[(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl
    · exact outside72 (by decide)

private theorem loseNode3172 {l k : ℕ} (size : 9≤l) (steps : 2≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-5,-5)) (loc72 l (-4,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-6,-6)) (rs:=[(-5,-8),(-4,-8),(-3,-7)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode3272 size (by omega))

private theorem loseNode3072 {l k : ℕ} (size : 9≤l) (steps : 3≤k) :
    ¬Keep45 (2*l+1) (zone72 l) (loc72 l challengeQ72) k (loc72 l (-4,-4)) (loc72 l (-3,-7)) := by
  cases k with
  | zero => omega
  | succ k =>
    apply forceNode72 (u:=(-5,-5)) (rs:=[(-4,-8),(-4,-7),(-2,-8)])
      (by simp [loc72,diagC69,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl
    · exact outside72 (by decide)
    · exact deeperNode72 (by decide) (loseNode3172 size (by omega))
    · exact outside72 (by decide)

/-- No larger-board escape is omitted: the proof checks every
local reply. This two-sided rectangle is deliberately wider on
all other axes than any of the tested ordinary/non-south prices. -/
theorem noCornerMount72 {l k : ℕ} {G : R45} (size : 9≤l) (steps : 8≤k)
    (west : (l:ℤ)-7≤G .west) (south : (l:ℤ)-7≤G .south) :
    ¬Mount68 (2*l+1) k G (loc72 l challengeW72) (loc72 l challengeQ72) (loc72 l challengeB72) := by
  rintro ⟨f,rep,hit|held⟩
  · have h := classifyLocal69
      (by decide : replies69 challengeW72 challengeQ72 challengeB72 [(-4,-7),(-3,-7)]=true) rep
    rw [hit,subAdd61] at h
    exact (by decide : challengeQ72∉([(-4,-7),(-3,-7)]:List P45)) h
  · have h := classifyLocal69
      (by decide : replies69 challengeW72 challengeQ72 challengeB72 [(-4,-7),(-3,-7)]=true) rep
    have reach := weakenKeep72 (B:=zone72 l) (fun f h => by
      have x := h .west
      have y := h .south
      simp [zone72,limits72,sub45,diagC69]
      simp [sideDist42] at x y
      omega) held
    simp at h
    rcases h with r|r
    · have same := congrArg (loc72 l) r
      simp only [loc72,addSub61] at same
      subst f
      exact loseNode072 size steps reach
    · have same := congrArg (loc72 l) r
      simp only [loc72,addSub61] at same
      subst f
      exact loseNode3072 size (by omega) reach

#print axioms noCornerMount72
end OMA.S_oeis_a225551.SolLower72