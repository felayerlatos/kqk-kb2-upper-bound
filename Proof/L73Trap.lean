import L72Window

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev O73 (l : ℕ) : P45 := ((l:ℤ)+5,(l:ℤ)+5)
abbrev at73 (l : ℕ) (p : P45) : P45 := add45 (O73 l) p
def queen73 : P45 := (-1,-2)
def white73 : P45 := (-3,-1)
def cap73 (p : P45) : Prop := p.1≤1 ∧ p.2≤1
instance (p : P45) : Decidable (cap73 p) := by unfold cap73; infer_instance
abbrev zone73 (l : ℕ) (p : P45) := cap73 (sub45 (O73 l) p)
abbrev baseF73 (l : ℕ) : R45 := uf71 ((l:ℤ)-5)

def oneFaceStock73 (F : R45) (a : Side42) : R45 :=
  fun s => dec68 F (some a) s+(if s=a then 1 else 0)

/-- Keeping the one paid face stocked throughout the King chase
already constitutes a zero-surcharge mount, even if no other face
is required to retain extra stock. -/
theorem oneFaceIff73 {n k : ℕ} {F : R45} {w q b : P45} (a : Side42) :
    Mount68 n k (oneFaceStock73 F a) w q b ↔ Mount68 n k (dec68 F none) w q b := by
  have eq : oneFaceStock73 F a=dec68 F none := by
    funext s
    by_cases h : a=s
    · subst s
      simp [oneFaceStock73,dec68]
    · simp [oneFaceStock73,dec68,h,Ne.symm h]
  rw [eq]

theorem shortenKeep73 {n i k : ℕ} {P : P45 → Prop} {q w b : P45}
    (short : i≤k) (h : Keep45 n P q k w b) :
    Keep45 n P q i w b := by
  induction i generalizing k w b with
  | zero =>
    cases k
    · exact h
    · exact h.1
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨h.1,?_⟩
      intro U step diff sep
      obtain ⟨f,rep,hf⟩ := h.2 U step diff sep
      exact ⟨f,rep,hf.imp id (fun h => ih (by omega) h)⟩

private theorem outside73 {l k : ℕ} {w b : P45} (outside : ¬cap73 b) :
    b≠queen73 ∧ ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l w) (at73 l b) := by
  refine ⟨fun h => outside (h ▸ (by decide : cap73 queen73)),?_⟩
  intro keep
  have atB : zone73 l (at73 l b) := by
    cases k
    · exact keep
    · exact keep.1
  exact outside (by simpa [zone73,subAdd61] using atB)

private theorem force73 {l k : ℕ} {w b U : P45} {rs : List P45}
    (_on : OnBoard (2*l+1) (at73 l U)) (step : KAdj w U) (diff : U≠queen73)
    (away : ¬close57 U b) (cert : replies69 U queen73 b rs=true)
    (ban : ∀ v∈rs, v≠queen73 ∧ ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l U) (at73 l v)) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) (k+1) (at73 l w) (at73 l b) := by
  intro h
  have adj : KAdj (at73 l w) (at73 l U) := by simpa [KAdj,add45,abs_le,Prod.ext_iff] using step
  have neq : at73 l U≠at73 l queen73 := by
    intro e
    exact diff (by simpa [subAdd61] using congrArg (sub45 (O73 l)) e)
  have apart : OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart (at73 l U) (at73 l b) := by
    simp [OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,close57,abs_le,add45] at away ⊢
    omega
  obtain ⟨f,rep,hit|hold⟩ := h.2 (at73 l U) adj neq apart
  · have mem := classifyLocal69 cert rep
    exact (ban _ mem).1 (by rw [hit,subAdd61])
  · have mem := classifyLocal69 cert rep
    change Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l U) f at hold
    exact (ban _ mem).2 (by simpa only [at73,addSub61] using hold)

private theorem deeper73 {l k : ℕ} {w b : P45} (ne : b≠queen73)
    (h : ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l w) (at73 l b)) :
    b≠queen73 ∧ ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l w) (at73 l b) := ⟨ne,h⟩

private theorem trap473 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-1,2)) (at73 l (1,-1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,1)) (rs:=[(2,-1),(2,0)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap573 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-1,2)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,1)) (rs:=[(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap373 {l k : ℕ} (size : 9≤l) (h : 2≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,1)) (at73 l (0,0)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,2)) (rs:=[(1,-1),(1,1)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · exact deeper73 (by decide) (trap473 size (by omega))
    · exact deeper73 (by decide) (trap573 size (by omega))

private theorem trap673 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,1)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,0)) (rs:=[(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap273 {l k : ℕ} (size : 9≤l) (h : 3≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,0)) (at73 l (0,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,1)) (rs:=[(0,0),(0,2),(1,1),(1,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap373 size (by omega))
    · exact outside73 (by decide)
    · exact deeper73 (by decide) (trap673 size (by omega))
    · exact outside73 (by decide)

private theorem trap773 {l k : ℕ} (size : 9≤l) (h : 3≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,0)) (at73 l (1,-1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,1)) (rs:=[(0,0),(2,-1),(2,0)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact deeper73 (by decide) (trap373 size (by omega))
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap1073 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (0,-1)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,0)) (rs:=[(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap973 {l k : ℕ} (size : 9≤l) (h : 2≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-1,-1)) (at73 l (0,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(0,-1)) (rs:=[(0,2),(1,1),(1,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact deeper73 (by decide) (trap1073 size (by omega))
    · exact outside73 (by decide)

private theorem trap873 {l k : ℕ} (size : 9≤l) (h : 3≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,0)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,-1)) (rs:=[(0,1),(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap973 size (by omega))
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap173 {l k : ℕ} (size : 9≤l) (h : 4≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,0)) (at73 l (0,0)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,0)) (rs:=[(0,1),(1,-1),(1,1)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact deeper73 (by decide) (trap273 size (by omega))
    · exact deeper73 (by decide) (trap773 size (by omega))
    · exact deeper73 (by decide) (trap873 size (by omega))

private theorem trap1373 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-1,2)) (at73 l (1,-1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,1)) (rs:=[(2,-1),(2,0)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap1473 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-1,2)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,1)) (rs:=[(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap1273 {l k : ℕ} (size : 9≤l) (h : 2≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,1)) (at73 l (0,0)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,2)) (rs:=[(1,-1),(1,1)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · exact deeper73 (by decide) (trap1373 size (by omega))
    · exact deeper73 (by decide) (trap1473 size (by omega))

private theorem trap1673 {l k : ℕ} (size : 9≤l) (h : 2≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,2)) (at73 l (0,0)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,2)) (rs:=[(1,-1),(1,1)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · exact deeper73 (by decide) (trap473 size (by omega))
    · exact deeper73 (by decide) (trap573 size (by omega))

private theorem trap1773 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,2)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,1)) (rs:=[(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap1573 {l k : ℕ} (size : 9≤l) (h : 3≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,1)) (at73 l (0,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,2)) (rs:=[(0,0),(0,2),(1,1),(1,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap1673 size (by omega))
    · exact outside73 (by decide)
    · exact deeper73 (by decide) (trap1773 size (by omega))
    · exact outside73 (by decide)

private theorem trap1173 {l k : ℕ} (size : 9≤l) (h : 4≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,0)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,1)) (rs:=[(0,0),(0,1),(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap1273 size (by omega))
    · exact deeper73 (by decide) (trap1573 size (by omega))
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap073 {l k : ℕ} (size : 9≤l) (h : 5≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,-1)) (at73 l (0,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-3,0)) (rs:=[(0,0),(0,2),(1,1),(1,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap173 size (by omega))
    · exact outside73 (by decide)
    · exact deeper73 (by decide) (trap1173 size (by omega))
    · exact outside73 (by decide)

private theorem trap1873 {l k : ℕ} (size : 9≤l) (h : 5≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,-1)) (at73 l (1,-1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-3,0)) (rs:=[(0,0),(2,-1),(2,0)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact deeper73 (by decide) (trap173 size (by omega))
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap2173 {l k : ℕ} (size : 9≤l) (h : 1≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-2,1)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-1,0)) (rs:=[(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

private theorem trap2073 {l k : ℕ} (size : 9≤l) (h : 3≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,0)) (at73 l (0,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-2,1)) (rs:=[(0,0),(0,2),(1,1),(1,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap1273 size (by omega))
    · exact outside73 (by decide)
    · exact deeper73 (by decide) (trap2173 size (by omega))
    · exact outside73 (by decide)

private theorem trap1973 {l k : ℕ} (size : 9≤l) (h : 5≤k) :
    ¬Keep45 (2*l+1) (zone73 l) (at73 l queen73) k (at73 l (-3,-1)) (at73 l (1,1)) := by
  cases k with
  | zero => omega
  | succ t =>
    apply force73 (U:=(-3,0)) (rs:=[(0,0),(0,1),(0,2),(1,2),(2,0),(2,2)])
      (by simp [at73,O73,add45,OnBoard]; omega) (by decide) (by decide) (by decide) (by decide)
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact deeper73 (by decide) (trap173 size (by omega))
    · exact deeper73 (by decide) (trap2073 size (by omega))
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)
    · exact outside73 (by decide)

theorem firstMenu73 {l : ℕ} {f : P45}
    (rep : BMove (2*l+1) (at73 l white73) (at73 l queen73) (at73 l (0,0)) f) :
    sub45 (O73 l) f ∈ [(0,1),(1,-1),(1,1)] :=
  classifyLocal69 (by decide : replies69 white73 queen73 (0,0) [(0,1),(1,-1),(1,1)]=true) rep

/-- The five-King-turn loss uses only the upper two floor bounds.
It remains valid at every sufficiently large true board width,
with no cap on escape towards the other two sides. -/
theorem noMountCorner73 {l k : ℕ} {F : R45} (size : 9≤l) (long : 5≤k)
    (e : (l:ℤ)-6≤F .east) (n : (l:ℤ)-6≤F .north) :
    ¬Mount68 (2*l+1) k F (at73 l white73) (at73 l queen73) (at73 l (0,0)) := by
  rintro ⟨f,rep,hit|held⟩
  · have h := firstMenu73 rep
    rw [hit,subAdd61] at h
    exact (by decide : queen73∉([(0,1),(1,-1),(1,1)]:List P45)) h
  · have h := firstMenu73 rep
    have inside := weakenKeep72 (B:=zone73 l) (fun f ok => by
      have a := ok .east
      have b := ok .north
      simp [zone73,cap73,sub45,O73]
      simp [sideDist42] at a b
      omega) held
    simp at h
    rcases h with r|r|r
    · have p := congrArg (at73 l) r
      simp only [at73,addSub61] at p
      subst f
      exact trap073 size long inside
    · have p := congrArg (at73 l) r
      simp only [at73,addSub61] at p
      subst f
      exact trap1873 size long inside
    · have p := congrArg (at73 l) r
      simp only [at73,addSub61] at p
      subst f
      exact trap1973 size long inside

#print axioms oneFaceIff73
#print axioms shortenKeep73
#print axioms noMountCorner73
end OMA.S_oeis_a225551.SolLower73