import L73Rotate

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private attackShift45 adjSub45 from L45Rect
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Continuation as in Keep45, but the black defence also tracks the
actual White King square in the preserved predicate. -/
def RelKeep73 (n : ℕ) (G : P45 → P45 → Prop) (q : P45) : ℕ → P45 → P45 → Prop
  | 0, w, b => G w b
  | k+1, w, b => G w b ∧ ∀ U, KAdj w U → U≠q →
      OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart U b →
      ∃ f, BMove n U q b f ∧ (f=q ∨ RelKeep73 n G q k U f)

theorem shrinkRel73 {n k : ℕ} {G H : P45 → P45 → Prop} {q w b : P45}
    (inc : ∀ u f, G u f → H u f) (h : RelKeep73 n G q k w b) :
    RelKeep73 n H q k w b := by
  induction k generalizing w b with
  | zero => exact inc _ _ h
  | succ k ih =>
    refine ⟨inc _ _ h.1,?_⟩
    intro U adj diff sep
    obtain ⟨f,rep,carry⟩ := h.2 U adj diff sep
    exact ⟨f,rep,carry.imp id (fun h => ih h)⟩

theorem toRel73 {n k : ℕ} {G : P45 → Prop} {q w b : P45}
    (h : Keep45 n G q k w b) : RelKeep73 n (fun _ f => G f) q k w b := by
  induction k generalizing w b with
  | zero => exact h
  | succ k ih =>
    refine ⟨h.1,?_⟩
    intro U adj diff sep
    obtain ⟨f,rep,carry⟩ := h.2 U adj diff sep
    exact ⟨f,rep,carry.imp id (fun h => ih h)⟩

/-- Only the cover half of replies69 is used. It permits replies
on a ray when the actual White King is shielding it. -/
def cover73 (w q b : P45) (R : List P45) : Bool :=
  kingOffsets69.all (fun z => let f := add45 b z; R.contains f || blocked69 w q f)

theorem coverSound73 {n : ℕ} {O w q b f : P45} {R : List P45}
    (cert : cover73 w q b R=true) (r : BMove n (add45 O w) (add45 O q) (add45 O b) f) :
    sub45 O f∈R := by
  let z := sub45 O f
  have adj : KAdj b z := by
    have j := adjSub45 (o:=O) r.2.1
    rw [subAdd61] at j
    exact j
  have listed := List.all_eq_true.mp cert _ (offset69 adj)
  rw [addSub61] at listed
  rcases Bool.or_eq_true_iff.mp listed with yes|no
  · exact List.contains_iff_mem.mp yes
  · exfalso
    have same : add45 O z=f := addSub61 O f
    rcases blockedSound69 no with ⟨ne|nei⟩|⟨neq,attack⟩
    · exact r.2.2.1 (by rw [←same,ne])
    · have shifted : KAdj (add45 O z) (add45 O w) := by
        simpa [KAdj,add45,Prod.ext_iff,abs_le] using nei
      exact r.2.2.2.1 (same ▸ shifted)
    · have nq : f≠add45 O q := by
        intro h
        apply neq
        have eq := congrArg (sub45 O) h
        rwa [subAdd61] at eq
      have atF := attackShift45 O attack
      rw [same] at atF
      exact (r.2.2.2.2.resolve_left nq) atF

inductive Fail73 where
  | leaf
  | step (u : P45) (rows : List (P45 × Fail73))

def tiny73 (p : P45) : Prop := -5≤p.1 ∧ p.1≤4 ∧ -5≤p.2 ∧ p.2≤4
instance (p : P45) : Decidable (tiny73 p) := by unfold tiny73; infer_instance

def failCheck73 (G : P45 → P45 → Prop) [DecidableRel G] (q : P45) :
    ℕ → P45 → P45 → Fail73 → Bool
  | _, w, b, .leaf => decide (¬G w b)
  | 0, _, _, .step _ _ => false
  | k+1, w, b, .step U rows =>
    decide (tiny73 U ∧ KAdj w U ∧ U≠q ∧ ¬close57 U b) &&
    cover73 U q b (rows.map Prod.fst) &&
    rows.all (fun r => decide (r.1≠q) && failCheck73 G q k U r.1 r.2)

theorem failSound73 {l k : ℕ} (big : 9≤l) {w q b : P45} {G : P45 → P45 → Prop}
    [DecidableRel G] {t : Fail73} (mark : failCheck73 G q k w b t=true) :
    ¬RelKeep73 (2*l+1) (fun U f => G (sub45 (O73 l) U) (sub45 (O73 l) f))
      (at73 l q) k (at73 l w) (at73 l b) := by
  induction k generalizing w b t with
  | zero =>
    cases t with
    | leaf =>
      have no : ¬G w b := of_decide_eq_true mark
      intro hold
      exact no (by simpa [RelKeep73,at73,subAdd61] using hold)
    | step U rows => simp [failCheck73] at mark
  | succ k ih =>
    cases t with
    | leaf =>
      have no : ¬G w b := of_decide_eq_true mark
      intro hold
      exact no (by simpa [at73,subAdd61] using hold.1)
    | step U rows =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp mark
      obtain ⟨adj0,cover⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨room,step,diff,away⟩ :
          tiny73 U ∧ KAdj w U ∧ U≠q ∧ ¬close57 U b := of_decide_eq_true adj0
      -- The chosen White step is on the actual board, not just legal
      -- in a translation-invariant infinite king graph.
      have _on : OnBoard (2*l+1) (at73 l U) := by
        simp [tiny73,OnBoard,at73,O73,add45] at room ⊢
        omega
      have adj : KAdj (at73 l w) (at73 l U) := by
        simpa [KAdj,add45,abs_le,Prod.ext_iff] using step
      have neq : at73 l U≠at73 l q := by
        intro h
        exact diff (by simpa [subAdd61] using congrArg (sub45 (O73 l)) h)
      have sep : OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart (at73 l U) (at73 l b) := by
        simp [OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,close57,abs_le,add45] at away ⊢
        omega
      intro hold
      obtain ⟨f,rep,h⟩ := hold.2 (at73 l U) adj neq sep
      have mem := coverSound73 cover rep
      obtain ⟨⟨a,p⟩,inR,eq⟩ := List.mem_map.mp mem
      have eqF : at73 l a=f := by
        change add45 (O73 l) a=f
        rw [show a=sub45 (O73 l) f from eq,addSub61]
      obtain ⟨ne,cont⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tail _ inR)
      have nQ : a≠q := of_decide_eq_true ne
      rcases h with h|h
      · exact nQ (by simpa [subAdd61] using congrArg (sub45 (O73 l)) (eqF.trans h))
      · exact ih cont (by simpa only [eqF] using h)

def eastGuard73 (w b : P45) : Prop :=
  b.1≤2 ∧ b.2≤1 ∧ (b.1<2 ∨ b.2<1) ∧ ¬(w=(0,0) ∧ b=(2,0))
def northGuard73 (_ b : P45) : Prop := b.1≤1 ∧ b.2≤2 ∧ (b.1<1 ∨ b.2<2)
def nearGuard73 (_ b : P45) : Prop := b.1≤3
instance : DecidableRel eastGuard73 := by intro w b; unfold eastGuard73; infer_instance
instance : DecidableRel northGuard73 := by intro w b; unfold northGuard73; infer_instance
instance : DecidableRel nearGuard73 := by intro w b; unfold nearGuard73; infer_instance

abbrev northF73 (l : ℕ) := dec68 (baseF73 l) (some .north)

theorem eastGuardFits73 {l : ℕ} {w b : P45}
    (h : mobileDebt73 (2*l+1) (eastF73 l) b)
    (notNear : ¬(sub45 (O73 l) w=(0,0) ∧ sub45 (O73 l) b=(2,0))) :
    eastGuard73 (sub45 (O73 l) w) (sub45 (O73 l) b) := by
  obtain ⟨a,h⟩ := h
  have east := h.1 .east
  have north := h.1 .north
  refine ⟨?_,?_,?_,notNear⟩
  · simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at east ⊢
    omega
  · simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at north ⊢
    omega
  · by_cases r : a=.east
    · right
      have hn := h.2 .north (by rw [r]; decide)
      simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at hn ⊢
      omega
    · left
      have he := h.2 .east (Ne.symm r)
      simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at he ⊢
      omega

theorem northGuardFits73 {l : ℕ} {w b : P45}
    (h : mobileDebt73 (2*l+1) (northF73 l) b) :
    northGuard73 (sub45 (O73 l) w) (sub45 (O73 l) b) := by
  obtain ⟨a,h⟩ := h
  have east := h.1 .east
  have north := h.1 .north
  refine ⟨?_,?_,?_⟩
  · simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at east ⊢
    omega
  · simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at north ⊢
    omega
  · by_cases r : a=.east
    · right
      have hn := h.2 .north (by rw [r]; decide)
      simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at hn ⊢
      omega
    · left
      have he := h.2 .east (Ne.symm r)
      simp [sideDist42,dec68,baseF73,uf71,sub45,O73] at he ⊢
      omega

theorem eastCannotAgain73 (l : ℕ) :
    ¬Bill68 (baseF73 l) (dec68 (eastF73 l) (some .east))
      (bump68 (bump68 (fun _ => 0) .east) .east) 2 0 := by
  intro bill
  have h := (bill.2.1 .east).2
  simp [bump68] at h

#print axioms coverSound73
#print axioms failSound73
#print axioms eastGuardFits73
#print axioms northGuardFits73
#print axioms eastCannotAgain73
end OMA.S_oeis_a225551.SolLower73
