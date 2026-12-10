import L61Basis

namespace OMA.S_oeis_a225551.SolLower61
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower47
open SolLower51 SolLower52 SolLower53 SolLower57 SolLower58 SolLower60
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

theorem subAdd61 (b d : P45) : sub45 b (add45 b d)=d := by
  simp [sub45,add45]

theorem addSub61 (b d : P45) : add45 b (sub45 b d)=d := by
  simp [sub45,add45]

theorem subSelf61 (b : P45) : sub45 b b=(0,0) := by simp [sub45]

private theorem adjShift61 (b a c : P45) :
    KAdj a c → KAdj (add45 b a) (add45 b c) := by
  simp [KAdj,add45,Prod.ext_iff,abs_le]

private theorem spanShift61 (b p a c : P45) :
    spans57 p a c → spans57 (add45 b p) (add45 b a) (add45 b c) := by
  simp [spans57,add45]

theorem rayShift61 (b q d : P45) :
    DefenseLine (sub45 b q) d ↔ DefenseLine q (add45 b d) := by
  simp [DefenseLine,sub45,add45]; omega

private theorem closeShift61 (b w d : P45) :
    close57 d (sub45 b w) ↔ close57 (add45 b d) w := by
  simp [close57,sub45,add45,abs_le]; omega

theorem staticShift61 {b q : P45} {R : List P45} (safe : Static61 (sub45 b q) R) :
    Static61 q (R.map (add45 b)) := by
  refine ⟨?_,?_⟩
  · intro z hz bad
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    exact safe.1 s hs ((rayShift61 b q s).mpr bad)
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,c,hc,sa,sc,sp⟩ := safe.2 s hs
    exact ⟨add45 b a,List.mem_map.mpr ⟨a,ha,rfl⟩,add45 b c,List.mem_map.mpr ⟨c,hc,rfl⟩,
      adjShift61 b s a sa,adjShift61 b s c sc,spanShift61 b s a c sp⟩

theorem paneTranslate61 {n : ℕ} {w q b : P45}
    (ne : q≠b) (far : ¬close57 b w)
    (room : ∀ z, Local61 z → OnBoard n (add45 b z)) :
    ∃ f, BMove n w q b f ∧
      (f=q ∨ ∃ R : List P45, f ∈ R ∧ Static61 q R ∧
          (∀ z ∈ R, Local61 (sub45 b z))) := by
  have nb : sub45 b q≠(0,0) := by
    intro eq
    apply ne
    have step := congrArg (add45 b) eq
    rw [addSub61] at step
    simpa [add45] using step
  have sep : ¬close57 (0,0) (sub45 b w) := by
    intro c
    apply far
    simpa [add45] using (closeShift61 b w (0,0)).mp c
  obtain ⟨d,C,adj,away,hb,ok⟩ := paneLocal61 (sub45 b q) (sub45 b w) nb sep
  let f := add45 b d
  have fh : KAdj b f := by simpa [f,add45] using adjShift61 b (0,0) d adj
  have fs : ¬close57 f w := fun c=>away ((closeShift61 b w d).mpr c)
  rcases ok with cap|⟨hd,loc,shape⟩
  · have eq : f=q := by simp [f,cap]
    have neW : f≠w := by intro e; apply fs; simp [e,close57]
    have sepW : ¬KAdj f w := fun e=>fs e.2
    exact ⟨f,⟨room d hb,fh,neW,sepW,Or.inl eq⟩,Or.inl eq⟩
  · have rf : ¬DefenseLine q f := fun bad=>shape.1 d hd ((rayShift61 b q d).mpr bad)
    obtain ⟨rep,_⟩ := legalOff57 (room d hb) fh fs rf
    let R := C.map (add45 b)
    refine ⟨f,rep,Or.inr ⟨R,List.mem_map.mpr ⟨d,hd,rfl⟩,staticShift61 shape,?_⟩⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    simpa only [subAdd61] using loc t ht

#print axioms paneTranslate61
end OMA.S_oeis_a225551.SolLower61


