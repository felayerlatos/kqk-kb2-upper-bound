import L68Across

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
open private keepStatic68 from L68Moves
open private boardFrom45 from L45Rect
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

def shieldTile68 : List P45 := [(1,-1),(2,-1),(0,0),(3,0),(0,1),(3,1),(1,2),(2,2)]

def ProtectedFree68 (n : ℕ) (F : R45) (w q b : P45) : Prop :=
  ∃ L : ℤ, (n:ℤ)=2*L+1 ∧ 5≤L ∧ (∀ s, F s≤L-2) ∧
    w.1≤L-2 ∧ w.2≤L-3 ∧ q=(L-1,L-2) ∧ (b=(L-1,L-1) ∨ b=(L,L-2))

/-- The protected adjacent Queen sample defeats the four one-sided
boxes, but not all reserves. The same eight cells work in both parity
predecessors with one real reply and no extra debit. Both replies
already have the two-layer stock needed to survive the next King step. -/
theorem protectedFree68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (v : ProtectedFree68 n F w q b) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ farK68 w f ∧
      Keep45 n (floors45 n (dec68 F none)) q k w f ∧
      (∀ s, dec68 F none s+2≤sideDist42 n s f) := by
  obtain ⟨L,board,big,ceiling,wx,wy,rfl,source⟩ := v
  let C : P45 := (L,L)
  let Q : P45 := (L-1,L-2)
  let R := shieldTile68.map (add45 C)
  have eq : sub45 C Q=(-1,-2) := by simp [C,Q,sub45]
  have chk : shapeCheck61 (-1,-2) shieldTile68 = true := by decide
  have shape : Static61 Q R := staticShift61 (by rw [eq]; exact (checkShape61 chk).2)
  have cover (p : P45) (mem : p∈R) : floors45 n (dec68 F none) p := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    have bound := (checkShape61 chk).1 z hz
    intro s
    have lim := ceiling s
    cases s <;> simp [Local61,sideDist42,add45,C,dec68] at bound ⊢ <;> omega
  have on (p : P45) (mem : p∈R) : OnBoard n p :=
    boardFrom45 (by intro s; have h := deep s; simp [dec68]; omega) (cover p mem)
  have ready (f : P45) (mem : f∈R) (adj : KAdj b f) (far : farK68 w f)
      (sep : ¬close57 f w) (stock : ∀ s, dec68 F none s+2≤sideDist42 n s f) :
      BMove n w Q b f ∧ f≠Q ∧ farK68 w f ∧
        Keep45 n (floors45 n (dec68 F none)) Q k w f ∧
        (∀ s, dec68 F none s+2≤sideDist42 n s f) := by
    obtain ⟨r,no⟩ := legalOff57 (on f mem) adj sep (shape.1 f mem)
    exact ⟨r,no,far,keepStatic68 shape on cover mem,stock⟩
  rcases source with e|e
  · refine ⟨add45 C (0,0),ready _ (List.mem_map.mpr ⟨(0,0),by decide,rfl⟩) ?_ ?_ ?_ ?_⟩
    · simp [e,C,add45,KAdj,Prod.ext_iff]
    · simp [C,add45,farK68] <;> omega
    · simp [C,add45,close57,abs_le] <;> omega
    · intro s; have cap := ceiling s
      cases s <;> simp [C,add45,sideDist42,dec68] <;> omega
  · refine ⟨add45 C (1,-1),ready _ (List.mem_map.mpr ⟨(1,-1),by decide,rfl⟩) ?_ ?_ ?_ ?_⟩
    · simp [e,C,add45,KAdj,Prod.ext_iff,abs_le] <;> omega
    · simp [C,add45,farK68] <;> omega
    · simp [C,add45,close57,abs_le] <;> omega
    · intro s; have cap := ceiling s
      cases s <;> simp [C,add45,sideDist42,dec68] <;> omega

#print axioms protectedFree68
end OMA.S_oeis_a225551.SolLower68