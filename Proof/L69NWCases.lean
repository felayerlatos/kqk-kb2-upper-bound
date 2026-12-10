import L69Repay

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0

def nwPane69 (z : P45) : Prop := -1≤z.1 ∧ z.1≤3 ∧ -3≤z.2 ∧ z.2≤3

instance (z : P45) : Decidable (nwPane69 z) := by unfold nwPane69; infer_instance

structure NWFrame69 where
  first : P45
  cells : List P45

def nwFrameCheck69 (q : P45) (a : NWFrame69) : Bool :=
  decide (KAdj (0,0) a.first ∧ 0≤a.first.1) &&
    (a.cells.contains a.first && (a.cells.all (fun z => decide (nwPane69 z)) && reserveCheck69 q a.cells))

def NWGood69 (q : P45) (a : NWFrame69) : Prop :=
  (KAdj (0,0) a.first ∧ 0≤a.first.1) ∧ a.first∈a.cells ∧
    (∀ z ∈ a.cells, nwPane69 z) ∧ Static61 q a.cells

theorem nwSound69 {q : P45} {a : NWFrame69} (h : nwFrameCheck69 q a=true) : NWGood69 q a := by
  obtain ⟨xy,tail⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mem,tail⟩ := Bool.and_eq_true_iff.mp tail
  obtain ⟨inBox,shape⟩ := Bool.and_eq_true_iff.mp tail
  exact ⟨of_decide_eq_true xy,List.contains_iff_mem.mp mem,
    (fun z hz => of_decide_eq_true ((List.all_eq_true.mp inBox) z hz)),reserveCertified69 shape⟩


def nwCatalog69 : List NWFrame69 := [
  ⟨(0,-1), [(-1,-2), (0,-2), (-1,-1), (0,-1)]⟩,
  ⟨(0,-1), [(-1,-1), (0,-1), (-1,0), (0,0)]⟩,
  ⟨(0,1), [(-1,0), (0,0), (-1,1), (0,1)]⟩,
  ⟨(0,1), [(-1,1), (0,1), (-1,2), (0,2)]⟩,
  ⟨(0,-1), [(0,-2), (1,-2), (0,-1), (1,-1)]⟩,
  ⟨(0,-1), [(0,-1), (1,-1), (0,0), (1,0)]⟩,
  ⟨(1,0), [(0,0), (1,0), (0,1), (1,1)]⟩,
  ⟨(0,1), [(0,1), (1,1), (0,2), (1,2)]⟩,
  ⟨(1,-1), [(1,-2), (2,-2), (1,-1), (2,-1)]⟩,
  ⟨(1,-1), [(1,-1), (2,-1), (1,0), (2,0)]⟩,
  ⟨(1,0), [(1,0), (2,0), (1,1), (2,1)]⟩,
  ⟨(1,1), [(1,1), (2,1), (1,2), (2,2)]⟩,
  ⟨(1,1), [(-1,0), (-1,1), (0,0), (0,2), (1,1), (1,2)]⟩,
  ⟨(0,-1), [(-1,-2), (-1,-1), (0,-3), (0,-1), (1,-3), (1,-2)]⟩,
  ⟨(1,-1), [(-1,-1), (-1,0), (0,-2), (0,0), (1,-2), (1,-1)]⟩
]

def nwCheck69 (q : P45) : Bool := decide (close57 (0,0) q) || nwCatalog69.any (nwFrameCheck69 q)

theorem nwCheckSound69 {q : P45} (h : nwCheck69 q=true) :
    close57 (0,0) q ∨ ∃ a, NWGood69 q a := by
  rcases Bool.or_eq_true_iff.mp h with near|some
  · exact Or.inl (of_decide_eq_true near)
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp some
    exact Or.inr ⟨a,nwSound69 ha⟩

theorem nwShort0 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (-1,-1) (j.val+1))=true := by
  revert j
  decide

theorem nwShort1 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (-1,0) (j.val+1))=true := by
  revert j
  decide

theorem nwShort2 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (-1,1) (j.val+1))=true := by
  revert j
  decide

theorem nwShort3 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (0,-1) (j.val+1))=true := by
  revert j
  decide

theorem nwShort4 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (0,1) (j.val+1))=true := by
  revert j
  decide

theorem nwShort5 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (1,-1) (j.val+1))=true := by
  revert j
  decide

theorem nwShort6 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (1,0) (j.val+1))=true := by
  revert j
  decide

theorem nwShort7 (j : Fin 11) : nwCheck69 (walkRay69 (-2,-3) (1,1) (j.val+1))=true := by
  revert j
  decide

theorem nwShortAll69 {d : P45} (hd : d∈dirs) (j : Fin 11) :
    nwCheck69 (walkRay69 (-2,-3) d (j.val+1))=true := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | exact nwShort0 j | exact nwShort1 j | exact nwShort2 j | exact nwShort3 j | exact nwShort4 j | exact nwShort5 j | exact nwShort6 j | exact nwShort7 j)

theorem nwFarAll69 {d : P45} (hd : d∈dirs) : nwCheck69 (walkRay69 (-2,-3) d 12)=true := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms nwShortAll69
#print axioms nwFarAll69
end OMA.S_oeis_a225551.SolLower69
