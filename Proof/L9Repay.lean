module
public import L9Frame
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower9
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower8
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private def five : List P4 := [(-1,-1),(0,-1),(1,-1),(-1,0),(1,0)]

/-- Three squares of the inner row and both side squares of the current
    row. Even an arbitrary new queen cannot cover all five without
    landing on the black king itself or on a capturable square. -/
private theorem fiveChoice (q : P4) (away : q≠(0,0)) :
    ∃ f, f∈five ∧ (f=q ∨ ¬DefenseLine q f) := by
  by_contra no
  have block (f : P4) (h : f∈five) : f≠q ∧ DefenseLine q f := by
    constructor
    · intro e; exact no ⟨f,h,Or.inl e⟩
    · by_contra k; exact no ⟨f,h,Or.inr k⟩
  have l := block (-1,-1) (by decide)
  have c := block (0,-1) (by decide)
  have r := block (1,-1) (by decide)
  have u := block (-1,0) (by decide)
  have v := block (1,0) (by decide)
  simp [DefenseLine,Prod.ext_iff] at l c r u v away
  by_cases row : q.2 = -1
  · omega
  · have shape : q.1=0 ∧ (q.2=0 ∨ q.2= -2) := by omega
    omega

/-- B has an inward row and both tangential squares at the same
    depth floor. A queen reposition, regardless of its ray, repays the
    loan as long as White is still three ranks behind. -/
theorem northPay {n : ℕ} {m : ℤ} {w Q b : P4} (nonneg : 0≤m)
    (wk : w.2+3≤b.2) (nq : Q≠b)
    (room : m+1≤b.1 ∧ b.1+m+1<n ∧ m+1≤b.2 ∧ b.2+m<n) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨ Edge n m f) := by
  let q : P4 := (Q.1-b.1,Q.2-b.2)
  have raw : Q=tile b q := by simp [tile,q,Prod.ext_iff]
  have diff : q≠(0,0) := by
    intro eq
    exact nq (by simp [raw,eq,tile])
  obtain ⟨p,mem,pay⟩ := fiveChoice q diff
  have seats : -1≤p.1 ∧ p.1≤1 ∧ -1≤p.2 ∧ p.2≤0 ∧ p≠(0,0) := by
    simp only [five,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  let f := tile b p
  have ed : Edge n m f := by
    simp only [Edge,f,tile,Prod.fst,Prod.snd]
    omega
  have on : OnBoard n f := by
    simp only [Edge,OnBoard] at ed ⊢
    omega
  obtain ⟨pxl,pxh,pyl,pyh,pnz⟩ := seats
  have adj : KAdj b f := by
    refine ⟨?_,?_,?_⟩
    · intro eq
      have z : tile b (0,0)=tile b p := by simpa only [tile, f, Prod.fst,Prod.snd,add_zero] using eq
      exact pnz (tileEq.mp z).symm
    · simp [f,tile,abs_le]; omega
    · simp [f,tile,abs_le]; omega
  have gap : w.2+2≤f.2 := by simp [f,tile]; omega
  have split : f≠w ∧ ¬KAdj f w := by
    constructor
    · intro eq
      have ev := congrArg Prod.snd eq
      omega
    · intro ev
      have ly := abs_le.mp ev.2.2
      omega
  refine ⟨f,⟨on,adj,split.1,split.2,?_⟩,?_⟩
  · rcases pay with eq|off
    · exact Or.inl (by simp [f,raw,eq])
    · right
      apply centre_not_attacked
      intro line
      simp only [raw,f,DefenseLine,tile,Prod.fst,Prod.snd] at line
      unfold DefenseLine at off
      omega
  · exact Or.inr ed

/-- Card the true-depth geometry in any verified orientation, without
    treating a face change as a bank payment. -/
theorem payInFrame {n : ℕ} {m : ℤ} {w Q b : P4} (F : Frame4 n) (nonneg : 0≤m)
    (wk : (F.toFun w).2+3≤(F.toFun b).2) (nq : Q≠b)
    (room : let B := F.toFun b
      m+1≤B.1 ∧ B.1+m+1<n ∧ m+1≤B.2 ∧ B.2+m<n) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨ Edge n m f) := by
  have nq' : F.toFun Q≠F.toFun b := by
    intro eq
    exact nq (by simpa only [F.left] using congrArg F.back eq)
  obtain ⟨g,r,take|ed⟩ := northPay nonneg wk nq' room
  · exact ⟨F.back g,F.reply r,Or.inl (by rw [take,F.left])⟩
  · exact ⟨F.back g,F.reply r,Or.inr (F.depth ed)⟩

theorem queenRepays {s j : ℕ} {w q b Q : P4} (F : Frame4 (2*s+9))
    (wk : (F.toFun w).2+3≤(F.toFun b).2)
    (room : let B := F.toFun b
      (s:ℤ)+1≤B.1 ∧ B.1+(s:ℤ)+1<(2*s+9:ℕ) ∧
        (s:ℤ)+1≤B.2 ∧ B.2+(s:ℤ)<(2*s+9:ℕ))
    (p : 0≤pathDebt (center s) w j) (st : Start (2*s+9) w q b)
    (m : WMove (2*s+9) w q b w Q) :
    ∃ f, BMove (2*s+9) w Q b f ∧ (f=Q ∨ unpaid s j 2 w f≤0) := by
  obtain ⟨_,_,_,ne,_⟩ := afterPlacement st m
  obtain ⟨f,r,cap|g⟩ := payInFrame F (m:=(s:ℤ)) (by omega) wk ne room
  · exact ⟨f,r,Or.inl cap⟩
  · have ed := edgeIffDepth.mp g
    exact ⟨f,r,Or.inr (by unfold unpaid; omega)⟩

/-- The named leaves of all three lower8 trees, merged by actual
    coordinates. Equal black squares at different white kings are not
    merged. -/
def firstLeaves : List (P4 × P4 × P4) :=
  [((3,4),(3,5),(0,6)), ((3,4),(3,5),(0,7)),
   ((3,6),(3,5),(0,6)), ((3,6),(3,5),(0,7)),
   ((2,5),(3,5),(1,8)), ((2,5),(3,5),(2,8)),
   ((4,5),(3,5),(1,8)), ((4,5),(3,5),(2,8)),
   ((4,5),(3,5),(4,8)), ((4,5),(3,5),(5,8)),
   ((3,5),(4,5),(2,8)), ((3,5),(4,5),(3,8)),
   ((5,5),(4,5),(5,8)), ((5,5),(4,5),(6,8))]

/-- A symbolic cover of all queen landings at these first-hit leaves.
    The first four face west, the rest face north. -/
theorem leafGeometry (s : ℕ) {w q b : P4} (mem : (w,q,b)∈firstLeaves) :
    ∃ F : Frame4 (2*s+9), (F.toFun (place s w)).2+3≤(F.toFun (place s b)).2 ∧
      let B := F.toFun (place s b)
      (s:ℤ)+1≤B.1 ∧ B.1+(s:ℤ)+1<(2*s+9:ℕ) ∧
        (s:ℤ)+1≤B.2 ∧ B.2+(s:ℤ)<(2*s+9:ℕ) := by
  simp only [firstLeaves,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> cases e
  all_goals
    first
    | (refine ⟨(Frame4.transpose (2*s+9)).chain (coreFrame (2*s+9) .south),?_⟩
       simp [coreFrame,Frame4.transpose,Frame4.chain,Frame4.mirror,DeepArrival.FileMirror.rot,tr] <;> omega)
    | (refine ⟨Frame4.identity (2*s+9),?_⟩
       simp [Frame4.identity,tr] <;> omega)

theorem leafQueenRepays {s j : ℕ} {w q b Q : P4} (mem : (w,q,b)∈firstLeaves)
    (p : 0≤pathDebt (center s) (place s w) j)
    (st : Start (2*s+9) (place s w) (place s q) (place s b))
    (m : WMove (2*s+9) (place s w) (place s q) (place s b) (place s w) Q) :
    ∃ f, BMove (2*s+9) (place s w) Q (place s b) f ∧
      (f=Q ∨ unpaid s j 2 (place s w) f≤0) := by
  obtain ⟨F,wk,room⟩ := leafGeometry s mem
  exact queenRepays F wk room p st m


private def twin (q b : P4) : P4 :=
  if b.1=0 then (0,13-b.2)
  else if q.1=3 then (if b.1≤2 then 3-b.1 else 9-b.1,8)
  else (if b.1≤3 then 5-b.1 else 11-b.1,8)

private theorem leafTwin (s : ℕ) {w q b : P4} (mem : (w,q,b)∈firstLeaves) :
    let f := place s (twin q b)
    Edge (2*s+9) (s:ℤ) f ∧ KAdj (place s b) f ∧ ¬DefenseLine (place s q) f ∧
      ((place s w).1≥f.1+3 ∨ (place s w).2+3≤f.2) := by
  simp only [firstLeaves,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> cases e <;>
    simp [twin,tr,Edge,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega

/-- Every legal first king move at these same leaves can use the
    adjacent refuge. A slow king move repays, a geodesic one need not. -/
theorem leafKingKeeps {s j : ℕ} {w q b U : P4} (mem : (w,q,b)∈firstLeaves)
    (m : WMove (2*s+9) (place s w) (place s q) (place s b) U (place s q)) :
    ∃ f, BMove (2*s+9) U (place s q) (place s b) f ∧
      Edge (2*s+9) (s:ℤ) f ∧
      unpaid s (j+1) 1 U f ≤ 1 - pathDebt (center s) U (j+1) := by
  let f := place s (twin q b)
  obtain ⟨ed,adj,off,far⟩ := leafTwin s mem
  change Edge (2*s+9) (s:ℤ) f at ed
  change KAdj (place s b) f at adj
  change ¬DefenseLine (place s q) f at off
  change (s:ℤ)+w.1≥f.1+3 ∨ (s:ℤ)+w.2+3≤f.2 at far
  have on : OnBoard (2*s+9) f := by
    unfold Edge at ed
    unfold OnBoard
    omega
  have move : KAdj (place s w) U := (sameQueenKing m).1
  have sep : Apart U f := by
    simp only [KAdj,abs_le] at move
    unfold Apart
    omega
  have r := replyOffRay on adj sep off
  have dep := edgeIffDepth.mp ed
  exact ⟨f,r,ed,by unfold unpaid; omega⟩

#print axioms northPay
#print axioms payInFrame
#print axioms leafGeometry
#print axioms leafQueenRepays
#print axioms leafKingKeeps
end OMA.S_oeis_a225551.SolLower9
