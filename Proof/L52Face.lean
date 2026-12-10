import L51Near

namespace OMA.S_oeis_a225551.SolLower52
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50 SolLower51
open private mateEdge from L6Ledger
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem sameFile52 {w q b : P45} (different : q≠b) (file : q.1=b.1)
    (clear : q.1≠w.1) : Attacked w q b := by
  by_cases up : q.2<b.2
  · let t := (b.2-q.2).toNat
    have len : (t:ℤ)=b.2-q.2 := by dsimp [t]; omega
    refine ⟨(0,1),by decide,t,by omega,?_,?_⟩
    · simp [Prod.ext_iff,file,len]
    · intro i lo hi hit
      have x := congrArg Prod.fst hit
      exact clear (by simpa using x)
  · have lt : b.2<q.2 := by
      by_contra! h
      apply different
      exact Prod.ext file (by omega)
    let t := (q.2-b.2).toNat
    have len : (t:ℤ)=q.2-b.2 := by dsimp [t]; omega
    refine ⟨(0,-1),by decide,t,by omega,?_,?_⟩
    · simp [Prod.ext_iff,file,len]
    · intro i lo hi hit
      have x := congrArg Prod.fst hit
      exact clear (by simpa using x)

theorem onSameFace52 {n : ℕ} {a : Side42} {w q b : P45}
    (onQ : sideDist42 n a q=0) (onB : sideDist42 n a b=0)
    (clear : sideDist42 n a w≠0) (different : q≠b) : Attacked w q b := by
  cases a
  · simp [sideDist42] at onQ onB clear
    exact sameFile52 different (onQ.trans onB.symm) (by omega)
  · simp [sideDist42] at onQ onB clear
    exact sameFile52 different (by omega) (by omega)
  · simp [sideDist42] at onQ onB clear
    exact sameRow49 different (onQ.trans onB.symm) (by omega)
  · simp [sideDist42] at onQ onB clear
    exact sameRow49 different (by omega) (by omega)

/-- In addition to reaching the face and supporting the check,
a White Queen already on the proposed mating face must allow at
least one *preparation* turn if the king needs all his approach
steps. This test depends on the current chess position and the
actual clock, not on the history of defensive charges. -/
def Face52 (n k : ℕ) (w q b : P45) (a : Side42) : Prop :=
  Eligible42 n k w b a ∧ (sideDist42 n a q≠0 ∨ sideDist42 n a w≤(k:ℤ))

theorem faceBack52 {n k : ℕ} {w q b U Q f : P45} {a : Side42}
    (m : WMove n w q b U Q) (rep : BMove n U Q b f) (can : Face52 n k U Q f a) :
    Face52 n (k+1) w q b a := by
  refine ⟨eligibleBack42 m rep can.1,?_⟩
  by_cases on : sideDist42 n a q=0
  · right
    rcases m with king|queen
    · have same : Q=q := king.1
      have d := can.2.resolve_left (by rw [same]; exact not_not_intro on)
      have z := whiteSide42 a (Or.inl king : WMove n w q b U Q)
      omega
    · have same : U=w := queen.1
      have d := can.1.2
      rw [same] at d
      omega
  · exact Or.inl on

theorem faceMono52 {n k K : ℕ} {a : Side42} {w q b : P45}
    (h : k≤K) (can : Face52 n k w q b a) : Face52 n K w q b a := by
  obtain ⟨⟨d,w'⟩,q'⟩ := can
  refine ⟨⟨by omega,by omega⟩,q'.elim Or.inl (fun z=>Or.inr (by omega))⟩

private theorem endFace52 {n : ℕ} {w q b U Q : P45}
    (nn : 2≤n) (st : Start n w q b) (m : WMove n w q b U Q) (check : Attacked U Q b)
    (none : ¬∃ f, BMove n U Q b f) (a : Side42) (on : sideDist42 n a b=0) :
    Face52 n 1 w q b a := by
  obtain ⟨eq,_,gap⟩ := realMateGeometry nn st m check none
  rw [eq] at gap
  have d : sideDist42 n a w≤2 := by
    cases a <;> simp [sideDist42,spread,abs_le,max_le_iff] at * <;> omega
  refine ⟨⟨by omega,by omega⟩,?_⟩
  by_cases onQ : sideDist42 n a q=0
  · right
    by_contra! late
    have notOn : sideDist42 n a w≠0 := by omega
    exact st.2.2.2.2.2.2.2 (onSameFace52 onQ on notOn st.2.2.2.2.1)
  · exact Or.inl onQ

theorem hasFace52 {n k : ℕ} {w q b : P45} (nn : 2≤n)
    (st : Start n w q b) (win : Win n k w q b) :
    ∃ a, Face52 n k w q b a := by
  induction k generalizing w q b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,live,all⟩ := win
    by_cases next : ∃ f, BMove n U Q b f
    · obtain ⟨f,r⟩ := next
      obtain ⟨no,tail⟩ := all f r
      obtain ⟨a,h⟩ := ih (stepStart st m r no) tail
      exact ⟨a,faceBack52 m r h⟩
    · have check := live.resolve_right next
      have e := mateEdge st m check next
      have ob := st.2.2.1
      have reaches : b.1=0 ∨ b.1=(n:ℤ)-1 ∨ b.2=0 ∨ b.2=(n:ℤ)-1 := by
        simp [Edge,OnBoard] at e ob
        omega
      rcases reaches with w|r|s|t
      · exact ⟨.west,faceMono52 (by omega : 1≤k+1) (endFace52 nn st m check next .west (by simp [sideDist42,w]))⟩
      · exact ⟨.east,faceMono52 (by omega : 1≤k+1) (endFace52 nn st m check next .east (by simp [sideDist42,r]))⟩
      · exact ⟨.south,faceMono52 (by omega : 1≤k+1) (endFace52 nn st m check next .south (by simp [sideDist42,s]))⟩
      · exact ⟨.north,faceMono52 (by omega : 1≤k+1) (endFace52 nn st m check next .north (by simp [sideDist42,t]))⟩

theorem lockFace52 {n k : ℕ} {w q b : P45} {a : Side42} (nn : 2≤n) (st : Start n w q b)
    (only : ∀ s, Eligible42 n k w b s → s=a)
    (on : sideDist42 n a q=0) (work : (k:ℤ)<sideDist42 n a w) :
    ¬Win n k w q b := by
  intro win
  obtain ⟨s,can⟩ := hasFace52 nn st win
  have same := only _ can.1
  subst s
  exact (not_le_of_gt work) (can.2.resolve_left (not_not_intro on))

/-- If the proposed White Queen move occupies the only live
face when the king uses the whole runway, the black reply does
not have to give up its normal or lateral square to close it. -/
theorem fixedFaceClass52 {n k : ℕ} {w q b Q f : P45} {a : Side42}
    (nn : 2≤n) (st : Start n w q b) (only : ∀ s, Eligible42 n (k+1) w b s → s=a)
    (work : (k:ℤ)<sideDist42 n a w) (on : sideDist42 n a Q=0)
    (move : WMove n w q b w Q) (rep : BMove n w Q b f) (no : f≠Q) :
    ¬Win n k w Q f :=
  lockFace52 nn (stepStart st move rep no) (fun s ok=>only s (eligibleBack42 move rep ok)) on work

#print axioms onSameFace52
#print axioms faceBack52
#print axioms hasFace52
#print axioms lockFace52
#print axioms fixedFaceClass52
end OMA.S_oeis_a225551.SolLower52
