import L47Meter

namespace OMA.S_oeis_a225551.SolLower47
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower46
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "fanGeo47" : tactic =>
  `(tactic| (simp [KAdj,DefenseLine,abs_le,Prod.ext_iff] at * <;> omega))

/-- Among the two tangent seats and the three retreat seats, a
Queen that does not attack the old Black square cannot attack all
five. If both tangent seats are attacked, her relative position is
one of the four knight offsets (±2,±1). -/
theorem freeFan47 {q : P45} (off : ¬DefenseLine q (0,0)) :
    ∃ f : P45, KAdj (0,0) f ∧ f.1≤0 ∧ ¬DefenseLine q f := by
  by_cases l : ¬DefenseLine q (0,-1)
  · exact ⟨(0,-1),by fanGeo47,by decide,l⟩
  by_cases r : ¬DefenseLine q (0,1)
  · exact ⟨(0,1),by fanGeo47,by decide,r⟩
  have pattern : (q.1= -2 ∧ q.2= -1) ∨ (q.1= -2 ∧ q.2=1) ∨
      (q.1=2 ∧ (q.2= -1 ∨ q.2=1)) := by fanGeo47
  rcases pattern with h|h|h
  · exact ⟨(-1,1),by fanGeo47,by decide,by fanGeo47⟩
  · exact ⟨(-1,-1),by fanGeo47,by decide,by fanGeo47⟩
  · exact ⟨(-1,0),by fanGeo47,by decide,by fanGeo47⟩

private theorem addFan47 (o u v : P45) : DefenseLine (add45 o u) (add45 o v) ↔ DefenseLine u v := by
  simp [add45,DefenseLine] <;> omega
private theorem addHop47 (o u v : P45) : KAdj (add45 o u) (add45 o v) ↔ KAdj u v := by
  simp [add45,KAdj,Prod.ext_iff,abs_le]

private theorem reverseHop47 {b f : P45} (a : KAdj b f) : KAdj f b := by
  simp [KAdj,Prod.ext_iff,abs_le] at a ⊢
  omega

private theorem awayReply47 {n : ℕ} {v : View46} {w q b f : P45}
    (board : OnBoard n f) (hop : KAdj b f) (off : ¬DefenseLine q f)
    (apart : (view46 n v w).1+2≤(view46 n v f).1) : BMove n w q b f := by
  refine ⟨board,hop,?_,?_,Or.inr (centre_not_attacked off)⟩
  · intro h
    rw [h] at apart
    omega
  · intro h
    have a := (viewAdj46 n v f w).2 h
    simp [KAdj,abs_le] at a
    omega

/-- Port of a two-seat refuge for a timed King-only horizon. It
does not speculate about White's next King direction. -/
theorem fanHold47 {n k : ℕ} {v : View46} {F : R45} {w q a b : P45}
    (nn : ∀ s, 0≤F s) (af : floors45 n F a) (bf : floors45 n F b)
    (freeA : ¬DefenseLine q a) (freeB : ¬DefenseLine q b) (hop : KAdj a b)
    (gapA : (view46 n v w).1+(k:ℤ)+2≤(view46 n v a).1)
    (gapB : (view46 n v w).1+(k:ℤ)+2≤(view46 n v b).1) :
    Keep45 n (floors45 n F) q k w a := by
  induction k generalizing w a b with
  | zero => exact af
  | succ k ih =>
    refine ⟨af,?_⟩
    intro U m _ _
    have m' := (viewAdj46 n v w U).2 m
    simp [KAdj,abs_le] at m'
    have nextA : (view46 n v U).1+(k:ℤ)+2≤(view46 n v a).1 := by omega
    have nextB : (view46 n v U).1+(k:ℤ)+2≤(view46 n v b).1 := by omega
    have r := awayReply47 (v:=v) (w:=U) (boardFrom45 nn bf) hop freeB (by omega)
    exact ⟨b,r,Or.inr (ih bf af freeB freeA (reverseHop47 hop) nextB nextA)⟩

/-- A sufficient non-forward choice at a dangerous fixed-Queen
King turn. Other faces retain their declared floors. If the real
horizontal gap is larger, the same two seats certify a longer
King-only continuation; there is no whole-board assumption. -/
theorem bufferedFan47 {n k : ℕ} {v : View46} {F : R45} {U q b : P45}
    (nn : ∀ s, 0≤F s) (old : floors45 n F b)
    (spare : ∀ s, s≠target46 v → F s+1≤sideDist42 n s b)
    (off : ¬DefenseLine q b)
    (apart : (view46 n v U).1+(k:ℤ)+3≤(view46 n v b).1) :
    ∃ f, BMove n U q b f ∧ sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f ∧
      Keep45 n (floors45 n F) q k U f := by
  let o := view46 n v b
  let q' := sub45 o (view46 n v q)
  have atQ : add45 o q'=view46 n v q := by
    simp [o,q',add45,sub45,Prod.ext_iff]
  have atB : add45 o (0,0)=view46 n v b := by simp [o,add45,Prod.ext_iff]
  have f0 : ¬DefenseLine q' (0,0) := by
    intro h
    have a := (addFan47 o q' (0,0)).2 h
    rw [atQ,atB] at a
    exact off ((viewLine46 n v q b).1 a)
  obtain ⟨i,ki,side,free⟩ := freeFan47 f0
  let f := put46 n v (add45 o i)
  have atF : view46 n v f=add45 o i := viewPut46 n v _
  have isFree : ¬DefenseLine q f := by
    intro h
    have a := (viewLine46 n v q f).2 h
    rw [atF,←atQ] at a
    exact free ((addFan47 o q' i).1 a)
  have hop : KAdj b f := by
    apply (viewAdj46 n v b f).1
    rw [atF,←atB]
    exact (addHop47 o (0,0) i).2 ki
  have chosen : sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f := by
    rw [←viewTarget46,←viewTarget46,atF]
    simp [o,add45] <;> omega
  have fl : floors45 n F f := by
    intro s
    by_cases same : s=target46 v
    · rw [same]
      exact le_trans (old _) chosen
    · have t := spare s same
      have h := (abs_le.mp (kingSide42 (n:=n) s hop)).2
      omega
  have gap : (view46 n v U).1+(k:ℤ)+2≤(view46 n v f).1 := by
    have l : -1≤i.1 := by simp [KAdj,abs_le] at ki; omega
    rw [atF]
    simp [o,add45] <;> omega
  exact ⟨f,awayReply47 (v:=v) (boardFrom45 nn fl) hop isFree (by omega),chosen,
    fanHold47 (v:=v) nn fl old isFree off (reverseHop47 hop) gap (by omega)⟩

#print axioms freeFan47
#print axioms fanHold47
#print axioms bufferedFan47
end OMA.S_oeis_a225551.SolLower47
