import L48Park
import L48Forced

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44 SolLower45 SolLower46 SolLower47
open private addFan47 addHop47 reverseHop47 from L47Fan
open private boardFrom45 from L45Rect
open private clearBox48 reply48 from L48Park
open private rightRay47 from L47Trap
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Two adjacent live faces share a real reply, rather than two
independent choices for two accounts. There are precisely the two
reported ray patterns where this particular joint wedge may fail. -/
theorem commonWedge48 {n : ℕ} {v : View46} {F : R45} {U q b : P45}
    (nn : ∀ s, 0≤F s) (old : floors45 n F b) (off : ¬DefenseLine q b)
    (spare : ∀ s, s≠target46 v → s≠opposite46 (retired46 v) → F s+1≤sideDist42 n s b)
    (clear : Clear48 n v U b) :
    (∃ f, BMove n U q b f ∧ floors45 n F f ∧
      sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f ∧
      sideDist42 n (opposite46 (retired46 v)) b≤sideDist42 n (opposite46 (retired46 v)) f) ∨
    sub45 (view46 n v b) (view46 n v q)=(-2,-1) ∨
      sub45 (view46 n v b) (view46 n v q)=(-1,-2) := by
  let o := view46 n v b
  let Q := sub45 o (view46 n v q)
  have atQ : add45 o Q=view46 n v q := by simp [o,Q,add45,sub45,Prod.ext_iff]
  have atB : add45 o (0,0)=view46 n v b := by simp [o,add45,Prod.ext_iff]
  have safe : ¬DefenseLine Q (0,0) := by
    intro h
    have r := (addFan47 o Q (0,0)).2 h
    rw [atQ,atB] at r
    exact off ((viewLine46 n v q b).1 r)
  rcases twoFaceWedge48 safe with ok|ex
  · obtain ⟨u,adj,x,y,safe⟩ := ok
    let f := put46 n v (add45 o u)
    have atF : view46 n v f=add45 o u := viewPut46 n v _
    have step : KAdj b f := by
      apply (viewAdj46 n v b f).1
      rw [atF,←atB]
      exact (addHop47 o (0,0) u).2 adj
    have hit : ¬DefenseLine q f := by
      intro h
      have z := (viewLine46 n v q f).2 h
      rw [atF,←atQ] at z
      exact safe ((addFan47 o Q u).1 z)
    have e : sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f := by
      rw [←viewTarget46,←viewTarget46,atF]
      simp [add45,o] <;> omega
    have t : sideDist42 n (opposite46 (retired46 v)) b≤
        sideDist42 n (opposite46 (retired46 v)) f := by
      rw [oppDepth46,oppDepth46,←viewY46,←viewY46,atF]
      simp [add45,o] <;> omega
    have kept : floors45 n F f := by
      intro s
      by_cases he : s=target46 v
      · rw [he]
        exact le_trans (old _) e
      by_cases hn : s=opposite46 (retired46 v)
      · rw [hn]
        exact le_trans (old _) t
      have delta := (abs_le.mp (kingSide42 (n:=n) s step)).2
      have buffer := spare s he hn
      omega
    have hop := (viewAdj46 n v f b).2 (reverseHop47 step)
    have gap := clearBox48 (w:=U) (f:=f) clear hop.2.1 (by have h := hop.2.2; omega)
    exact Or.inl ⟨f,reply48 (boardFrom45 nn kept) step (Or.inr (centre_not_attacked hit)) gap,kept,e,t⟩
  · exact Or.inr ex

local macro "dualGeo48" : tactic =>
  `(tactic| (simp [loc45,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- Real interior counterexample to demanding that every King turn
admit one answer with both matched counts zero. Both directions stay
eligible on the actual short clock. This is a single common-choice
obstruction, not an asymptotic one-face chase. -/
theorem dualExample48 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L) :
    let W := loc45 L (-1) (-1)
    let U := loc45 L 0 0
    let Q := loc45 L 1 2
    let B := loc45 L 3 3
    Start n W Q B ∧ WMove n W Q B U Q ∧ (∃ f, BMove n U Q B f) ∧
      ∀ f, BMove n U Q B f →
        1≤jointStep47 n .east W U B f+jointStep47 n .north W U B f ∧
        Eligible42 n (L-1).toNat U f .east ∧ Eligible42 n (L-1).toNat U f .north ∧
        (∀ s, Eligible42 n (L-1).toNat U f s → s=.east ∨ s=.north) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,
      by dualGeo48,centre_not_attacked (by dualGeo48)⟩
  · exact Or.inl ⟨rfl,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48⟩
  · exact ⟨loc45 L 4 3,⟨by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,
      Or.inr (centre_not_attacked (by dualGeo48))⟩⟩
  intro f rep
  have adj := rep.2.1
  have box : L+2≤f.1 ∧ f.1≤L+4 ∧ L+2≤f.2 ∧ f.2≤L+4 := by dualGeo48
  have nq : f≠loc45 L 1 2 := by dualGeo48
  have safe := rep.2.2.2.2.resolve_left nq
  have one : f.1=L+4 ∨ f.2=L+4 := by
    by_contra! r
    have set : (f.1=L+2 ∧ f.2=L+2) ∨
        (f.1=L+2 ∧ f.2=L+3) ∨ (f.1=L+3 ∧ f.2=L+2) := by dualGeo48
    rcases set with a|a|a
    · exact safe (nearQueen46 (by dualGeo48 : KAdj (loc45 L 1 2) f))
    · exact safe (nearQueen46 (by dualGeo48 : KAdj (loc45 L 1 2) f))
    · exact safe (rightRay47 (s:=0) (by decide) (by dualGeo48) (by dualGeo48) (by dualGeo48))
  have k : ((L-1).toNat:ℤ)=L-1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold jointStep47
    simp [sideDist42]
    split <;> split <;> dualGeo48
  · simp [Eligible42,sideDist42,k] <;> omega
  · simp [Eligible42,sideDist42,k] <;> omega
  · intro s ok
    cases s <;> simp [Eligible42,sideDist42,k] at ok ⊢ <;> omega

/-- The lower of the two old alternate seats is stronger for the
actual matched-count objective: it excludes EVERY East-advancing
White king move immediately, not just the named follow-up. -/
theorem lowThird48 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 3 0 0 false
      (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 4 (-1)) ∧
    Five44 L (loc45 L 4 (-1)) ∧
    ∀ U Q, WMove n (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 4 (-1)) U Q →
      U.1≤L+2 := by
  have p := squeezeParent47 board big
  have mv : WMove n (loc45 L 1 (-1)) (checkQ43 L) (loc45 L 5 0)
      (loc45 L 2 (-1)) (checkQ43 L) :=
    Or.inl ⟨rfl,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48⟩
  have rep : BMove n (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 5 0) (loc45 L 4 (-1)) :=
    ⟨by dualGeo48,by dualGeo48,by dualGeo48,by dualGeo48,Or.inr (centre_not_attacked (by dualGeo48))⟩
  refine ⟨p.king mv rep (by dualGeo48),by simp [Five44] <;> omega,?_⟩
  intro U Q a
  rcases a with king|queen
  · have edge := king.2.2.1
    have gap := king.2.2.2.2.2
    have ne := king.2.2.2.2.1
    dualGeo48
  · simp [queen.1]

/-- At the fake lip, dropping the dead Southern floor is not just
a lower P choice. The old true-edge budget proves the specified
East-advancing White king move cannot win on the proposed clock. -/
theorem fakeKingFails48 {n r : ℕ} (space : 3*(r:ℤ)+11≤(n:ℤ)) (rpos : 1≤r) :
    ∃ f, BMove n (lipW48 n r 2 1) (lipQ48 n r 2) (lipX48 n r,2) f ∧
      ¬Win n (2*r+3) (lipW48 n r 2 1) (lipQ48 n r 2) f := by
  have sp : 3*(r:ℤ)+9+2≤(n:ℤ) := by omega
  let f : P45 := (lipX48 n r-1,1)
  obtain ⟨rep,_,only,far,one⟩ := leaveFakeLip48 space rpos
  have neq : f≠lipQ48 n r 2 := by simp [f,lipQ48,Prod.ext_iff]
  have mv := (lipWhite48 (h:=2) (i:=0) (b:=(lipX48 n r,2)) sp
    (by decide) (by omega) rfl (le_refl _) (by simp)).1
  have st := stepStart (legalLip48 sp (by decide)) mv rep neq
  refine ⟨f,rep,?_⟩
  intro win
  have bill := wallBill46 (v:=.se) (m:=(r:ℤ)+3) (by omega) st win only far one
    (by simp [f,target46,sideDist42,lipX48]; omega)
  simp [target46,sideDist42,lipW48,lipX48] at bill
  omega

#print axioms commonWedge48
#print axioms dualExample48
#print axioms lowThird48
#print axioms fakeKingFails48
end OMA.S_oeis_a225551.SolLower48
