import L68Ledger
import L41Root

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45
set_option linter.unnecessarySeqFocus false

private theorem uniform68 {n : ℕ} {g : ℤ} {b : P45} :
    Edge n g b ↔ floors45 n (fun _ => g) b := by
  constructor
  · intro h s
    cases s <;> simp [sideDist42,Edge] at h ⊢ <;> omega
  · intro h
    have a := h .west
    have c := h .east
    have d := h .south
    have u := h .north
    simp [sideDist42,Edge] at * <;> omega

private theorem holdKeep68 {n k : ℕ} {m : ℤ} {w q b : P45}
    (h : Hold41 n m q k w b) : Keep45 n (floors45 n (fun _ => m)) q k w b := by
  induction k generalizing w b with
  | zero =>
    exact uniform68.mp (show Edge n m b from h)
  | succ k ih =>
    refine ⟨uniform68.mp (show Edge n m b from h.1),?_⟩
    intro U aj nq apt
    obtain ⟨f,r,tail⟩ := h.2 U aj nq apt
    exact ⟨f,r,tail.imp id (fun h => ih h)⟩

theorem initialKeep68 {n k : ℕ} {g : ℤ} {w q b : P45}
    (_nn : 5≤n) (gg : 2≤g) (space : 2*g+2≤(n:ℤ)) (depth : Edge n g b) (nq : q≠b) :
    Keep45 n (floors45 n (fun _ => g-2)) q k w b := by
  apply holdKeep68
  have atSeat : Edge n (g-2) b := by simp [Edge] at depth ⊢ <;> omega
  cases k with
  | zero => exact atSeat
  | succ k =>
    refine ⟨atSeat,?_⟩
    intro U _ _ apart
    exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo k (by omega) (by omega)
      (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using depth) nq apart

private theorem prefixStart68 {n j z : ℕ} {A P C w q b : P45}
    (s : Start n A P C) (h : RootLine38 n A P C j z w q b) : Start n w q b := by
  induction h with
  | nil => exact s
  | king _ m r nq ih => exact stepStart ih m r nq
  | queen _ m _ r nq ih => exact stepStart ih m r nq

/-- At the actual contact, the minimum white distance and black
true depth arise simultaneously from the same old pair. -/
theorem pairMargins68 {n : ℕ} {L d c j z : ℤ} {w q b : P45}
    (board : (n:ℤ)=2*L+1) (dd : 0≤d ∧ d≤4) (wc : w.1≤j ∧ w.2≤j)
    (contact : ¬modeWide38 L d w b) (_on : OnBoard n b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b) :
    Edge n (margin41 L d j) w ∧ Edge n (L-c-z) b := by
  obtain ⟨_,_,_,_,_,sum,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have wsum : 2*L+d-4≤w.1+w.2 := by
    by_contra! bad
    exact contact (Or.inl (by omega))
  unfold margin41
  simp [Edge,OnBoard] at *
  omega

theorem rootClock68 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    3*L-8≤((k+1:ℕ):ℤ) ∨
      ∃ (W Q B : P45) (d c _t : ℤ) (x : PairExitWide38 n L d c W Q B k)
        (y : Cut68 n x.k x.w x.q x.b (fun _ => L-c-(x.z:ℤ)-2)),
        WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧ B≠Q ∧
        ¬modeWide38 L d x.w x.b ∧
        1+x.j+x.z+y.j+y.z+y.k=k+1 ∧
        8*L-17+(x.z:ℤ)≤3*((k+1:ℕ):ℤ)+(y.p:ℤ) := by
  obtain ⟨W,Q,B,d,c,t,x,mv,r,noc,dd,cs,tt,wcap,exit⟩ := rootTrace41 board (by omega) win
  rcases exit with ⟨hi,paid⟩|⟨near,_,_,_⟩
  · exact Or.inl (by omega)
  have st : Start n (0,0) (1,0) (orig38 L) := by
    have s : ¬DefenseLine (1,0) (orig38 L) := by simp [DefenseLine]; omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked s⟩ <;>
      simp [OnBoard,orig38,KAdj,abs_le,Prod.ext_iff] <;> omega
  have atX := prefixStart68 (stepStart st mv r noc) x.path
  have caps := rootLineCaps38 x.path
  have wc : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
  let e := margin41 L d (t+(x.j:ℤ))
  let g := L-c-(x.z:ℤ)
  obtain ⟨wk,bk⟩ : Edge n e x.w ∧ Edge n g x.b :=
    pairMargins68 board (by omega) wc near x.onB x.pair
  have time := x.time
  have nn : 5≤n := by omega
  have sw : ∀ s, e≤sideDist42 n s x.w := uniform68.mp wk
  by_cases depth : 2≤g
  · have width : width45 n (fun _ => g-2) := by
      simp [width45,g]
      omega
    obtain ⟨y⟩ := trace68 width (initialKeep68 nn depth (by dsimp [g]; omega) bk atX.2.2.2.2.1) atX x.tail
    have clock := cutClock68 (by omega : 2≤n) sw (fun _ => le_rfl) y
    have more := y.time
    have score : 2≤3*d-2*c-3*t := by omega
    have out : 8*L-17+(x.z:ℤ)≤3*((k+1:ℕ):ℤ)+(y.p:ℤ) := by
      dsimp [e,g,margin41] at clock
      omega
    exact Or.inr ⟨W,Q,B,d,c,t,x,y,mv,r,noc,near,by omega,out⟩
  · left
    have a := approachEnd42 (by omega : 2≤n) atX (fun s _ => sw s) x.tail
    dsimp [e,g,margin41] at a depth
    omega

/-- A required linear amount of close Queen work on the actual
selected line, not a statement that White may be forced to play it. -/
theorem requiredClose68 {n k : ℕ} {L C : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (short : ((k+1:ℕ):ℤ)<3*L-8)
    (trial : 4*((k+1:ℕ):ℤ)≤10*L+C) (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
      ∃ (W Q B : P45) (d c : ℤ) (x : PairExitWide38 n L d c W Q B k)
        (y : Cut68 n x.k x.w x.q x.b (fun _ => L-c-(x.z:ℤ)-2)),
        WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧ B≠Q ∧
        ¬modeWide38 L d x.w x.b ∧ 1+x.j+x.z+y.j+y.z+y.k=k+1 ∧
        2*L-68-3*C+4*(x.z:ℤ)≤4*(y.p:ℤ) := by
  rcases rootClock68 board big win with high|⟨W,Q,B,d,c,t,x,y,mv,r,no,near,time,clock⟩
  · omega
  · exact ⟨W,Q,B,d,c,x,y,mv,r,no,near,time,by omega⟩

#print axioms initialKeep68
#print axioms rootClock68
#print axioms requiredClose68
end OMA.S_oeis_a225551.SolLower68