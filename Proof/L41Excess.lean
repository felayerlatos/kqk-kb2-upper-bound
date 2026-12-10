import L41Surplus

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower38
open private changed41 from L41Rebate

/-- The actual first violating prefix in the selected winning
continuation. It retains its unspent winning clock. -/
structure Excess41 (n H : ℕ) (A P C : P41) (T : ℕ) where
  j : ℕ
  z : ℕ
  qq : ℕ
  last : Bool
  k : ℕ
  w : P41
  q : P41
  b : P41
  tape : Tape41 n A P C j z qq last w q b
  time : j+z+k=T
  over : z+H<j
  tail : Win n k w q b

private theorem followExcess41 {n H j z a k : ℕ} {last : Bool} {A P C w q b : P41}
    (already : Tape41 n A P C j z a last w q b)
    (win : Win n k w q b) (no : ¬Surplus41 n H k j z w q b) :
    Nonempty (Excess41 n H A P C (j+z+k)) := by
  classical
  induction k generalizing j z a last w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases now : z+H<j
    · exact ⟨⟨j,z,a,last,k+1,w,q,b,already,rfl,now,win⟩⟩
    obtain ⟨U,Q,m,live,all⟩ := win
    have bad : ∃ f, BMove n U Q b f ∧
        ¬Surplus41 n H k (if Q=q then j+1 else j) (if Q=q then z else z+1) U Q f := by
      by_contra! allGood
      apply no
      exact ⟨by omega,U,Q,m,live,fun f rep => ⟨(all _ rep).1,allGood _ rep⟩⟩
    obtain ⟨f,rep,next⟩ := bad
    obtain ⟨neq,tail⟩ := all _ rep
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have rest := ih (already.king (Or.inl km) rep neq) tail (by simpa using next)
      have eq : (j+1+z+k)=(j+z+(k+1)) := by omega
      exact eq ▸ rest
    · have eq := qm.1
      subst U
      have new := changed41 qm.2.2.2.2
      have rest := ih (already.queen (Or.inr qm) new rep neq) tail (by simpa [new] using next)
      have eq : (j+(z+1)+k)=(j+z+(k+1)) := by omega
      exact eq ▸ rest

theorem excessActual41 {n H k : ℕ} {w q b : P41}
    (win : Win n k w q b) (no : ¬Surplus41 n H k 0 0 w q b) :
    Nonempty (Excess41 n H w q b k) := by
  simpa only [Nat.zero_add] using followExcess41 Tape41.nil win no

/-- Compose the true initial moves, root contact and an actual
continuation that exceeds H. The clocks still sum to the original
number of White moves. -/
theorem rootExcess41 {n H k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (short : 10*((k+1:ℕ):ℤ)<28*L-10*(H:ℤ)-144)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c : ℤ) (x : PairExitWide38 n L d c W Q B k)
       (y : Excess41 n H x.w x.q x.b x.k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧
      B≠Q ∧ ¬modeWide38 L d x.w x.b ∧ y.z+H<y.j ∧
      1+x.j+x.z+y.j+y.z+y.k=k+1 := by
  obtain ⟨W,Q,B,d,c,_,x,mv,rep,nc,near,no⟩ := rootNeedsSurplus41 board big short win
  obtain ⟨y⟩ := excessActual41 x.tail no
  have a := x.time
  have b := y.time
  exact ⟨W,Q,B,d,c,x,y,mv,rep,nc,near,y.over,by omega⟩

#check rootExcess41
#print axioms excessActual41
#print axioms rootExcess41
end OMA.S_oeis_a225551.SolLower41
