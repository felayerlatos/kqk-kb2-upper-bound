import L48Clock
import L48Together
import L47Coupled

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Plug the new interior dock into the existing audited account.
The matched count on the right is only that of the genuine prefix
BEFORE docking. The possible first King and its one docking layer
are included in the fixed clock debit; the continuation has P=0.
The hypothesis is a switch criterion, not a root coverage claim. -/
theorem earlyParkJoin48 {n K j z d k : ℕ} {L m R : ℤ} {v : View46} {w q b : P45}
    {last : Bool} {hist : List Round47} {D P : R45}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (short : L+4+(K:ℤ)<3*L-4)
    (t : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last w q b)
    (tag : Tags47 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) t hist D P)
    (time : j+z+(k+1)=K) (nonneg : 0≤R) (raw : L-5-(z:ℤ)-R≤m)
    (book : Book47 (initial47 n L (target46 v)) m (sideDist42 n (target46 v) b)
      R (D (target46 v)) (P (target46 v)))
    (st : Start n w q b) (win : Win n (k+1) w q b)
    (only : Only46 n (k+1) w b (target46 v)) (g : ParkGuard48 n (k+1) v w b)
    (m1 : 1≤m) (stock : m≤sideDist42 n (target46 v) b) :
    ∃ U Q B, WMove n w q b U Q ∧ BMove n U Q b B ∧
      Nonempty (QuietCut48 n k v (m-1) U Q B) ∧
      3*L-1≤L+4+(K:ℤ)+P (target46 v) := by
  obtain ⟨U,Q,B,mv,rep,tail,_,clock,_⟩ :=
    dockClock48 (by omega : 2≤n) st win only g m1 stock
  have eq := taggedCost47 tag (target46 v)
  have bonus := bonus47 board (target46 v)
  obtain ⟨_,S,R0,_,_,loss⟩ := sideCounts42 t (target46 v)
  have Dnon : 0≤D (target46 v) := by unfold kingCredit45 at eq; omega
  have must : 0<R := by unfold kingCredit45 at eq; omega
  have bank := book.last.resolve_left (by omega)
  refine ⟨U,Q,B,mv,rep,tail,?_⟩
  unfold kingCredit45 at eq
  omega

#print axioms earlyParkJoin48
end OMA.S_oeis_a225551.SolLower48
