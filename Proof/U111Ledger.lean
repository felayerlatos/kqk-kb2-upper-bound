import U110Frame

namespace OMA.S_oeis_a225551.SolUpper111
open SolUpper110
set_option linter.unnecessarySeqFocus false

/-- All genuine choices of adjacent edges as the low corner. -/
def face111 (m : ℤ) (flipX flipY swap : Bool) (b : P) : P :=
  let x := if flipX then m-b.1 else b.1
  let y := if flipY then m-b.2 else b.2
  if swap then (y,x) else (x,y)

inductive Trail111 : ℕ → P → P → Prop
  | same (b) : Trail111 0 b b
  | step {k b c z} : Trail111 k b c → KAdj c z → Trail111 (k+1) b z

theorem trailSpeed111 {k : ℕ} {b z : P} (path : Trail111 k b z) :
    |z.1-b.1|≤(k:ℤ) ∧ |z.2-b.2|≤(k:ℤ) := by
  induction path with
  | same b => simp
  | step prev adj ih =>
    simp [KAdj,abs_le] at adj ih ⊢
    omega

theorem faceSpeed111 {k : ℕ} {b z : P} (path : Trail111 k b z)
    (m : ℤ) (w n t : Bool) :
    (face111 m w n t b).1+(face111 m w n t b).2-2*(k:ℤ)≤
      (face111 m w n t z).1+(face111 m w n t z).2 := by
  have step := trailSpeed111 path
  simp only [abs_le] at step
  cases w <;> cases n <;> cases t <;> simp [face111] <;> omega

/-- Even spending prep real White turns, no orientation of any
resulting Black seat can be paid unless the original deficit has
received at least prep * 5 units. H need only be nonnegative. -/
theorem prepare111 {prep K H : ℕ} {m : ℤ} {b z : P} {a c d : Bool}
    (path : Trail111 prep b z) (payWithin : prep≤K)
    (bill : 4*((face111 m a c d z).1+(face111 m a c d z).2)+(H:ℤ)+12≤
      3*((K-prep:ℕ):ℤ)) :
    4*((face111 m a c d b).1+(face111 m a c d b).2)+12-3*(K:ℤ)≤5*(prep:ℤ) := by
  have h := faceSpeed111 path m a c d
  omega

/-- Reachable left recut seat inspected in witnesses111.jsonl.
This rules out importing the 4-sum ledger by a symmetry or by a
bounded number of preliminary White moves. It is not a mate lower bound. -/
theorem leftPrepare111 {s prep H : ℕ} {z : P} {a c d : Bool}
    (size : 14≤s) (path : Trail111 prep ((s:ℤ),(s:ℤ)-2) z)
    (within : prep≤2*s-3)
    (bill : 4*((face111 (2*(s:ℤ)+2) a c d z).1+(face111 (2*(s:ℤ)+2) a c d z).2)+
      (H:ℤ)+12≤3*((2*s-3-prep:ℕ):ℤ)) :
    2*s+13≤5*prep := by
  have h := prepare111 path within bill
  cases a <;> cases c <;> cases d <;> simp [face111] at h <;> omega

/-- The right pre-recut top row on the recorded even-s path.
All four near-edge pairs, including after any prep, have the same obstruction. -/
theorem rightHighPrepare111 {s prep H : ℕ} {z : P} {a c d : Bool}
    (size : 14≤s) (path : Trail111 prep ((s:ℤ)+1,(s:ℤ)-1) z)
    (within : prep≤2*s-1)
    (bill : 4*((face111 (2*(s:ℤ)+2) a c d z).1+(face111 (2*(s:ℤ)+2) a c d z).2)+
      (H:ℤ)+12≤3*((2*s-1-prep:ℕ):ℤ)) :
    2*s+15≤5*prep := by
  have h := prepare111 path within bill
  cases a <;> cases c <;> cases d <;> simp [face111] at h <;> omega

#print axioms leftPrepare111
#print axioms rightHighPrepare111
end OMA.S_oeis_a225551.SolUpper111
