import Delayed
import Ledger
namespace OMA.S_oeis_a225551.Delayed
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open KnightRun StraightTurn TimedHandoff DeepArrival AlignedHandoff

private theorem join {n a w q b u v z} (l : Line n a w q b u v z)
    {k W Q B} (r : Line n k u v z W Q B) : Line n (a+k) w q b W Q B := by
  induction l with
  | nil => simpa using r
  | step wm bm _ ih => rw [Nat.succ_add];exact Line.step wm bm (ih r)

private theorem chaseLine {n c r t w b} (p : Chase n c r t w b) :
    Line n t ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) w (c,r) b := by
  induction p with
  | start => exact .nil _ _ _
  | step _ _ _ _ wm bm ih => exact join ih (.step wm bm (.nil _ _ _))

/-- One actual path from the original Start followed by a forced finish
for every response after the endpoint. Earlier off-path replies remain open. -/
theorem funded {p t u : ℕ} (sp : 8≤p) (tm : 1≤t ∧ p≤t+4+2*u) :
    let c:=p+t
    let M:=c+2*u
    let n:=2*M+11
    let w : Sq:=((M:ℤ)+9,(M:ℤ)+9)
    let q : Sq:=((M:ℤ)+2,(M:ℤ)+3)
    let b : Sq:=((M:ℤ)+1,(M:ℤ)+1)
    let W : Sq:=((c:ℤ)+2,(p:ℤ))
    let Q : Sq:=((c:ℤ)+1,(c:ℤ))
    let B : Sq:=((p:ℤ),(p:ℤ))
    let spent:=13+4*u+t
    let bank:=2*c+(c+1)-t+2*u
    Start n w q b ∧ Line n spent w q b W Q B ∧ Win n bank W Q B ∧ spent+bank=2*n-3-n/2 := by
  dsimp only
  let n:=2*(p+t+2*u)+11
  have start := (family (p+t+2*u+1) 0 (by omega) (by omega)).1
  have first := source_line (n:=n) (c:=(p:ℤ)+t) (by omega) u (by dsimp [n];omega)
  have rel := turn (c:=p+t) (r:=p+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have h := relative_chase (n:=n) (by omega) (by omega) (by omega) (by dsimp [n];omega) rel
  have normal : Chase n (p+t) (p+t+1) ((t:ℕ)) ((p:ℤ),(p:ℤ)+t+2) ((p:ℤ),p) := by
    convert h using 1 <;> (try simp [high,Prod.ext_iff]) <;> omega
  have last := transpose (chaseLine normal)
  have link : Line n t ((p:ℤ)+t+3,(p:ℤ)+t) ((p:ℤ)+t+1,(p:ℤ)+t) ((p:ℤ)+t,(p:ℤ)+t-2)
      ((p:ℤ)+t+2,(p:ℤ)) ((p:ℤ)+t+1,(p:ℤ)+t) ((p:ℤ),p) := by
    convert last using 1 <;> simp [Prod.ext_iff] <;> omega
  have actual := join first link
  have win := swapWin (diag_credit (n:=n) (p:=p) (t:=t) (D:=2*u) sp tm (by dsimp [n];omega))
  refine ⟨?_,?_,?_,by omega⟩
  · convert start using 1 <;> (try simp [Prod.ext_iff]) <;> omega
  · convert actual using 1 <;> simp [n,Prod.ext_iff] <;> omega
  · convert win using 1 <;> simp [n,Prod.ext_iff] <;> omega

#print axioms funded
end OMA.S_oeis_a225551.Delayed
