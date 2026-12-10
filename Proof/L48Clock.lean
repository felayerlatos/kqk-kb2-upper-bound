import L48Park

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower46 SolLower47
open private changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- A sufficient clock guard for a repeatable anywhere-in-board
park. Clearance is measured on the PERPENDICULAR axis. The other
quantity is physical room, not a claimed floor on a dead side. -/
def ParkGuard48 (n k : ℕ) (v : View46) (w b : P45) : Prop :=
  (k:ℤ)+1≤(view46 n v b).1 ∧
  (k:ℤ)+1≤(view46 n v b).2 ∧ (view46 n v b).2+(k:ℤ)+1<(n:ℤ) ∧
  2*(k:ℤ)+3≤(view46 n v w).2-(view46 n v b).2

private theorem stepGuard48 {n k : ℕ} {v : View46} {w q b U Q f : P45}
    (old : ParkGuard48 n (k+1) v w b)
    (mv : WMove n w q b U Q) (rep : BMove n U Q b f) :
    ParkGuard48 n k v U f := by
  have nb := (viewAdj46 n v b f).2 rep.2.1
  have x := abs_le.mp nb.2.1
  have y := abs_le.mp nb.2.2
  have u : (view46 n v w).2-1≤(view46 n v U).2 := by
    simpa only [viewY46] using whiteSide42 (retired46 v) mv
  obtain ⟨bx,bycoord,top,g⟩ := old
  exact ⟨by omega,by omega,by omega,by omega⟩

structure QuietCut48 (n K : ℕ) (v : View46) (M : ℤ) (A Q C : P45) where
  j : ℕ
  z : ℕ
  adjQ : ℕ
  k : ℕ
  last : Bool
  w : P45
  q : P45
  b : P45
  path : Tape41 n A Q C j z adjQ last w q b
  history : List Round47
  D : R45
  P : R45
  tags : Tags47 n A Q C path history D P
  remTime : j+z+k=K
  cool : P (target46 v)=0
  vacated : M≤(z:ℤ)
  win : Win n k w q b
  bill : M+sideDist42 n (target46 v) A-1≤(K:ℤ)

/-- Same-process transfer. For every actual move proposed by a short
Win, the guard installs a reply with zero matched King count on the
sole live candidate. Adjacent as well as separated Queen moves can
occur before the cut, without accruing a Queen-block charge. -/
private theorem walkQuiet48 {n K j z d k : ℕ} {v : View46} {M : ℤ}
    {A Q C w q b : P45} {D P : R45} {last : Bool} {hist : List Round47}
    (nn : 2≤n) (path : Tape41 n A Q C j z d last w q b)
    (tag : Tags47 n A Q C path hist D P) (cool : P (target46 v)=0)
    (clock : j+z+k=K)
    (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (g : ParkGuard48 n k v w b)
    (p : Park48 n v (M-(z:ℤ)) q b) : Nonempty (QuietCut48 n K v M A Q C) := by
  induction k generalizing j z d w q b D P last hist with
  | zero => exact win.elim
  | succ k ih =>
    have can := onlyExists46 nn only st win
    by_cases low : M≤(z:ℤ)
    · obtain ⟨F,S,R,_,_,walk⟩ := sideCounts42 path (target46 v)
      have deadline := can.2
      have bill : M+sideDist42 n (target46 v) A-1≤(K:ℤ) := by omega
      exact ⟨⟨j,z,d,k+1,last,w,q,b,path,hist,D,P,tag,clock,cool,low,win,bill⟩⟩
    have stock := p.choose_spec.edgeB
    have kpos : 1≤k := by have e := can.1; omega
    obtain ⟨U,Q',mv,_,all⟩ := win
    have vertical : (view46 n v w).2-1≤(view46 n v U).2 := by
      simpa only [viewY46] using whiteSide42 (retired46 v) mv
    have clear : 4≤(view46 n v U).2-(view46 n v b).2 := by
      have slack := g.2.2.2
      omega
    rcases mv with king|queen
    · have eq := king.1; subst Q'
      have mv : WMove n w q b U q := Or.inl king
      have y : 3≤|(view46 n v b).2-(view46 n v U).2| := by
        by_contra! h
        have e := abs_le.mp (by omega : |(view46 n v b).2-(view46 n v U).2|≤2)
        omega
      obtain ⟨f,rep,land,zero⟩ := parkKing48 (w:=w) p (Or.inr y)
      obtain ⟨no,tail⟩ := all f rep
      have ct := Tags47.king (mv:=mv) (r:=rep) (noc:=no) tag
      exact ih (path.king mv rep no) ct (by simp [cool,zero]) (by omega) (stepStart st mv rep no)
        tail (onlyStep46 only mv rep) (stepGuard48 g mv rep) land
    · have eq := queen.1; subst U
      have mv : WMove n w q b w Q' := Or.inr queen
      have near : Clear48 n v w b := by
        right
        by_contra! h
        have e := abs_le.mp (by omega : |(view46 n v b).2-(view46 n v w).2|≤3)
        omega
      have room : TileRoom48 n v b := by
        obtain ⟨x,y,z,_⟩ := g
        exact ⟨by omega,by omega,by omega⟩
      obtain ⟨f,rep,land⟩ := retile48 (by omega : 1≤M-(z:ℤ)) stock room near queen.2.1 queen.2.2.2.1
      obtain ⟨no,tail⟩ := all f rep
      have land' := (land.resolve_left no).1
      have eqM : M-((z:ℤ)+1)=M-(z:ℤ)-1 := by omega
      have ht := changed41 queen.2.2.2.2
      have ct := Tags47.queen (mv:=mv) (change:=ht) (r:=rep) (noc:=no) tag
      exact ih (path.queen mv ht rep no) ct cool (by omega) (stepStart st mv rep no)
        tail (onlyStep46 only mv rep) (stepGuard48 g mv rep) (by simpa [eqM] using land')

theorem parkClock48 {n k : ℕ} {v : View46} {m : ℤ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (g : ParkGuard48 n k v w b)
    (p : Park48 n v m q b) : Nonempty (QuietCut48 n k v m w q b) :=
  walkQuiet48 (M:=m)
    nn (Tape41.nil : Tape41 n w q b 0 0 0 false w q b) Tags47.nil rfl
    (by simp) st win only g (by simpa using p)

/-- Attach the parked column directly to a sole-live-face guarded
state. The one possible matched move is the very first King move;
the returned actual continuation has matched count zero. If White
starts with a Queen, that first move is also uncounted. -/
theorem dockClock48 {n k : ℕ} {v : View46} {m : ℤ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (win : Win n (k+1) w q b)
    (only : Only46 n (k+1) w b (target46 v)) (g : ParkGuard48 n (k+1) v w b)
    (m1 : 1≤m) (stock : m≤sideDist42 n (target46 v) b) :
    ∃ U Q B, WMove n w q b U Q ∧ BMove n U Q b B ∧
      Nonempty (QuietCut48 n k v (m-1) U Q B) ∧
      (let p := if U=w then 0 else jointStep47 n (target46 v) w U b B
       0≤p ∧ p≤1) ∧
      m+sideDist42 n (target46 v) w-2≤((k+1:ℕ):ℤ) ∧
      (U=w → m+sideDist42 n (target46 v) w-1≤((k+1:ℕ):ℤ)) := by
  obtain ⟨U,Q,mv,_,replies⟩ := win
  have onQ : OnBoard n Q := by
    rcases mv with a|a
    · rw [a.1]; exact st.2.1
    · exact a.2.1
  have neq : Q≠b := by
    rcases mv with a|a
    · rw [a.1]; exact st.2.2.2.2.1
    · exact a.2.2.2.1
  have vertical : (view46 n v w).2-1≤(view46 n v U).2 := by
    simpa only [viewY46] using whiteSide42 (retired46 v) mv
  have clear : Clear48 n v U b := by
    right
    have h := g.2.2.2
    by_contra! bad
    have y := abs_le.mp (by omega : |(view46 n v b).2-(view46 n v U).2|≤3)
    omega
  have room : TileRoom48 n v b := by
    obtain ⟨x,y,z,_⟩ := g
    exact ⟨by omega,by omega,by omega⟩
  obtain ⟨f,rep,land⟩ := retile48 m1 stock room clear onQ neq
  obtain ⟨no,tail⟩ := replies f rep
  obtain ⟨c⟩ := parkClock48 nn (stepStart st mv rep no) tail (onlyStep46 only mv rep)
    (stepGuard48 g mv rep) (land.resolve_left no).1
  have d := c.bill
  have lost := whiteSide42 (target46 v) mv
  refine ⟨U,Q,f,mv,rep,⟨c⟩,?_,by omega,?_⟩
  · dsimp
    split
    · omega
    · unfold jointStep47
      split <;> omega
  · intro h
    rw [h] at d
    omega

#print axioms parkClock48
#print axioms dockClock48
end OMA.S_oeis_a225551.SolLower48
