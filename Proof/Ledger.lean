import Reflected
namespace OMA.S_oeis_a225551.Delayed
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open KnightRun StraightTurn TimedHandoff AlignedHandoff DeepArrival
open private swapWhite swapBlack from RunLib

/-- One history with a legal move of each colour per counted white move. -/
inductive Line (n : ℕ) : ℕ → Sq → Sq → Sq → Sq → Sq → Sq → Prop where
  | nil (w q b) : Line n 0 w q b w q b
  | step {k w q b u v z W Q B} : WMove n w q b u v → BMove n u v b z →
      Line n k u v z W Q B → Line n (k+1) w q b W Q B

theorem transpose {n k w q b u v z} (P : Line n k w q b u v z) :
    Line n k w.swap q.swap b.swap u.swap v.swap z.swap := by
  induction P with
  | nil => exact .nil _ _ _
  | step wm bm _ ih => exact .step (swapWhite wm) (swapBlack bm) ih

/-- After the opening king move, these are all three coordinate updates
of Run.reduction before contact. K counts king updates, U all queen restores,
D the restores in which both queen coordinates decrease. -/
inductive Pre (m A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | start : Pre m A A (m+1) (m+2) 0 0 0
  | turn {a c r K U D} : Pre m A (a+1) c r K U D → Pre m A a r c (K+1) U D
  | straight {a c r K U D} : Pre m A a c (r+1) K U D → Pre m A a c r K (U+1) D
  | diagonal {a c r K U D} : Pre m A a (c+1) (r+1) K U D → Pre m A a c r K (U+1) (D+1)

theorem inventory {m A a c r K U D} (v : Pre m A a c r K U D) :
    a+K=A ∧ c+r+U+D=2*m+3 ∧ D≤U := by
  induction v <;> omega

theorem square_account {m h s c r t K U D : ℕ} (path : Pre m (m+7+3*h) (s+1) s s K U D)
    (corner : c+2=s) (height : r≤c+1) (time : t≤2*c+r) :
    let n := 2*m+2*h+9
    let spent := 1+K+U+(c+7-r)+t
    2*c+11≤n ∧ spent+(2*c+r-t+D)=2*n-3-n/2 := by
  have I := inventory path
  dsimp;omega

theorem excluded {m h p t s K U D : ℕ} (same : 2*m+2*h+9=2*p+5)
    (size : s=p+t+2) : ¬Pre m (m+7+3*h) (s+1) s s K U D := by
  intro P
  have := inventory P
  omega

private theorem kingOne {n} {w q b u : Sq} (board : OnBoard n u) (adj : KAdj w u)
    (different : u≠q ∧ u≠b) (apart : ¬KAdj u b) : WMove n w q b u q :=
  Or.inl ⟨rfl,board,adj,different.1,different.2,apart⟩

private theorem queenOne {n} {w q b : Sq} {u v : ℤ} (dir : (u,v)∈dirs)
    (board : OnBoard n (q.1+u,q.2+v)) (away : (q.1+u,q.2+v)≠w ∧ (q.1+u,q.2+v)≠b) :
    WMove n w q b w (q.1+u,q.2+v) := by
  right;exact ⟨rfl,board,away.1,away.2,(u,v),dir,1,by decide,by simp,by intro l lo hi;omega⟩

private theorem knightBlack {n} {w q b z : Sq} (board : OnBoard n z) (adj : KAdj b z)
    (away : z≠w ∧ ¬KAdj z w) (off : z.1≠q.1 ∧ z.2≠q.2 ∧ z.1-q.1≠z.2-q.2 ∧ z.1-q.1≠q.2-z.2) :
    BMove n w q b z := by
  refine ⟨board,adj,away.1,away.2,Or.inr ?_⟩
  intro hit
  obtain ⟨a,b⟩ := q
  obtain ⟨f,g⟩ := z
  have := rayShape hit
  dsimp at *;omega


/-- On the sharp upper-boundary family, the first segment is drawn with
axes exchanged so it ends at the canonical L1 gate. -/
theorem thirteen {n : ℕ} {c : ℤ} (lo : 3≤c) (room : c+9<n) :
    Line n 13 (c+9,c+9) (c+3,c+2) (c+1,c+1) (c,c+3) (c,c+1) (c-2,c) := by
  apply Line.step (u:=(c+8,c+8)) (v:=(c+3,c+2)) (z:=(c,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+8,c+8)) (v:=(c+2,c+2)) (z:=(c+1,c))
  · convert (queenOne (w:=(c+8,c+8)) (b:=(c,c+1)) (q:=(c+3,c+2)) (n:=n) (u:=-1) (v:=0) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+7,c+7)) (v:=(c+2,c+2)) (z:=(c,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+6,c+6)) (v:=(c+2,c+2)) (z:=(c+1,c))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+5,c+5)) (v:=(c+2,c+2)) (z:=(c,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+4,c+4)) (v:=(c+2,c+2)) (z:=(c+1,c))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+3,c+3)) (v:=(c+2,c+2)) (z:=(c,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+2,c+3)) (v:=(c+2,c+2)) (z:=(c-1,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+2,c+3)) (v:=(c+1,c+2)) (z:=(c,c))
  · convert (queenOne (w:=(c+2,c+3)) (b:=(c-1,c+1)) (q:=(c+2,c+2)) (n:=n) (u:=-1) (v:=0) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+1,c+3)) (v:=(c+1,c+2)) (z:=(c-1,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+1,c+3)) (v:=(c,c+2)) (z:=(c-1,c))
  · convert (queenOne (w:=(c+1,c+3)) (b:=(c-1,c+1)) (q:=(c+1,c+2)) (n:=n) (u:=-1) (v:=0) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c,c+3)) (v:=(c,c+2)) (z:=(c-1,c-1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c,c+3)) (v:=(c,c+1)) (z:=(c-2,c))
  · convert (queenOne (w:=(c,c+3)) (b:=(c-1,c-1)) (q:=(c,c+2)) (n:=n) (u:=0) (v:=-1) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  exact .nil _ _ _


private theorem advance_pair {n : ℕ} {c : ℤ} (lo : 3≤c) (room : c+11<n) {k W Q B}
    (tail : Line n k (c+9,c+9) (c+2,c+3) (c+1,c+1) W Q B) :
    Line n (k+4) (c+11,c+11) (c+4,c+5) (c+3,c+3) W Q B := by
  apply Line.step (u:=(c+10,c+10)) (v:=(c+4,c+5)) (z:=(c+2,c+2))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+10,c+10)) (v:=(c+3,c+4)) (z:=(c+1,c+1))
  · convert (queenOne (w:=(c+10,c+10)) (b:=(c+2,c+2)) (q:=(c+4,c+5)) (n:=n) (u:= -1) (v:= -1) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+10,c+10)) (v:=(c+2,c+3)) (z:=(c,c+2))
  · convert (queenOne (w:=(c+10,c+10)) (b:=(c+1,c+1)) (q:=(c+3,c+4)) (n:=n) (u:= -1) (v:= -1) (by decide) (by simp [OnBoard] <;> omega) (by simp [Prod.ext_iff] <;> omega)) using 1 <;> simp [Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  apply Line.step (u:=(c+9,c+9)) (v:=(c+2,c+3)) (z:=(c+1,c+1))
  · apply kingOne <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · apply knightBlack <;> simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  exact tail

theorem source_line {n : ℕ} {c : ℤ} (lo : 3≤c) (u : ℕ) (room : c+2*u+9<n) :
    let a:=c+2*(u:ℤ)
    Line n (13+4*u) (a+9,a+9) (a+2,a+3) (a+1,a+1) (c+3,c) (c+1,c) (c,c-2) := by
  dsimp only
  induction u with
  | zero =>
    simpa using transpose (thirteen (n:=n) (c:=c) lo (by omega))
  | succ u ih =>
    have tail := ih (by omega)
    have line := advance_pair (c:=c+2*u) (by omega) (by omega) tail
    convert line using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem source {p t : ℕ} (size : 3≤p) (tm : 1≤t) :
    let c:=p+t
    let n:=2*c+11
    let r:=c+1
    Start n ((c:ℤ)+9,(c:ℤ)+9) ((c:ℤ)+2,(c:ℤ)+3) ((c:ℤ)+1,(c:ℤ)+1) ∧
    Line n 13 ((c:ℤ)+9,(c:ℤ)+9) ((c:ℤ)+2,(c:ℤ)+3) ((c:ℤ)+1,(c:ℤ)+1)
      ((c:ℤ)+3,c) ((c:ℤ)+1,c) ((c:ℤ),(c:ℤ)-2) ∧
    Chase n c r t ((p:ℤ),(r:ℤ)+1) (p,p) ∧ 13+t+(2*c+r-t)=2*n-3-n/2 := by
  dsimp only
  have start := (family (p+t+1) 0 (by omega) (by omega)).1
  have line := transpose (thirteen (n:=2*(p+t)+11) (c:=(p:ℤ)+t) (by omega) (by omega))
  have rel := turn (c:=p+t) (r:=p+t+1) 0 (t-1) (by omega) (by omega) (by decide)
  have chase := relative_chase (n:=2*(p+t)+11) (by omega) (by omega) (by omega) (by omega) rel
  refine ⟨?_,?_,?_,by omega⟩
  · convert start using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert line using 1 <;> simp [Prod.ext_iff] <;> omega
  · convert chase using 1 <;> simp [high,Prod.ext_iff] <;> omega
#print axioms source_line
#print axioms source
#print axioms square_account
end OMA.S_oeis_a225551.Delayed
