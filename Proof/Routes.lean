import SquareRoutes
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun Upstream Delayed
open private schedule from Flight
open private extend orient from SourceTree
open private restore swapWhite from RunLib
open private shuttle from SquareRoutes
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- Choose j consecutive straight black replies, then the actual turn. -/
private theorem drift {n m a0 a c r K U D : ℕ} {W Q B w q : Sq}
    (pr : Pre m a0 a c r K U D) (seen : Seen n W Q B (K+U) w q (bk c r))
    (first : WMove n w q (bk c r) (pair a a) (pair c r))
    (room : c<n ∧ r<n ∧ r<a ∧ 3 ≤ c)
    (j : ℕ) (low : j+3 ≤ r) :
    Pre m a0 a c (r-j) K (U+j) D ∧ Seen n W Q B (1+K+U+j) (pair a a) (pair c (r-j)) (turnB c (r-j)) := by
  induction j generalizing r w q U with
  | zero =>
    have rear0 : rear (pair a a) c r := Or.inr (by dsimp [pair];omega)
    have bm := (@replies n (pair a a) c r ((c:ℤ)-2) ((r:ℤ)-1) rear0).2
      ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨by simpa using pr,by convert extend seen first bm using 1 <;> (try simp [turnB]) <;> omega⟩
  | succ j ih =>
    let R:=r-1
    have pred : R+1=r := by dsimp [R];omega
    have rear0 : rear (pair a a) c r := Or.inr (by dsimp [pair];omega)
    have bm := (@replies n (pair a a) c r ((c:ℤ)-1) ((r:ℤ)-3) rear0).2
      ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
    have pr' : Pre m a0 a c R K (U+1) D := .straight (pred ▸ pr)
    have seen' : Seen n W Q B (K+(U+1)) (pair a a) (pair c r) (bk c R) := by
      convert extend seen first bm using 1 <;> (try simp [bk,pair,R,Prod.ext_iff]) <;> omega
    have wm := restore (n:=n) (x:=(c:ℤ)-1) rear0
      (by simp [OnBoard];omega : OnBoard n (((c:ℤ)-1)+1,(r:ℤ)-1)) (Or.inl rfl)
    have first' : WMove n (pair a a) (pair c r) (bk c R) (pair a a) (pair c R) := by
      convert wm using 1 <;> (try simp [bk,pair,R,Prod.ext_iff]) <;> omega
    obtain ⟨pr'',s'⟩ := ih pr' seen' first' (by dsimp [R];omega) (by dsimp [R];omega)
    rw [show R-j=r-(j+1) by dsimp [R];omega] at pr'' s'
    exact ⟨by convert pr'' using 1 <;> omega,by convert s' using 1 <;> omega⟩

/-- An actual family of histories for every bank D and skew d=j+1 that leaves
three files. This selects black moves only to witness reachability. -/
theorem witness {m h D j : ℕ} (hh : h ≤ m) (space : D+j+4 ≤ m) :
    let s:=m+1-D-j
    let L:=m+2-D
    let a:=s+1
    let K:=A m h-a
    ∃ c r, (min c r=s ∧ max c r=L) ∧
      Pre m (A m h) a c r K (D+j) D ∧
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (1+K+(D+j)) (pair a a) (pair c r) (turnB c r) ∧
      (1+K+(D+j))+(a+c+r+D)=target (dim m h) := by
  dsimp only
  let C:=fc m D
  let R:=fr m D
  let a:=A m h-1
  let n:=dim m h
  have facts : 3 ≤ C ∧ 3 ≤ R ∧ C<a ∧ R<a ∧ a<n ∧ j+3 ≤ C ∧ C<R := by dsimp [C,R,fc,fr,a,A,n,dim];omega
  obtain ⟨line,wm,pr⟩ := schedule (by omega : 4 ≤ m) hh D (by omega)
  have seen : Seen n (fw (A m h) 0) (fq m 0) (pair m m) (0+D) (fw (A m h) D) (fq m D) (bk C R) := Or.inl (by simpa using line)
  have back : rear (pair (A m h) (A m h)) C R := Or.inl (by dsimp [pair,a] at *;omega)
  have bm := (@replies n (pair (A m h) (A m h)) C R ((C:ℤ)-2) ((R:ℤ)-1) back).2
    ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩
  have atTurn := extend seen wm bm
  have rear1 : rear (pair a a) C R := Or.inl (by dsimp [pair];omega)
  have sw := @switch_step n (pair (A m h) (A m h)) (pair a a) C R (by simp [pair,OnBoard];omega)
    (by simp [KAdj,pair,a,A,Prod.ext_iff,abs_le] <;> omega) rear1
  have pr1 : Pre m (A m h) a R C 1 D D := .turn (by convert pr using 1 <;> dsimp [a,A] <;> omega)
  have at1 : Seen n (fw (A m h) 0) (fq m 0) (pair m m) (1+D)
      (pair (A m h) (A m h)) (pair R C) (bk R C) := by
    convert orient atTurn using 1 <;> (try simp [bk,Prod.ext_iff,pair]) <;> omega
  obtain ⟨pr2,at2⟩ := drift pr1 at1 (swapWhite sw) (by omega) j (by omega)
  let t:=a-(C-j+1)
  obtain ⟨c,r,shape,path,arr⟩ := shuttle pr2 at2 (by omega) t (by dsimp [t];omega)
  have ec : min c r=m+1-D-j ∧ max c r=m+2-D := by dsimp [C,R,fc,fr] at *;omega
  have ea : a-t=m+1-D-j+1 := by dsimp [t,C,fc];omega
  rw [ea] at path arr
  refine ⟨c,r,ec,?_,?_,?_⟩
  · convert path using 1 <;> dsimp [t,a,C,fc,A] <;> omega
  · convert arr using 1 <;> (try simp [fw,fq]) <;> dsimp [t,a,C,fc,A] <;> omega
  · unfold target dim A;omega
#print axioms witness
end OMA.S_oeis_a225551.SkewPursuit