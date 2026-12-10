import SourceTree
namespace OMA.S_oeis_a225551.Upstream
open KnightRun Delayed
open private restore from RunLib
open private join from Funded
open private extend orient from SourceTree
open private swapWhite swapBlack from RunLib
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

def fc (m j : ℕ) := m+1-j
def fr (m j : ℕ) := m+2-j
def fw (a j : ℕ) := if j=0 then pair (a+1) (a+1) else pair a a
def fq (m j : ℕ) := if j=0 then pair (m+1) (m+2) else pair (fc m j+1) (fr m j+1)

/-- At j>0 Black has just deviated SW for the j-th time; the next queen
restore is still on White's clock. The two sides of the conjunction keep
arrival and the proposed action distinct. -/
private theorem schedule {m h : ℕ} (large : 4 ≤ m) (hh : h ≤ m) (j : ℕ) (space : j+1 ≤ m) :
    let n:=dim m h
    let a:=A m h
    let C:=fc m j
    let R:=fr m j
    Line n j (fw a 0) (fq m 0) (pair m m) (fw a j) (fq m j) (bk C R) ∧
    WMove n (fw a j) (fq m j) (bk C R) (pair a a) (pair C R) ∧ Pre m a a C R 0 j j := by
  dsimp only
  induction j with
  | zero =>
    have base : bk (fc m 0) (fr m 0)=pair m m := by simp [bk,fc,fr,pair,Prod.ext_iff] <;> omega
    refine ⟨by rw [base];exact .nil _ _ _,?_,by simpa [fc,fr] using (Pre.start (m:=m) (A:=A m h))⟩
    rw [base]
    left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [fw,fq,fc,fr,pair,A,dim,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  | succ j ih =>
    obtain ⟨line,mv,trace⟩ := ih (by omega)
    let a:=A m h
    let n:=dim m h
    let C:=fc m j
    let R:=fr m j
    have old : 3 ≤ C ∧ 4 ≤ R ∧ C < a ∧ C+R+1 < n := by dsimp [C,R,fc,fr,a,n,A,dim];omega
    have nx : fc m (j+1)+1=C ∧ fr m (j+1)+1=R := by dsimp [C,R,fc,fr];omega
    have eq : bk (fc m (j+1)) (fr m (j+1))=((C:ℤ)-2,(R:ℤ)-3) := by simp [bk,Prod.ext_iff];omega
    have back : rear (pair a a) C R := Or.inl (by dsimp [pair];omega)
    have bm := (@replies n (pair a a) C R ((C:ℤ)-2) ((R:ℤ)-3) back).2
      ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inr rfl,rfl⟩⟩
    have act := restore (n:=n) (x:=(C:ℤ)-2) back
      (by simp [OnBoard];omega : OnBoard n (((C:ℤ)-2)+1,(R:ℤ)-1)) (Or.inr rfl)
    refine ⟨?_,?_,?_⟩
    · convert join line (.step mv bm (.nil _ _ _)) using 1 <;> (try simp [fw,fq,pair,Prod.ext_iff,eq]) <;> omega
    · convert act using 1 <;> (try simp [fw,fq,pair,Prod.ext_iff,eq]) <;> omega
    · apply Pre.diagonal
      simpa only [nx.1,nx.2] using trace

theorem flight {m h j : ℕ} (large : 4 ≤ m) (hh : h ≤ m) (inside : j+1 ≤ m)
    (banked : m ≤ 2*j+9) :
    let n:=dim m h
    let a:=A m h
    let C:=fc m j
    let R:=fr m j
    let bill:=1+a+C+R+j
    Start n (fw a 0) (fq m 0) (pair m m) ∧
    Line n j (fw a 0) (fq m 0) (pair m m) (fw a j) (fq m j) (bk C R) ∧
    Win n bill (fw a j) (fq m j) (bk C R) ∧ j+bill=target n := by
  dsimp only
  obtain ⟨line,mv,tr⟩ := schedule large hh j inside
  have cut : Frontier (dim m h) m (A m h) 10 (fw (A m h) 0) (fq m 0) (pair m m) := by
    intro a c r K U D path seen cpos rpos stop costly bound;omega
  refine ⟨(original (by omega : 1 ≤ m) hh).1,line,?_,?_⟩
  · apply tree cut _ _ _ _ 0 j j _ _ tr (Or.inl (by simpa using line)) _ rfl _ mv <;>
      dsimp [fc,fr,A,dim] <;> omega
  · dsimp [A,dim,fc,fr,target];omega

/-- A geometric handoff is available at *every* remaining node if the
nonaligned Hard obligations are proved. Its present statement consumes
no saved diagonal moves. -/
theorem skew_handoff {n a c r D : ℕ} (board : a < n ∧ c+2 < n ∧ r+2 < n)
    (pos : 3 ≤ c ∧ 3 ≤ r ∧ a=min c r+1) (next : Skew.Hard n (c+r)) :
    Win n (a+c+r+D) (pair a a) (pair c r) (turnB c r) := by
  apply Skew.iterate next
  · unfold Skew.skew;omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold Skew.clock;omega
  · left;simp [turnB,Prod.ext_iff];omega


private theorem turns {m h : ℕ} (large : 4 ≤ m) (hh : h ≤ m) (j : ℕ) (limit : j ≤ 5+3*h) :
    let n:=dim m h
    let a0:=A m h
    let a:=a0-j
    ∃ c r, ((c=m+1 ∧ r=m+2) ∨ (c=m+2 ∧ r=m+1)) ∧
      Pre m a0 a c r j 0 0 ∧
      Seen n (fw a0 0) (fq m 0) (pair m m) (j+1) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  induction j with
  | zero =>
    obtain ⟨line,mv,pr⟩ := schedule large hh 0 (by omega)
    let a:=A m h
    let n:=dim m h
    have back : rear (pair a a) (m+1:ℕ) (m+2:ℕ) := by left;dsimp [pair,a,A];omega
    have bm := (@replies n (pair a a) (m+1:ℕ) (m+2:ℕ) ((m+1:ℕ)-2:ℤ) ((m+2:ℕ)-1:ℤ) back).2
      ⟨by simp [OnBoard,n,dim];omega,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨m+1,m+2,Or.inl ⟨rfl,rfl⟩,by simpa [fc,fr] using pr,?_⟩
    exact Or.inl (join line (.step mv bm (.nil _ _ _)))
  | succ j ih =>
    obtain ⟨c,r,shape,pr,seen⟩ := ih (by omega)
    let a:=A m h-j
    let p:=A m h-(j+1)
    let n:=dim m h
    have ar : a=p+1 ∧ min c r < p ∧ p < n := by dsimp [a,p,n,A,dim];omega
    have back : rear (pair p p) c r := by unfold rear pair;dsimp;omega
    have sw := @switch_step n (pair a a) (pair p p) c r (by simp [pair,OnBoard];omega)
      (by simp [KAdj,pair,Prod.ext_iff,abs_le];omega) back
    have bx : rear (pair p p) r c := by unfold rear pair;dsimp;omega
    have bm := (@replies n (pair p p) r c ((r:ℤ)-2) ((c:ℤ)-1) bx).2
      ⟨by simp [OnBoard,n,dim];omega,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨r,c,by omega,Pre.turn (by convert pr using 1 <;> dsimp [p,A] <;> omega),?_⟩
    exact extend (orient seen) (swapWhite sw) bm

theorem first_open {m h : ℕ} (large : 10 ≤ m) (hh : h ≤ m) :
    ∃ c r, ((c=m+1 ∧ r=m+2) ∨ (c=m+2 ∧ r=m+1)) ∧
      Pre m (A m h) (m+2) c r (5+3*h) 0 0 ∧
      Seen (dim m h) (fw (A m h) 0) (fq m 0) (pair m m) (6+3*h)
        (pair (m+2) (m+2)) (pair c r) (turnB c r) ∧
      m+2=min c r+1 ∧ 10 < min c r ∧ (6+3*h)+(m+2+c+r)=target (dim m h) := by
  obtain ⟨c,r,shape,pr,seen⟩ := turns (by omega : 4 ≤ m) hh (5+3*h) (by omega)
  have v : A m h-(5+3*h)=m+2 := by unfold A;omega
  rw [v] at pr seen
  exact ⟨c,r,shape,pr,by convert seen using 1 <;> omega,by omega,by omega,by unfold target dim;omega⟩

theorem keeper {a c r : ℕ} (low : 3 ≤ min c r ∧ a=min c r+1) :
    (c ≤ r ∧ Skew.Keeper a a c r a (a-1)) ∨ (r < c ∧ Skew.Keeper a a c r (a-1) a) := by
  by_cases h : c ≤ r
  · left;refine ⟨h,?_⟩;simp [Skew.Keeper,Skew.skew,KAdj,Skew.king,Prod.ext_iff,abs_le];omega
  · right;refine ⟨by omega,?_⟩;simp [Skew.Keeper,Skew.skew,KAdj,Skew.king,Prod.ext_iff,abs_le];omega

#print axioms first_open

/-- One funded move beyond the cut, including the entire actual reply list.
The cost of this move is exactly the fall of the smaller king coordinate. -/
theorem three_exits {n a c r D : ℕ} (space : a < n ∧ c < n ∧ r < n)
    (pos : 3 ≤ min c r ∧ a=min c r+1) :
    ∃ I J : ℕ, ((c ≤ r ∧ I=a ∧ J=a-1) ∨ (r < c ∧ I=a-1 ∧ J=a)) ∧
      WMove n (pair a a) (pair c r) (turnB c r) (pair I J) (pair c r) ∧
      (∀ f g : ℤ, BMove n (pair I J) (pair c r) (turnB c r) (f,g) ↔
        (f=(c:ℤ)-1 ∧ g=(r:ℤ)-2) ∨ (f=(c:ℤ)-3 ∧ (g=(r:ℤ)-1 ∨ g=(r:ℤ)-2))) ∧
      1+(min I J+c+r+D)=a+c+r+D := by
  have pick : ∃ I J, ((c ≤ r ∧ I=a ∧ J=a-1) ∨ (r < c ∧ I=a-1 ∧ J=a)) ∧ Skew.Keeper a a c r I J := by
    rcases keeper pos with ⟨e,k⟩|⟨e,k⟩
    · exact ⟨a,a-1,Or.inl ⟨e,rfl,rfl⟩,k⟩
    · exact ⟨a-1,a,Or.inr ⟨e,rfl,rfl⟩,k⟩
  obtain ⟨I,J,choice,k⟩ := pick
  obtain ⟨_,_,_,adj,back⟩ := k
  have s : rear (pair I J) c r := by unfold rear pair;dsimp;omega
  have sw : rear (pair J I) r c := by unfold rear pair;dsimp;omega
  refine ⟨I,J,choice,@switch_step n (pair a a) (pair I J) c r (by simp [pair,OnBoard];omega) adj s,?_,by omega⟩
  intro f g
  have hit := @replies n (pair J I) r c g f sw
  constructor
  · intro bm
    obtain ⟨_,sh⟩ := hit.1 (swapBlack bm)
    omega
  · intro v
    exact swapBlack (hit.2 ⟨by simp [OnBoard];omega,by omega⟩)
#print axioms three_exits

#print axioms keeper
#print axioms flight
#print axioms skew_handoff
end OMA.S_oeis_a225551.Upstream
