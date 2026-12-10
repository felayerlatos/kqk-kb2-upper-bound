import SideCut
import Skew
namespace OMA.S_oeis_a225551.Upstream
open KnightRun StraightTurn Delayed
open private restore from RunLib
open private swapWhite swapBlack from RunLib
open private sealEdge from Skew
open private join from Funded
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

def dim (m h : ℕ) := 2*m+2*h+9
def A (m h : ℕ) := m+7+3*h
def target (n : ℕ) := 2*n-3-n/2
def pair (a b : ℕ) : Sq := (a,b)
def bk (c r : ℕ) : Sq := ((c:ℤ)-1,(r:ℤ)-2)
def turnB (c r : ℕ) : Sq := ((c:ℤ)-2,(r:ℤ)-1)

def Seen (n : ℕ) (W Q B : Sq) (k : ℕ) (w q b : Sq) : Prop :=
  Line n k W Q B w q b ∨ Line n k W Q B w.swap q.swap b.swap

private theorem extend {n W Q B k w q b u v z} (s : Seen n W Q B k w q b)
    (m : WMove n w q b u v) (r : BMove n u v b z) : Seen n W Q B (k+1) u v z := by
  rcases s with l|l
  · exact Or.inl (join l (.step m r (.nil _ _ _)))
  · exact Or.inr (join l (.step (swapWhite m) (swapBlack r) (.nil _ _ _)))

private theorem orient {n W Q B k w q b} (s : Seen n W Q B k w q b) :
    Seen n W Q B k w.swap q.swap b.swap := s.symm

theorem widths {m A a c r K U D} (v : Pre m A a c r K U D) :
    min c r+D ≤ m+1 ∧ max c r+D ≤ m+2 := by
  induction v <;> omega

/-- The only outstanding black replies are recorded with a full path from
the original Start. cap bounds the excess of the short wall over saved moves. -/
def Frontier (n m a0 cap : ℕ) (W Q B : Sq) : Prop :=
  ∀ a c r K U D : ℕ, Pre m a0 a c r K U D →
    Seen n W Q B (1+K+U) (pair a a) (pair c r) (turnB c r) →
    3 ≤ c → 3 ≤ r → a=min c r+1 → D+10 < min c r → min c r ≤ D+cap →
    Win n (a+c+r+D) (pair a a) (pair c r) (turnB c r)

theorem tree {n m a0 cap : ℕ} {W Q B : Sq} (done : Frontier n m a0 cap W Q B)
    (k a c r K U D : ℕ) (w q : Sq) (path : Pre m a0 a c r K U D)
    (seen : Seen n W Q B (K+U) w q (bk c r))
    (geo : min c r < a ∧ 3 ≤ a ∧ a < n ∧ 1 ≤ c ∧ 3 ≤ r ∧ c+r+1 < n ∧ (16 < n ∨ min c r ≤ 4))
    (bill : k=1+a+c+r+D) (limit : min c r ≤ D+cap)
    (first : WMove n w q (bk c r) (pair a a) (pair c r)) :
    Win n k w q (bk c r) := by
  induction k generalizing a c r K U D w q with
  | zero => omega
  | succ k ih =>
    have rear0 : rear (pair a a) c r := by unfold rear pair;dsimp;omega
    have spec := fun f g => @replies n (pair a a) c r f g rear0
    have live := (spec ((c:ℤ)-1) ((r:ℤ)-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
    refine ⟨_,_,first,Or.inr ⟨_,live⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have s := extend seen first bm
    obtain ⟨on,opt⟩ := (spec f g).1 bm
    refine ⟨by simp [pair,Prod.ext_iff];omega,?_⟩
    rcases opt with ⟨rfl,rfl⟩|⟨side,rfl⟩
    · have c2 : 2 ≤ c := by simp [OnBoard] at on;omega
      by_cases rim : c=2
      · subst c
        have H := sealEdge (n:=n) (i:=a) (j:=a) (u:=r) (h:=2) (b:=(r:ℤ)-1)
          (by omega) (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
        exact liftBudget (swapWin H) (by unfold Skew.sealCost;split <;> omega)
      by_cases paid : min c r ≤ D+10
      · exact liftBudget (paid_turn (n:=n) (a:=a) (c:=c) (r:=r) (D:=D) (by omega) (by omega) paid) (by omega)
      by_cases stop : a=min c r+1
      · exact liftBudget (done a c r K U D path (by convert s using 1 <;> (try simp [turnB]) <;> omega) (by omega) (by omega) stop (by omega) limit) (by omega)
      let p:=a-1
      have z := @switch_step n (pair a a) (pair p p) c r (by simp [OnBoard,pair,p];omega)
        (by simp [KAdj,pair,p,abs_le,Prod.ext_iff];omega) (by unfold rear pair;dsimp [p];omega)
      have nxt : Pre m a0 p r c (K+1) U D := Pre.turn (by convert path using 1 <;> dsimp [p] <;> omega)
      have seen' : Seen n W Q B (K+1+U) (pair a a).swap (pair c r).swap (bk r c) := by
        convert orient s using 1 <;> (try simp [bk,Prod.ext_iff]) <;> omega
      exact swapWin (ih p r c (K+1) U D _ _ nxt seen' (by dsimp [p];omega) (by dsimp [p];omega)
        (by omega) (swapWhite z))
    · by_cases rim : r=3
      · subst r
        have H := sealEdge (n:=n) (i:=a) (j:=a) (u:=c) (h:=3) (b:=f)
          (by omega) (by omega) (Or.inr rfl) (by omega) (by omega) (by simp [OnBoard] at on;omega)
        exact liftBudget H (by unfold Skew.sealCost;split <;> omega)
      let C:=(f+1).toNat
      let R:=r-1
      have uval : (C:ℤ)=f+1 := by dsimp [C];simp [OnBoard] at on;omega
      have vval : (R:ℤ)=(r:ℤ)-1 := by dsimp [R];omega
      have mv := restore (n:=n) rear0 (by simp [OnBoard];omega : OnBoard n (f+1,(r:ℤ)-1)) side
      let d:=if C=c then D else D+1
      have both : (C=c ∧ d=D) ∨ (C+1=c ∧ d=D+1) := by dsimp [d];split <;> omega
      have nxt : Pre m a0 a C R K (U+1) d := by
        rcases both with ⟨u,dd⟩|⟨u,dd⟩
        · rw [dd,u];apply Pre.straight;convert path using 1 <;> dsimp [R] <;> omega
        · rw [dd];apply Pre.diagonal;convert path using 1 <;> dsimp [R] <;> omega
      have seen' : Seen n W Q B (K+(U+1)) (pair a a) (pair c r) (bk C R) := by
        convert s using 1 <;> (try simp [bk,pair,Prod.ext_iff]) <;> omega
      have leg : WMove n (pair a a) (pair c r) (bk C R) (pair a a) (pair C R) := by
        convert mv using 1 <;> (try simp [bk,pair,Prod.ext_iff]) <;> omega
      have nonneg : 0 ≤ f := by simp [OnBoard] at on;omega
      have H := ih a C R K (U+1) d _ _ nxt seen' (by omega) (by omega) (by omega) leg
      convert H using 1 <;> (try simp [bk,Prod.ext_iff]) <;> omega

theorem original {m h : ℕ} (large : 1 ≤ m) (height : h ≤ m) :
    let n:=dim m h
    let a:=A m h
    let W:=pair (a+1) (a+1)
    let Q:=pair (m+1) (m+2)
    let B:=pair m m
    Start n W Q B ∧ (Frontier n m a (m+1) W Q B → Win n (target n) W Q B) := by
  dsimp only
  have root := (family m h height (by omega)).1
  constructor
  · simpa [dim,A,pair] using root
  intro done
  let a:=A m h
  let n:=dim m h
  let W:=pair (a+1) (a+1)
  let Q:=pair (m+1) (m+2)
  let B:=pair m m
  have bs : bk (m+1) (m+2)=B := by simp [bk,B,pair,Prod.ext_iff] <;> omega
  have seen : Seen n W Q B (0+0) W Q (bk (m+1) (m+2)) := by rw [bs];exact Or.inl (.nil _ _ _)
  have mv : WMove n W Q (bk (m+1) (m+2)) (pair a a) Q := by
    rw [bs];left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [W,Q,B,pair,a,A,n,dim,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  have H := tree done (target n) a (m+1) (m+2) 0 0 0 W Q (.start) seen
    (by dsimp [n,dim,a,A];omega) (by dsimp [target,n,dim,a,A];omega) (by omega) mv
  simpa [bs] using H

theorem closed_small {m h : ℕ} (size : 1 ≤ m ∧ m ≤ 9) (height : h ≤ m) :
    let a:=A m h
    Win (dim m h) (target (dim m h)) (pair (a+1) (a+1)) (pair (m+1) (m+2)) (pair m m) := by
  apply (original size.1 height).2
  intro a c r K U D path _ _ _ _ unpaid _
  have := widths path
  omega

theorem accounts {m h a c r K U D : ℕ} (v : Pre m (A m h) a c r K U D) :
    (1+K+U)+(a+c+r+D)=target (dim m h) := by
  have I:=inventory v
  unfold A at I
  unfold target dim;omega

theorem earliest {m h a c r K U D : ℕ} (v : Pre m (A m h) a c r K U D) (stop : a=min c r+1) :
    6+3*h+U+D ≤ 1+K+U ∧ (1+K+U=6+3*h → U=0 ∧ D=0) := by
  have I:=inventory v
  have F:=widths v
  unfold A at I
  omega

/-- No callback is needed anywhere below this node. The two count-only
tests imply the geometric test for arbitrary interleavings of real replies. -/
theorem banked_any {m h a c r K U D : ℕ} {W Q B w q : Sq}
    (v : Pre m (A m h) a c r K U D)
    (seen : Seen (dim m h) W Q B (K+U) w q (bk c r))
    (geo : min c r < a ∧ 3 ≤ a ∧ a < dim m h ∧ 1 ≤ c ∧ 3 ≤ r ∧ c+r+1 < dim m h ∧ (16 < dim m h ∨ min c r ≤ 4))
    (covered : min c r ≤ D+10 ∨ m ≤ 2*D+9 ∨ 2*m ≤ U+3*D+18)
    (first : WMove (dim m h) w q (bk c r) (pair a a) (pair c r)) :
    Win (dim m h) (target (dim m h)-(K+U)) w q (bk c r) := by
  have F:=widths v
  have I:=inventory v
  have money:=accounts v
  have cut : Frontier (dim m h) m (A m h) 10 W Q B := by
    intro a c r K U D path seen cpos rpos stop high lim;omega
  exact tree cut _ a c r K U D w q v seen geo (by omega) (by omega) first

#print axioms banked_any
#print axioms original
#print axioms closed_small
#print axioms earliest
end OMA.S_oeis_a225551.Upstream
