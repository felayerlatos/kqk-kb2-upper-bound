import SeamChase
import SeamStrip
import SeamRegression
namespace OMA.S_oeis_a225551.Seam
open KnightRun Upstream Delayed
open EdgeBridge (tr)
theorem stripVerified : Strip := by
  intro f h v l hf hh hv hl far g n fit
  have p:=@Edge.edgePost Edge.checked f h v l hf hh hv hl far g n fit
  simpa [tr] using p

/-- Local full-reply continuation in the Start callback's balance, both orientations. -/
theorem allSkews {n c r D : ℕ} (short : 11 ≤ min c r) (tall : 18 ≤ max c r)
    (apart : min c r+4 ≤ max c r) (board : 2*max c r+5 ≤ n) :
    let a:=min c r+1
    Win n (a+c+r+D) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  by_cases e : c ≤ r
  · have win:=@entry stripVerified n c r D (by omega) (by omega) (by omega) (by omega)
      ((c:ℤ)-2) ((r:ℤ)-1) (Or.inl ⟨rfl,rfl⟩)
    convert win using 1 <;> simp [pair,turnB,Prod.ext_iff] <;> omega
  · have win:=@entry stripVerified n r c D (by omega) (by omega) (by omega) (by omega)
      ((r:ℤ)-1) ((c:ℤ)-2) (Or.inr ⟨rfl,rfl⟩)
    convert swapWin win using 1 <;> simp [pair,turnB,Prod.ext_iff] <;> omega

/-- Uniform upper bound for this specified Start family, with no frontier premise. -/
theorem originalFamily {m h : ℕ} (size : 1 ≤ m) (height : h ≤ m) :
    Start (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m) ∧
    Win (dim m h) (target (dim m h)) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m) := by
  refine ⟨(Upstream.original size height).1,SkewPursuit.remaining size height ?_⟩
  intro a c r K U D path seen stop costly high gap _ account
  have wi:=widths path
  have p:=@allSkews (dim m h) c r D (by omega) high gap (by unfold dim;omega)
  dsimp only at p;rw [← stop] at p;exact p

/-- A selected legal history to the first formerly open cut and a forced
continuation from it. The bank is the original n-board target minus elapsed time. -/
theorem fourthPaid {m h : ℕ} (size : 16 ≤ m) (height : h ≤ m) :
    ∃ c r, min c r=m-2 ∧ max c r=m+2 ∧
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (12+3*h) (pair (m-1) (m-1)) (pair c r) (turnB c r) ∧
      Win (dim m h) (3*m-1) (pair (m-1) (m-1)) (pair c r) (turnB c r) ∧
      (12+3*h)+(3*m-1)=target (dim m h) := by
  obtain ⟨c,r,geom,_,arr,_⟩ := @SkewPursuit.witness m h 0 3 height (by omega)
  have es : m+1-0-3=m-2 := by omega
  rw [es] at arr
  have ea : m-2+1=m-1 := by omega
  rw [ea] at arr
  have et : 1+(A m h-(m-1))+(0+3)=12+3*h := by unfold A;omega
  rw [et] at arr
  have p:=@allSkews (dim m h) c r 0 (by omega) (by omega) (by omega) (by unfold dim;omega)
  dsimp only at p
  rw [show min c r+1=m-1 by omega,show m-1+c+r+0=3*m-1 by omega] at p
  exact ⟨c,r,by omega,by omega,arr,p,by unfold target dim;omega⟩
#print axioms formerExit41
#print axioms allSkews
#print axioms originalFamily
#print axioms fourthPaid
end OMA.S_oeis_a225551.Seam