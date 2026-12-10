import RunLib
namespace OMA.S_oeis_a225551.DeepArrival.FileMirror
abbrev Point := ℤ × ℤ
def rot (n : ℕ) (p : Point) : Point := ((n:ℤ)-1-p.1,p.2)
@[simp] theorem twice (n : ℕ) (p : Point) : rot n (rot n p)=p := by ext <;> simp [rot]
@[simp] theorem rotEq {n : ℕ} {p q : Point} : rot n p = rot n q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (rot n) h,congrArg _⟩
@[simp] theorem board {n : ℕ} {p : Point} : OnBoard n (rot n p) ↔ OnBoard n p := by simp [OnBoard,rot];omega
@[simp] theorem adj {n : ℕ} {p q : Point} : KAdj (rot n p) (rot n q) ↔ KAdj p q := by
  change (rot n p ≠ rot n q ∧ _ ∧ _) ↔ (p ≠ q ∧ _ ∧ _)
  rw [show (rot n p ≠ rot n q) ↔ p ≠ q from not_congr rotEq]
  apply and_congr_right
  intro _
  simp only [rot,abs_le];omega
private theorem ray (n : ℕ) {blk : Point → Prop} {a b : Point} (h : Slide blk a b) :
    Slide (fun p => blk (rot n p)) (rot n a) (rot n b) := by
  obtain ⟨d,hd,k,hk,rfl,free⟩ := h
  have dir : (-d.1,d.2) ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨_,dir,k,hk,?_,?_⟩
  · ext <;> (simp [rot] <;> ring)
  · intro j lo hi
    convert free j lo hi using 2; ext <;> (simp [rot] <;> ring)
private theorem inverseEq {n : ℕ} {p q : Point} : rot n p=q ↔ p=rot n q := by
  constructor <;> intro h <;> simpa using congrArg (rot n) h
theorem attack {n : ℕ} {w q b : Point} (h : Attacked w q b) : Attacked (rot n w) (rot n q) (rot n b) := by
  simpa only [Attacked,Reach,inverseEq] using ray n (blk:=fun t => t=w) (a:=q) (b:=b) h
theorem white {n : ℕ} {w q b W Q : Point} (h : WMove n w q b W Q) :
    WMove n (rot n w) (rot n q) (rot n b) (rot n W) (rot n Q) := by
  simp only [WMove,rotEq,board,adj,ne_eq] at *
  rcases h with king|⟨eq,on,ne,nb,sl⟩
  · exact Or.inl king
  · exact Or.inr ⟨eq,on,ne,nb,by simpa only [Reach,inverseEq] using ray n sl⟩
theorem black {n : ℕ} {w q b z : Point} (h : BMove n w q b z) :
    BMove n (rot n w) (rot n q) (rot n b) (rot n z) := by
  simp only [BMove,board,adj,ne_eq,rotEq] at *
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.imp id (fun no yes => no (by simpa using attack (n:=n) yes))⟩
theorem rotateWin {n k : ℕ} {w q b : Point} (h : Win n k w q b) :
    Win n k (rot n w) (rot n q) (rot n b) := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨W,Q,legal,live,all⟩ := h
    refine ⟨_,_,white legal,live.imp attack (fun ⟨z,hz⟩ => ⟨_,black hz⟩),?_⟩
    intro z move
    obtain ⟨nc,win⟩ := all (rot n z) (by simpa using black move)
    exact ⟨fun eq => nc (by simpa using congrArg (rot n) eq),by simpa using ih win⟩
end OMA.S_oeis_a225551.DeepArrival.FileMirror
