module
public import L6Face
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower6
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,Apart,DefenseLine] <;> omega))

private theorem offReply {n : ℕ} {W q b f : P4} (on : OnBoard n f)
    (adj : KAdj b f) (sep : Apart W f) (off : ¬DefenseLine q f) : BMove n W q b f := by
  exact ⟨on,adj,by intro eq; rw [eq] at sep; unfold Apart at sep; omega,
    by intro a; simp [Apart,KAdj,abs_le] at a sep; omega,Or.inr (centre_not_attacked off)⟩

private theorem stepOnRay {q d : P4} {j l : ℕ} (dir : d∈dirs) (one : l=j+1) :
    KAdj (q.1+(j:ℤ)*d.1,q.2+(j:ℤ)*d.2) (q.1+(l:ℤ)*d.1,q.2+(l:ℤ)*d.2) := by
  have r : (l:ℤ)=(j:ℤ)+1 := by omega
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dir
  rcases dir with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [r,KAdj,abs_le,Prod.ext_iff]

private theorem horizontalUnmask {n : ℕ} {w W q b : P4} (hn : 2≤n)
    (bon : OnBoard n b) (ky : KAdj w W) (apart : Apart W b)
    (sameQ : q.2=b.2) (sameW : w.2=b.2) (farQ : q.1+3≤b.1 ∨ b.1+3≤q.1) :
    ∃ f, BMove n W q b f := by
  have ud := ky
  simp [KAdj,abs_le,sameW] at ud
  have across : W.1+2≤b.1 ∨ b.1+2≤W.1 := by unfold Apart at apart; omega
  let dy : ℤ := if b.2+1<n then 1 else -1
  have fit : (dy=1 ∨ dy= -1) ∧ 0≤b.2+dy ∧ b.2+dy<n := by
    unfold dy
    unfold OnBoard at bon
    split <;> omega
  refine ⟨(b.1,b.2+dy), offReply ?_ ?_ ?_ ?_⟩
  · unfold OnBoard at bon
    geo
  · geo
  · geo
  · geo

private theorem verticalUnmask {n : ℕ} {w W q b : P4} (hn : 2≤n)
    (bon : OnBoard n b) (ky : KAdj w W) (apart : Apart W b)
    (sameQ : q.1=b.1) (sameW : w.1=b.1) (farQ : q.2+3≤b.2 ∨ b.2+3≤q.2) :
    ∃ f, BMove n W q b f := by
  have ob : OnBoard n b.swap := ⟨bon.2.2.1,bon.2.2.2,bon.1,bon.2.1⟩
  have sep : Apart W.swap b.swap := by simp [Apart] at apart ⊢; omega
  obtain ⟨f,r⟩ := horizontalUnmask (q:=q.swap) hn ob ((transAdj w W).2 ky) sep sameQ sameW farQ
  exact ⟨f.swap,transBlack r⟩

private theorem diagonalUnmask {n : ℕ} {W q b : P4} {dx dy l : ℤ} (bon : OnBoard n b)
    (qon : OnBoard n q) (far : Apart W b) (ld : 2≤l)
    (hx : dx=1 ∨ dx= -1) (hy : dy=1 ∨ dy= -1)
    (qx : q.1=b.1+l*dx) (qy : q.2=b.2+l*dy) :
    ∃ f, BMove n W q b f := by
  let X : P4 := (b.1+dx,b.2)
  let Y : P4 := (b.1,b.2+dy)
  unfold OnBoard at bon qon
  have ox : OnBoard n X := by
    rcases hx with rfl|rfl <;> simp at qx <;> unfold X <;> geo
  have oy : OnBoard n Y := by
    rcases hy with rfl|rfl <;> simp at qy <;> unfold Y <;> geo
  have sx : KAdj b X := by unfold X; geo
  have sy : KAdj b Y := by unfold Y; geo
  have lx : ¬DefenseLine q X := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp at qx qy <;> unfold X <;> geo
  have ly : ¬DefenseLine q Y := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp at qx qy <;> unfold Y <;> geo
  by_cases side : W.2+2≤b.2 ∨ b.2+2≤W.2
  · exact ⟨X,offReply ox sx (by unfold X; geo) lx⟩
  · exact ⟨Y,offReply oy sy (by unfold Y; unfold Apart at far; geo) ly⟩

/-- An uncovered check originates at least three squares down its ray:
    the old king strictly between and initially not adjacent to Black.
    Orthogonal checks leave a transverse step, and diagonal ones have
    two orthogonal candidates toward the checking queen. -/
theorem kingUncoverEscape {n : ℕ} {w W q b : P4} (hn : 2≤n) (st : Start n w q b)
    (king : KAdj w W) (sep : Apart W b) (check : Attacked W q b) :
    ∃ f, BMove n W q b f := by
  obtain ⟨_,qon,bon,_,_,_,oldSafe,oldCheck⟩ := st
  obtain ⟨d,dd,l,len,loc,_⟩ := check
  have block : ∃ j : ℕ, 1≤j ∧ j<l ∧ (q.1+(j:ℤ)*d.1,q.2+(j:ℤ)*d.2)=w := by
    by_contra h
    exact oldCheck ⟨d,dd,l,len,loc,fun j j1 jl eq => h ⟨j,j1,jl,eq⟩⟩
  obtain ⟨j,j1,jl,wloc⟩ := block
  have l3 : 3≤l := by
    by_contra h
    have one : l=j+1 := by omega
    apply oldSafe
    rw [←wloc,loc]
    exact stepOnRay dd one
  have bx := congrArg Prod.fst loc
  have by0 := congrArg Prod.snd loc
  have wx := congrArg Prod.fst wloc
  have wy := congrArg Prod.snd wloc
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at bx by0 wx wy
  · exact horizontalUnmask hn bon king sep (by omega) (by omega) (by omega)
  · exact horizontalUnmask hn bon king sep (by omega) (by omega) (by omega)
  · exact verticalUnmask hn bon king sep (by omega) (by omega) (by omega)
  · exact verticalUnmask hn bon king sep (by omega) (by omega) (by omega)
  · exact diagonalUnmask bon qon sep (l:=(l:ℤ)) (dx:= -1) (dy:= -1)
      (by omega) (by decide) (by decide) (by omega) (by omega)
  · exact diagonalUnmask bon qon sep (l:=(l:ℤ)) (dx:= -1) (dy:=1)
      (by omega) (by decide) (by decide) (by omega) (by omega)
  · exact diagonalUnmask bon qon sep (l:=(l:ℤ)) (dx:=1) (dy:= -1)
      (by omega) (by decide) (by decide) (by omega) (by omega)
  · exact diagonalUnmask bon qon sep (l:=(l:ℤ)) (dx:=1) (dy:=1)
      (by omega) (by decide) (by decide) (by omega) (by omega)

/-- Actual mate requires a queen move and two-square royal separation,
    without any pre-selected side of the board. -/
theorem realMateGeometry {n : ℕ} {w q b W Q : P4} (hn : 2≤n)
    (st : Start n w q b) (m : WMove n w q b W Q) (check : Attacked W Q b)
    (none : ¬∃ f, BMove n W Q b f) :
    W=w ∧ Q≠q ∧ spread W b≤2 := by
  have gap := realMateGap hn st.2.2.1 check none
  have apart := legalFar st m
  have orig := m
  rcases m with ⟨rfl,_,ka,_,_,_⟩|⟨eq,_⟩
  · exact (none (kingUncoverEscape hn st ka apart check)).elim
  · have ne : Q≠q := by rintro rfl; exact (sameQueenKing orig).1.1 eq.symm
    exact ⟨eq,ne,gap⟩

#print axioms kingUncoverEscape
#print axioms realMateGeometry
end OMA.S_oeis_a225551.SolLower6
