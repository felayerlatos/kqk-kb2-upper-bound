module
public import SolRules
@[expose] public section
namespace OMA.S_oeis_a225551.SolHandoff
open KnightRun Shared EvenWindow DeepArrival
open EdgeBridge (After)
set_option maxHeartbeats 75000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem liftAfter {n k l : ℕ} {w q b : ℤ × ℤ} (p : After n k w q b)
    (le : k ≤ l) : After n l w q b :=
  ⟨p.1, fun z m => ⟨(p.2 z m).1, liftBudget (p.2 z m).2 le⟩⟩

/-- From a knight-offset setup, at this distance the fixed supporting king
does not hide a queen ray or suppress any of the three candidate replies. -/
theorem westReplies {n : ℕ} {u v f g : ℤ}
    (room : 3 ≤ u ∧ 5 ≤ v ∧ u<n ∧ v<n ∧ (9≤u ∨ 8≤v)) :
    BMove n (4,4) (u,v) (u-2,v-1) (f,g) ↔ SouthTurn.Replies u v (f,g) := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    simp [OnBoard] at on
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(u,v) := by simp [Prod.ext_iff];omega
    have off : ¬DefenseLine (u,v) (f,g) := fun L =>
      (safe.resolve_left ne) (centre_attack_leftBelow L ne (by dsimp;omega))
    simp [SouthTurn.Replies,Prod.ext_iff]
    simp [DefenseLine] at off
    omega
  · rintro (p|p|p) <;> simp only [Prod.mk.injEq] at p <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

private theorem westCopy {n : ℕ} {u v f g : ℤ}
    (p : SouthTurn.Replies u v (f,g)) (room : 0≤f ∧ 4≤g ∧ f+2<n ∧ g+1<n) :
    WMove n (4,4) (u,v) (f,g) (4,4) (f+2,g+1) := by
  simp only [SouthTurn.Replies,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],?_⟩
  · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  · exact ⟨(1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  · exact ⟨(-1,0),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩

def Strip (u x y : ℤ) := 0 ≤ x ∧ x < u ∧ 0 ≤ y ∧ y<5 ∧ u-x≠5-y

/-- One supporting king tempo inside the real southern strip. Before moving,
the king is at (i-1,h+1); all children stay below the roof. -/
private theorem floorStep {n k : ℕ} {u x y i h : ℤ}
    (room : 13 ≤ u ∧ u<n ∧ (i=5 ∨ i=6) ∧ (h=2 ∨ h=3))
    (here_ : u-4≤x ∧ 2≤y) (cell : Strip u x y)
    (tail : ∀ f g, x-1≤f → y-1≤g → Strip u f g → Win n k (i,h) (u,5) (f,g)) :
    Win n (k+1) (i-1,h+1) (u,5) (x,y) := by
  have cb:=cell
  unfold Strip at cb
  have mv : WMove n (i-1,h+1) (u,5) (x,y) (i,h) (u,5) := by
    left;simp [OnBoard,KAdj,Prod.ext_iff,abs_le];omega
  have live : BMove n (i,h) (u,5) (x,y) (x-1,y-1) := by
    exact ⟨by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
      by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩
  refine ⟨_,_,mv,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ ⟨on,adj,_,_,safe⟩
  simp [OnBoard] at on
  simp [KAdj,Prod.ext_iff,abs_le] at adj
  have ne : (f,g)≠(u,5) := by simp [Prod.ext_iff];omega
  have off : ¬DefenseLine (u,5) (f,g) := fun L =>
    (safe.resolve_left ne) (centre_attack_leftBelow L ne (by dsimp;omega))
  simp [DefenseLine] at off
  exact ⟨ne,tail f g (by omega) (by omega) (by unfold Strip;omega)⟩

def FinalChase (n : ℕ) : Prop :=
  ∀ {u x y : ℤ}, (13≤u ∧ u≤(n:ℤ)-2) → u-5≤x → Strip u x y →
    Win n (u-4).toNat (6,2) (u,5) (x,y)

/-- On row five the king, not the queen, spends the next two white tempi.
Those two steps bring it to (6,2), from which the old low-roof chase applies.
The resulting bill is u-2, one less than the d4 roof. -/
theorem floorFive {n : ℕ} (walk : FinalChase n) (u : ℤ) (room : 13≤u ∧ u≤(n:ℤ)-2) :
    After n (u-2).toNat (4,4) (u,5) (u-2,4) := by
  let k := (u-4).toNat
  have spec := fun f g => @westReplies n u 5 f g (by omega)
  refine ⟨Or.inr ⟨_,(spec (u-3) 3).2 (Or.inl rfl)⟩,?_⟩
  rintro ⟨x,y⟩ bm
  have p:=(spec x y).1 bm
  simp [SouthTurn.Replies,Prod.ext_iff] at p
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  have first := @floorStep n (k+1) u x y 5 3 (by omega) (by omega) (by unfold Strip;omega)
  have bill : (u-2).toNat=k+1+1 := by dsimp [k];omega
  rw [bill]
  apply first
  intro f g fx gy inside
  have next := @floorStep n k u f g 6 2 (by omega) (by omega) inside
  apply next
  intro F G Fx Gy q
  exact walk room (by omega) q

private theorem leftFinish {n k : ℕ} {v g : ℤ}
    (room : 8≤v ∧ v+2<n ∧ 0≤g ∧ g≤v-1)
    (time : v-4 ≤ (k:ℤ) ∧ 4 ≤ k) :
    Win n (k+1) (4,4) (3,v) (0,g) := by
  have w := EdgeDeadline.variableEdge (n:=n) (k:=k) (i:=4) (h:=4) (u:=v) (r:=3) (x:=g)
    (by omega) (Or.inr rfl) (by omega) (by intro f ef;constructor <;> intro <;> omega)
  simpa using swapWin w

/-- 2*v+u is the physical southwest copy potential. Each copied queen move
decreases it by one (west/southeast) or by three (southwest). Start the
corner table exactly where that potential can first fall to ≤25. -/
theorem westDescent {n : ℕ} (walk : FinalChase n)
    (corner : ∀ {c r : ℤ}, (3 ≤ c ∧ 6 ≤ r ∧ 23 ≤ c+2*r ∧ c+2*r ≤ 25) →
      After n (c+2*r-12).toNat (4,4) (c,r) (c-2,r-1))
    (k : ℕ) (u v : ℤ)
    (space : 3≤u ∧ 5≤v ∧ v+2<n ∧ u+v≤(n:ℤ)+3)
    (lower : 23≤u+2*v) (clock : u+2*v-12 ≤ (k:ℤ)) :
    After n k (4,4) (u,v) (u-2,v-1) := by
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    by_cases roof : v=5
    · subst v
      exact liftAfter (floorFive walk u (by omega)) (by omega)
    by_cases ring : u+2*v≤25
    · exact liftAfter (corner (by omega)) (by omega)
    have fit : 9≤u ∨ 8≤v := by omega
    have spec := fun f g => @westReplies n u v f g (by omega)
    refine ⟨Or.inr ⟨_,(spec (u-3) (v-2)).2 (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have p := (spec f g).1 bm
    have form := p
    simp [SouthTurn.Replies,Prod.ext_iff] at form
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    by_cases edge : f=0
    · have eql : u=3 := by omega
      subst u;subst f
      exact leftFinish (by omega) (by omega)
    have mv := westCopy (n:=n) p (by omega)
    have go := ih (f+2) (g+1) (by omega) (by omega) (by omega)
    refine ⟨_,_,mv,?_⟩
    change After n k (4,4) (f+2,g+1) (f,g)
    simpa only [add_sub_cancel_right] using go

#print axioms westReplies
#print axioms floorFive
#print axioms westDescent
end OMA.S_oeis_a225551.SolHandoff
