module
public import R9Compact
@[expose] public section
namespace OMA.S_oeis_a225551.SolRim20
open KnightRun Shared
set_option linter.unnecessarySeqFocus false
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))

def covers (i h x y : ℤ) : Prop := i-1≤x ∧ x≤i+1 ∧ h-1≤y ∧ y≤h+1

private def ExitPlan (i h u v x y : ℤ) : Prop :=
  ∃ f g, KAdj (x,y) (f,g) ∧ ¬covers i h f g ∧
    ((f,g)=(u,v) ∨ ¬DefenseLine (u,v) (f,g))

private theorem horizontalExit {i h u x y : ℤ} (gap : ¬covers i h x y) (neq : u≠x) :
    ExitPlan i h u y x y := by
  by_cases adj : x-1≤u ∧ u≤x+1
  · let f : ℤ := if x<u then x-1 else x+1
    have e : f+u=2*x := by dsimp [f];split <;> omega
    have a (g : ℤ) (one : g=y-1 ∨ g=y+1) (notGuard : ¬covers i h f g) :
        ExitPlan i h u y x y := ⟨f,g,by geo,notGuard,Or.inr (by geo)⟩
    by_cases top : covers i h f (y-1)
    · by_cases bot : covers i h f (y+1)
      · have take : ¬covers i h u y := by
          intro protect
          unfold covers at top bot protect gap
          exact gap (by omega)
        exact ⟨u,y,by geo,take,Or.inl rfl⟩
      · exact a _ (Or.inr rfl) bot
    · exact a _ (Or.inl rfl) top
  · have a (g : ℤ) (one : g=y-1 ∨ g=y+1) (notGuard : ¬covers i h x g) :
        ExitPlan i h u y x y := ⟨x,g,by geo,notGuard,Or.inr (by geo)⟩
    by_cases top : covers i h x (y-1)
    · apply a _ (Or.inr rfl)
      intro bot
      unfold covers at top bot gap
      exact gap (by omega)
    · exact a _ (Or.inl rfl) top

private theorem diagonalExit {i h u v x y : ℤ} (gap : ¬covers i h x y)
    (_nx : u≠x) (ny : v≠y) (diag : u-x=v-y ∨ u-x=y-v) :
    ExitPlan i h u v x y := by
  let f : ℤ := if x<u then x-1 else x+1
  let g : ℤ := if y<v then y-1 else y+1
  have fx : KAdj (x,y) (f,y) := by dsimp [f]; split <;> geo
  have gy : KAdj (x,y) (x,g) := by dsimp [g]; split <;> geo
  have l1 : ¬DefenseLine (u,v) (f,y) := by dsimp [f];split <;> geo
  have l2 : ¬DefenseLine (u,v) (x,g) := by dsimp [g];split <;> geo
  by_cases big : covers i h f y
  · have no : ¬covers i h x g := by
      intro a
      unfold covers at big gap a
      exact gap (by omega)
    exact ⟨x,g,gy,no,Or.inr l2⟩
  · exact ⟨f,y,fx,big,Or.inr l1⟩

private theorem escapePlan {i h u v x y : ℤ} (gap : ¬covers i h x y)
    (neq : (u,v)≠(x,y)) (line : DefenseLine (u,v) (x,y)) :
    ExitPlan i h u v x y := by
  by_cases horizontal : v=y
  · subst v
    exact horizontalExit gap (by intro e; exact neq (by rw [e]))
  by_cases vertical : u=x
  · subst u
    have gap' : ¬covers h i y x := by unfold covers at *;omega
    obtain ⟨G,F,adj,far,cap|clear⟩ := horizontalExit (u:=v) gap' horizontal
    · exact ⟨F,G,by simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega,
        by unfold covers at *;omega,Or.inl (by simp [Prod.ext_iff] at cap ⊢;omega)⟩
    · exact ⟨F,G,by simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega,
        by unfold covers at *;omega,Or.inr (by simp [DefenseLine] at clear ⊢;omega)⟩
  exact diagonalExit gap vertical horizontal (by simp [DefenseLine] at line;omega)

def depth (n k : ℕ) (b : ℤ×ℤ) : Prop :=
  (k:ℤ)≤b.1 ∧ b.1+(k:ℤ)<n ∧ (k:ℤ)≤b.2 ∧ b.2+(k:ℤ)<n

/-- On a square with eight real neighbors a checking queen cannot
    mate with only a king. Two off-ray neighbors suffice, except that
    a protected opposing pair in the adjacent orthogonal case leaves
    the queen open to capture. -/
theorem interiorCheckEscape {n : ℕ} {i h u v x y : ℤ}
    (_qb : OnBoard n (u,v)) (qn : (u,v)≠(x,y)) (gap : ¬covers i h x y)
    (room : depth n 1 (x,y)) (check : Attacked (i,h) (u,v) (x,y)) :
    ∃ z, BMove n (i,h) (u,v) (x,y) z := by
  have l : DefenseLine (u,v) (x,y) := by
    by_contra no
    exact centre_not_attacked no check
  obtain ⟨f,g,adj,out,good⟩ := escapePlan gap qn l
  have aa := adj
  simp [KAdj,abs_le,Prod.ext_iff] at aa
  unfold depth at room
  unfold covers at out
  have bd : OnBoard n (f,g) := by geo
  exact ⟨(f,g),bd,adj,by geo,by geo,good.imp id (fun a => centre_not_attacked a)⟩

/-- A white turn cannot both force a black neighbor step and deliver
    mate. If depth is at least k, there are not enough such steps. -/
theorem depthBlocked {n k : ℕ} {w q b : ℤ×ℤ} (on : OnBoard n q) (ne : q≠b)
    (sep : ¬covers w.1 w.2 b.1 b.2) (room : depth n k b) :
    ¬Win n k w q b := by
  induction k generalizing w q b with
  | zero => exact id
  | succ j ih =>
    rintro ⟨W,Q,wm,live,all⟩
    have G : OnBoard n Q ∧ Q≠b ∧ ¬covers W.1 W.2 b.1 b.2 := by
      rcases wm with ⟨rfl,_,_,_,ne',far⟩|⟨rfl,on',_,ne',_⟩
      · exact ⟨on,ne,by unfold covers; simp [KAdj,abs_le,Prod.ext_iff] at ne' far ⊢;omega⟩
      · exact ⟨on',ne',sep⟩
    have esc : ∃ z, BMove n W Q b z := by
      rcases live with chk|ok
      · rcases W with ⟨i,h⟩
        rcases Q with ⟨u,v⟩
        rcases b with ⟨x,y⟩
        exact interiorCheckEscape G.1 G.2.1 G.2.2 (by unfold depth at room ⊢;dsimp at *;omega) chk
      · exact ok
    obtain ⟨z,m⟩ := esc
    obtain ⟨noCap,tail⟩ := all z m
    have D : depth n j z := by
      have adj := m.2.1
      unfold depth at room ⊢
      simp [KAdj,abs_le] at adj
      omega
    have nextGap : ¬covers W.1 W.2 z.1 z.2 := by
      have d := m.2.2.1
      have f := m.2.2.2.1
      unfold covers
      simp [KAdj,abs_le,Prod.ext_iff] at d f
      omega
    exact (ih G.1 (Ne.symm noCap) nextGap D) tail

#print axioms interiorCheckEscape
#print axioms depthBlocked
end OMA.S_oeis_a225551.SolRim20
