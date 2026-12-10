import U98Root

namespace OMA.S_oeis_a225551.SolUpper98
open SolLower38 SolLower45 SolLower90 SolUpper94
set_option linter.unnecessarySeqFocus false

/-- A clock obstruction for the existing receiver, not a no-mate claim.
At the common (t,t) seat after five White moves, either re-arm at once
would require two more moves than its inherited certificate allows. -/
theorem immediateWestGap98 {m : Bool} {q : P45} (aim : anchor98 m q=(0,0)) :
    cost98 m q = -8 := by
  cases m <;> simp [anchor98,add45,Prod.ext_iff,cost98] at * <;> omega

theorem centerRearmTooDear98 {t : ℕ} (size : 4≤t) {m : Bool} {q : P45}
    (aim : anchor98 m q=(0,0)) :
    ¬ (3*(t:ℤ)+cost98 m q≤((3*t-10:ℕ):ℤ)) := by
  rw [immediateWestGap98 aim]
  omega

theorem centerShadowTooDear98 {t : ℕ} (size : 4≤t) (m : Bool) :
    ¬ (3*(t:ℤ)+cost98 m (2,1)≤((3*t-9:ℕ):ℤ)) := by
  cases m <;> simp [cost98] <;> omega

private theorem commonMount98 {t : ℕ} (big : 16≤t) {d e : ℤ}
    (near : -1≤d ∧ d≤1 ∧ -1≤e ∧ e≤1 ∧ d-e≠1) :
    WMove (board98 t) (1,1) (1,0) (at98 t (d,e)) (1,1) (at98 t (2,1)) := by
  right
  refine ⟨rfl,?_,?_,?_,(1,1),by decide,t+1,by omega,?_,?_⟩
  · simp [board98,at98,add45,OnBoard];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff];omega
  · simp [at98,add45,Prod.ext_iff] <;> omega
  · intro j lo hi stop
    simp [at98,add45,Prod.ext_iff] at stop
    omega

private theorem keepCommon98 {t : ℕ} (big : 16≤t) {s : ℤ} {b f : P45}
    (sk : 1≤s ∧ s<4) (box : box94 8 b)
    (ok : f∈menu98 (2,1) b) (safe : f≠(2,1)) :
    WMove (board98 t) (s,s) (at98 t (2,1)) (at98 t b) (s+1,s+1) (at98 t (2,1)) ∧
    BMove (board98 t) (s+1,s+1) (at98 t (2,1)) (at98 t b) (at98 t f) ∧
    at98 t f≠at98 t (2,1) :=
  ⟨king98 big sk (by decide) box,
    (menuCorrect98 big (by omega) (by decide) box).2 ok,fun h=>safe (shiftEq94.mp h)⟩

/-- Each of the two first replies can reach the same tight seat on a
legal selected path. The path does not quantify over every reply. -/
theorem commonSeatPaths98 {t : ℕ} (big : 16≤t) {d : P45}
    (entry : d=(-1,0) ∨ d=(1,-1)) :
    RootLine38 (board98 t) (1,1) (1,0) (at98 t d) 3 1 (4,4) (at98 t (2,1)) (at98 t (0,0)) ∧
    upperT90 (board98 t)-5=3*t-9 := by
  refine ⟨?_, by simp [upperT90,board98];omega⟩
  have launch {x y : ℤ} {f : P45}
      (near : -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 ∧ x-y≠1) (box : box94 8 (x,y))
      (ok : f∈menu98 (2,1) (x,y)) (no : f≠(2,1)) :
      RootLine38 (board98 t) (1,1) (1,0) (at98 t (x,y)) 0 1
        (1,1) (at98 t (2,1)) (at98 t f) := by
    refine .queen .nil (commonMount98 big near) ?_
      ((menuCorrect98 big (by decide) (by decide) box).2 ok) (fun h=>no (shiftEq94.mp h))
    simp [at98,add45,Prod.ext_iff];omega
  rcases entry with rfl|rfl
  · have a := launch (x:=-1) (y:=0) (f:=(-2,-1)) (by decide) (by decide) (by decide) (by decide)
    have b := keepCommon98 big (s:=1) (b:=(-2,-1)) (f:=(-2,-2)) (by decide) (by decide) (by decide) (by decide)
    have c := keepCommon98 big (s:=2) (b:=(-2,-2)) (f:=(-1,-1)) (by decide) (by decide) (by decide) (by decide)
    have e := keepCommon98 big (s:=3) (b:=(-1,-1)) (f:=(0,0)) (by decide) (by decide) (by decide) (by decide)
    exact ((a.king b.1 b.2.1 b.2.2).king c.1 c.2.1 c.2.2).king e.1 e.2.1 e.2.2
  · have a := launch (x:=1) (y:=-1) (f:=(0,-2)) (by decide) (by decide) (by decide) (by decide)
    have b := keepCommon98 big (s:=1) (b:=(0,-2)) (f:=(-1,-1)) (by decide) (by decide) (by decide) (by decide)
    have c := keepCommon98 big (s:=2) (b:=(-1,-1)) (f:=(-1,0)) (by decide) (by decide) (by decide) (by decide)
    have e := keepCommon98 big (s:=3) (b:=(-1,0)) (f:=(0,0)) (by decide) (by decide) (by decide) (by decide)
    exact ((a.king b.1 b.2.1 b.2.2).king c.1 c.2.1 c.2.2).king e.1 e.2.1 e.2.2

/-- One of the two actual on-time White moves in the small exact test
generalizes in legality. Of its four replies, the low diagonal already
connects to the old west gate without a spare tempo. -/
theorem centerCheckLow98 {t : ℕ} (big : 16≤t) :
    WMove (board98 t) (4,4) (at98 t (2,1)) (at98 t (0,0)) (4,4) (at98 t (2,0)) ∧
    (∀ f : P45, BMove (board98 t) (4,4) (at98 t (2,0)) (at98 t (0,0)) (at98 t f) ↔
      f∈[(0,1),(0,-1),(-1,1),(-1,-1)]) ∧
    Win (board98 t) (3*t-10) (4,4) (at98 t (2,0)) (at98 t (-1,-1)) := by
  refine ⟨queen98 big (by decide) (by decide) (by decide) (by decide),
    fun f => menuCorrect98 big (by decide) (by decide) (by decide),?_⟩
  have gate := westGate98 big false (2,0) (3*t-10) (by decide) (by decide)
    (by simp [cost98];omega)
  exact (gate.2 _ ((menuCorrect98 big (by decide) (by decide) (by decide)).2 (by decide))).2

#print axioms commonSeatPaths98
#print axioms centerCheckLow98
#print axioms immediateWestGap98
#print axioms centerRearmTooDear98
#print axioms centerShadowTooDear98
end OMA.S_oeis_a225551.SolUpper98
