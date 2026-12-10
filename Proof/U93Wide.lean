import U92Belt

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun Shared SolLower45 SolUpper91 SolUpper92
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4500000

/-- The resource equation does not need the old v≤13 cap.
Only the physical board and the far separation matter. -/
def WideBank93 (n k : ℕ) (a : Belt92) : Prop :=
  a.fit n ∧ a.cost+10≤(k:ℤ)

local macro "wide93" : tactic =>
  `(tactic| (simp [Belt92.w,Belt92.q,Belt92.b,Belt92.D,Belt92.cost,Belt92.cross,
    Belt92.copy,Belt92.fit,WideBank93,Copy92,BayRoom92,OnBoard,KAdj,abs_le,Prod.ext_iff,
    DefenseLine] at * <;> omega))

theorem wideCross93 {n k : ℕ} {a : Belt92} (bank : WideBank93 n (k+1) a) (far : 8≤a.D)
    (notEdge : a.cross.b.2≠0) :
    WMove n a.w a.q a.cross.b a.cross.w a.cross.q ∧ WideBank93 n k a.cross ∧
      a.cross.cost+1=a.cost := by
  rcases a with ⟨i,x,v,m⟩
  cases m
  all_goals
    refine ⟨Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> wide93

theorem wideSlide93 {n k : ℕ} {a : Belt92} {d e : ℤ}
    (bank : WideBank93 n (k+1) a) (far : 8≤a.D)
    (way : Copy92 a d e) (notEdge : (a.copy d e).b.2≠0) :
    WMove n a.w a.q (a.copy d e).b (a.copy d e).w (a.copy d e).q ∧
      WideBank93 n k (a.copy d e) ∧ (a.copy d e).cost+d+e=a.cost := by
  have c := copyCoords92 way
  refine ⟨Or.inr ⟨rfl,?_,?_,?_,?_⟩,?_,?_⟩
  · wide93
  · wide93
  · rcases a with ⟨i,x,v,m⟩
    cases m <;> wide93
  · refine ⟨(d,-e),?_,1,by decide,?_,?_⟩
    · rcases c with ⟨rfl|rfl,rfl|rfl,h⟩
      · omega
      · decide
      · decide
      · decide
    · wide93
    · intro j _ _
      omega
  · rcases a with ⟨i,x,v,m⟩
    cases m <;> wide93
  · wide93

theorem wideSouth93 {n k : ℕ} {a : Belt92} {f : P45} (bank : WideBank93 n k a)
    (rep : BMove n a.w a.q a.b f) (edge : f.2=0) : Win n k a.w a.q f := by
  have low : a.v≤3 := by
    have way := (beltReplies92 bank.1).1 rep
    rcases a with ⟨i,x,v,m⟩
    rcases way with ⟨_,eq|⟨d,e,use,eq⟩⟩ <;> cases m <;> wide93
  exact beltSouth92 ⟨bank.1,by omega,bank.2⟩ rep edge

theorem wideNext93 {n k : ℕ} {L R : ℤ} {a : Belt92} {f : P45}
    (bank : WideBank93 n (k+1) a) (room : BayRoom92 n L R a) (far : 8≤a.D)
    (rep : BMove n a.w a.q a.b f) :
    f≠a.q ∧ (Win n (k+1) a.w a.q f ∨
      ∃ c,c.b=f ∧ WMove n a.w a.q f c.w c.q ∧ WideBank93 n k c ∧
        BayRoom92 n L R c ∧ c.cost+1≤a.cost ∧ c.v≤a.v ∧ a.D≤c.D+1) := by
  refine ⟨beltNoTake92 bank.1 rep,?_⟩
  by_cases edge : f.2=0
  · exact Or.inl (wideSouth93 bank rep edge)
  · right
    rcases (beltReplies92 bank.1).1 rep with ⟨_,atCross|⟨d,e,use,atCopy⟩⟩
    · subst f
      obtain ⟨wm,funded,dec⟩ := wideCross93 bank far edge
      exact ⟨a.cross,rfl,wm,funded,by wide93,le_of_eq dec,by wide93,by wide93⟩
    · subst f
      obtain ⟨wm,funded,eq⟩ := wideSlide93 bank far use edge
      have steps := copyCoords92 use
      exact ⟨a.copy d e,rfl,wm,funded,by wide93,by omega,by wide93,by wide93⟩

/-- Harvest the actual clock at any nondecreasing moving separation
cut. A Black turn can reduce D by at most one and cannot raise v,
so it cannot skip such a cut, even when v changes by a board-scale amount. -/
theorem movingCut93 {n k : ℕ} {L R roof reserve : ℤ} {a : Belt92} {cut : ℤ→ℤ}
    (monotone : ∀ {u v},u≤v → cut u≤cut v)
    (seven : ∀ v,7≤cut v) (bank : WideBank93 n k a) (room : BayRoom92 n L R a)
    (under : a.v≤roof) (spacing : cut a.v≤a.D) (extra : a.cost+reserve≤(k:ℤ))
    (finish : ∀ {j c},WideBank93 n j c → BayRoom92 n L R c → c.v≤roof →
      c.cost+reserve≤(j:ℤ) → c.D=cut c.v → After n j c.w c.q c.b) :
    After n k a.w a.q a.b := by
  induction k generalizing a with
  | zero => exfalso; wide93
  | succ k ih =>
    by_cases now : a.D=cut a.v
    · exact finish bank room under extra now
    · have far : 8≤a.D := by have h := seven a.v; omega
      refine ⟨Or.inr (beltLive92 bank.1),?_⟩
      intro f rep
      obtain ⟨nc,done|⟨c,where_,wm,budget,local_,lower,roof_,dist⟩⟩ :=
        wideNext93 bank room far rep
      · exact ⟨nc,done⟩
      · have nextDist : cut c.v≤c.D := by
          have h := monotone roof_
          omega
        have tail := ih budget local_ (roof_.trans under) nextDist (by omega)
        refine ⟨nc,c.w,c.q,wm,?_⟩
        change After n k c.w c.q f
        simpa only [where_] using tail

/-- A genuinely unbounded cut, not a new fixed roof. Its remaining
obligation is the stated receiver for this growing tangential gap. -/
theorem slopedCut93 {n k : ℕ} {L R : ℤ} {a : Belt92}
    (bank : WideBank93 n k a) (room : BayRoom92 n L R a)
    (dist : max 7 (a.v-5)≤a.D)
    (finish : ∀ {j c},WideBank93 n j c → BayRoom92 n L R c →
      c.D=max 7 (c.v-5) → After n j c.w c.q c.b) :
    After n k a.w a.q a.b := by
  refine movingCut93 (cut:=fun v=>max 7 (v-5)) (roof:=(n:ℤ)-1) (reserve:=10)
      ?_ ?_ bank room ?_ dist bank.2 ?_
  · intro u v le
    exact max_le_max (by rfl) (by omega)
  · intro v
    exact le_max_left _ _
  · have h := bank.1.2.2.2.2.2.1
    omega
  · intro _ _ pay inside _ _ hit
    exact finish pay inside hit

#print axioms wideNext93
#print axioms movingCut93
#print axioms slopedCut93
end OMA.S_oeis_a225551.SolUpper93
