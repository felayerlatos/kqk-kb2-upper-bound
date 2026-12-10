module
public import L12Low
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower12
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [N,tr,OnBoard,Edge,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))
local macro "km" : tactic => `(tactic| exact Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩)

/-- Ability to force a positive UNPAID PREFIX deficit, not checkmate.
    Both starts count actual turns from the same bank origin. -/
inductive PrefixLoss (s : ℕ) : ℕ → ℕ → P → P → P → Prop
  | hit {J Z W Q B} : 1≤unpaid s J Z W B → PrefixLoss s J Z W Q B
  | K {J Z w q b W} : WMove (N s) w q b W q →
      (∃ f, BMove (N s) W q b f) →
      (∀ f, BMove (N s) W q b f → f≠q) →
      (∀ f, BMove (N s) W q b f → PrefixLoss s (J+1) Z W q f) →
      PrefixLoss s J Z w q b
  | Q {J Z w q b Q} : WMove (N s) w q b w Q →
      (∃ f, BMove (N s) w Q b f) →
      (∀ f, BMove (N s) w Q b f → f≠Q) →
      (∀ f, BMove (N s) w Q b f → PrefixLoss s J (Z+1) w Q f) →
      PrefixLoss s J Z w q b

abbrev W27 (s : ℕ) := place s (2,7)

theorem highOnlyMove {s : ℕ} :
    WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (PQueen s) := by
  refine Or.inr ⟨rfl,by geo,by geo,by geo,(-1,0),by decide,3,by decide,by geo,?_⟩
  intro j lo hi
  rintro (e|e) <;> simp [tr,Prod.ext_iff] at e

theorem highOnlyReplies {s : ℕ} (f : P) :
    BMove (N s) (W0 s) (PQueen s) (B0 s) f ↔
      f=PLow s ∨ f=PHigh s ∨ f=place s (2,8) := by
  change BMove (N s) (tile (s,s) (3,6)) (tile (s,s) (1,5)) (tile (s,s) (1,7)) f ↔ _
  rw [realTileReplies]
  constructor
  · rintro ⟨a,mem,rfl,_⟩
    have h : (localReplies (3,6) (1,5) (1,7)).all
        (fun a => decide (a=(0,7) ∨ a=(0,8) ∨ a=(2,8)))=true := by decide
    simp only [List.all_eq_true,decide_eq_true_eq] at h
    rcases h a mem with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨(0,7),by decide,rfl,by geo⟩
    · exact ⟨(0,8),by decide,rfl,by geo⟩
    · exact ⟨(2,8),by decide,rfl,by geo⟩

private theorem noTake {s : ℕ} {W b f : P} (far : ¬KAdj b (PQueen s))
    (r : BMove (N s) W (PQueen s) b f) : f≠PQueen s := by
  intro e
  subst f
  exact far r.2.1

private theorem lossOr {s J : ℕ} {U b good f : P}
    (known : (localReplies U (1,5) b).all (fun a => decide (a=good ∨ trueDepth 9 a=(-1:ℤ)))=true)
    (z : pathDebt (4,4) U J=0)
    (r : BMove (N s) (place s U) (PQueen s) (place s b) f) :
    f=place s good ∨ 1≤unpaid s J 2 (place s U) f := by
  change BMove (N s) (tile (s,s) U) (tile (s,s) (1,5)) (tile (s,s) b) f at r
  obtain ⟨x,mem,rfl,_⟩ := realTileReplies.mp r
  simp only [List.all_eq_true,decide_eq_true_eq] at known
  rcases known x mem with rfl|g
  · exact Or.inl rfl
  · right
    change 1≤unpaid s J 2 (place s U) (place s x)
    unfold unpaid
    rw [translatedDepth,g,shiftedDebt,z]
    omega

/-- At [0,7], Black must climb to [0,8] to avoid paying at once.
    Even without a second queen, the geodesic king can force the
    next unpaid layer from this west initial choice. -/
theorem forcedWestLow {s : ℕ} (big : 2≤s) :
    PrefixLoss s 2 2 (W0 s) (PQueen s) (PLow s) := by
  apply PrefixLoss.K (W:=W27 s) (by km)
  · exact ⟨PHigh s,replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
  · intro f r; exact noTake (by geo) r
  intro f r
  rcases lossOr (J:=3) (U:=(2,7)) (b:=(0,7)) (good:=(0,8)) (by decide) (by decide) r with eq|h
  · subst f
    apply PrefixLoss.K (W:=C2W s) (by km)
    · exact ⟨PLow s,replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
    · intro f r; exact noTake (by geo) r
    intro f r
    rcases lossOr (J:=4) (U:=(2,8)) (b:=(0,8)) (good:=(0,7)) (by decide) (by decide) r with eq|h
    · subst f
      apply PrefixLoss.K (W:=PSplit s) (by km)
      · exact ⟨_,(paidBreachReplies (by omega) _).mpr (Or.inl rfl)⟩
      · intro f r; exact noTake (by geo) r
      intro f r
      apply PrefixLoss.hit
      have e := paidBreachExactDepth (by omega : 1≤s) r
      unfold unpaid
      change 1≤(s:ℤ)+2-trueDepth (N s) f-↑(2:ℕ)-pathDebt (center s) (PSplit s) 5
      rw [e,shiftedDebt,show pathDebt (4,4) (1,9) 5=0 by decide]
      omega
    · exact PrefixLoss.hit h
  · exact PrefixLoss.hit h

/-- Starting on the other west seat delays the problem, but does not
    cure it. The protected lower11 queen fork is now entered on an
    actual depth-preserving reply, or the loss occurred even earlier. -/
theorem forcedWestHigh {s : ℕ} (big : 2≤s) :
    PrefixLoss s 2 2 (W0 s) (PQueen s) (PHigh s) := by
  apply PrefixLoss.K (W:=W27 s) (by km)
  · exact ⟨PLow s,replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
  · intro f r; exact noTake (by geo) r
  intro f r
  rcases lossOr (J:=3) (U:=(2,7)) (b:=(0,8)) (good:=(0,7)) (by decide) (by decide) r with eq|h
  · subst f
    apply PrefixLoss.K (W:=C2W s) (by km)
    · exact ⟨PHigh s,replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
    · intro f r; exact noTake (by geo) r
    intro f r
    rcases lossOr (J:=4) (U:=(2,8)) (b:=(0,7)) (good:=(0,8)) (by decide) (by decide) r with eq|h
    · subst f
      apply PrefixLoss.Q (Q:=CQ s) (protectedQueen big)
      · exact ⟨_,(protectedReplies big _).mpr (Or.inl rfl)⟩
      · intro f r
        rcases (protectedReplies big f).mp r with rfl|rfl <;> geo
      intro f r
      rcases (protectedReplies big f).mp r with rfl|rfl
      · obtain ⟨mv,uc⟩ := protectedLow big
        apply PrefixLoss.K mv
        · exact ⟨place s (-2,8),replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
        · intro f r e;subst f;have a:=r.2.1;simp [KAdj,tr,abs_le] at a <;> omega
        · intro f r
          exact PrefixLoss.hit (by rw [uc f r])
      · obtain ⟨mv,uc⟩ := protectedHighWait big
        apply PrefixLoss.K mv
        · exact ⟨CL s,replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
        · intro f r e;subst f;have a:=r.2.1;simp [KAdj,tr,abs_le] at a <;> omega
        intro f r
        rcases uc f r with rfl|h
        · obtain ⟨m,cc⟩ := protectedDelayed big
          apply PrefixLoss.K m
          · exact ⟨place s (-2,8),replyOffRay (by geo) (by geo) (by geo) (by geo)⟩
          · intro f r e;subst f;have a:=r.2.1;simp [KAdj,tr,abs_le] at a <;> omega
          · intro f r
            exact PrefixLoss.hit (by rw [cc f r])
        · exact PrefixLoss.hit (by rw [h])
    · exact PrefixLoss.hit h
  · exact PrefixLoss.hit h

/-- In this real first-queen family the EAST seat is the only
    candidate not already excluded by a forcing prefix. -/
theorem westExclusion {s : ℕ} {f : P} (big : 2≤s)
    (r : BMove (N s) (W0 s) (PQueen s) (B0 s) f)
    (notEast : f≠place s (2,8)) :
    PrefixLoss s 2 2 (W0 s) (PQueen s) f := by
  rcases (highOnlyReplies f).mp r with rfl|rfl|eq
  · exact forcedWestLow big
  · exact forcedWestHigh big
  · exact (notEast eq).elim

#print axioms highOnlyReplies
#print axioms forcedWestLow
#print axioms forcedWestHigh
#print axioms westExclusion
end OMA.S_oeis_a225551.SolLower12
