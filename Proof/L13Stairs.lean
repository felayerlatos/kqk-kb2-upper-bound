module
public import L13Pace
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Inner (d : ℤ) (p : P) : Prop := d≤p.1 ∧ p.1≤8-d ∧ d≤p.2 ∧ p.2≤8-d

theorem innerDepth {s : ℕ} {d : ℤ} {a : P} (h : Inner d a) :
    Edge (N s) ((s:ℤ)+d) (place s a) := by
  simp [Inner,Edge,N,tr] at h ⊢
  omega

theorem placeAdj {s : ℕ} {a b : P} (h : KAdj a b) : KAdj (place s a) (place s b) := by
  simp [KAdj,tr,abs_le,Prod.ext_iff] at h ⊢
  omega

theorem replyRelative {s : ℕ} {d : ℤ} {W p b f : P} (big : 0≤(s:ℤ)+d)
    (ed : Inner d f) (adj : KAdj b f) (away : Apart W (place s f))
    (off : ¬DefenseLine p f) : BMove (N s) W (place s p) (place s b) (place s f) := by
  have on := innerDepth (s:=s) ed
  refine replyOffRay ?_ (placeAdj adj) away (liftOff off)
  unfold Edge at on
  unfold OnBoard
  omega

theorem liveDepth {s : ℕ} {d : ℤ} {p : P} (lo : -1≤d) (ed : Inner d p) :
    Edge (N s) ((s:ℤ)-1) (place s p) := by
  simp [Inner,Edge,tr,N] at ed ⊢
  omega

theorem freeNotQueen {s : ℕ} {p a : P} (off : ¬DefenseLine p a) :
    place s a≠place s p := by
  intro e
  have eq := placeEq.mp e
  subst a
  exact off (Or.inl rfl)

theorem relativeRear {s j : ℕ} {d H : ℤ} {W p b a : P}
    (pace : Pace s j W) (dl : -1≤d) (dh : d≤3) (floor : 0≤(s:ℤ)+d)
    (bD : Inner d b) (aD : Inner d a) (bY : b.2≤H) (aY : a.2≤H)
    (gap : (s:ℤ)+H+2≤W.2) (adj : KAdj b a)
    (bO : ¬DefenseLine p b) (aO : ¬DefenseLine p a) :
    SeatReady s j W (place s p) (place s b) := by
  exact finishRow pace (C:= -1-d) (m:=(s:ℤ)+d) (by omega) floor
    (by unfold N;omega) (by omega) gap (innerDepth bD) (innerDepth aD)
    (by simp [tr];omega) (by simp [tr];omega) (placeAdj adj) (liftOff bO) (liftOff aO)

/-- A short common descent. The only White-file information needed
    is the first geodesic king cannot land on [2,7]. The second
    zero-debt king is then answered using row separation alone. -/
def Stair (p b c d a : P) : Prop :=
  (b=(1,7) ∨ b=(1,8)) ∧ c.1≤1 ∧ d.2≤6 ∧ a.2≤6 ∧
  Inner 0 b ∧ Inner 0 c ∧ Inner 0 d ∧ Inner 0 a ∧
  KAdj (2,8) b ∧ KAdj b c ∧ KAdj c d ∧ KAdj d a ∧
  ¬DefenseLine p b ∧ ¬DefenseLine p c ∧ ¬DefenseLine p d ∧ ¬DefenseLine p a

theorem stairsWalk {s : ℕ} {p b c d a : P} (h : Stair p b c d a) :
    BMove (N s) (W0 s) (place s p) (DN s) (place s b) ∧
    Walkway s 4 2 (W0 s) (place s p) (place s b) := by
  obtain ⟨init,cX,dY,aY,bD,cD,dD,aD,k0,k1,k2,k3,bO,cO,dO,aO⟩:=h
  refine ⟨replyRelative (d:=0) (by omega) bD k0 ?_ bO,?_⟩
  · rcases init with rfl|rfl <;> simp [Apart,tr] <;> omega
  · right
    refine ⟨bankPace s,liveDepth (by omega) bD,freeNotQueen bO,?_⟩
    intro U move pace
    have right : (s:ℤ)+3≤U.1 := by
      have no := (sameQueenKing move).2.2
      have side := pace.1
      have y : U.2=(s:ℤ)+7 := by have y0 := pace.2.2; omega
      rcases init with rfl|rfl <;>
        simp [KAdj,tr,Prod.ext_iff,abs_le,y] at no <;> omega
    refine ⟨place s c,replyRelative (d:=0) (by omega) cD k1 ?_ cO,Or.inr (Or.inr ?_)⟩
    · unfold Apart
      simp [tr]
      omega
    · refine ⟨pace,liveDepth (by omega) cD,freeNotQueen cO,?_⟩
      intro V _ next
      have y : V.2=(s:ℤ)+8 := by have y0 := next.2.2; omega
      refine ⟨place s d,replyRelative (d:=0) (by omega) dD k2 ?_ dO,
        Or.inr (walkwayRear ?_)⟩
      · unfold Apart
        simp [tr]
        omega
      · exact relativeRear (H:=6) next (by omega) (by omega) (by omega)
          dD aD dY aY (by omega) k3 dO aO

theorem sixStairs {s : ℕ} {p : P}
    (h : p=(3,5) ∨ p=(6,5) ∨ p=(3,3) ∨ p=(-2,8) ∨ p=(4,8) ∨ p=(0,5)) :
    ∃ f, BMove (N s) (W0 s) (place s p) (DN s) f ∧ Walkway s 4 2 (W0 s) (place s p) f := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,stairsWalk (b:=(1,8)) (c:=(0,7)) (d:=(0,6)) (a:=(1,6))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩
  · exact ⟨_,stairsWalk (b:=(1,8)) (c:=(0,7)) (d:=(0,6)) (a:=(1,6))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩
  · exact ⟨_,stairsWalk (b:=(1,7)) (c:=(0,7)) (d:=(1,6)) (a:=(0,5))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩
  · exact ⟨_,stairsWalk (b:=(1,7)) (c:=(0,7)) (d:=(1,6)) (a:=(0,5))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩
  · exact ⟨_,stairsWalk (b:=(1,7)) (c:=(0,6)) (d:=(0,5)) (a:=(0,6))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩
  · exact ⟨_,stairsWalk (b:=(1,8)) (c:=(1,7)) (d:=(2,6)) (a:=(3,6))
      (by unfold Stair Inner DefenseLine KAdj; decide)⟩

#print axioms replyRelative
#print axioms stairsWalk
#print axioms sixStairs
end OMA.S_oeis_a225551.SolLower13
