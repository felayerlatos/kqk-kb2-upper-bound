module
public import L10Cross
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geoq" : tactic =>
  `(tactic| (simp [west,north,Frame4.transpose,Frame4.mirror,Frame4.chain,coreFrame,
    DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

def ShortWest (p : Pt) : Prop := ∃ y : ℤ, (y=5 ∨ y=6 ∨ y=7) ∧
    ¬DefenseLine p (0,y) ∧ ¬DefenseLine p (0,y+1)

private def tinyX : List ℤ := [-3,-2,-1,0,1,2,3]
private def tinyY : List ℤ := [2,3,4,5,6,7,8,9]
private def lineB (p a : Pt) : Bool :=
  decide (p.1=a.1 ∨ p.2=a.2 ∨ p.1-p.2=a.1-a.2 ∨ p.1+p.2=a.1+a.2)
private def shortB (p : Pt) : Bool :=
  ([5,6,7] : List ℤ).any (fun y => !lineB p (0,y) && !lineB p (0,y+1))

private theorem tinyCert :
    tinyX.all (fun x => tinyY.all (fun y =>
      !lineB (4,5) (x,y) || shortB (x,y) ||
        decide ((x,y)=(2,5) ∨ (x,y)=(-2,5) ∨ (x,y)=(2,7)
          ∨ (x,y)=(0,1) ∨ (x,y)=(0,5) ∨ (x,y)=(0,9))))=true := by decide

private theorem shortOrSix (p : Pt) (ray : DefenseLine (4,5) p) :
    ShortWest p ∨ p=(0,1) ∨ p=(2,5) ∨ p=(0,5) ∨ p=(-2,5) ∨ p=(2,7) ∨ p=(0,9) := by
  by_cases g : ShortWest p
  · exact Or.inl g
  · by_cases flat : p.1=0
    · simp [DefenseLine,Prod.ext_iff,flat] at ray ⊢
      omega
    · have obstacle (y : ℤ) (yr : y=5 ∨ y=6 ∨ y=7) :
          DefenseLine p (0,y) ∨ DefenseLine p (0,y+1) := by
        by_cases L : DefenseLine p (0,y)
        · exact Or.inl L
        · right
          by_contra R
          exact g ⟨y,yr,L,R⟩
      have a := obstacle 5 (Or.inl rfl)
      have c := obstacle 7 (Or.inr (Or.inr rfl))
      simp [DefenseLine,flat] at a c
      have smallX : -3≤p.1 ∧ p.1≤3 := by omega
      have smallY : 2≤p.2 ∧ p.2≤9 := by omega
      have inX : p.1∈tinyX := by simp [tinyX]; omega
      have inY : p.2∈tinyY := by simp [tinyY]; omega
      have data := tinyCert
      simp only [List.all_eq_true] at data
      have h := data p.1 inX p.2 inY
      simp only [lineB,shortB,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
        List.any_eq_true,decide_eq_true_eq,decide_eq_false_iff_not] at h
      rcases h with (off|short)|goal
      · exact (off ray).elim
      · left
        obtain ⟨y,mem,L,R⟩ := short
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        exact ⟨y,mem,by simpa [lineB,DefenseLine] using L,by simpa [lineB,DefenseLine] using R⟩
      · change p=(2,5) ∨ p=(-2,5) ∨ p=(2,7) ∨ p=(0,1) ∨ p=(0,5) ∨ p=(0,9) at goal
        rcases goal with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private theorem physicalQueenRay {s : ℕ} {p w b : Pt}
    (m : WMove (N s) w (Q0 s) b w (place s p)) :
    Reach (fun a => a=w ∨ a=b) (Q0 s) (place s p) := by
  rcases m with ⟨_,_,a,_⟩|⟨_,_,_,_,r⟩
  · exact (a.1 rfl).elim
  · exact r

private theorem onRay {s : ℕ} {p w b : Pt}
    (r : Reach (fun a => a=w ∨ a=b) (Q0 s) (place s p)) :
    DefenseLine (4,5) p := by
  obtain ⟨d,hd,k,_,eq,_⟩ := r
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [DefenseLine,tr,Prod.ext_iff] at eq ⊢ <;> omega

private theorem blockedNW {s : ℕ} {t : ℤ} (far : 2≤t)
    (r : Reach (fun a => a=W0 s ∨ a=B0 s) (Q0 s) (place s (4-t,5+t))) : False := by
  obtain ⟨d,hd,k,_,eq,clear⟩ := r
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tr,Prod.ext_iff] at eq <;> try omega
  apply clear 1 (by decide) (by omega)
  exact Or.inl (by simp [tr,Prod.ext_iff] <;> omega)

theorem queenRaySix {s : ℕ} {p w b : Pt}
    (m : WMove (N s) w (Q0 s) b w (place s p)) :
    ShortWest p ∨ p=(0,1) ∨ p=(2,5) ∨ p=(0,5) ∨ p=(-2,5) ∨ p=(2,7) ∨ p=(0,9) :=
  shortOrSix p (onRay (physicalQueenRay m))

/-- Four, not six, possible spoilers on an actual Queen ray. The two
    northwest candidates beyond [3,6] are obstructed by the white king. -/
theorem queenFour {s : ℕ} {p : Pt}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    ShortWest p ∨ p=(0,1) ∨ p=(2,5) ∨ p=(0,5) ∨ p=(-2,5) := by
  have r := physicalQueenRay m
  rcases shortOrSix p (onRay r) with h|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact (blockedNW (t:=2) (by decide) (by simpa using r)).elim
  · exact (blockedNW (t:=4) (by decide) (by simpa using r)).elim

theorem liftOff {s : ℕ} {q a : Pt} (hyp : ¬DefenseLine q a) :
    ¬DefenseLine (place s q) (place s a) := by
  intro line
  simp [DefenseLine,tr] at line
  unfold DefenseLine at hyp
  omega

theorem westOff {s : ℕ} {q a : Pt} (hyp : ¬DefenseLine q a) :
    Free ((west s).toFun (place s q)) ((west s).toFun (place s a)) := by
  intro line
  simp [DefenseLine,west,Frame4.transpose,tr] at line
  unfold DefenseLine at hyp
  omega

private theorem shortChoice {s : ℕ} {p : Pt} (ok : ShortWest p) :
    ∃ f, BMove (N s) (W0 s) (place s p) (B0 s) f ∧
      Fence s (west s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) (place s p) f := by
  obtain ⟨y,name,lo,hi⟩ := ok
  refine ⟨place s (0,y+1),replyOffRay ?_ ?_ ?_ (liftOff hi),⟨by omega,by omega,?_ ,by geoq,?_⟩⟩
  · geoq
  · geoq
  · geoq
  · refine ⟨(west s).toFun (place s (0,y)),?_,?_,westOff hi,?_,?_,?_,westOff lo⟩
    all_goals geoq
  · rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]
    omega

def RaisedQueen (s : ℕ) (Q : Pt) : Prop := Q=place s (0,1) ∨ Q=place s (-2,5)
def NorthQueen (s : ℕ) (Q : Pt) : Prop := Q=place s (2,5) ∨ Q=place s (0,5)

private theorem raisedChoice {s : ℕ} {Q : Pt} (shape : RaisedQueen s Q) :
    BMove (N s) (W0 s) Q (B0 s) (place s (1,6)) ∧
      Fence s (west s) ((s:ℤ)+1) (-1) ((s:ℤ)+1) 2 2 (W0 s) Q (place s (1,6)) := by
  rcases shape with rfl|rfl <;> refine
    ⟨replyOffRay (by geoq) (by geoq) (by geoq) (by geoq),
      ⟨by omega,by omega,⟨(west s).toFun (place s (1,7)),by geoq⟩,by geoq,?_⟩⟩ <;>
    rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide] <;> omega

private theorem northChoice {s : ℕ} {Q : Pt} (shape : NorthQueen s Q) :
    BMove (N s) (W0 s) Q (B0 s) (place s (1,8)) ∧
      Fence s (north s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) Q (place s (1,8)) := by
  have debt : (s:ℤ)+2-(s:ℤ)-(2:ℕ)-pathDebt (center s) (W0 s) 2≤0 := by
    rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]
    omega
  rcases shape with rfl|rfl
  · exact ⟨replyOffRay (by geoq) (by geoq) (by geoq) (by geoq),
      ⟨by omega,by omega,⟨(north s).toFun (place s (0,8)),by geoq⟩,by geoq,debt⟩⟩
  · exact ⟨replyOffRay (by geoq) (by geoq) (by geoq) (by geoq),
      ⟨by omega,by omega,⟨(north s).toFun (place s (2,8)),by geoq⟩,by geoq,debt⟩⟩

/-- Stable choice for every legal Queen at the earliest refunded cut:
    a stricter west line except for four squares. For two special
    squares keep a higher west reserve; for two turn to the north. -/
theorem allQueenExits {s : ℕ} {Q : Pt} (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) Q) :
    ∃ f, BMove (N s) (W0 s) Q (B0 s) f ∧
      (Fence s (west s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) Q f ∨
      RaisedQueen s Q ∧ f=place s (1,6) ∧
        Fence s (west s) ((s:ℤ)+1) (-1) ((s:ℤ)+1) 2 2 (W0 s) Q f ∨
      NorthQueen s Q ∧ f=place s (1,8) ∧ Fence s (north s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) Q f) := by
  obtain ⟨p,h⟩ := unTile (s,s) Q
  change Q=place s p at h
  subst Q
  rcases queenFour m with base|rfl|rfl|rfl|rfl
  · obtain ⟨f,r,g⟩ := shortChoice (s:=s) base
    exact ⟨f,r,Or.inl g⟩
  · have form : RaisedQueen s _ := Or.inl rfl
    obtain ⟨r,g⟩ := raisedChoice form
    exact ⟨_,r,Or.inr (Or.inl ⟨form,rfl,g⟩)⟩
  · have form : NorthQueen s _ := Or.inl rfl
    obtain ⟨r,g⟩ := northChoice form
    exact ⟨_,r,Or.inr (Or.inr ⟨form,rfl,g⟩)⟩
  · have form : NorthQueen s _ := Or.inr rfl
    obtain ⟨r,g⟩ := northChoice form
    exact ⟨_,r,Or.inr (Or.inr ⟨form,rfl,g⟩)⟩
  · have form : RaisedQueen s _ := Or.inr rfl
    obtain ⟨r,g⟩ := raisedChoice form
    exact ⟨_,r,Or.inr (Or.inl ⟨form,rfl,g⟩)⟩

/-- A real first king breach in either exceptional north handoff
    turns west without spending phantom king debt. The black landing
    gains a true layer, although the adjacent pair is credited only s. -/
theorem specialNorthExit {s : ℕ} {Q U : Pt} (shape : NorthQueen s Q)
    (m : WMove (N s) (W0 s) Q (place s (1,8)) U Q)
    (out : (s:ℤ)+6<U.2) :
    (U=place s (3,7) ∨ U=place s (4,7)) ∧
      BMove (N s) U Q (place s (1,8)) (place s (1,7)) ∧
      Edge (N s) ((s:ℤ)+1) (place s (1,7)) ∧
      Fence s (west s) ((s:ℤ)+1) 0 (s:ℤ) 3 2 U Q (place s (1,7)) := by
  have mk := sameQueenKing m
  have dest : U=place s (3,7) ∨ U=place s (4,7) := by
    simp [tr,KAdj,abs_le,Prod.ext_iff] at mk ⊢
    omega
  refine ⟨dest,?_,by geoq,?_⟩
  · rcases dest with rfl|rfl <;> rcases shape with rfl|rfl <;>
      exact replyOffRay (by geoq) (by geoq) (by geoq) (by geoq)
  · refine ⟨by omega,by omega,⟨(west s).toFun (place s (1,8)),?_⟩,?_,?_⟩
    · rcases shape with rfl|rfl <;> geoq
    · rcases dest with rfl|rfl <;> geoq
    · rcases dest with rfl|rfl <;> rw [shiftedDebt] <;>
        simp only [show pathDebt (4,4) (3,7) 3=0 by decide,
          show pathDebt (4,4) (4,7) 3=0 by decide] <;> omega

/-- Nor can the king immediately breach the new west gate with the
    queen still fixed. This is the actual black seat [1,7]. -/
theorem noImmediateReExit {s : ℕ} {Q U V : Pt}
    (u : U=place s (3,7) ∨ U=place s (4,7))
    (m : WMove (N s) U Q (place s (1,7)) V Q) :
    (s:ℤ)+3≤V.1 := by
  have step := sameQueenKing m
  rcases u with rfl|rfl <;> simp [tr,KAdj,abs_le,Prod.ext_iff] at step <;> omega

#print axioms queenRaySix
#print axioms queenFour
#print axioms allQueenExits
#print axioms specialNorthExit
#print axioms noImmediateReExit
end OMA.S_oeis_a225551.SolLower10
