import L85Gate

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84

open private away68 fitLarge68 from L68Moves

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

def specialQ85 (l : ℕ) : P45 := loc72 l (0,-1)
def specialSeat85 (l : ℕ) (b : P45) : Prop := b=loc72 l (1,1) ∨ b=loc72 l (1,2)
def specialPane85 : List P45 := [(1,1),(1,2),(2,0),(2,2),(3,0),(3,1)]
def ie85 (l j : ℕ) (w : P45) : Prop :=
  (∀ a, 2*(l:ℤ)-2-(j:ℤ)≤sideDist42 (2*l+1) a w) ∧
  2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) .east w ∧
  2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) .north w

local macro "g85s" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45,Edge,
    specialQ85,farK68,dec68] at * <;> omega))

theorem specialKeep85 {l : ℕ} {b : P45} (big : 9≤l) (hi : specialSeat85 l b) :
    Warm85 l 3 (specialQ85 l) b := by
  have shape : Static61 (0,-1) specialPane85 := reserveCertified69 (by decide)
  have fit (p : P45) (ok : p∈specialPane85) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l p) := by
    simp [specialPane85] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> intro a <;> cases a <;> g85s
  intro k w
  rcases hi with rfl|rfl
  · exact keepTranslated71 (by intro a;g85s) shape fit (by decide)
  · exact keepTranslated71 (by intro a;g85s) shape fit (by decide)

theorem specialSwap85 {l j : ℕ} {w b : P45} (big : 9≤l) (_spent : l-1≤j)
    (hi : specialSeat85 l b) :
    (∃ f, BMove (2*l+1) w (specialQ85 l) b f ∧ f≠specialQ85 l ∧ specialSeat85 l f ∧ farK68 w f) ∨
    ((l:ℤ)-1≤w.1 ∧ (l:ℤ)-1≤w.2) := by
  rcases hi with rfl|rfl
  · by_cases far : farK68 w (loc72 l (1,2))
    · have h := replyLocal83 (l:=l) (w:=w) (a:=(1,1)) (q:=(0,-1)) (f:=(1,2))
        (by g85s) (by decide) (by g85s) (by decide)
      exact Or.inl ⟨_,h.1,h.2,Or.inr rfl,far⟩
    · exact Or.inr (by g85s)
  · by_cases far : farK68 w (loc72 l (1,1))
    · have h := replyLocal83 (l:=l) (w:=w) (a:=(1,2)) (q:=(0,-1)) (f:=(1,1))
        (by g85s) (by decide) (by g85s) (by decide)
      exact Or.inl ⟨_,h.1,h.2,Or.inl rfl,far⟩
    · exact Or.inr (by g85s)

theorem specialOrdinary85 {l k : ℕ} {w b Q : P45} (big : 9≤l)
    (seat : specialSeat85 l b) (far : farK68 w b) (onQ : OnBoard (2*l+1) Q) (notB : Q≠b) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-3)) w Q b := by
  let F := uf71 ((l:ℤ)-2)
  have de : OneDebt70 (2*l+1) F .north b := by
    constructor
    · intro s; rcases seat with rfl|rfl <;> cases s <;> dsimp [F] <;> g85s
    · intro s non; rcases seat with rfl|rfl <;> cases s <;> dsimp [F] <;> g85s
  have deep (a : Side42) : 2≤F a := by dsimp [F];g85s
  have h : Mount68 (2*l+1) k (dec68 F none) w Q b := by
    by_cases farQ : farVec68 (sub45 b Q)
    · have large (u : Seat68) (shape : SeatGood68 (sub45 b Q) 3 u)
            (stock : F u.dir+2≤sideDist42 (2*l+1) u.dir b) :
            Mount68 (2*l+1) k (dec68 F none) w Q b := by
        obtain ⟨r,_,held⟩ := playSeatAt68 (k:=k) (away68 far shape.1)
          (by intro a; dsimp [F];g85s) shape (fun _ fit => fitLarge68 de.1 stock fit)
        exact ⟨_,r,Or.inr held⟩
      by_cases H : axisH68 (sub45 b Q)
      · obtain ⟨u,_,su,_,hu,_⟩ := axisSeatsH68 H
        apply large u hu
        rw [su]
        rcases seat with rfl|rfl <;> dsimp [F] <;> g85s
      · by_cases V : axisV68 (sub45 b Q)
        · obtain ⟨u,_,su,_,hu,_⟩ := axisSeatsV68 V
          apply large u hu
          rw [su]
          rcases seat with rfl|rfl <;> dsimp [F] <;> g85s
        · exact oneDebtOrdinary73 far deep de ⟨farQ,H,V⟩
    · have adj : KAdj b Q := by
        simp [KAdj,farVec68,sub45,abs_le] at farQ ⊢
        exact ⟨Ne.symm notB,by omega⟩
      have sep : ¬close57 Q w := by g85s
      exact ⟨Q,⟨onQ,adj,by g85s,fun a => sep a.2,Or.inl rfl⟩,Or.inl rfl⟩
  have eq : dec68 F none=uf71 ((l:ℤ)-3) := by funext a; dsimp [F]; g85s
  rwa [eq] at h

/-- A narrow alternating pair need not stay safe forever.
At the first failed far reply, the east/north distances have
already been paid for, and the west/south distances are then
large enough using the actual just-spent King turn. -/
theorem specialClock85 {l j k : ℕ} {w b : P45} (big : 9≤l) (spent : l-1≤j)
    (front : ie85 l j w) (seat : specialSeat85 l b) (far : farK68 w b)
    (st : Start (2*l+1) w (specialQ85 l) b) (win : Win (2*l+1) k w (specialQ85 l) b) :
    5*(l:ℤ)-5≤2*((2+j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have ff : ie85 l (j+1) U := by
        have x (a : Side42) := whiteSide42 a (Or.inl K : WMove (2*l+1) w (specialQ85 l) b U (specialQ85 l))
        refine ⟨?_,?_,?_⟩
        · intro a; have y := front.1 a; have z := x a; omega
        · have y := front.2.1; have z := x .east; omega
        · have y := front.2.2; have z := x .north; omega
      rcases specialSwap85 big spent (w:=U) seat with ⟨f,r,no,next,fresh⟩|⟨wx,wy⟩
      · have h := ih (by omega) ff next fresh (stepStart st (Or.inl K) r no) (all _ r).2
        omega
      · have gap : Apart U b := by have a := K.2.2.2.2.1; have h := K.2.2.2.2.2; g85s
        obtain ⟨f,r,hold⟩ := keepKing45 (specialKeep85 big seat (k+1) w) K.2.2.1 K.2.2.2.1 gap
        obtain ⟨no,tail⟩ := all _ r
        have trueE (a : Side42) : 2*(l:ℤ)-1-((j+1:ℕ):ℤ)≤sideDist42 (2*l+1) a U := by
          have x := ff.2.1
          have y := ff.2.2
          cases a <;> g85s
        have h := fixedDepth83 (h:=3) big (by decide) trueE (hold.resolve_left no)
          (stepStart st (Or.inl K) r no) tail
        omega
    · have same := qm.1
      subst U
      obtain ⟨f,r,hold⟩ := specialOrdinary85 (k:=k) big seat far qm.2.1 qm.2.2.2.1
      obtain ⟨no,tail⟩ := all _ r
      have h := fixedDepth83 (h:=3) big (by decide) front.1 (hold.resolve_left no)
        (stepStart st (Or.inr qm) r no) tail
      omega

theorem specialLate85 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : w.1+w.2=2*(l:ℤ)-2)
    (seat : b=b83 l ∨ b=c83 l) (st : Start (2*l+1) w (q83 l) b)
    (mv : WMove (2*l+1) w (q83 l) b w (specialQ85 l))
    (all : ∀ f, BMove (2*l+1) w (specialQ85 l) b f →
      f≠specialQ85 l ∧ Win (2*l+1) k w (specialQ85 l) f) :
    5*(l:ℤ)-5≤2*((2+j+k:ℕ):ℤ) := by
  have ff : ie85 l j w := by
    refine ⟨?_,by g85s,by g85s⟩
    intro a; cases a <;> g85s
  have sep : farK68 w (loc72 l (1,2)) := by g85s
  have step : BMove (2*l+1) w (specialQ85 l) b (loc72 l (1,2)) ∧
      loc72 l (1,2)≠specialQ85 l := by
    rcases seat with rfl|rfl
    · exact replyLocal83 (l:=l) (w:=w) (a:=(1,1)) (q:=(0,-1)) (f:=(1,2))
        (by g85s) (by decide) (by g85s) (by decide)
    · exact replyLocal83 (l:=l) (w:=w) (a:=(0,1)) (q:=(0,-1)) (f:=(1,2))
        (by g85s) (by decide) (by g85s) (by decide)
  exact specialClock85 big (by omega) ff (Or.inr rfl) sep (stepStart st mv step.1 step.2) (all _ step.1).2

#print axioms specialClock85
#print axioms specialLate85
end OMA.S_oeis_a225551.SolLower85

