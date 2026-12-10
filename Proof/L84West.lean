import L84Near
import L84Strip

namespace OMA.S_oeis_a225551.SolLower84
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower82 SolLower83

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000

local macro "g84w" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,strip84,edgeW84,dec68,farK68,
     nearWhite84,northSeat84,shelteredQ84,Cap38,orig38,width45] at * <;> omega))

def ordinaryWestSeats84 (l : ℕ) (b : P45) : Prop :=
  b=dropB83 l ∨ b=loc72 l northSeat84

def shelteredSeats84 (l : ℕ) (b : P45) : Prop :=
  b=loc72 l (1,3) ∨ b=loc72 l (2,3)

theorem ordinaryWestKeep84 {l k : ℕ} {w b : P45} (big : 9≤l) (seat : ordinaryWestSeats84 l b) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (dropQ83 l) k w b := by
  rcases seat with rfl|rfl
  · exact exactDropKeep83 big
  · let S : List P45 := [(-1,1),(-2,1),(-2,2),(0,2),(-1,3),(0,3)]
    have geom : Static61 (1,0) S := reserveCertified69 (by decide)
    have here (p : P45) (mem : p∈S) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l p) := by
      simp [S] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g84w
    exact keepTranslated71 (by intro s;g84w) geom here (by decide : northSeat84∈S)

theorem ordinaryWestStep84 {l j : ℕ} {w b : P45} (big : 9≤l) (st : strip84 l j w)
    (seat : ordinaryWestSeats84 l b) :
    ∃ f, BMove (2*l+1) w (dropQ83 l) b f ∧ f≠dropQ83 l ∧ ordinaryWestSeats84 l f := by
  rcases seat with rfl|rfl
  · have rep := replyLocal83 (l:=l) (w:=w) (a:=(0,2)) (q:=(1,0)) (f:=(0,3))
      (by g84w) (by decide) (by g84w) (by decide)
    exact ⟨_,rep.1,rep.2,Or.inr rfl⟩
  · have rep := replyLocal83 (l:=l) (w:=w) (a:=(0,3)) (q:=(1,0)) (f:=(0,2))
      (by g84w) (by decide) (by g84w) (by decide)
    exact ⟨_,rep.1,rep.2,Or.inl rfl⟩

def protectedPane84 : List P45 := [(1,3),(2,3),(0,4),(2,4),(0,5),(1,5)]

theorem shelterKeep84 {l k : ℕ} {w b : P45} (big : 9≤l) (seat : shelteredSeats84 l b) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-5))) (loc72 l shelteredQ84) k w b := by
  have shape : Static61 shelteredQ84 protectedPane84 := reserveCertified69 (by decide)
  have here (p : P45) (mem : p∈protectedPane84) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-5)) (loc72 l p) := by
    simp [protectedPane84] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g84w
  rcases seat with rfl|rfl
  · exact keepTranslated71 (by intro s;g84w) shape here (by decide : ((1,3):P45)∈protectedPane84)
  · exact keepTranslated71 (by intro s;g84w) shape here (by decide : ((2,3):P45)∈protectedPane84)

theorem shelterStep84 {l j : ℕ} {w b : P45} (big : 9≤l) (str : strip84 l j w) (seat : shelteredSeats84 l b) :
    ∃ f, BMove (2*l+1) w (loc72 l shelteredQ84) b f ∧ f≠loc72 l shelteredQ84 ∧ shelteredSeats84 l f := by
  rcases seat with rfl|rfl
  · have rep := replyLocal83 (l:=l) (w:=w) (a:=(1,3)) (q:=(-1,2)) (f:=(2,3))
      (by g84w) (by decide) (by g84w) (by decide)
    exact ⟨_,rep.1,rep.2,Or.inr rfl⟩
  · have rep := replyLocal83 (l:=l) (w:=w) (a:=(2,3)) (q:=(-1,2)) (f:=(1,3))
      (by g84w) (by decide) (by g84w) (by decide)
    exact ⟨_,rep.1,rep.2,Or.inl rfl⟩

theorem shelteredClock84 {l j k : ℕ} {w b : P45} (big : 9≤l) (str : strip84 l j w)
    (seat : shelteredSeats84 l b) (st : Start (2*l+1) w (loc72 l shelteredQ84) b)
    (win : Win (2*l+1) k w (loc72 l shelteredQ84) b) :
    3*(l:ℤ)-10≤2*((j+k:ℕ):ℤ) := by
  apply westLoop84 (h:=5) (debt:=10) (seats:=shelteredSeats84 l) big (by decide) (by decide)
    (fun {_ _ _} hs => shelterKeep84 big hs)
    (fun {_ _ _} hs t => shelterStep84 big hs t) ?_ str seat st win
  intro j k w b Q strip pts here m all
  have depth : floors45 (2*l+1) (uf71 ((l:ℤ)-5+2)) b := by
    rcases pts with rfl|rfl <;> intro s <;> cases s <;> g84w
  have mount := remountDepth83 (h:=5) (k:=k) big (by decide) depth (noBQueen84 m) (apartStart84 here)
  have h := paidMount84 (h:=5) big (by decide) strip here m mount all
  omega

/-- Far deployments lose at most one layer even at y=3: the
physical north is the only genuinely cold face. -/
theorem northOrdinary84 {l k : ℕ} {w Q : P45} (big : 9≤l)
    (far : farK68 w (loc72 l northSeat84)) (no : Q≠loc72 l northSeat84) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-4)) w Q (loc72 l northSeat84) := by
  let F := uf71 ((l:ℤ)-3)
  have h : OneDebt70 (2*l+1) F .north (loc72 l northSeat84) := by
    refine ⟨?_,?_⟩
    · intro s
      cases s <;> dsimp [F] <;> g84w
    · intro s neW
      cases s <;> dsimp [F] <;> g84w
  have a := oneDebtFar73 (F:=F) (k:=k) far (by intro s;dsimp [F];g84w) (by dsimp [F];g84w) h no
  have eq : dec68 F none=uf71 ((l:ℤ)-4) := by
    funext x
    simp [F,uf71,dec68] <;> omega
  rwa [eq] at a

theorem westQueenPayment84 {l j k : ℕ} {w b Q : P45} (big : 9≤l) (str : strip84 l j w)
    (seat : ordinaryWestSeats84 l b) (st : Start (2*l+1) w (dropQ83 l) b)
    (mv : WMove (2*l+1) w (dropQ83 l) b w Q)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    3*(l:ℤ)-9≤2*((j+(k+1):ℕ):ℤ) := by
  have pay : Mount68 (2*l+1) k (uf71 ((l:ℤ)-4)) w Q b → 3*(l:ℤ)-9≤2*((j+(k+1):ℕ):ℤ) :=
    fun x => by
      have h := paidMount84 (h:=4) big (by decide) str st mv x all
      omega
  rcases seat with rfl|rfl
  · have uniform : floors45 (2*l+1) (uf71 ((l:ℤ)-4+2)) (dropB83 l) := by
      intro s
      cases s <;> g84w
    exact pay (remountDepth83 (h:=4) big (by decide) uniform (noBQueen84 mv) (apartStart84 st))
  · by_cases far : farK68 w (loc72 l northSeat84)
    · exact pay (northOrdinary84 big far (noBQueen84 mv))
    · have g : w=loc72 l nearWhite84 := by g84w
      subst w
      rcases nearQueen84 (k:=k) big mv with special|ordinary
      · subst Q
        have step := replyLocal83 (l:=l) (w:=loc72 l nearWhite84) (a:=(0,3)) (q:=(-1,2)) (f:=(1,3))
          (by g84w) (by decide) (by g84w) (by decide)
        have next := shelteredClock84 big str (Or.inl rfl) (stepStart st mv step.1 step.2) (all _ step.1).2
        omega
      · exact pay ordinary

/-- The common f=(0,3) after every one of the three westward moves
admits a uniform tail, independent of the half-width parity. -/
theorem westTail84 {l j k : ℕ} {w b : P45} (big : 9≤l) (str : strip84 l j w) (seat : ordinaryWestSeats84 l b)
    (st : Start (2*l+1) w (dropQ83 l) b) (win : Win (2*l+1) k w (dropQ83 l) b) :
    3*(l:ℤ)-9≤2*((j+k:ℕ):ℤ) :=
  westLoop84 (h:=3) (debt:=9) (seats:=ordinaryWestSeats84 l) big (by decide) (by decide)
    (fun {_ _ _} hs => ordinaryWestKeep84 big hs)
    (fun {_ _ _} hs t => ordinaryWestStep84 big hs t)
    (fun {_ _ _ _ _} hx u p v q => westQueenPayment84 big hx u p v q) str seat st win

theorem tightDropClosed84 {l k : ℕ} (big : 9≤l) (budget : 2*(k:ℤ)≤3*(l:ℤ)-8)
    (st : Start (2*l+1) (dropW83 l) (dropQ83 l) (dropB83 l)) :
    ¬Win (2*l+1) k (dropW83 l) (dropQ83 l) (dropB83 l) := by
  intro win
  obtain ⟨j,U,clock,x,y,m,all⟩ := onlyWestDrop83 big budget st win
  have strip : strip84 l 0 U := by g84w
  obtain ⟨f,r,no,seat⟩ := ordinaryWestStep84 big strip (Or.inl rfl : ordinaryWestSeats84 l (dropB83 l))
  have h := westTail84 big strip seat (stepStart st m r no) (all _ r).2
  omega

#print axioms northOrdinary84
#print axioms shelteredClock84
#print axioms westTail84
#print axioms tightDropClosed84
end OMA.S_oeis_a225551.SolLower84
