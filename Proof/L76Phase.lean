import L76Gate

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower71 SolLower74 SolLower75
open private apart41 changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev freshBook76 (L : ℤ) : R45 := uf71 (L-4)
abbrev inwardPartner76 (l : ℕ) : P45 := atL74 l (0,1)

def SixSeat76 (l : ℕ) (b : P45) : Prop := b=inwardSeat75 l ∨ b=inwardPartner76 l

local macro "g76" : tactic =>
  `(tactic| (simp [atL74,SixSeat76,KAdj,abs_le,Prod.ext_iff,Apart,DefenseLine,OnBoard,Cap38,
    below74,pairPoint74,add45,sub45,uf71,freshBook76,plus75,sideDist42,orig38] at * <;> omega))

/-- All six squares clear of the actual Queen's four rays. This
depends on the new Queen location, not its earlier route. -/
def ClearSix76 (l : ℕ) (q : P45) : Prop := ∀ p ∈ inwardShelf75, ¬DefenseLine q (atL74 l p)

theorem namedClear76 (l : ℕ) : ClearSix76 l (qOld74 l) := by
  intro p pp
  simp [inwardShelf75] at pp
  rcases pp with rfl|rfl|rfl|rfl|rfl|rfl <;> g76

theorem sixHold76 {l k : ℕ} {w q b : P45} (big : 9≤l) (clear : ClearSix76 l q) (seat : SixSeat76 l b) :
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (freshBook76 l) 3)) q k w b := by
  let O : P45 := ((l:ℤ),(l:ℤ))
  let Q := sub45 O q
  have geom := reserveCertified69 (by decide : reserveCheck69 (2,2) inwardShelf75=true)
  have shape : Static61 Q inwardShelf75 := by
    refine ⟨?_,geom.2⟩
    intro p hp
    have h := clear p hp
    dsimp [Q,O,sub45]
    g76
  have fit (p : P45) (hp : p∈inwardShelf75) :
      floors45 (2*l+1) (plus75 (freshBook76 l) 3) (atL74 l p) := by
    simp [inwardShelf75] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g76
  have h (p : P45) (hp : p∈inwardShelf75) :
      Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (freshBook76 l) 3)) q k w (atL74 l p) := by
    have out := keepTranslated71 (O:=O) (w:=w) (k:=k) (by intro s; g76) shape fit hp
    simpa only [Q,addSub61] using out
  rcases seat with rfl|rfl
  · exact h (1,0) (by decide)
  · exact h (0,1) (by decide)

theorem sixStep76 {l : ℕ} {w U q b : P45} (big : 9≤l) (clear : ClearSix76 l q)
    (prior : below74 l 1 w) (walk : KAdj w U) (seat : SixSeat76 l b) :
    ∃ f, BMove (2*l+1) U q b f ∧ f≠q ∧ SixSeat76 l f := by
  rcases seat with rfl|rfl
  · have h := alternate74 (n:=2*l+1) (b:=inwardSeat75 l) (q:=q) (h:=1) prior walk (v:=inwardPartner76 l)
      (by g76) (by g76) (clear (0,1) (by decide)) (by g76)
    exact ⟨_,h.1,h.2,Or.inr rfl⟩
  · have h := alternate74 (n:=2*l+1) (b:=inwardPartner76 l) (q:=q) (h:=1) prior walk (v:=inwardSeat75 l)
      (by g76) (by g76) (clear (1,0) (by decide)) (by g76)
    exact ⟨_,h.1,h.2,Or.inl rfl⟩

/-- The second quiet seat is warm. The first can be purely a
bridge. There is no requirement that both seats belong to the
deep static region. -/
structure OneHotPair76 (l : ℕ) (q A B : P45) : Prop where
  onA : OnBoard (2*l+1) A
  onB : OnBoard (2*l+1) B
  adj : KAdj A B
  offA : ¬DefenseLine q A
  offB : ¬DefenseLine q B
  posA : pairPoint74 l 1 1 A
  posB : pairPoint74 l 1 1 B
  hold : ∀ (k : ℕ) (w : P45),
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (freshBook76 l) 3)) q k w B

theorem sixPair76 {l : ℕ} {q : P45} (big : 9≤l) (clear : ClearSix76 l q) :
    OneHotPair76 l q (inwardSeat75 l) (inwardPartner76 l) :=
  ⟨by g76,by g76,by g76,clear (1,0) (by decide),clear (0,1) (by decide),by g76,by g76,
    fun _ _ => sixHold76 big clear (Or.inr rfl)⟩

theorem oneHotStep76 {l : ℕ} {q A B w U b : P45} (p : OneHotPair76 l q A B)
    (low : below74 l 1 w) (walk : KAdj w U) (seat : b=A ∨ b=B) :
    ∃ f, BMove (2*l+1) U q b f ∧ f≠q ∧ (f=A ∨ f=B) := by
  rcases seat with h|h <;> subst b
  · have h := alternate74 low walk p.onB p.adj p.offB p.posB
    exact ⟨B,h.1,h.2,Or.inr rfl⟩
  · have adj : KAdj B A := by simpa [KAdj,ne_comm,abs_sub_comm] using p.adj
    have h := alternate74 low walk p.onA adj p.offA p.posA
    exact ⟨A,h.1,h.2,Or.inl rfl⟩

theorem oneHotCross76 {l k : ℕ} {q A B w U b : P45} (p : OneHotPair76 l q A B)
    (low : below74 l 1 w) (walk : KAdj w U) (diff : U≠q) (apart : Apart U b) (seat : b=A ∨ b=B) :
    ∃ f, BMove (2*l+1) U q b f ∧
      (f=q ∨ Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (freshBook76 l) 3)) q k U f) := by
  rcases seat with rfl|rfl
  · exact ⟨B,(alternate74 low walk p.onB p.adj p.offB p.posB).1,Or.inr (p.hold k U)⟩
  · exact keepKing45 (p.hold (k+1) w) walk diff apart

structure FreshCut76 (l T : ℕ) (q A : P45) where
  j : ℕ
  k : ℕ
  w : P45
  b : P45
  path : RootLine38 (2*l+1) (0,0) q A j 0 w q b
  above : ¬below74 l 1 w
  time : j+k=T
  hot : Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (freshBook76 l) 3)) q k w b
  win : Win (2*l+1) k w q b

abbrev SpentCut76 (l T : ℕ) (q A : P45) :=
  EarlyCut74 (2*l+1) l 1 1 (0,0) q A T

/-- Before the cut, King turns can never change the category.
The first early Queen irreversibly changes it. On each White
turn we choose a legal response without knowing the next turn. -/
theorem followOneHotFrom76 {l j k : ℕ} {w q b A B : P45} (big : 9≤l) (pair0 : OneHotPair76 l q A B)
    (hist : LowLine74 (2*l+1) (l:ℤ) 1 (0,0) q A j 0 w q b)
    (seat : b=A ∨ b=B) (win : Win (2*l+1) k w q b) :
    3*(l:ℤ)-4≤((j+k:ℕ):ℤ) ∨ Nonempty (FreshCut76 l (j+k) q A) ∨
      ∃ x : SpentCut76 l (j+k) q A, 1≤x.z := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    have prior := lowAt74 hist
    obtain ⟨U,V,m,_,all⟩ := win
    rcases m with K|Q
    · have e := K.1
      subst V
      have mv : WMove (2*l+1) w q b U q := Or.inl K
      by_cases low : below74 (l:ℤ) 1 U
      · obtain ⟨f,rep,nq,seat'⟩ := oneHotStep76 pair0 prior K.2.2.1 seat
        have h := ih (hist.king mv rep nq low) seat' (all f rep).2
        have time : j+1+k=j+(k+1) := by omega
        exact time ▸ h
      · have gap := apart41 K.2.2.2.2.1 K.2.2.2.2.2
        obtain ⟨f,rep,hot⟩ := oneHotCross76 (k:=k) pair0 prior K.2.2.1 K.2.2.2.1 gap seat
        obtain ⟨nq,next⟩ := all f rep
        exact Or.inr (Or.inl ⟨⟨j+1,k,U,f,(forgetLow74 hist).king mv rep nq,
          low,by omega,hot.resolve_left nq,next⟩⟩)
    · have e := Q.1
      subst U
      have p : pairPoint74 (l:ℤ) 1 1 b := by
        rcases seat with rfl|rfl
        · exact pair0.posA
        · exact pair0.posB
      have bx : 1≤b.1 ∧ b.1+1<(2*l+1:ℕ) := by simp [pairPoint74] at p; omega
      have byy : 1≤b.2 ∧ b.2+1<(2*l+1:ℕ) := by simp [pairPoint74] at p; omega
      have cap : Cap38 ((l:ℤ)+1) b := ⟨p.1,p.2.1⟩
      have d := p.2.2
      obtain take|⟨f,rep,pair⟩ := pairReset38 Q.2.1 Q.2.2.2.1 bx byy cap d (Or.inl prior)
      · exact ((all _ take).1 rfl).elim
      · obtain ⟨nq,next⟩ := all f rep
        have path := hist.queen (Or.inr Q) (changed41 Q.2.2.2.2) rep nq
        have pp : Pair38 (2*l+1) (2*(l:ℤ)+1) ((l:ℤ)+(1+((0+1:ℕ):ℤ))) V f := by
          simpa [add_assoc] using pair
        have out := followThreshold76 (c:=1) (t:=0) (by push_cast; omega) (by omega) (by decide)
          (by simp : ((0,0):P45).1≤(0:ℤ) ∧ ((0,0):P45).2≤(0:ℤ)) path rep.1 pp next
        have time : j+(0+1)+k=j+(k+1) := by omega
        rcases out with h|⟨x,h⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (time ▸ ⟨x,by simpa using h⟩))

theorem followOneHot76 {l T : ℕ} {q A B : P45} (big : 9≤l)
    (pair0 : OneHotPair76 l q A B) (win : Win (2*l+1) T (0,0) q A) :
    3*(l:ℤ)-4≤(T:ℤ) ∨ Nonempty (FreshCut76 l T q A) ∨
      ∃ x : SpentCut76 l T q A, 1≤x.z := by
  have h := followOneHotFrom76 big pair0 (LowLine74.nil (by g76)) (Or.inl rfl) win
  have time : (0+T:ℕ)=T := Nat.zero_add T
  exact time ▸ h

#print axioms namedClear76
#print axioms sixHold76
#print axioms sixPair76
#print axioms oneHotCross76
#print axioms followOneHot76
end OMA.S_oeis_a225551.SolLower76
