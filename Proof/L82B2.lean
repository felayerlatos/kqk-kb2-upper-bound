import L82Root

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76
open private prefixStart68 uniform68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

local macro "g82b" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,shift38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74,width45,loc72,diagC69,add45] at * <;> omega))

def b2Pane82 : List P45 :=
    [(-2,-1),(-2,0),(-2,1),(-1,-2),(-1,2),(0,-2),(0,2),(1,-2),(1,2),(2,-1),(2,0),(2,1)]

def b2Seat82 (L : ℤ) (b : P45) : Prop := b=(L+2,L+1) ∨ b=(L+1,L+2)

/-- The genuine fixed Queen at b2 does not attack this common
pane. Unlike the general d=3 cross, it retains depth L-2. -/
theorem b2Hot82 {l k : ℕ} {w b : P45} (big : 9≤l) (seat : b2Seat82 (l:ℤ) b) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2))) (1,1) k w b := by
  let q : P45 := (1-(l:ℤ),1-(l:ℤ))
  have base := reserveCertified69 (by decide : reserveCheck69 (-8,-8) b2Pane82=true)
  have tile : Static61 q b2Pane82 := by
    refine ⟨?_,base.2⟩
    intro p mem
    simp [b2Pane82] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [q] <;> g82b
  have fits (p : P45) (mem : p∈b2Pane82) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-2)) (loc72 l p) := by
    simp [b2Pane82] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;>
      cases s <;> g82b
  have eq : loc72 l q=(1,1) := by dsimp only [q]; g82b
  rcases seat with rfl|rfl
  · have h := keepTranslated71 (k:=k) (w:=w) (O:=diagC69 l) (by intro s; g82b)
      tile fits (by decide : ((2,1):P45)∈b2Pane82)
    rw [show add45 (diagC69 l) q=loc72 l q by rfl,eq] at h
    exact h
  · have h := keepTranslated71 (k:=k) (w:=w) (O:=diagC69 l) (by intro s; g82b)
      tile fits (by decide : ((1,2):P45)∈b2Pane82)
    rw [show add45 (diagC69 l) q=loc72 l q by rfl,eq] at h
    exact h

theorem b2PairStep82 {l : ℕ} {w U b : P45} (big : 9≤l)
    (low : below74 (l:ℤ) 3 w) (step : KAdj w U) (seat : b2Seat82 (l:ℤ) b) :
    ∃ f, BMove (2*l+1) U (1,1) b f ∧ f≠(1,1) ∧ b2Seat82 (l:ℤ) f := by
  rcases seat with rfl|rfl
  · let f : P45 := ((l:ℤ)+1,(l:ℤ)+2)
    have no : ¬DefenseLine (1,1) f := by dsimp [f]; g82b
    refine ⟨f,⟨by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,
      Or.inr (centre_not_attacked no)⟩,by dsimp [f]; g82b,Or.inr rfl⟩
  · let f : P45 := ((l:ℤ)+2,(l:ℤ)+1)
    have no : ¬DefenseLine (1,1) f := by dsimp [f]; g82b
    refine ⟨f,⟨by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,
      Or.inr (centre_not_attacked no)⟩,by dsimp [f]; g82b,Or.inl rfl⟩

/-- If White changes Queen before crossing, pay for that real
Queen move exactly once. Later threshold counters start after it,
with the same clock and the incremented pair cap. -/
theorem b2AfterQueen82 {l j k : ℕ} {w Q f : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : below74 (l:ℤ) 3 w)
    (pair : Pair38 (2*l+1) (2*(l:ℤ)+3) ((l:ℤ)+3) Q f)
    (st : Start (2*l+1) w Q f) (win : Win (2*l+1) k w Q f) :
    5*(l:ℤ)-5≤2*((j+2+k:ℕ):ℤ) := by
  have p : Pair38 (2*l+1) (2*(l:ℤ)+3) ((l:ℤ)+(3+((0:ℕ):ℤ))) Q f := by simpa using pair
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  rcases followThreshold74 (t:=(j:ℤ)) board (by omega) (by decide) cap
    (LowLine74.nil low : LowLine74 (2*l+1) (l:ℤ) 3 w Q f 0 0 w Q f) st.2.2.1 p win with wall|out
  · omega
  obtain ⟨x⟩ := out
  have tr := earlyPath74 x
  have caps := rootLineCaps38 tr
  have time := x.spent
  have cross := x.above
  let e : ℤ := 2*(l:ℤ)-1-(j:ℤ)-(x.kingCount:ℤ)
  have edge : Edge (2*l+1) e x.w := by dsimp [e]; g82b
  have front : ∀ s, e≤sideDist42 (2*l+1) s x.w := uniform68.mp edge
  have here := prefixStart68 st tr
  by_cases z : 4≤(l:ℤ)-3-(x.z:ℤ)
  · let F := frame74 (l:ℤ) (3+(x.z:ℤ))
    have ff (s : Side42) : F s=(l:ℤ)-5-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have eq : hot74 (l:ℤ) (3+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨c⟩ := fundOne82 (by intro s; rw [ff]; omega)
      (by simp [F,width45,frame74,uf71]; omega) hold here x.tail
    have r := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front (fun s => (ff s).ge)
      c.cut c.funded
    dsimp [EarlyCut74.kingCount,e] at r
    omega
  · have r := approachEnd42 (by omega : 2≤2*l+1) here (fun s _ => front s) x.tail
    dsimp [EarlyCut74.kingCount,e] at r
    omega

theorem b2Guard82 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : below74 (l:ℤ) 3 w) (seat : b2Seat82 (l:ℤ) b)
    (st : Start (2*l+1) w (1,1) b) (win : Win (2*l+1) k w (1,1) b) :
    5*(l:ℤ)-5≤2*((1+j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      obtain ⟨f,rep,no,next⟩ := b2PairStep82 big low step seat
      have Ucap : U.1≤(j:ℤ)+1 ∧ U.2≤(j:ℤ)+1 := by g82b
      have here := stepStart st (Or.inl K) rep no
      have tail := (all _ rep).2
      by_cases wlow : below74 (l:ℤ) 3 U
      · have r := ih (j:=j+1) (by omega) wlow next here tail
        omega
      · let e : ℤ := 2*(l:ℤ)-2-(j:ℤ)
        have edge : Edge (2*l+1) e U := by dsimp [e]; g82b
        have front := uniform68.mp edge
        let F := uf71 ((l:ℤ)-3)
        have eq : uf71 ((l:ℤ)-2)=(fun s => F s+1) := by funext s; simp [F,uf71]; omega
        have hot := b2Hot82 (k:=k) (w:=U) big next
        rw [eq] at hot
        obtain ⟨c⟩ := fundOne82 (by intro s; simp [F,uf71]; omega)
          (by simp [F,uf71,width45]; omega) hot here tail
        have h := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front
          (m:=(l:ℤ)-3) (fun _ => le_rfl) c.cut c.funded
        dsimp [e] at h
        omega
    · have same := qm.1
      subst U
      have bounds : (1≤b.1 ∧ b.1+1<2*l+1) ∧ (1≤b.2 ∧ b.2+1<2*l+1) ∧
          Cap38 ((l:ℤ)+2) b ∧ 2*(l:ℤ)+3≤b.1+b.2 := by
        rcases seat with rfl|rfl <;> g82b
      rcases pairReset38 qm.2.1 qm.2.2.2.1 bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
          (Or.inl low) with takes|⟨f,rep,pp⟩
      · exact ((all _ takes).1 rfl).elim
      · obtain ⟨no,tail⟩ := all _ rep
        have r := b2AfterQueen82 big cap low pp (stepStart st (Or.inr qm) rep no) tail
        omega

theorem b2RootBound82 {l k : ℕ} (big : 9≤l)
    (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (1,1))
    (all : ∀ f, BMove (2*l+1) (0,0) (1,1) (orig38 (l:ℤ)) f → f≠(1,1) ∧ Win (2*l+1) k (0,0) (1,1) f) :
    5*(l:ℤ)-5≤2*((k+1:ℕ):ℤ) := by
  let f : P45 := ((l:ℤ)+2,(l:ℤ)+1)
  have off : ¬DefenseLine (1,1) f := by dsimp [f]; g82b
  have rep : BMove (2*l+1) (0,0) (1,1) (orig38 (l:ℤ)) f :=
    ⟨by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,by dsimp [f]; g82b,
      Or.inr (centre_not_attacked off)⟩
  obtain ⟨no,tail⟩ := all _ rep
  have here := stepStart (originalStart74 (L:=(l:ℤ)) (by omega) (by omega)) m rep no
  have h := b2Guard82 (j:=0) big (by decide) (by g82b) (Or.inl rfl : b2Seat82 (l:ℤ) f) here tail
  omega

def fiveOpen82 (L : ℤ) (W Q : P45) : Prop :=
  (Q=(1,0) ∧ (W=(0,1) ∨ W=(1,1))) ∨
  (W=(0,0) ∧ (Q=(L+2,0) ∨ Q=(1,L+2) ∨ Q=(L+3,L+2)))

theorem reduceRootFive82 {l k : ℕ} (size : 9≤l)
    (short : 2*((k+1:ℕ):ℤ)<5*(l:ℤ)-5)
    (win : Win (2*l+1) (k+1) (0,0) (1,0) (orig38 (l:ℤ))) :
    ∃ W Q, fiveOpen82 (l:ℤ) W Q ∧ WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W Q ∧
      ∀ f, BMove (2*l+1) W Q (orig38 (l:ℤ)) f → f≠Q ∧ Win (2*l+1) k W Q f := by
  obtain ⟨W,Q,h,m,all⟩ := reduceRoot82 (by omega) (by omega) short win
  refine ⟨W,Q,?_,m,all⟩
  rcases h with kings|⟨rfl,rank|rfl|file|ne⟩
  · exact Or.inl kings
  · exact Or.inr ⟨rfl,Or.inl rank⟩
  · have r := b2RootBound82 size m all
    omega
  · exact Or.inr ⟨rfl,Or.inr (Or.inl file)⟩
  · exact Or.inr ⟨rfl,Or.inr (Or.inr ne)⟩

#print axioms b2Hot82
#print axioms b2PairStep82
#print axioms b2AfterQueen82
#print axioms b2RootBound82
#print axioms reduceRootFive82
end OMA.S_oeis_a225551.SolLower82
