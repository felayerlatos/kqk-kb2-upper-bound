import L82RankGeo

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76
open private prefixStart68 uniform68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

local macro "g82rf" : tactic =>
  `(tactic| (simp [axis82,capQueen82,capSeat82,below74,Cap38,Edge,OnBoard,DefenseLine,
    Prod.swap,Prod.ext_iff,orig38,shift38,Apart,KAdj,abs_le,close57,sideDist42,uf71,
    hot74,frame74,width45,loc72,diagC69,add45,sub45] at * <;> omega))

def capPane82 : List P45 := [(0,1),(0,2),(1,1),(1,2)]

theorem capWarm82 {l k : ℕ} {flip : Bool} {w p : P45} (big : 9≤l) (mem : p∈capPane82) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2))) (capQueen82 l flip)
      k w (loc72 l (axis82 flip p)) := by
  let q := axis82 flip (2,if flip then 1-(l:ℤ) else -(l:ℤ))
  let S := capPane82.map (axis82 flip)
  have hop : ∀ z ∈ S, ∃ a ∈ S, ∃ c ∈ S, KAdj z a ∧ KAdj z c ∧ spans57 z a c := by
    cases flip
    · exact (reserveCertified69 (by decide : reserveCheck69 (2,-9) (capPane82.map (axis82 false))=true)).2
    · exact (reserveCertified69 (by decide : reserveCheck69 (-9,2) (capPane82.map (axis82 true))=true)).2
  have tile : Static61 q S := by
    refine ⟨?_,hop⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    simp [capPane82] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> dsimp only [q] <;> cases flip <;> g82rf
  have fits (z : P45) (hz : z∈S) : floors45 (2*l+1) (uf71 ((l:ℤ)-2)) (loc72 l z) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    simp [capPane82] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> cases flip <;> g82rf
  have r := keepTranslated71 (k:=k) (w:=w) (O:=diagC69 l) (by intro s; g82rf)
    tile fits (List.mem_map.mpr ⟨p,mem,rfl⟩)
  have eq : add45 (diagC69 l) q=capQueen82 l flip := by dsimp [q];cases flip <;> g82rf
  rwa [eq] at r

theorem capAlternating82 {l : ℕ} {w U : P45} {flip hi : Bool} (big : 9≤l)
    (low : below74 (l:ℤ) 3 w) (step : KAdj w U) :
    BMove (2*l+1) U (capQueen82 l flip) (capSeat82 l flip hi) (capSeat82 l flip (!hi)) ∧
      capSeat82 l flip (!hi)≠capQueen82 l flip := by
  have off : ¬DefenseLine (capQueen82 l flip) (capSeat82 l flip (!hi)) := by
    cases flip <;> cases hi <;> g82rf
  exact ⟨⟨by cases flip <;> cases hi <;> g82rf,by cases flip <;> cases hi <;> g82rf,
    by cases flip <;> cases hi <;> g82rf,by cases flip <;> cases hi <;> g82rf,
    Or.inr (centre_not_attacked off)⟩,by cases flip <;> cases hi <;> g82rf⟩

/-- Both orientations can turn inward at the original White sum
threshold. At the low old seat the two reserve destinations
cannot both be blocked by the same White King. -/
theorem capCross82 {l : ℕ} {w U : P45} {flip hi : Bool} (big : 9≤l)
    (low : below74 (l:ℤ) 3 w) (step : KAdj w U) :
    ∃ p∈capPane82,
      BMove (2*l+1) U (capQueen82 l flip) (capSeat82 l flip hi) (loc72 l (axis82 flip p)) ∧
      loc72 l (axis82 flip p)≠capQueen82 l flip := by
  cases hi with
  | true =>
    obtain ⟨r,no⟩ := capAlternating82 (flip:=flip) (hi:=true) big low step
    exact ⟨(1,2),by decide,r,no⟩
  | false =>
    have rep (p : P45) (site : p=(0,2) ∨ p=(1,1))
        (gap : ¬close57 (loc72 l (axis82 flip p)) U) :
        BMove (2*l+1) U (capQueen82 l flip) (capSeat82 l flip false) (loc72 l (axis82 flip p)) ∧
        loc72 l (axis82 flip p)≠capQueen82 l flip := by
      have off : ¬DefenseLine (capQueen82 l flip) (loc72 l (axis82 flip p)) := by
        rcases site with rfl|rfl <;> cases flip <;> g82rf
      refine ⟨⟨?_,?_,?_,?_,Or.inr (centre_not_attacked off)⟩,?_⟩ <;>
        rcases site with rfl|rfl <;> cases flip <;> g82rf
    by_cases h : close57 (loc72 l (axis82 flip (0,2))) U
    · have gap : ¬close57 (loc72 l (axis82 flip (1,1))) U := by cases flip <;> g82rf
      exact ⟨(1,1),by decide,rep (1,1) (Or.inr rfl) gap⟩
    · exact ⟨(0,2),by decide,rep (0,2) (Or.inl rfl) h⟩

theorem cappedAfterQueen82 {l j k : ℕ} {d c : ℤ} {w Q f : P45} (big : 9≤l) (score : d=3 ∧ c=3 ∨ d=4 ∧ c=4)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : below74 (l:ℤ) d w)
    (pair : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) Q f)
    (st : Start (2*l+1) w Q f) (win : Win (2*l+1) k w Q f) :
    5*(l:ℤ)-5≤2*((j+2+k:ℕ):ℤ) := by
  have p : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+(c+((0:ℕ):ℤ))) Q f := by simpa using pair
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  rcases followThreshold74 (t:=(j:ℤ)) board (by omega) (by omega) cap
    (LowLine74.nil low : LowLine74 (2*l+1) (l:ℤ) d w Q f 0 0 w Q f) st.2.2.1 p win with wall|out
  · omega
  obtain ⟨x⟩ := out
  have tr := earlyPath74 x
  have caps := rootLineCaps38 tr
  have time := x.spent
  have cross := x.above
  let e : ℤ := 2*(l:ℤ)+d-4-(j:ℤ)-(x.kingCount:ℤ)
  have edge : Edge (2*l+1) e x.w := by dsimp [e]; g82rf
  have front : ∀ s, e≤sideDist42 (2*l+1) s x.w := uniform68.mp edge
  have here := prefixStart68 st tr
  by_cases z : 4≤(l:ℤ)-c-(x.z:ℤ)
  · let F := frame74 (l:ℤ) (c+(x.z:ℤ))
    have ff (s : Side42) : F s=(l:ℤ)-c-2-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have eq : hot74 (l:ℤ) (c+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨fin⟩ := fundOne82 (by intro s; rw [ff]; omega)
      (by simp [F,width45,frame74,uf71]; omega) hold here x.tail
    have r := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front (fun s => (ff s).ge)
      fin.cut fin.funded
    dsimp [EarlyCut74.kingCount,e] at r
    omega
  · have r := approachEnd42 (by omega : 2≤2*l+1) here (fun s _ => front s) x.tail
    dsimp [EarlyCut74.kingCount,e] at r
    omega

theorem cappedGuard82 {l j k : ℕ} {w : P45} {flip hi : Bool} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : below74 (l:ℤ) 3 w)
    (st : Start (2*l+1) w (capQueen82 l flip) (capSeat82 l flip hi))
    (win : Win (2*l+1) k w (capQueen82 l flip) (capSeat82 l flip hi)) :
    5*(l:ℤ)-5≤2*((1+j+k:ℕ):ℤ) := by
  induction k generalizing j w hi with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤(j:ℤ)+1 ∧ U.2≤(j:ℤ)+1 := by g82rf
      by_cases wlow : below74 (l:ℤ) 3 U
      · obtain ⟨rep,no⟩ := capAlternating82 (flip:=flip) (hi:=hi) big low step
        have r := ih (j:=j+1) (by omega) wlow (stepStart st (Or.inl K) rep no) (all _ rep).2
        omega
      · obtain ⟨p,mem,rep,no⟩ := capCross82 (flip:=flip) (hi:=hi) big low step
        have here := stepStart st (Or.inl K) rep no
        have tail := (all _ rep).2
        let e : ℤ := 2*(l:ℤ)-2-(j:ℤ)
        have edge : Edge (2*l+1) e U := by dsimp [e]; g82rf
        have front := uniform68.mp edge
        let F := uf71 ((l:ℤ)-3)
        have eq : uf71 ((l:ℤ)-2)=(fun s => F s+1) := by funext s; simp [F,uf71]; omega
        have hot := capWarm82 (flip:=flip) (k:=k) (w:=U) big mem
        rw [eq] at hot
        obtain ⟨c⟩ := fundOne82 (by intro s; simp [F,uf71]; omega)
          (by simp [F,uf71,width45]; omega) hot here tail
        have h := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front
          (m:=(l:ℤ)-3) (fun _ => le_rfl) c.cut c.funded
        dsimp [e] at h
        omega
    · have same := qm.1
      subst U
      have mv : WMove (2*l+1) w (capQueen82 l flip) (capSeat82 l flip hi) w Q := Or.inr qm
      rcases cappedReset82 big low mv with take|⟨d,c,f,score,rep,no,pp⟩
      · exact ((all _ take).1 rfl).elim
      · have low' : below74 (l:ℤ) d w := by unfold below74 at *; omega
        have r := cappedAfterQueen82 big score cap low' pp (stepStart st mv rep no) (all _ rep).2
        omega

theorem cappedRootBound82 {l k : ℕ} {flip : Bool} (big : 9≤l)
    (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (capQueen82 l flip))
    (all : ∀ f, BMove (2*l+1) (0,0) (capQueen82 l flip) (orig38 (l:ℤ)) f →
      f≠capQueen82 l flip ∧ Win (2*l+1) k (0,0) (capQueen82 l flip) f) :
    5*(l:ℤ)-5≤2*((k+1:ℕ):ℤ) := by
  let f := capSeat82 l flip false
  have off : ¬DefenseLine (capQueen82 l flip) f := by dsimp [f]; cases flip <;> g82rf
  have rep : BMove (2*l+1) (0,0) (capQueen82 l flip) (orig38 (l:ℤ)) f :=
    ⟨by dsimp [f]; cases flip <;> g82rf,by dsimp [f]; cases flip <;> g82rf,
      by dsimp [f]; cases flip <;> g82rf,by dsimp [f]; cases flip <;> g82rf,
      Or.inr (centre_not_attacked off)⟩
  obtain ⟨no,tail⟩ := all _ rep
  have here := stepStart (originalStart74 (L:=(l:ℤ)) (by omega) (by omega)) m rep no
  have h := cappedGuard82 (j:=0) (flip:=flip) (hi:=false) big (by decide) (by g82rf) here tail
  omega

def threeOpen82 (L : ℤ) (W Q : P45) : Prop :=
  (Q=(1,0) ∧ (W=(0,1) ∨ W=(1,1))) ∨
  (W=(0,0) ∧ Q=(L+3,L+2))

theorem reduceRootThree82 {l k : ℕ} (size : 9≤l)
    (short : 2*((k+1:ℕ):ℤ)<5*(l:ℤ)-5)
    (win : Win (2*l+1) (k+1) (0,0) (1,0) (orig38 (l:ℤ))) :
    ∃ W Q, threeOpen82 (l:ℤ) W Q ∧ WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W Q ∧
      ∀ f, BMove (2*l+1) W Q (orig38 (l:ℤ)) f → f≠Q ∧ Win (2*l+1) k W Q f := by
  obtain ⟨W,Q,h,m,all⟩ := reduceRootFive82 size short win
  refine ⟨W,Q,?_,m,all⟩
  rcases h with kings|⟨rfl,rank|file|ne⟩
  · exact Or.inl kings
  · subst Q
    have r := cappedRootBound82 (flip:=false) size m all
    omega
  · subst Q
    have r := cappedRootBound82 (flip:=true) size m all
    omega
  · exact Or.inr ⟨rfl,ne⟩

#print axioms capWarm82
#print axioms capCross82
#print axioms cappedAfterQueen82
#print axioms cappedRootBound82
#print axioms reduceRootThree82
end OMA.S_oeis_a225551.SolLower82
