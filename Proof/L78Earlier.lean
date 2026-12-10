import L77Phase

namespace OMA.S_oeis_a225551.SolLower77
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76
open private prefixStart68 from L68Root
open private legalOff57 from L57Vane
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- One fixed opening Queen, with any later Queens accounted
explicitly in z₀. An initial White King move counts in j₀. -/
structure FirstBill77 (l T : ℕ) where
  j0 : ℕ
  z0 : ℕ
  rem : ℕ
  w : P45
  q : P45
  b : P45
  pre : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j0 (1+z0) w q b
  cross : ¬below74 (l:ℤ) 1 w
  count : (l:ℤ)-1≤(j0:ℤ)
  time : 1+j0+z0+rem=T
  meter : Meter76 (2*l+1) rem w q b (2*(l:ℤ)-3-(j0:ℤ)) (book76 l z0) (saves76 z0)

theorem FirstBill77.actual {l T : ℕ} (a : FirstBill77 l T) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (a.j0+a.meter.j) (1+a.z0+a.meter.z)
      a.meter.w a.meter.q a.meter.b := joinTrace70 a.pre a.meter.path

theorem FirstBill77.rootTime {l T : ℕ} (a : FirstBill77 l T) :
    1+a.j0+a.z0+a.meter.j+a.meter.z+a.meter.k=T := by
  have t := a.time
  have u := a.meter.time
  omega

theorem FirstBill77.rootClock {l T : ℕ} (a : FirstBill77 l T) :
    8*(l:ℤ)-18+(a.z0:ℤ)≤3*(T:ℤ)+(a.meter.p:ℤ) := by
  have t := a.time
  have b := a.meter.clock
  by_cases z : a.z0=0
  · simp [book76,saves76,z] at b
    omega
  · simp [book76,saves76,z] at b
    omega

theorem FirstBill77.rootQuarter {l T : ℕ} (a : FirstBill77 l T) {C : ℤ}
    (h : 4*(a.meter.p:ℤ)≤3*(a.meter.z:ℤ)+C) :
    38*(l:ℤ)-81+7*(a.z0:ℤ)≤15*(T:ℤ)+C := by
  have t := a.time
  have b := a.meter.quarter C h
  by_cases z : a.z0=0
  · simp [book76,saves76,z] at b
    omega
  · simp [book76,saves76,z] at b
    omega

theorem billAfterFirst77 {l k : ℕ} {Q A : P45} (big : 9≤l)
    (opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) Q A)
    (route : 3*(l:ℤ)-4≤(k:ℤ) ∨ Nonempty (FreshCut76 l k Q A) ∨
      ∃ x : SpentCut76 l k Q A, 1≤x.z) :
    3*(l:ℤ)-7≤((k+1:ℕ):ℤ) ∨ Nonempty (FirstBill77 l (k+1)) := by
  have rootStart := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by push_cast; omega) (by omega)
  rcases route with long|fresh|⟨a,sz⟩
  · exact Or.inl (by omega)
  · right
    obtain ⟨a⟩ := fresh
    have pre := joinTrace70 opening a.path
    simp only [Nat.zero_add,Nat.add_zero] at pre
    have start := prefixStart68 rootStart pre
    have margin := cutMargins76 a.path a.above
    have hot := a.hot
    have room : width45 (2*l+1) (plus75 (freshBook76 l) 1) := by
      simp [width45,plus75,freshBook76,uf71]
      omega
    obtain ⟨y⟩ := meterTwo76 (F:=freshBook76 (l:ℤ)) (m:=(l:ℤ)-4) (by omega) margin.1
      (fun _ => le_rfl) (by intro s; change 1≤(l:ℤ)-4; omega) room hot start a.win
    have t := a.time
    exact ⟨⟨a.j,0,a.k,a.w,Q,a.b,pre,a.above,margin.2,by omega,y⟩⟩
  · have path := earlyPath74 a
    have pre := joinTrace70 opening path
    simp only [Nat.zero_add] at pre
    have start := prefixStart68 rootStart pre
    have margin := cutMargins76 path a.above
    have time : a.kingCount+a.z+a.k=k := a.spent
    by_cases thick : 4≤(l:ℤ)-1-(a.z:ℤ)
    · right
      let F := frame74 l (1+(a.z:ℤ))
      have room : width45 (2*l+1) F := by
        simp [width45,F,frame74,uf71]
        omega
      have eq : hot74 (l:ℤ) (1+(a.z:ℤ))=(fun s => F s+1) := by
        funext s
        simp [F,hot74,frame74,uf71]
        omega
      have hot := a.hot thick
      rw [eq] at hot
      have keep : Keep45 (2*l+1) (floors45 (2*l+1) F) a.q a.k a.w a.b :=
        weakenKeep72 (fun _ h s => by have v := h s; change F s+1≤_ at v; omega) hot
      have stock : Stock68 (2*l+1) F a.b := keepAt45 hot
      have depth (s : Side42) : book76 l a.z≤F s := by
        simp [book76,show a.z≠0 by omega,F,frame74,uf71]
        omega
      obtain ⟨y⟩ := meterPlain76 (by omega) margin.1 depth room keep stock start a.tail
      have spent : saves76 a.z=0 := by simp [saves76,show a.z≠0 by omega]
      exact ⟨⟨a.kingCount,a.z,a.k,a.w,a.q,a.b,pre,a.above,margin.2,by omega,spent.symm ▸ y⟩⟩
    · left
      have d := approachEnd42 (by omega : 2≤2*l+1) start (fun s _ => margin.1 s) a.tail
      omega

local macro "o77" : tactic =>
  `(tactic| (simp [atL74,orig38,OnBoard,DefenseLine,close57,KAdj,abs_le,Prod.ext_iff,add45,below74] at * <;> omega))

theorem northRootClock77 {l k : ℕ} (big : 9≤l)
    (all : ∀ f, BMove (2*l+1) (0,0) (qFirst74 l) (orig38 (l:ℤ)) f →
      f≠qFirst74 l ∧ Win (2*l+1) k (0,0) (qFirst74 l) f) :
    3*(l:ℤ)-7≤((k+1:ℕ):ℤ) ∨ Nonempty (FirstBill77 l (k+1)) := by
  have rep := firstNorth77 big
  have opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (inwardPartner76 l) :=
    .queen .nil (nFirst74 big) (by o77) rep.1 rep.2
  have low : below74 l 1 (0,0) := by o77
  have trace : LowLine74 (2*l+1) l 1 (0,0) (qFirst74 l) (inwardPartner76 l) 0 0 (0,0)
      (qFirst74 l) (inwardPartner76 l) := .nil low
  have route := followAnchored77 big (northFirstPair77 big) trace (Or.inr rfl) (all _ rep.1).2
  have time : (0+k:ℕ)=k := Nat.zero_add k
  exact billAfterFirst77 big opening (time ▸ route)

/-- All three second King moves after the old first Black reply
enter the same pair. The actual second King is part of j₀. -/
theorem secondKing77 {l k : ℕ} {U : P45} (big : 9≤l)
    (m : WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) U (qFirst74 l))
    (all : ∀ f, BMove (2*l+1) U (qFirst74 l) (qSeed74 l) f →
      f≠qFirst74 l ∧ Win (2*l+1) k U (qFirst74 l) f) :
    3*(l:ℤ)-7≤((k+2:ℕ):ℤ) ∨ Nonempty (FirstBill77 l (k+2)) := by
  have walk : KAdj (0,0) U := by
    rcases m with K|Q
    · exact K.2.2.1
    · exact (changed41 Q.2.2.2.2 rfl).elim
  have init := nFirstRep74 big
  have opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (qSeed74 l) :=
    .queen .nil (nFirst74 big) (by o77) init.1 init.2
  have rep : BMove (2*l+1) U (qFirst74 l) (qSeed74 l) (diagFirst76 l) ∧ diagFirst76 l≠qFirst74 l :=
    legalOff57 (by o77) (by o77) (by o77) (by o77)
  have low : below74 l 1 (0,0) := by o77
  have initLine : LowLine74 (2*l+1) l 1 (0,0) (qFirst74 l) (qSeed74 l) 0 0 (0,0)
      (qFirst74 l) (qSeed74 l) := .nil low
  have hist := initLine.king m rep.1 rep.2 (by o77)
  have route := followAnchored77 big (northFirstPair77 big) hist (Or.inl rfl) (all _ rep.1).2
  have time : (0+1+k:ℕ)+1=k+2 := by omega
  exact time ▸ billAfterFirst77 big opening route

theorem northCapture77 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (atL74 l (1,2)) (inwardPartner76 l) (atL74 l (1,2)) :=
  ⟨by o77,by o77,by o77,by o77,Or.inl rfl⟩

theorem northWestHold77 {l k : ℕ} {w : P45} (big : 9≤l) :
    (BMove (2*l+1) (0,0) (atL74 l (1,4)) (inwardPartner76 l) (atL74 l (0,0)) ∧
      atL74 l (0,0)≠atL74 l (1,4)) ∧
      Keep45 (2*l+1) (floor77 l) (atL74 l (1,4)) k w (atL74 l (0,0)) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 (1,4) diagShelf76=true)
  have fit (p : P45) (hp : p∈diagShelf76) : floor77 l (atL74 l p) := by
    apply boxEq77.mp
    rw [localBox77]
    simp [diagShelf76,square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  exact ⟨legalOff57 (by o77) (by o77) (by o77) (by o77),
    keepTranslated71 (by intro s; simp [plus75,freshBook76,uf71]; omega) geom fit (by decide)⟩

#print axioms FirstBill77.actual
#print axioms FirstBill77.rootTime
#print axioms FirstBill77.rootClock
#print axioms FirstBill77.rootQuarter
#print axioms northRootClock77
#print axioms secondKing77
#print axioms northCapture77
#print axioms northWestHold77
end OMA.S_oeis_a225551.SolLower77
