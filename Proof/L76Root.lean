import L76Ledger
import L76Phase

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower68 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75
open private prefixStart68 uniform68 from L68Root
open private legalOff57 from L57Vane
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def book76 (L : ℤ) (z : ℕ) : ℤ := if z=0 then L-4 else L-3-(z:ℤ)
def saves76 (z : ℕ) : ℕ := if z=0 then 2 else 0

theorem cutMargins76 {l j z : ℕ} {Q B w q b : P45}
    (t : RootLine38 (2*l+1) (0,0) Q B j z w q b) (above : ¬below74 (l:ℤ) 1 w) :
    (∀ s, 2*(l:ℤ)-3-(j:ℤ)≤sideDist42 (2*l+1) s w) ∧
      (l:ℤ)-1≤(j:ℤ) := by
  have caps := rootLineCaps38 t
  simp only [below74] at above
  simp only [Prod.fst,Prod.snd,zero_add] at caps
  refine ⟨?_,by omega⟩
  apply uniform68.mp
  simp [Edge]
  omega

/-- T counts from the original three pieces, not from the
second opening move, the crossing, or either remount. -/
structure NamedBill76 (l T : ℕ) where
  j0 : ℕ
  z0 : ℕ
  rem : ℕ
  w : P45
  q : P45
  b : P45
  pre : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j0 (2+z0) w q b
  cross : ¬below74 (l:ℤ) 1 w
  count : (l:ℤ)-1≤(j0:ℤ)
  time : 2+j0+z0+rem=T
  meter : Meter76 (2*l+1) rem w q b (2*(l:ℤ)-3-(j0:ℤ)) (book76 l z0) (saves76 z0)

theorem NamedBill76.actual {l T : ℕ} (a : NamedBill76 l T) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (a.j0+a.meter.j) (2+a.z0+a.meter.z)
      a.meter.w a.meter.q a.meter.b := joinTrace70 a.pre a.meter.path

theorem NamedBill76.rootTime {l T : ℕ} (a : NamedBill76 l T) :
    2+a.j0+a.z0+a.meter.j+a.meter.z+a.meter.k=T := by
  have t := a.time
  have u := a.meter.time
  omega

theorem NamedBill76.rootClock {l T : ℕ} (a : NamedBill76 l T) :
    8*(l:ℤ)-15+(a.z0:ℤ)≤3*(T:ℤ)+(a.meter.p:ℤ) := by
  have t := a.time
  have b := a.meter.clock
  by_cases z : a.z0=0
  · simp [book76,saves76,z] at b
    omega
  · simp [book76,saves76,z] at b
    omega

theorem NamedBill76.rootQuarter {l T : ℕ} (a : NamedBill76 l T) {C : ℤ}
    (h : 4*(a.meter.p:ℤ)≤3*(a.meter.z:ℤ)+C) :
    38*(l:ℤ)-66+7*(a.z0:ℤ)≤15*(T:ℤ)+C := by
  have t := a.time
  have b := a.meter.quarter C h
  by_cases z : a.z0=0
  · simp [book76,saves76,z] at b
    omega
  · simp [book76,saves76,z] at b
    omega

/-- One actual early change of the Black reply. For every White
strategy on this opening branch, stay fresh until the first
crossing or the first early Queen. In the latter case switch
once to the monotone charged phase. No third remount assumption. -/
theorem billAfterPair76 {l k : ℕ} {Q A B : P45} (big : 9≤l)
    (opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 2 (0,0) Q A)
    (pair0 : OneHotPair76 l Q A B) (win : Win (2*l+1) k (0,0) Q A) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) := by
  have rootStart := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by push_cast; omega) (by omega)
  rcases followOneHot76 big pair0 win with long|fresh|⟨a,sz⟩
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

theorem billAfterTwo76 {l k : ℕ} {Q : P45} (big : 9≤l)
    (opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 2 (0,0) Q (inwardSeat75 l))
    (clear : ClearSix76 l Q) (win : Win (2*l+1) k (0,0) Q (inwardSeat75 l)) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) :=
  billAfterPair76 big opening (sixPair76 big clear) win

theorem namedBill76 {l k : ℕ} (big : 9≤l)
    (win : Win (2*l+1) k (0,0) (qOld74 l) (inwardSeat75 l)) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) :=
  billAfterTwo76 big (namedInward75 (k:=k) big).1 (namedClear76 l) win

local macro "opening76" : tactic =>
  `(tactic| (simp [atL74,orig38,add45,OnBoard,DefenseLine,close57,
    KAdj,abs_le,Prod.ext_iff] at * <;> omega))

theorem rootSecondPath76 {l : ℕ} {Q A : P45} (big : 9≤l)
    (second : WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) Q)
    (rep : BMove (2*l+1) (0,0) Q (qSeed74 l) A) (nq : A≠Q) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 2 (0,0) Q A := by
  have first := nFirstRep74 big
  have root : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (qSeed74 l) :=
    .queen .nil (nFirst74 big) (by opening76) first.1 first.2
  rcases second with K|Qc
  · exact (K.2.2.1.1 rfl).elim
  · exact root.queen (Or.inr Qc) (changed41 Qc.2.2.2.2) rep nq

/-- Any second actual White Queen after the same first Black
reply can use the interface if the new ray avoids the six seats.
The Black prefix is chosen on the actual move, not later. -/
theorem clearSecond76 {l k : ℕ} {Q : P45} (big : 9≤l)
    (second : WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) Q)
    (clear : ClearSix76 l Q) (win : Win (2*l+1) k (0,0) Q (inwardSeat75 l)) :
    3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) := by
  have rep : BMove (2*l+1) (0,0) Q (qSeed74 l) (inwardSeat75 l) ∧ inwardSeat75 l≠Q :=
    legalOff57 (by opening76) (by opening76) (by opening76) (clear (1,0) (by decide))
  exact billAfterTwo76 big (rootSecondPath76 big second rep.1 rep.2) clear win

/-- Comparison with the nominal old score/cap on the same
2+j+z entry clock. The old threshold cost, rather than the
minimum score of all six seats, is the correct comparison. -/
theorem oneTransfer76 {L j : ℤ} {z : ℕ} :
    let oldE := 2*L-2-j
    let oldF := L-5-(z:ℤ)
    let newE := 2*L-3-j
    let newF := book76 L z
    let s := (saves76 z:ℤ)
    (3*newE+2*newF-6+s)-(3*oldE+2*oldF-6)=1 ∧
    (15*newE+8*newF-27+4*s)-(15*oldE+8*oldF-27)=1 := by
  dsimp
  by_cases z0 : z=0 <;> simp [book76,saves76,z0] <;> omega

#print axioms cutMargins76
#print axioms NamedBill76.actual
#print axioms NamedBill76.rootTime
#print axioms NamedBill76.rootClock
#print axioms NamedBill76.rootQuarter
#print axioms billAfterPair76
#print axioms billAfterTwo76
#print axioms rootSecondPath76
#print axioms namedBill76
#print axioms clearSecond76
#print axioms oneTransfer76
end OMA.S_oeis_a225551.SolLower76
