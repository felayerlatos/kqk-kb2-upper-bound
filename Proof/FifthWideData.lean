import FifthWideTables
import NearWestJoin

namespace OMA.S_oeis_a225551.NearWestFifth
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper111 SolUpper112 NearWestTrial
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def lagList5 : List ℤ := [-1,0,1]
def seamList5 : List ℤ := [1,2,3,4,6,7,8]

def wideCheck5 : Bool :=
  lagList5.all (fun j => first112.all fun d =>
    checkMenu112 (j,6) (settle112 d) d
      (fun f => auditWide5 1 8 10 (j,6) (settle112 d) f (wideArms5 j d f))) &&
  lagList5.all (fun j => seamList5.all (fun c =>
    !decide (j≤c-2) || auditWide5 4 10 (2*c-6) (j,6) (c,5) zero110 (seamPlan5 j c)))

theorem widePacked5 : wideCheck5=true := by native_decide

theorem lagListMem5 {j : ℤ} (h : |j|≤1) : j∈lagList5 := by
  simp [abs_le] at h
  simp [lagList5]
  omega

theorem seamListMem5 {c : ℤ} (h : 1≤c ∧ c≤8 ∧ c≠5) : c∈seamList5 := by
  simp [seamList5]
  omega

theorem wideMenuCertified5 {j : ℤ} (hj : |j|≤1) {d : P} (hd : d∈first112) :
    checkMenu112 (j,6) (settle112 d) d
      (fun f => auditWide5 1 8 10 (j,6) (settle112 d) f (wideArms5 j d f))=true := by
  have p := widePacked5
  simp only [wideCheck5,Bool.and_eq_true] at p
  exact List.all_eq_true.mp (List.all_eq_true.mp p.1 j (lagListMem5 hj)) d hd

theorem seamPlanCertified5 {j c : ℤ} (hj : |j|≤1) (hc : 1≤c ∧ c≤8 ∧ c≠5)
    (cap : j≤c-2) :
    auditWide5 4 10 (2*c-6) (j,6) (c,5) zero110 (seamPlan5 j c)=true := by
  have p := widePacked5
  simp only [wideCheck5,Bool.and_eq_true] at p
  have a := List.all_eq_true.mp (List.all_eq_true.mp p.2 j (lagListMem5 hj)) c (seamListMem5 hc)
  simpa only [decide_eq_true cap,Bool.not_true,Bool.false_or] using a

theorem fifthFarStrip {s : ℕ} (size : 14≤s) {i x : ℤ} (west : 10≤x)
    (far : x≤(s:ℤ)-6) (near : |i-x|≤1) :
    Win (2*s+3) (2*s) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
  let y : ℤ := (s:ℤ)-5
  let j : ℤ := i-x
  let c : ℤ := (s:ℤ)+3-x
  have h := curtainWide5 (n:=2*s+3) (k:=2*s) (x:=x) (y:=y) (c:=c) (j:=j)
     (by simp [roomWide5,y];omega) near (by dsimp [c];omega) (by dsimp [c];omega)
     (by omega) (by dsimp [y];omega) (by omega) (wideArms5 j) (fun d hd => wideMenuCertified5 (j:=j) near hd)
  convert h using 1 <;> (try simp [shift110,zero110,Prod.ext_iff,y,j,c]) <;> omega

theorem fifthSeam {s : ℕ} (size : 14≤s) {i x : ℤ} (west : 10≤x)
    (near : |i-x|≤1) (cap : i≤(s:ℤ)+1)
    (lane : 1≤(s:ℤ)+3-x ∧ (s:ℤ)+3-x≤8 ∧ (s:ℤ)+3-x≠5) :
    Win (2*s+3) (2*s) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
  let y : ℤ := (s:ℤ)-5
  let j : ℤ := i-x
  let c : ℤ := (s:ℤ)+3-x
  have h := soundWide5 4 (n:=2*s+3) (k:=2*s) (x:=x) (y:=y)
    (Cn:=10) (Cw:=2*c-6) (w:=(j,6)) (q:=(c,5)) (b:=zero110) (plan:=seamPlan5 j c)
    (by simp [roomWide5,y];omega) (by omega) (by omega)
    (by dsimp [y];omega) (by dsimp [c];omega)
    (seamPlanCertified5 near lane (by dsimp [j,c];omega))
  convert h using 1 <;> (try simp [shift110,zero110,Prod.ext_iff,y,j,c]) <;> omega

/-- Close **all** fifth pre-cut row seats allowed by the original
queen rectangle and the reachable white-king cap, at the inherited clock.
True-west x=0 is already covered by the older edge theorem. -/
theorem fifthWholeBoard98 {t : ℕ} (big : 16≤t) {i x : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1))
    (near : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (sq : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x ((t:ℤ)-7)) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-7) := by
  by_cases xz : x=0
  · exact knownReceivers105 (by omega) on near sq (Or.inr (Or.inl xz))
  have xp := sq.1.1
  by_cases shallow : x≤9
  · exact fifthBoard9831 big ⟨by omega,shallow⟩ near
  let s : ℕ := t-2
  have ss : 14≤s := by dsimp [s];omega
  have intS : (s:ℤ)=(t:ℤ)-2 := by dsimp [s];omega
  have farLeft : 10≤x := by omega
  have right := sq.2.1
  have diag := sq.2.2.2
  let c : ℤ := (s:ℤ)+3-x
  have ok : 1≤c ∧ c≠5 := by dsimp [c];omega
  have a : Win (2*s+3) (2*s) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
    by_cases far : 9≤c
    · exact fifthFarStrip ss farLeft (by dsimp [c] at far;omega) near
    · exact fifthSeam ss farLeft near (by omega) ⟨ok.1,by dsimp [c] at *;omega,ok.2⟩
  convert a using 1 <;> (try simp [board98,s,intS,Prod.ext_iff]) <;> omega

def skipFifth5 (t : ℕ) : ℤ → ℤ → ℤ → Prop := fun _ _ y => y=(t:ℤ)-7

/-- The conditional obligation now starts at row six or deeper.
It is not a closed proof of this opening's entire first response. -/
theorem leftAfterFifth5 {t : ℕ} (big : 38≤t)
    (R : leftRemainderSkipNW t (skipFifth5 t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (skipFifth5 t) ?_ R
  intro i x y on near sw cap eq
  change y=(t:ℤ)-7 at eq
  subst y
  exact fifthWholeBoard98 (by omega) on near cap sw

#print axioms widePacked5
#print axioms fifthFarStrip
#print axioms fifthSeam
#print axioms fifthWholeBoard98
#print axioms leftAfterFifth5
end OMA.S_oeis_a225551.NearWestFifth
