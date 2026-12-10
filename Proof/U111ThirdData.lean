import U111ThirdRules

namespace OMA.S_oeis_a225551.SolUpper111
open SolUpper98 SolUpper100
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def thirdTable111 : Array ThirdRow111 := #[
  ⟨-1,6,(1,-2),[⟨(-1,-1),.north,581⟩,⟨(-1,1),.north,481⟩,⟨(0,1),.north,276⟩]⟩,
  ⟨0,6,(1,-2),[⟨(-1,-1),.north,771⟩,⟨(-1,1),.north,675⟩,⟨(0,1),.north,475⟩]⟩,
  ⟨1,6,(1,-2),[⟨(-1,-1),.west,1070⟩,⟨(-1,1),.west,949⟩,⟨(0,1),.north,672⟩]⟩,
  ⟨-1,7,(1,-3),[⟨(-1,0),.north,537⟩,⟨(-1,1),.north,480⟩,⟨(0,-1),.north,377⟩,⟨(0,1),.north,275⟩]⟩,
  ⟨0,7,(1,-3),[⟨(-1,0),.north,730⟩,⟨(-1,1),.north,674⟩,⟨(0,-1),.north,577⟩,⟨(0,1),.north,474⟩]⟩,
  ⟨1,7,(1,-3),[⟨(-1,0),.west,1027⟩,⟨(-1,1),.west,947⟩,⟨(0,-1),.north,768⟩,⟨(0,1),.north,671⟩]⟩,
  ⟨-1,8,(-3,3),[⟨(-1,-1),.west,1064⟩,⟨(-1,0),.north,523⟩,⟨(0,-1),.west,1060⟩,⟨(0,1),.west,930⟩,⟨(1,0),.west,1012⟩,⟨(1,1),.west,923⟩]⟩,
  ⟨0,8,(-3,3),[⟨(-1,-1),.west,1069⟩,⟨(-1,0),.north,716⟩,⟨(0,-1),.west,1063⟩,⟨(0,1),.north,456⟩,⟨(1,0),.west,1015⟩,⟨(1,1),.west,929⟩]⟩,
  ⟨1,8,(-3,3),[⟨(-1,-1),.west,1073⟩,⟨(-1,0),.north,880⟩,⟨(0,-1),.west,1068⟩,⟨(0,1),.west,946⟩,⟨(1,0),.north,513⟩,⟨(1,1),.north,450⟩]⟩]

def thirdRow111 (c : ℕ) (i : ℤ) : ThirdRow111 :=
  thirdTable111[(c-6)*3+(i+1).toNat]?.getD ⟨0,0,(0,0),[]⟩

def checkThirdTag111 (c : ℕ) (i : ℤ) : Bool :=
  let r := thirdRow111 c i
  decide (r.cut=c ∧ r.lag=i) && checkThird111 r

def checkThirdPack111 : Bool :=
  ([6,7,8]:List ℕ).all fun c =>
    ([-1,0,1]:List ℤ).all fun i => checkThirdTag111 c i

theorem thirdPacked111 : checkThirdPack111=true := by native_decide

theorem thirdAt111 {c : ℕ} {i : ℤ} (hc : c∈([6,7,8]:List ℕ)) (hi : i∈([-1,0,1]:List ℤ)) :
    (thirdRow111 c i).cut=c ∧ (thirdRow111 c i).lag=i ∧ checkThird111 (thirdRow111 c i)=true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp thirdPacked111 c hc) i hi
  simp only [checkThirdTag111,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

/-- Third row off the adjacent true-West strip. The two intermediate
columns use a diagonal queen move, and the entire much farther
band uses one horizontal queen move then chooses North or West
according to the actual Black reply. -/
theorem thirdRowWide111 {t : ℕ} (big : 38≤t) {i x : ℤ}
    (near : |i-x|≤1) (west : 8≤x)
    (box : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x ((t:ℤ)-5)) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-5) := by
  by_cases central : (t:ℤ)-4≤x
  · exact thirdRowCenter111 big near central box
  let gap : ℤ := (t:ℤ)+1-x
  have gl : 6≤gap := by dsimp [gap];omega
  have ww : i-x∈([-1,0,1]:List ℤ) := by simp [abs_le] at near;simp;omega
  let q : ℕ := min 8 gap.toNat
  have qq : q∈([6,7,8]:List ℕ) := by
    dsimp [q]
    rw [min_def]
    split <;> simp <;> omega
  have qe : q=8 ∨ (q:ℤ)=gap := by
    unfold q
    rw [min_def]
    split <;> omega
  have qm : (q:ℤ)≤gap := by unfold q;rw [min_def];split <;> omega
  obtain ⟨cc,lag,ok⟩ := thirdAt111 qq ww
  apply checkedThird111 big (r:=thirdRow111 q (i-x)) lag.symm near west
  · rw [cc];exact qm
  · rw [cc];exact qe
  · exact ok

#print axioms thirdPacked111
#print axioms thirdRowWide111
end OMA.S_oeis_a225551.SolUpper111
