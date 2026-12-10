import L86Mouth

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68 SolLower69 SolLower71 SolLower72 SolLower81

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000

def AfterFeeWindow86 (n k : ℕ) (F : R45) (W Q B : P45) : Prop :=
  ReadyOrd86 n F W Q B ∧
    ∀ U, WMove n W Q B U Q →
      ∃ f, BMove n U Q B f ∧ f≠Q ∧ Keep45 n (floors45 n F) Q k U f ∧ ReadyOrd86 n F U Q f ∧
        ∀ V, WMove n U Q f V Q →
          ∃ g, BMove n V Q f g ∧ g≠Q ∧ Keep45 n (floors45 n F) Q k V g ∧ ReadyOrd86 n F V Q g

local macro "g86b" : tactic =>
  `(tactic| (simp [O81,Mouth81,loc72,pt71,orig38,diagC69,add45,shapeQ81,paidTwice81,paid81,
    uf71,frame172,frame072,dec68,book172,bump68,delay72,Prod.ext_iff,OnBoard,sideDist42,
    shortW72,chaseW72,firstLeft81,firstRight81,newQ81,beforeW81,beforeB81] at * <;> omega))

theorem oldGapActuallyEast86 {l : ℕ} (big : 12≤l) :
    RootLine38 (2*l+1) (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortF72)
      2 0 (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l beforeB81) ∧
    sideDist42 (2*l+1) .east (loc72 l shortW72)=sideDist42 (2*l+1) .east (loc72 l chaseW72)+1 ∧
    sideDist42 (2*l+1) .east (loc72 l chaseW72)=sideDist42 (2*l+1) .east (loc72 l beforeW81)+1 := by
  have a := earlyActualReply72 (l:=l) (by omega)
  have b := secondPursuit81 big
  exact ⟨(RootLine38.nil.king a.2.1 a.2.2 (by unfold chaseB72 shortQ72;g86b)).king b.1 b.2.1
    (by unfold shortQ72;g86b),by g86b,by g86b⟩

/-- Keep the old rooted two-charge witness intact. For either
actual reply at its second Q, the next two King turns and any
Queen at their exit have a same-clock ordinary-price defense. -/
theorem afterOldTwoFees86 {l k : ℕ} {f : P45} (big : 13≤l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
      (l-1+delay72 l+7) 4 (loc72 l beforeW81) (loc72 l newQ81) f ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 7 3 2 true (loc72 l beforeW81) (loc72 l newQ81) f ∧
    Bill68 (frame072 l) (paidTwice81 l) book172 3 2 ∧
    AfterFeeWindow86 (2*l+1) k (paidTwice81 l) (loc72 l beforeW81) (loc72 l newQ81) f := by
  obtain ⟨path,bank,bill,_⟩ := twoFees81 (by omega) rep
  refine ⟨path,bank,bill,?_⟩
  have mouth : Mouth81 (2*l+1) 1 (O81 l) (paidTwice81 l) := by
    refine ⟨by g86b,by g86b,by g86b,by g86b,?_⟩
    intro s
    cases s <;> g86b
  have W : add45 (O81 l) (0,2)=loc72 l beforeW81 := by g86b
  have Q : add45 (O81 l) shapeQ81=loc72 l newQ81 := by g86b
  rcases finalMenu81 rep with a|a
  · have e : add45 (O81 l) (-1,-1)=f := by rw [a];g86b
    have h := mouthNoFastFee86 (k:=k) (e:= -1) (by decide) mouth (Or.inl rfl)
    dsimp only at h
    rw [W,Q,e] at h
    exact h
  · have e : add45 (O81 l) (1,-1)=f := by rw [a];g86b
    have h := mouthNoFastFee86 (k:=k) (e:=1) (by decide) mouth (Or.inr rfl)
    dsimp only at h
    rw [W,Q,e] at h
    exact h

theorem uniqueSat86 {M F R : R45} {z p : ℕ} (bill : Bill68 M F R z p)
    {s t : Side42} (A : Sat72 R z p s) (B : Sat72 R z p t) : s=t := by
  by_contra h
  have nn (a : Side42) := (bill.2.1 a).1
  have total := bill.2.2.1
  have l := nn .west
  have r := nn .east
  have b := nn .south
  have n := nn .north
  cases s <;> cases t <;> simp [Sat72,total68] at * <;> omega

/-- Two actual four-face payments open the transverse room, even
when a transverse face previously had no spare layer. This is a
geometric promotion, not an assumption of initially warm stock. -/
theorem pairOpensMouth86 {n r : ℕ} {O : P45} {F : R45}
    (before : floors45 n F O) (south : F .south=O.2)
    (depth : ∀ s, 2*(r:ℤ)+5≤F s) :
    Mouth81 n r (add45 O (0,-2)) (fun s=>F s-4) := by
  have a := before .west
  have b := before .east
  have c := before .north
  refine ⟨?_,?_,?_,?_,?_⟩
  · g86b
  · g86b
  · g86b
  · g86b
  · intro s
    have h := depth s
    dsimp only
    omega

/-- A pair with the same relative endpoint as the documented fast
gap may start with a cold transverse face. No symmetry of the
original chess root is used in this local transfer. -/
theorem afterTranslatedPair86 {n r k : ℕ} {O : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (dir : e= -1 ∨ e=1)
    (before : floors45 n F O) (south : F .south=O.2)
    (depth : ∀ s, 2*(r:ℤ)+5≤F s) :
    AfterFeeWindow86 n k (fun s=>F s-4) O (add45 O (0,-1)) (add45 O (e,-3)) := by
  have m := pairOpensMouth86 before south depth
  have v := mouthNoFastFee86 (k:=k) pos m dir
  dsimp only at v
  have w : add45 (add45 O (0,-2)) (0,2)=O := by g86b
  have q : add45 (add45 O (0,-2)) shapeQ81=add45 O (0,-1) := by g86b
  have b : add45 (add45 O (0,-2)) (e,-1)=add45 O (e,-3) := by g86b
  rw [w,q,b] at v
  exact v

#print axioms pairOpensMouth86
#print axioms afterTranslatedPair86
#print axioms oldGapActuallyEast86
#print axioms afterOldTwoFees86
#print axioms uniqueSat86
end OMA.S_oeis_a225551.SolLower86

