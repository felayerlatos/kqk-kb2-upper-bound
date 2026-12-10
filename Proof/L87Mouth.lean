import L87Quiet
import L86Bridge

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower81 SolLower86
open private kingWalk86 from L86Mouth
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2450000

local macro "g87m" : tactic =>
  `(tactic| (simp [Mouth81,Room81,Window81,OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,
    shapeQ81,add45,sub45,sideDist42,floors45,width45,farK68,DefenseLine,Stock68,dec68,
    shortWhite86,shortBlack86] at * <;> omega))

theorem twoDeepMouth87 {n r : ℕ} {O w : P45} {F : R45} {e : ℤ} {i : ℕ}
    (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1) (small : i=1 ∨ i=2) (low : O.2≤w.2) :
    EntryStock87 n F w (add45 O ((i:ℤ)*e,-2)) := by
  rcases dir with rfl|rfl <;> rcases small with rfl|rfl <;>
    refine Or.inr ⟨.south,⟨?_,?_⟩,?_⟩
  all_goals first
    | (intro s ne; cases s <;> (first | contradiction | g87m))
    | (intro s; cases s <;> g87m)
    | g87m

def QuietWindow87 (n : ℕ) (F : R45) (W Q B : P45) : Prop :=
  QuietSeed87 n F W Q B ∧
    ∀ U, WMove n W Q B U Q →
      ∃ f,BMove n U Q B f ∧ f≠Q ∧ (∀ k,Keep45 n (floors45 n F) Q k U f) ∧ QuietSeed87 n F U Q f ∧
        ∀ V, WMove n U Q f V Q →
          ∃ g,BMove n V Q f g ∧ g≠Q ∧ (∀ k,Keep45 n (floors45 n F) Q k V g) ∧ QuietSeed87 n F V Q g

/-- Horizontal position of the initial White king is unrestricted.
A low second King step on the far side of the stripe has a
different, stocked response. The exact near case is the same
protected-check calculation as in lower86, not a new scan. -/
theorem mouthQuietWindow87 {n r : ℕ} {O W : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1)
    (highW : O.2+2≤W.2) :
    QuietWindow87 n F W (add45 O shapeQ81) (add45 O (e,-1)) := by
  have initial : Stock68 n F (add45 O (e,-1)) := by intro s; rcases dir with rfl|rfl <;> cases s <;> g87m
  have gap : Apart W (add45 O (e,-1)) := by g87m
  refine ⟨ordinarySeeds87 (Or.inl initial) (mouthStockOrd86 pos room initial gap),?_⟩
  intro U first
  have walk := kingWalk86 first
  have height : O.2+1≤U.2 := by g87m
  have far : farK68 U (add45 O (2*e,-2)) := by g87m
  have on : OnBoard n (add45 O (2*e,-2)) :=
    mouthPriceBoard86 pos room _ (by rcases dir with rfl|rfl <;> decide)
  have hop : KAdj (add45 O (e,-1)) (add45 O (2*e,-2)) := by rcases dir with rfl|rfl <;> g87m
  have sep : ¬close57 (add45 O (2*e,-2)) U := by g87m
  have off : ¬DefenseLine (add45 O shapeQ81) (add45 O (2*e,-2)) := by rcases dir with rfl|rfl <;> g87m
  have p := legalOff57 on hop sep off
  have good : (2*e,-2)∈OldShelf86 e := by simp [OldShelf86]
  have aux : EntryStock87 n F U (add45 O (2*e,-2)) :=
    twoDeepMouth87 (i:=2) room dir (Or.inr rfl) (by omega)
  have next : ReadyOrd86 n F U (add45 O shapeQ81) (add45 O (2*e,-2)) :=
    mouthFarOrd86 (i:=2) pos room dir (Or.inr rfl) (by simpa using far)
  refine ⟨_,p.1,p.2,fun k=>shortShelfKeep86 (k:=k) room dir good,ordinarySeeds87 aux next,?_⟩
  intro V second
  have walk2 := kingWalk86 second
  have low : O.2≤V.2 := by g87m
  have step {q : P45} (which : q=(e,-2) ∨ q=(3*e,-1) ∨ q=(e,-1))
      (sep : ¬close57 (add45 O q) V) :
      BMove n V (add45 O shapeQ81) (add45 O (2*e,-2)) (add45 O q) ∧
        add45 O q≠add45 O shapeQ81 ∧ ∀ k, Keep45 n (floors45 n F) (add45 O shapeQ81) k V (add45 O q) := by
    have legal : OnBoard n (add45 O q) :=
      mouthPriceBoard86 pos room _ (by rcases which with rfl|rfl|rfl <;> rcases dir with rfl|rfl <;> decide)
    have hop : KAdj (add45 O (2*e,-2)) (add45 O q) := by
      rcases which with rfl|rfl|rfl <;> rcases dir with rfl|rfl <;> g87m
    have off : ¬DefenseLine (add45 O shapeQ81) (add45 O q) := by
      rcases which with rfl|rfl|rfl <;> rcases dir with rfl|rfl <;> g87m
    have t := legalOff57 legal hop sep off
    refine ⟨t.1,t.2,fun k=>shortShelfKeep86 (k:=k) room dir ?_⟩
    rcases which with rfl|rfl|rfl <;> simp [OldShelf86]
  have auxV : EntryStock87 n F V (add45 O (e,-2)) := by
    simpa using twoDeepMouth87 (i:=1) room dir (Or.inl rfl) low
  by_cases high : O.2+1≤V.2
  · have t := step (Or.inl rfl) (by g87m)
    have head : farK68 V (add45 O ((1:ℤ)*e,-2)) := by g87m
    exact ⟨_,t.1,t.2.1,t.2.2,ordinarySeeds87 auxV (by simpa using mouthFarOrd86 (i:=1) pos room dir (Or.inl rfl) head)⟩
  · by_cases inner : e*(V.1-O.1)≤1
    · have t := step (Or.inr (Or.inl rfl)) (by rcases dir with rfl|rfl <;> g87m)
      have st : Stock68 n F (add45 O (3*e,-1)) := by intro s; rcases dir with rfl|rfl <;> cases s <;> g87m
      have away : Apart V (add45 O (3*e,-1)) := by rcases dir with rfl|rfl <;> g87m
      exact ⟨_,t.1,t.2.1,t.2.2,ordinarySeeds87 (Or.inl st) (mouthStockOrd86 pos room st away)⟩
    · by_cases outer : 3≤e*(V.1-O.1)
      · have t := step (Or.inr (Or.inr rfl)) (by rcases dir with rfl|rfl <;> g87m)
        have away : Apart V (add45 O (e,-1)) := by rcases dir with rfl|rfl <;> g87m
        exact ⟨_,t.1,t.2.1,t.2.2,ordinarySeeds87 (Or.inl initial) (mouthStockOrd86 pos room initial away)⟩
      · have land : V=add45 O (shortWhite86 e) := by rcases dir with rfl|rfl <;> g87m
        subst V
        have t := step (Or.inl rfl) (by rcases dir with rfl|rfl <;> g87m)
        exact ⟨_,t.1,t.2.1,t.2.2,ordinarySeeds87 auxV (fun k Q mv=>mouthNearMount86 pos room dir mv)⟩

local macro "g87b" : tactic =>
  `(tactic| (simp [O81,Mouth81,loc72,pt71,orig38,diagC69,add45,shapeQ81,paidTwice81,paid81,
    uf71,frame172,frame072,dec68,book172,bump68,delay72,Prod.ext_iff,OnBoard,sideDist42,
    shortW72,chaseW72,firstLeft81,firstRight81,newQ81,beforeW81,beforeB81] at * <;> omega))

/-- This extension is on both actual reply branches of the old
second paid move. The earlier direction choices are still a fixed
documented realized line, not a forced prefix of the original root. -/
theorem afterOldTwoFeesQuiet87 {l : ℕ} {f : P45} (big : 13≤l)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
      (l-1+delay72 l+7) 4 (loc72 l beforeW81) (loc72 l newQ81) f ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 7 3 2 true (loc72 l beforeW81) (loc72 l newQ81) f ∧
    Bill68 (frame072 l) (paidTwice81 l) book172 3 2 ∧
    QuietWindow87 (2*l+1) (paidTwice81 l) (loc72 l beforeW81) (loc72 l newQ81) f := by
  obtain ⟨path,bank,bill,_⟩ := afterOldTwoFees86 (k:=0) big rep
  refine ⟨path,bank,bill,?_⟩
  have mouth : Mouth81 (2*l+1) 1 (O81 l) (paidTwice81 l) := by
    refine ⟨by g87b,by g87b,by g87b,by g87b,?_⟩
    intro s
    cases s <;> g87b
  have Q : add45 (O81 l) shapeQ81=loc72 l newQ81 := by g87b
  have height : (O81 l).2+2≤(loc72 l beforeW81).2 := by g87b
  rcases finalMenu81 rep with a|a
  · have e : add45 (O81 l) (-1,-1)=f := by rw [a];g87b
    have h := mouthQuietWindow87 (e:= -1) (by decide) mouth (Or.inl rfl) height
    rw [Q,e] at h
    exact h
  · have e : add45 (O81 l) (1,-1)=f := by rw [a];g87b
    have h := mouthQuietWindow87 (e:=1) (by decide) mouth (Or.inr rfl) height
    rw [Q,e] at h
    exact h

#print axioms twoDeepMouth87
#print axioms mouthQuietWindow87
#print axioms afterOldTwoFeesQuiet87
end OMA.S_oeis_a225551.SolLower87
