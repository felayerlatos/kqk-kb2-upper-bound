import L86MouthRay
import L86Pace

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower81 SolLower82 SolLower84
open private changed41 from L41Rebate
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2400000

def OldShelf86 (e : ℤ) : List P45 :=
  [(3*e,-1),(3*e,0),(2*e,-2),(2*e,0),(e,-2),(e,-1)]

def ReadyOrd86 (n : ℕ) (F : R45) (w q b : P45) : Prop :=
  ∀ (k : ℕ) (Q : P45), WMove n w q b w Q → Mount68 n k (dec68 F none) w Q b

local macro "g86s" : tactic =>
  `(tactic| (simp [Mouth81,Room81,Window81,OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,
    shapeQ81,add45,sub45,sideDist42,floors45,width45,farK68,DefenseLine,Stock68,dec68,
    shortWhite86,shortBlack86] at * <;> omega))

theorem shortShelfFits86 {n r : ℕ} {O p : P45} {F : R45} {e : ℤ}
    (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1) (mem : p∈OldShelf86 e) :
    floors45 n F (add45 O p) := by
  intro a
  simp [OldShelf86] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases dir with rfl|rfl <;> cases a <;> g86s

theorem shortShelfKeep86 {n r k : ℕ} {O w p : P45} {F : R45} {e : ℤ}
    (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1) (mem : p∈OldShelf86 e) :
    Keep45 n (floors45 n F) (add45 O shapeQ81) k w (add45 O p) := by
  have h : Static61 shapeQ81 (OldShelf86 e) := by
    rcases dir with rfl|rfl <;> exact reserveCertified69 (by decide)
  exact keepTranslated71 (by intro s;have v := room.2.2.2.2 s;omega) h
    (fun _ m=>shortShelfFits86 room dir m) mem

theorem mouthStockOrd86 {n r : ℕ} {O w q b : P45} {F : R45}
    (pos : 1≤r) (room : Mouth81 n r O F) (stocks : Stock68 n F b) (away : Apart w b) :
    ReadyOrd86 n F w q b := by
  intro k Q mv
  have deep (s : Side42) : 2≤F s := by have v := room.2.2.2.2 s;omega
  have floors (s : Side42) : F s≤sideDist42 n s b := by have x := stocks s;omega
  have wd : width45 n F := by g86s
  obtain ⟨f,r,z⟩ := reuseStock68 (k:=k) deep wd floors (noBQueen84 mv) away stocks
  exact ⟨f,r,z.imp id (fun a=>a.1)⟩

theorem mouthFarOrd86 {n r : ℕ} {O w q : P45} {F : R45} {e : ℤ} {i : ℕ}
    (pos : 1≤r) (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1) (small : i=1 ∨ i=2)
    (far : farK68 w (add45 O ((i:ℤ)*e,-2))) :
    ReadyOrd86 n F w q (add45 O ((i:ℤ)*e,-2)) := by
  intro k Q mv
  have deep (s : Side42) : 2≤F s := by have v := room.2.2.2.2 s;omega
  have wd : width45 n F := by g86s
  have debt : OneDebt70 n F .south (add45 O ((i:ℤ)*e,-2)) := by
    constructor
    · intro s
      rcases dir with rfl|rfl <;> rcases small with rfl|rfl <;> cases s <;> g86s
    · intro s ne
      rcases dir with rfl|rfl <;> rcases small with rfl|rfl <;> cases s <;> (first | contradiction | g86s)
  exact oneDebtFar73 far deep wd debt (noBQueen84 mv)

private theorem kingWalk86 {n : ℕ} {w q b U : P45} (m : WMove n w q b U q) :
    KAdj w U := by
  rcases m with yes|no
  · exact yes.2.2.1
  · exact (changed41 no.2.2.2.2 rfl).elim

/-- For either translated mouth of the lower81 charged cycle,
accept an immediate Queen relocation or each of the next two
actual White King turns. Any Queen at any one of these interfaces
has a legal reply at the ordinary debit with all-horizon Keep.
This does not forbid a charge after a longer King run. -/
theorem mouthNoFastFee86 {n r k : ℕ} {O : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1) :
    let W := add45 O (0,2)
    let Q := add45 O shapeQ81
    let B := add45 O (e,-1)
    ReadyOrd86 n F W Q B ∧
      ∀ U, WMove n W Q B U Q →
        ∃ f,BMove n U Q B f ∧ f≠Q ∧ Keep45 n (floors45 n F) Q k U f ∧
          ReadyOrd86 n F U Q f ∧
            ∀ V, WMove n U Q f V Q →
              ∃ g,BMove n V Q f g ∧ g≠Q ∧ Keep45 n (floors45 n F) Q k V g ∧
                ReadyOrd86 n F V Q g := by
  dsimp only
  have initial : Stock68 n F (add45 O (e,-1)) := by intro s;rcases dir with rfl|rfl <;> cases s <;> g86s
  have gap : Apart (add45 O (0,2)) (add45 O (e,-1)) := by rcases dir with rfl|rfl <;> g86s
  refine ⟨mouthStockOrd86 pos room initial gap,?_⟩
  intro U first
  have walk := kingWalk86 first
  have height : O.2+1≤U.2 := by g86s
  have far : farK68 U (add45 O (2*e,-2)) := by g86s
  have on : OnBoard n (add45 O (2*e,-2)) :=
    mouthPriceBoard86 pos room _ (by rcases dir with rfl|rfl <;> decide)
  have hop : KAdj (add45 O (e,-1)) (add45 O (2*e,-2)) := by rcases dir with rfl|rfl <;> g86s
  have sep : ¬close57 (add45 O (2*e,-2)) U := by g86s
  have off : ¬DefenseLine (add45 O shapeQ81) (add45 O (2*e,-2)) := by rcases dir with rfl|rfl <;> g86s
  have p := legalOff57 on hop sep off
  have good : (2*e,-2)∈OldShelf86 e := by simp [OldShelf86]
  have next : ReadyOrd86 n F U (add45 O shapeQ81) (add45 O (2*e,-2)) :=
    mouthFarOrd86 (i:=2) pos room dir (Or.inr rfl) (by simpa using far)
  refine ⟨_,p.1,p.2,shortShelfKeep86 room dir good,next,?_⟩
  intro V second
  have walk2 := kingWalk86 second
  have low : O.2≤V.2 := by g86s
  have xbounds : -2≤V.1-O.1 ∧ V.1-O.1≤2 := by g86s
  have step {q : P45} (which : q=(e,-2) ∨ q=(3*e,-1))
      (sep : ¬close57 (add45 O q) V) :
      BMove n V (add45 O shapeQ81) (add45 O (2*e,-2)) (add45 O q) ∧
        add45 O q≠add45 O shapeQ81 ∧ Keep45 n (floors45 n F) (add45 O shapeQ81) k V (add45 O q) := by
    have legal : OnBoard n (add45 O q) :=
      mouthPriceBoard86 pos room _ (by rcases which with rfl|rfl <;> rcases dir with rfl|rfl <;> decide)
    have hop : KAdj (add45 O (2*e,-2)) (add45 O q) := by
      rcases which with rfl|rfl <;> rcases dir with rfl|rfl <;> g86s
    have off : ¬DefenseLine (add45 O shapeQ81) (add45 O q) := by
      rcases which with rfl|rfl <;> rcases dir with rfl|rfl <;> g86s
    have t := legalOff57 legal hop sep off
    refine ⟨t.1,t.2,shortShelfKeep86 room dir ?_⟩
    rcases which with rfl|rfl <;> simp [OldShelf86]
  by_cases high : O.2+1≤V.2
  · have t := step (Or.inl rfl) (by g86s)
    have head : farK68 V (add45 O ((1:ℤ)*e,-2)) := by g86s
    exact ⟨_,t.1,t.2.1,t.2.2,by simpa using mouthFarOrd86 (i:=1) pos room dir (Or.inl rfl) head⟩
  · by_cases inner : e*(V.1-O.1)≤1
    · have t := step (Or.inr rfl) (by rcases dir with rfl|rfl <;> g86s)
      have st : Stock68 n F (add45 O (3*e,-1)) := by intro s;rcases dir with rfl|rfl <;> cases s <;> g86s
      have away : Apart V (add45 O (3*e,-1)) := by rcases dir with rfl|rfl <;> g86s
      exact ⟨_,t.1,t.2.1,t.2.2,mouthStockOrd86 pos room st away⟩
    · have land : V=add45 O (shortWhite86 e) := by rcases dir with rfl|rfl <;> g86s
      subst V
      have t := step (Or.inl rfl) (by rcases dir with rfl|rfl <;> g86s)
      exact ⟨_,t.1,t.2.1,t.2.2,fun k Q mv => mouthNearMount86 pos room dir mv⟩

/-- The replacement neither resets the account nor asks for a
different remaining clock. A live continuation carries the very
same new floor, Z+1, and unchanged P and face charges. -/
theorem ordinaryHandoff86 {n T z p : ℕ} {w q b Q : P45} {M F R : R45}
    (ready : ReadyOrd86 n F w q b) (bill : Bill68 M F R z p)
    (st : Start n w q b) (mv : WMove n w q b w Q)
    (all : ∀ f,BMove n w Q b f → f≠Q ∧ Win n T w Q f) :
    ∃ f, BMove n w Q b f ∧ Start n w Q f ∧ Win n T w Q f ∧
      Keep45 n (floors45 n (dec68 F none)) Q T w f ∧ Bill68 M (dec68 F none) R (z+1) p := by
  obtain ⟨f,rep,h⟩ := ready T Q mv
  obtain ⟨no,tail⟩ := all f rep
  exact ⟨f,rep,stepStart st mv rep no,tail,h.resolve_left no,billFree68 bill⟩

#print axioms mouthNoFastFee86
#print axioms ordinaryHandoff86
end OMA.S_oeis_a225551.SolLower86

