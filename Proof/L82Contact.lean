import L76Ledger
import L72Root

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower75 SolLower76
open private changed41 from L41Rebate
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The deeper six-square invariant remains centered. It does not
chase the White King down the old southwest sales corridor. -/
def deepContact82 : List P45 := [(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]

/-- This second pane also covers the last three hot waypoints of
the actual old corridor and the return from the cold predecessor. -/
def priorPane82 : List P45 :=
  [(-2,-2),(-2,-1),(-1,-3),(-1,0),(0,-3),(0,-2),(0,1),(1,-1),(1,1),(2,-1),(2,0)]

abbrev preSaleReturn82 (l : ℕ) := loc72 l (-1,-3)

local macro "g82c" : tactic =>
  `(tactic| (simp [preSaleReturn82,loc72,pt71,diagC69,add45,sub45,cyW71,cyQ71,cyB71,soldW72,unsoldB72,
    OnBoard,KAdj,abs_le,close57,Apart,Prod.ext_iff,DefenseLine,sideDist42,uf71,
    dec68,frame072,width45,floors45,Stock68,plus75] at * <;> omega))

theorem deepContactHold82 {l k : ℕ} {w b : P45} (size : 9≤l) (hb : b∈deepContact82) :
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (frame072 l) 2)) (cyQ71 l) k w (loc72 l b) := by
  have static := reserveCertified69 (by decide : reserveCheck69 (3,2) deepContact82=true)
  have fit (v : P45) (h : v∈deepContact82) : floors45 (2*l+1) (plus75 (frame072 l) 2) (loc72 l v) := by
    simp [deepContact82] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g82c
  exact keepTranslated71 (by intro s; g82c) static fit hb

theorem priorHot82 {l k : ℕ} {w b : P45} (size : 9≤l) (hb : b∈priorPane82) :
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (frame072 l) 1)) (cyQ71 l) k w (loc72 l b) := by
  have static := reserveCertified69 (by decide : reserveCheck69 (3,2) priorPane82=true)
  have fit (v : P45) (h : v∈priorPane82) : floors45 (2*l+1) (plus75 (frame072 l) 1) (loc72 l v) := by
    simp [priorPane82] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g82c
  exact keepTranslated71 (by intro s; g82c) static fit hb

/-- No guessed next King direction. One common reply is legal
against EVERY King move at the old prospective sale. -/
theorem preSaleKing82 {l k : ℕ} {U : P45} (size : 9≤l)
    (m : WMove (2*l+1) (soldW72 l) (cyQ71 l) (unsoldB72 l) U (cyQ71 l)) :
    BMove (2*l+1) U (cyQ71 l) (unsoldB72 l) (preSaleReturn82 l) ∧
    preSaleReturn82 l≠cyQ71 l ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (frame072 l) 1)) (cyQ71 l) k U (preSaleReturn82 l) := by
  have adj : KAdj (soldW72 l) U := by
    rcases m with K|q
    · exact K.2.2.1
    · exact (changed41 q.2.2.2.2 rfl).elim
  have rep := legalOff57 (n:=2*l+1) (w:=U) (q:=cyQ71 l) (b:=unsoldB72 l) (f:=preSaleReturn82 l)
    (by g82c) (by g82c) (by g82c) (by g82c)
  exact ⟨rep.1,rep.2,priorHot82 size (by decide)⟩

structure TwoOrdinary82 (n T : ℕ) (A Q0 B0 : P45) (M F R : R45) (Z P : ℕ) where
  first : RelayOne75 n T A Q0 B0 F
  second : DonorExit71 n first.k first.w first.q first.b M (dec68 F none) R (Z+1) P
  allMoves : RootLine38 n A Q0 B0 (first.j+second.j) 2 second.w second.q second.b
  clock : first.j+1+second.j+1+second.k=T

/-- The first handover needs just TWO spare physical layers,
not the three used to get a deeper twice-heated relay. After the
first direct remount the second move only needs ordinary stock.
Both are actual turns, each charged once, with no face quotes. -/
theorem twoOrdinaryTight82 {n T Z P : ℕ} {w q b : P45} {M F R : R45}
    (deep : ∀ s, 3≤F s) (wide : width45 n F)
    (hold : Keep45 n (floors45 n (plus75 F 2)) q T w b)
    (bill : Bill68 M F R Z P) (st : Start n w q b) (win : Win n T w q b) :
    Nonempty (TwoOrdinary82 n T w q b M F R Z P) := by
  obtain ⟨a⟩ := relayOne75 (fun s => by have d := deep s; omega) wide hold st win
  have down (s : Side42) : dec68 F none s≤F s := by simp [dec68]
  have deep' (s : Side42) : 2≤dec68 F none s := by have d := deep s; simp [dec68]; omega
  have eq : (fun s => dec68 F none s+1)=F := by funext s; simp [dec68]
  obtain ⟨b⟩ := sponsorExit71 deep' (widthDown68 wide down) (eq.symm ▸ a.keep)
    (billFree68 bill) a.start a.tail
  have h := a.clock
  have u := b.time
  exact ⟨⟨a,b,joinTrace70 a.path b.line,by omega⟩⟩

theorem contactTwo82 {l T : ℕ} (size : 9≤l)
    (win : Win (2*l+1) T (cyW71 l) (cyQ71 l) (cyB71 l)) :
    Nonempty (TwoOrdinary82 (2*l+1) T (cyW71 l) (cyQ71 l) (cyB71 l)
      (frame072 l) (frame072 l) (fun _=>0) 0 0) := by
  exact twoOrdinaryTight82 (by intro s; g82c) (by g82c)
    (deepContactHold82 size (by decide : ((2,0):P45)∈deepContact82))
    (by simp [Bill68,total68]) (rootStart72 size) win

/-- A deliberately ordinary history is admitted by the Bank
kernel. Required Stock at the actual current endpoint is supplied
separately when resuming; it is not assumed from this syntax. -/
theorem ordinaryTrace82 {n j z : ℕ} {A Q0 B0 w q b : P45}
    (path : RootLine38 n A Q0 B0 j z w q b) :
    BankLine68 n A Q0 B0 j z 0 true w q b := by
  induction path with
  | nil => exact .nil
  | king _ m n e ih => exact ih.king m n e
  | queen _ m e n no ih => exact ih.armed m e n no

#print axioms deepContactHold82
#print axioms preSaleKing82
#print axioms twoOrdinaryTight82
#print axioms contactTwo82
#print axioms ordinaryTrace82
end OMA.S_oeis_a225551.SolLower82
