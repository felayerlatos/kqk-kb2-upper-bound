import L72Trap
import L69Origin

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false

local macro "num72" : tactic =>
  `(tactic| (simp [loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68] at * <;> omega))

theorem kStep72 {l : ℕ} {w q b U f : P45}
    (ou : OnBoard (2*l+1) (loc72 l U)) (of : OnBoard (2*l+1) (loc72 l f))
    (wk : KAdj w U) (un : U≠q) (away : ¬close57 U b)
    (bk : KAdj b f) (bf : ¬close57 f U) (off : ¬DefenseLine q f) :
    WMove (2*l+1) (loc72 l w) (loc72 l q) (loc72 l b) (loc72 l U) (loc72 l q) ∧
    BMove (2*l+1) (loc72 l U) (loc72 l q) (loc72 l b) (loc72 l f) ∧ loc72 l f≠loc72 l q := by
  exact ⟨kMove71 ou wk un away,reply71 of bk bf off⟩

def delay72 (l : ℕ) : ℕ := if l%2=1 then 0 else 1

/-- Same NE entrance for either parity of the half-width. The even
half-width takes one last sideways W step while still in wide mode. -/
theorem rootContact72 {l : ℕ} (size : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l) 1
      (cyW71 l) (cyQ71 l) (cyB71 l) := by
  by_cases odd : l%2=1
  · simpa [delay72,odd] using (contactNE71 (by omega : 8≤l) odd).1
  have par : (l-5)%2≠0 := by omega
  have err : ((l-5:ℕ):ℤ)=(l:ℤ)-5 := by omega
  have lead := nePrefix69 (l:=l) (i:=l-5) (by omega : 8≤l) (by omega)
  have h0 : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-5) 1
      (loc72 l (-5,-5)) (loc72 l (3,2)) (loc72 l (1,1)) := by
    simpa [err,sub_eq_add_neg,neSeat69,oldQ69,par,diagC69,add45] using lead
  have k1 := kStep72 (l:=l) (w:=(-5,-5)) (q:=(3,2)) (b:=(1,1)) (U:=(-4,-4)) (f:=(2,0))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := h0.king k1.1 k1.2.1 k1.2.2
  have k2 := kStep72 (l:=l) (w:=(-4,-4)) (q:=(3,2)) (b:=(2,0)) (U:=(-3,-3)) (f:=(1,1))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := h1.king k2.1 k2.2.1 k2.2.2
  have k3 := kStep72 (l:=l) (w:=(-3,-3)) (q:=(3,2)) (b:=(1,1)) (U:=(-2,-2)) (f:=(2,0))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := h2.king k3.1 k3.2.1 k3.2.2
  have k4 := kStep72 (l:=l) (w:=(-2,-2)) (q:=(3,2)) (b:=(2,0)) (U:=(-1,-2)) (f:=(1,1))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := h3.king k4.1 k4.2.1 k4.2.2
  have k5 := kStep72 (l:=l) (w:=(-1,-2)) (q:=(3,2)) (b:=(1,1)) (U:=(-1,-1)) (f:=(2,0))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := h4.king k5.1 k5.2.1 k5.2.2
  have eq : l-5+1+1+1+1+1=l-1+delay72 l := by simp [delay72,odd]; omega
  simpa only [eq,loc72,pt71,diagC69,add45,cyW71,cyQ71,cyB71] using h5

theorem rootStart72 {l : ℕ} (size : 9≤l) :
    Start (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) := by
  have orig : Start (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) := by
    have h : ¬DefenseLine (1,0) (orig38 (l:ℤ)) := by simp [DefenseLine]; omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked h⟩ <;>
      simp [OnBoard,orig38,KAdj,abs_le,Prod.ext_iff] <;> omega
  exact prefixStart68 orig (rootContact72 size)

theorem bankRoot72 {n j z p : ℕ} {A Q0 B0 w q b : P45} {hot : Bool}
    (path : BankLine68 n A Q0 B0 j z p hot w q b) :
    RootLine38 n A Q0 B0 j z w q b := by
  induction path with
  | nil => exact .nil
  | king _ w r no ih => exact ih.king w r no
  | unarmed _ _ w ch r no ih => exact ih.queen w ch r no
  | armed _ w ch r no ih => exact ih.queen w ch r no
  | earned _ _ w ch r no ih => exact ih.queen w ch r no
  | paid _ _ _ w ch r no ih => exact ih.queen w ch r no

abbrev frame072 (l : ℕ) : R45 := uf71 ((l:ℤ)-4)
abbrev frame172 (l : ℕ) : R45 := dec68 (frame072 l) (some .south)
abbrev book172 : R45 := bump68 (fun _ => 0) .south
abbrev soldW72 (l : ℕ) := loc72 l (-5,-5)
abbrev soldQ72 (l : ℕ) := loc72 l (-1,-2)
abbrev soldB72 (l : ℕ) := loc72 l (-3,-5)
abbrev unsoldB72 (l : ℕ) := loc72 l (-2,-4)

def initialShelf72 : List P45 := [(-3,-3),(-3,-2),(-2,-4),(-2,-1),(-1,-4),(-1,-3),(-1,0),(0,-2),(0,1),(1,-1),(1,1),(2,-1),(2,0)]
def westShelf72 : List P45 := [(-3,-5),(-2,-5),(-4,-4),(-2,-4),(-4,-3),(-3,-3)]
def southShelf72 : List P45 := [(-3,-6),(-2,-6),(-3,-5),(-2,-5)]

theorem keepInitial72 {l k : ℕ} {w b : P45} (size : 9≤l) (hb : b∈initialShelf72) :
    Keep45 (2*l+1) (floors45 (2*l+1) (frame072 l)) (cyQ71 l) k w (loc72 l b) := by
  have st := reserveCertified69 (by decide : reserveCheck69 (3,2) initialShelf72=true)
  have fit (p : P45) (mem : p∈initialShelf72) : floors45 (2*l+1) (frame072 l) (loc72 l p) := by
    simp [initialShelf72] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num72
  exact keepTranslated71 (by intro s; num72) st fit hb

theorem keepWest72 {l k : ℕ} {w : P45} (size : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (dec68 (frame072 l) (some .west)))
      (soldQ72 l) k w (soldB72 l) := by
  have st := reserveCertified69 (by decide : reserveCheck69 (-1,-2) westShelf72=true)
  have fit (p : P45) (mem : p∈westShelf72) :
      floors45 (2*l+1) (dec68 (frame072 l) (some .west)) (loc72 l p) := by
    simp [westShelf72] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num72
  exact keepTranslated71 (by intro s; cases s <;> num72) st fit (by decide : ((-3,-5):P45)∈westShelf72)

theorem keepSouth72 {l k : ℕ} {w b : P45} (size : 9≤l) (hb : b∈southShelf72) :
    Keep45 (2*l+1) (floors45 (2*l+1) (frame172 l)) (soldQ72 l) k w (loc72 l b) := by
  have st := reserveCertified69 (by decide : reserveCheck69 (-1,-2) southShelf72=true)
  have fit (p : P45) (mem : p∈southShelf72) :
      floors45 (2*l+1) (frame172 l) (loc72 l p) := by
    simp [southShelf72] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num72
  exact keepTranslated71 (by intro s; cases s <;> num72) st fit hb

theorem preSaleBank72 {l : ℕ} (size : 9≤l) :
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 4 0 0 false
      (soldW72 l) (cyQ71 l) (unsoldB72 l) := by
  have h0 : BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 0 0 0 true (cyW71 l) (cyQ71 l) (cyB71 l) := .nil
  have k1 := kStep72 (l:=l) (w:=(-1,-1)) (q:=(3,2)) (b:=(2,0)) (U:=(-2,-2)) (f:=(1,-1))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := h0.king (next:=true) k1.1 k1.2.1 k1.2.2
  have k2 := kStep72 (l:=l) (w:=(-2,-2)) (q:=(3,2)) (b:=(1,-1)) (U:=(-3,-3)) (f:=(0,-2))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := h1.king (next:=true) k2.1 k2.2.1 k2.2.2
  have k3 := kStep72 (l:=l) (w:=(-3,-3)) (q:=(3,2)) (b:=(0,-2)) (U:=(-4,-4)) (f:=(-1,-3))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := h2.king (next:=true) k3.1 k3.2.1 k3.2.2
  have k4 := kStep72 (l:=l) (w:=(-4,-4)) (q:=(3,2)) (b:=(-1,-3)) (U:=(-5,-5)) (f:=(-2,-4))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := h3.king (next:=false) k4.1 k4.2.1 k4.2.2
  exact h4

theorem saleMove72 {l : ℕ} (size : 9≤l) :
    WMove (2*l+1) (soldW72 l) (cyQ71 l) (unsoldB72 l) (soldW72 l) (soldQ72 l) := by
  refine Or.inr ⟨rfl,by num72,by num72,by num72,(-1,-1),by decide,4,by decide,by num72,?_⟩
  intro i _ _ hit
  rcases hit with h|h <;> num72

theorem saleReply72 {l : ℕ} (size : 9≤l) :
    BMove (2*l+1) (soldW72 l) (soldQ72 l) (unsoldB72 l) (soldB72 l) ∧ soldB72 l≠soldQ72 l :=
  reply71 (by num72) (by decide) (by decide) (by decide)

theorem actualSale72 {l k : ℕ} (size : 9≤l) :
    farK68 (soldW72 l) (unsoldB72 l) ∧
    ¬Stock68 (2*l+1) (frame072 l) (unsoldB72 l) ∧
    Mount68 (2*l+1) k (dec68 (frame072 l) (some .west)) (soldW72 l) (soldQ72 l) (unsoldB72 l) ∧
    Mount68 (2*l+1) k (frame172 l) (soldW72 l) (soldQ72 l) (unsoldB72 l) := by
  have rep := (saleReply72 size).1
  refine ⟨by num72,?_ ,⟨_,rep,Or.inr (keepWest72 size)⟩,
    ⟨_,rep,Or.inr (keepSouth72 size (by decide : ((-3,-5):P45)∈southShelf72))⟩⟩
  intro hot
  have t := hot .south
  num72

theorem bookSale72 {l : ℕ} :
    Bill68 (frame072 l) (frame172 l) book172 1 0 ∧ Sat72 book172 1 0 .south := by
  have base : Bill68 (frame072 l) (frame072 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  have new := billBump68 base (by decide : Side42.south≠.west) (by decide : (0:ℤ)≤0)
  exact ⟨new,by simp [Sat72,book172,bump68]⟩

theorem atSale72 {l : ℕ} (size : 9≤l) :
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 4 1 0 false
      (soldW72 l) (soldQ72 l) (soldB72 l) := by
  have old := preSaleBank72 size
  have far := (actualSale72 (k:=0) size).1
  have r := saleReply72 size
  exact old.unarmed (Or.inl far) (saleMove72 size) (by num72) r.1 r.2

theorem lateBank72 {l : ℕ} (size : 9≤l) :
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 6 1 0 false
      (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeB72) := by
  have k1 := kStep72 (l:=l) (w:=(-5,-5)) (q:=(-1,-2)) (b:=(-3,-5)) (U:=(-5,-4)) (f:=(-2,-6))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := (atSale72 size).king (next:=false) k1.1 k1.2.1 k1.2.2
  have k2 := kStep72 (l:=l) (w:=(-5,-4)) (q:=(-1,-2)) (b:=(-2,-6)) (U:=(-4,-4)) (f:=(-3,-6))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := h1.king (next:=false) k2.1 k2.2.1 k2.2.2
  exact h2

theorem challengeMove72 {l : ℕ} (size : 9≤l) :
    WMove (2*l+1) (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeB72)
      (loc72 l challengeW72) (loc72 l challengeQ72) := by
  unfold challengeW72 challengeB72 challengeQ72
  refine Or.inr ⟨rfl,by num72,by num72,by num72,(0,-1),by decide,4,by decide,by num72,?_⟩
  intro i _ _ hit
  rcases hit with h|h <;> num72

theorem debtAtChallenge72 {l : ℕ} (_size : 9≤l) :
    OneDebt70 (2*l+1) (frame172 l) .south (loc72 l challengeB72) := by
  unfold challengeB72
  constructor
  · intro s
    cases s <;> num72
  · intro s ne
    cases s <;> (first | contradiction | num72)

/-- Around the original clock this first trouble is real when at
least eight White turns remain AFTER White's challenging Queen. -/
theorem exactBlock72 {l k : ℕ} (size : 9≤l) (long : 8≤k) :
    Block72 (2*l+1) k 1 0 (frame072 l) (frame172 l) book172
      (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeQ72) (loc72 l challengeB72) .south := by
  have old := (bookSale72 (l:=l))
  refine ⟨challengeMove72 size,old.1,old.2,?_,?_,?_⟩
  · have debt := debtAtChallenge72 size
    have d : ∀ s, 2≤frame172 l s := by intro s; cases s <;> num72
    have w : width45 (2*l+1) (frame172 l) := by unfold width45; num72
    have nq : loc72 l challengeQ72≠loc72 l challengeB72 := by unfold challengeQ72 challengeB72; num72
    have ap : Apart (loc72 l challengeW72) (loc72 l challengeB72) := by unfold challengeW72 challengeB72; num72
    obtain ⟨f,rep,h⟩ := payChosen70 (k:=k) d w debt nq ap
    exact ⟨f,rep,h.imp id (fun h => h.2)⟩
  · exact noCornerMount72 size long (by num72) (by num72)
  · intro c ne
    apply noCornerMount72 size long
    · cases c <;> num72
    · cases c <;> (first | contradiction | num72)

theorem rootedBlock72 {l k : ℕ} (size : 9≤l) (long : 8≤k) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+6) 2
      (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeB72) ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 6 1 0 false
      (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeB72) ∧
    Block72 (2*l+1) k 1 0 (frame072 l) (frame172 l) book172
      (loc72 l challengeW72) (soldQ72 l) (loc72 l challengeQ72) (loc72 l challengeB72) .south := by
  have bank := lateBank72 size
  exact ⟨joinTrace70 (rootContact72 size) (bankRoot72 bank),bank,exactBlock72 size long⟩

#print axioms rootContact72
#print axioms keepInitial72
#print axioms actualSale72
#print axioms exactBlock72
#print axioms rootedBlock72
end OMA.S_oeis_a225551.SolLower72