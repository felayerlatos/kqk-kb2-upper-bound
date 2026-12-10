import L72Repair

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unnecessarySeqFocus false

local macro "num72" : tactic =>
  `(tactic| (simp [loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68] at * <;> omega))

def shortW72 : P45 := (-5,-6)
def shortB72 : P45 := (-3,-6)
def shortQ72 : P45 := (-1,-5)
def shortF72 : P45 := (-2,-7)
def chaseW72 : P45 := (-4,-7)
def chaseB72 : P45 := (-2,-8)

theorem firstMenu72 {l : ℕ} {f : P45}
    (rep : BMove (2*l+1) (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortB72) f) :
    f=loc72 l shortF72 := by
  have mem := classifyLocal69
    (by decide : replies69 shortW72 shortQ72 shortB72 [shortF72]=true) rep
  have rel : sub45 (diagC69 l) f=shortF72 := by simpa using mem
  have eq := congrArg (loc72 l) rel
  simpa only [loc72,addSub61] using eq

theorem secondMenu72 {l : ℕ} {f : P45}
    (rep : BMove (2*l+1) (loc72 l chaseW72) (loc72 l shortQ72) (loc72 l shortF72) f) :
    f=loc72 l chaseB72 := by
  have mem := classifyLocal69
    (by decide : replies69 chaseW72 shortQ72 shortF72 [chaseB72]=true) rep
  have rel : sub45 (diagC69 l) f=chaseB72 := by simpa using mem
  have eq := congrArg (loc72 l) rel
  simpa only [loc72,addSub61] using eq

/-- At the seventh postcontact White move, already ONE actual
following King turn defeats every floor keeping south at l-7.
Both forced contracts have real legal replies, not stalemate. -/
theorem earlyNoSouth72 {l k : ℕ} {G : R45} (_size : 9≤l) (one : 1≤k) (side : (l:ℤ)-7≤G .south) :
    ¬Mount68 (2*l+1) k G (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortB72) := by
  rintro ⟨f,rep,verified⟩
  have h := firstMenu72 rep
  subst f
  have nc : loc72 l shortF72≠loc72 l shortQ72 := by unfold shortF72 shortQ72; num72
  have held := verified.resolve_left nc
  cases k with
  | zero => omega
  | succ k =>
    have adj : KAdj (loc72 l shortW72) (loc72 l chaseW72) := by unfold shortW72 chaseW72; num72
    have nq : loc72 l chaseW72≠loc72 l shortQ72 := by unfold chaseW72 shortQ72; num72
    have gap : Apart (loc72 l chaseW72) (loc72 l shortF72) := by unfold chaseW72 shortF72; num72
    obtain ⟨b,r,extra⟩ := keepKing45 held adj nq gap
    have h := secondMenu72 r
    subst b
    have finalNC : loc72 l chaseB72≠loc72 l shortQ72 := by unfold chaseB72 shortQ72; num72
    have cap := keepAt45 (extra.resolve_left finalNC) .south
    unfold chaseB72 at cap
    num72

theorem earlyThen72 {l : ℕ} (size : 9≤l) :
    WMove (2*l+1) (soldW72 l) (soldQ72 l) (soldB72 l) (loc72 l shortW72) (soldQ72 l) ∧
    BMove (2*l+1) (loc72 l shortW72) (soldQ72 l) (soldB72 l) (loc72 l shortB72) ∧
    loc72 l shortB72≠soldQ72 l := by
  unfold shortW72 shortB72
  exact kStep72 (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem earlyAttack72 {l : ℕ} (size : 9≤l) :
    WMove (2*l+1) (loc72 l shortW72) (soldQ72 l) (loc72 l shortB72) (loc72 l shortW72) (loc72 l shortQ72) := by
  unfold shortW72 shortQ72 shortB72
  refine Or.inr ⟨rfl,by num72,by num72,by num72,(0,-1),by decide,3,by decide,by num72,?_⟩
  intro i _ _ hit
  rcases hit with h|h <;> num72

theorem earlyActualReply72 {l : ℕ} (size : 9≤l) :
    BMove (2*l+1) (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortB72) (loc72 l shortF72) ∧
    WMove (2*l+1) (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortF72)
      (loc72 l chaseW72) (loc72 l shortQ72) ∧
    BMove (2*l+1) (loc72 l chaseW72) (loc72 l shortQ72) (loc72 l shortF72) (loc72 l chaseB72) := by
  unfold shortW72 shortQ72 shortB72 shortF72 chaseW72 chaseB72
  have r := reply71 (l:=l) (x:=(-5)) (y:=(-6)) (a:=(-1)) (b:=(-5)) (c:=(-3)) (d:=(-6)) (e:=(-2)) (f:=(-7))
    (by num72) (by decide) (by decide) (by decide)
  have k := kStep72 (l:=l) (w:=(-5,-6)) (q:=(-1,-5)) (b:=(-2,-7)) (U:=(-4,-7)) (f:=(-2,-8))
    (by num72) (by num72) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨r.1,k.1,k.2.1⟩

theorem earlyBlock72 {l k : ℕ} (size : 9≤l) (one : 1≤k) :
    Block72 (2*l+1) k 1 0 (frame072 l) (frame172 l) book172
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortQ72) (loc72 l shortB72) .south := by
  have old := (bookSale72 (l:=l))
  refine ⟨earlyAttack72 size,old.1,old.2,?_,?_,?_⟩
  · have debt : OneDebt70 (2*l+1) (frame172 l) .south (loc72 l shortB72) := debtAtChallenge72 size
    have d : ∀ s, 2≤frame172 l s := by intro s; cases s <;> num72
    have w : width45 (2*l+1) (frame172 l) := by unfold width45; num72
    have nq : loc72 l shortQ72≠loc72 l shortB72 := by unfold shortQ72 shortB72; num72
    have ap : Apart (loc72 l shortW72) (loc72 l shortB72) := by unfold shortW72 shortB72; num72
    obtain ⟨f,rep,h⟩ := payChosen70 (k:=k) d w debt nq ap
    exact ⟨f,rep,h.imp id (fun h => h.2)⟩
  · exact earlyNoSouth72 size one (by num72)
  · intro c ne
    apply earlyNoSouth72 size one
    cases c <;> (first | contradiction | num72)

theorem earliestNamedRoot72 {l k : ℕ} (size : 9≤l) (one : 1≤k) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+5) 2
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortB72) ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 5 1 0 false
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortB72) ∧
    Block72 (2*l+1) k 1 0 (frame072 l) (frame172 l) book172
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortQ72) (loc72 l shortB72) .south := by
  have moves := earlyThen72 size
  have bank := (atSale72 size).king (next:=false) moves.1 moves.2.1 moves.2.2
  exact ⟨joinTrace70 (rootContact72 size) (bankRoot72 bank),bank,earlyBlock72 size one⟩

/-- Zero residual White turns are different: the forced seat
still meets the ordinary floors before the following King step. -/
theorem earlyOrdinaryAtZero72 {l : ℕ} (size : 9≤l) :
    Mount68 (2*l+1) 0 (dec68 (frame172 l) none)
      (loc72 l shortW72) (loc72 l shortQ72) (loc72 l shortB72) := by
  refine ⟨_,(earlyActualReply72 size).1,Or.inr ?_⟩
  change floors45 (2*l+1) (dec68 (frame172 l) none) (loc72 l shortF72)
  intro s
  unfold shortF72
  cases s <;> num72

theorem earlyClockIff72 {l k : ℕ} (size : 9≤l) :
    Block72 (2*l+1) k 1 0 (frame072 l) (frame172 l) book172
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortQ72) (loc72 l shortB72) .south ↔ 1≤k := by
  constructor
  · intro h
    cases k with
    | zero =>
      obtain ⟨_,_,_,_,no,_⟩ := h
      exact (no (earlyOrdinaryAtZero72 size)).elim
    | succ k => omega
  · exact earlyBlock72 size

theorem rootDeadline72 {l T : ℕ} (size : 9≤l) :
    Block72 (2*l+1) (T-(l+delay72 l+7)) 1 0 (frame072 l) (frame172 l) book172
      (loc72 l shortW72) (soldQ72 l) (loc72 l shortQ72) (loc72 l shortB72) .south ↔
    l+delay72 l+8≤T := by
  rw [earlyClockIff72 size]
  omega

#print axioms earlyClockIff72
#print axioms rootDeadline72
#print axioms earlyActualReply72
#print axioms earlyNoSouth72
#print axioms earlyBlock72
#print axioms earliestNamedRoot72
end OMA.S_oeis_a225551.SolLower72