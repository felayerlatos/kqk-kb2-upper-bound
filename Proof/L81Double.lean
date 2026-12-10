import L72Early
import L80Gate

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev west81 (l : ℕ) := dec68 (frame072 l) (some .west)
abbrev paid81 (l : ℕ) : R45 := fun s => frame172 l s-2
abbrev paidTwice81 (l : ℕ) : R45 := fun s => paid81 l s-2
abbrev beforeW81 := (-3,-6)
abbrev beforeB81 := (-3,-8)
abbrev newQ81 := (-3,-7)
abbrev firstLeft81 := (-4,-9)
abbrev firstRight81 := (-2,-9)

local macro "geo81" : tactic =>
  `(tactic| (simp [paid81,paidTwice81,loc72,pt71,orig38,shortW72,shortB72,shortQ72,
    chaseW72,chaseB72,shortF72,soldQ72,diagC69,add45,sub45,OnBoard,KAdj,Apart,abs_le,close57,
    DefenseLine,Prod.ext_iff,farK68,Across68,ProtectedFree68,EastStock68,sideDist42,uf71,frame172,frame072,dec68]
      at * <;> omega))

private theorem cellMenu81 {l : ℕ} {w q b f : P45} {R : List P45}
    (cert : replies69 w q b R=true) (rep : BMove (2*l+1) (loc72 l w) (loc72 l q) (loc72 l b) f) :
    ∃ v∈R, f=loc72 l v := by
  exact ⟨sub45 (diagC69 l) f,classifyLocal69 cert rep,(addSub61 _ _).symm⟩

/-- The second King turn is real. All unrestricted replies are
listed. Exactly one stays inside the unchanged announced floor. -/
theorem secondPursuit81 {l : ℕ} (room : 12≤l) :
    WMove (2*l+1) (loc72 l chaseW72) (loc72 l shortQ72) (loc72 l chaseB72)
      (loc72 l beforeW81) (loc72 l shortQ72) ∧
    BMove (2*l+1) (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l chaseB72) (loc72 l beforeB81) ∧
    ∀ f, BMove (2*l+1) (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l chaseB72) f →
      floors45 (2*l+1) (paid81 l) f → f=loc72 l beforeB81 := by
  have r := kStep72 (l:=l) (w:=chaseW72) (q:=shortQ72) (b:=chaseB72)
    (U:=beforeW81) (f:=beforeB81) (by geo81) (by geo81)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨r.1,r.2.1,?_⟩
  intro f m hold
  obtain ⟨v,h,rfl⟩ := cellMenu81
    (by decide : replies69 beforeW81 shortQ72 chaseB72 [(-3,-9),beforeB81,(-2,-9)]=true) m
  simp at h
  rcases h with rfl|rfl|rfl
  · have t := hold .south
    geo81
  · rfl
  · have t := hold .south
    geo81

theorem nextQueen81 {l : ℕ} (room : 12≤l) :
    WMove (2*l+1) (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l beforeB81)
      (loc72 l beforeW81) (loc72 l newQ81) := by
  refine Or.inr ⟨rfl,by geo81,by geo81,by geo81,(-1,-1),by decide,2,by decide,by geo81,?_⟩
  intro i lo hi h
  rcases h with h|h <;> geo81

theorem finalMenu81 {l : ℕ} {f : P45}
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    f=loc72 l firstLeft81 ∨ f=loc72 l firstRight81 := by
  obtain ⟨v,h,rfl⟩ := cellMenu81
    (by decide : replies69 beforeW81 newQ81 beforeB81 [firstLeft81,firstRight81]=true) rep
  simp at h
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem secondNoSouth81 {l k : ℕ} {G : R45} (room : 12≤l) (more : 1≤k)
    (floor : (l:ℤ)-9≤G .south) :
    ¬Mount68 (2*l+1) k G (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) := by
  rintro ⟨f,rep,h⟩
  have nf : f≠loc72 l newQ81 := by
    rcases finalMenu81 rep with e|e <;> rw [e] <;> geo81
  have keep := h.resolve_left nf
  cases k with
  | zero => omega
  | succ k =>
    have squeeze {b U : P45} {S : List P45} (atF : f=loc72 l b)
        (step : KAdj (loc72 l beforeW81) (loc72 l U))
        (away : Apart (loc72 l U) f) (dq : loc72 l U≠loc72 l newQ81)
        (cert : replies69 U newQ81 b S=true)
        (south : ∀ v∈S, v.2= -10 ∧ v≠newQ81) : False := by
      obtain ⟨g,r,x⟩ := keepKing45 keep step dq away
      rw [atF] at r
      obtain ⟨v,mem,hv⟩ := cellMenu81 cert r
      have nc : g≠loc72 l newQ81 := by
        rw [hv]
        intro e
        have p := congrArg (sub45 (diagC69 l)) e
        simp only [loc72,subAdd61] at p
        exact (south v mem).2 p
      have val := keepAt45 (x.resolve_left nc) .south
      have sv := (south v mem).1
      rw [hv] at val
      geo81
    rcases finalMenu81 rep with e|e
    · refine squeeze (U:=(-4,-7)) e (by geo81) (by rw [e]; geo81) (by geo81)
        (by decide : replies69 (-4,-7) newQ81 firstLeft81 [(-5,-10),(-4,-10)]=true) ?_
      intro v m
      simp at m
      rcases m with rfl|rfl <;> decide
    · refine squeeze (U:=(-2,-7)) e (by geo81) (by rw [e]; geo81) (by geo81)
        (by decide : replies69 (-2,-7) newQ81 firstRight81 [(-2,-10),(-1,-10)]=true) ?_
      intro v m
      simp at m
      rcases m with rfl|rfl <;> decide

theorem payFirstBook81 {l : ℕ} :
    Bill68 (frame072 l) (paid81 l) book172 2 1 ∧ Sat72 book172 2 1 .south := by
  have h := bookSale72 (l:=l)
  exact ⟨billClose68 h.1,by simp [Sat72,book172,bump68]⟩

theorem secondBlock81 {l k : ℕ} (room : 12≤l) (more : 1≤k) :
    Block72 (2*l+1) k 2 1 (frame072 l) (paid81 l) book172
      (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l newQ81) (loc72 l beforeB81) .south := by
  have bk := payFirstBook81 (l:=l)
  refine ⟨nextQueen81 room,bk.1,bk.2,?_,?_,?_⟩
  · have debt : OneDebt70 (2*l+1) (paid81 l) .south (loc72 l beforeB81) := by
      constructor
      · intro s
        cases s <;> geo81
      · intro s h
        cases s <;> (first | contradiction | geo81)
    have deep : ∀ s, 2≤paid81 l s := by intro s; cases s <;> geo81
    have wide : width45 (2*l+1) (paid81 l) := by unfold width45; geo81
    have r := payChosen70 (k:=k) (w:=loc72 l beforeW81) (q:=loc72 l newQ81) deep wide debt (by geo81) (by geo81)
    obtain ⟨f,rep,h⟩ := r
    exact ⟨f,rep,h.imp id (fun h => h.2)⟩
  · exact secondNoSouth81 room more (by geo81)
  · intro c ne
    apply secondNoSouth81 room more
    cases c <;> (first | contradiction | geo81)

theorem beforeSecondBank81 {l : ℕ} (room : 12≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+7) 3
      (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l beforeB81) ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 7 2 1 false
      (loc72 l beforeW81) (loc72 l shortQ72) (loc72 l beforeB81) := by
  obtain ⟨hist,bk,block⟩ := earliestNamedRoot72 (l:=l) (k:=1) (by omega) (by decide)
  have moves := earlyActualReply72 (l:=l) (by omega)
  have m := earlyAttack72 (l:=l) (by omega)
  have first := bk.paid (by geo81) (by geo81) m (by geo81) moves.1 (by geo81)
  have firstK := first.king (next:=false) moves.2.1 moves.2.2 (by geo81)
  have second := secondPursuit81 room
  have secondK := firstK.king (next:=false) second.1 second.2.1 (by geo81)
  have line := joinTrace70 (rootContact72 (l:=l) (by omega)) (bankRoot72 secondK)
  exact ⟨line,secondK⟩

theorem twoFees81 {l : ℕ} {f : P45} (room : 12≤l)
    (reply : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1+delay72 l+7) 4 (loc72 l beforeW81) (loc72 l newQ81) f ∧
    BankLine68 (2*l+1) (cyW71 l) (cyQ71 l) (cyB71 l) 7 3 2 true (loc72 l beforeW81) (loc72 l newQ81) f ∧
    Bill68 (frame072 l) (paidTwice81 l) book172 3 2 ∧ Sat72 book172 3 2 .south := by
  have both := beforeSecondBank81 room
  have no : f≠loc72 l newQ81 := by rcases finalMenu81 reply with e|e <;> rw [e] <;> geo81
  have m := nextQueen81 room
  have h := payFirstBook81 (l:=l)
  refine ⟨both.1.queen m (by geo81) reply no,both.2.paid (by geo81) (by geo81) m (by geo81) reply no,
    billClose68 h.1,by simp [Sat72,book172,bump68]⟩

#print axioms secondPursuit81
#print axioms finalMenu81
#print axioms secondNoSouth81
#print axioms secondBlock81
#print axioms beforeSecondBank81
#print axioms twoFees81
end OMA.S_oeis_a225551.SolLower81
