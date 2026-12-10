import L89Budget

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower69 SolLower70
  SolLower71 SolLower72 SolLower81 SolLower86 SolLower87 SolLower88
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Moving the focus to a different candidate edge does not
reissue the clock. Every actual Queen consumed at least one
unit of White's non-geodesic slack on EVERY side. -/
theorem traceSlack89 {n K k : ℕ} {M : R45} {A x : Seat87}
    {r : Side42 → List Mark86}
    (line : Trace87 n M A x r) (time : x.j+x.z+k=A.j+A.z+K) (s : Side42) :
    (k:ℤ)-sideDist42 n s x.w≤(K:ℤ)-sideDist42 n s A.w-((x.z:ℤ)-A.z) := by
  obtain ⟨j,z,p,loss⟩ := traceCounts87 line s
  omega

theorem traceLayers89 {n : ℕ} {M : R45} {A x : Seat87} {r : Side42 → List Mark86}
    (line : Trace87 n M A x r) (s : Side42) :
    A.F s-2*((x.z:ℤ)-A.z)≤x.F s ∧ x.F s≤A.F s := by
  induction line with
  | nil => simp
  | @step x r U Q f d _ turn ih =>
    rcases d with _|_|a|_ <;> simp [after87,dec68]
    all_goals
      first | (split <;> omega) | omega

theorem reserveTrace89 {n : ℕ} {M : R45} {A x : Seat87} {r : Side42 → List Mark86}
    (line : Trace87 n M A x r) (s : Side42) :
    sideDist42 n s A.b-A.F s-((x.j:ℤ)-A.j)≤sideDist42 n s x.b-x.F s := by
  induction line with
  | nil => simp
  | @step x r U Q f d _ turn ih =>
    have h := (abs_le.mp (kingSide42 (n:=n) s turn.black.2.1)).2
    rcases d with _|_|a|_ <;> simp [after87,dec68]
    all_goals
      first | (split <;> omega) | omega

theorem kingDistanceTrace89 {n : ℕ} {M : R45} {A x : Seat87} {r : Side42 → List Mark86}
    (line : Trace87 n M A x r) (s : Side42) :
    sideDist42 n s A.w-((x.j:ℤ)-A.j)≤sideDist42 n s x.w ∧
    sideDist42 n s x.w≤sideDist42 n s A.w+((x.j:ℤ)-A.j) := by
  induction line with
  | nil => simp
  | @step x r U Q f d _ turn ih =>
    cases d with
    | king =>
      have eq : Q=x.q := turn.kind.1
      subst Q
      rcases turn.white with k|q
      · have h := abs_le.mp (kingSide42 (n:=n) s k.2.2.1)
        simp [after87]
        omega
      · exact (turn.kind.2 q.1).elim
    | ordinary =>
      have eq := turn.kind.1
      subst U
      exact ih
    | face a =>
      have eq := turn.kind.1
      subst U
      exact ih
    | four =>
      have eq := turn.kind.1
      subst U
      exact ih

def maxLive89 (n k : ℕ) (x : Seat87) (s : Side42) : Prop :=
  Eligible42 n k x.w x.b s ∧
    ∀ e, Eligible42 n k x.w x.b e → sideDist42 n s x.w≤sideDist42 n e x.w

/-- A formerly trailing face actually ties or overtakes. Its
initial deficit and the very same receipt force the terminal
clock cut, even if other faces became cold in the meantime. -/
theorem costOfOvertake89 {n K k : ℕ} {M : R45} {A x : Seat87}
    {r : Side42 → List Mark86} {primary side : Side42} {lead : ℤ}
    (board : 2≤n)
    (line : Trace87 n M A x r) (time : x.j+x.z+k=A.j+A.z+K)
    (behind : sideDist42 n primary A.w+lead≤sideDist42 n side A.w)
    (depth : ∀ s, 2*((K:ℤ)-sideDist42 n primary A.w-lead)+3≤A.F s)
    (max : maxLive89 n k x side)
    (width : width45 n A.F) (st : Start n x.w x.q x.b)
    (hold : Keep45 n (floors45 n x.F) x.q k x.w x.b) :
    ¬Win n k x.w x.q x.b := by
  let a : ℤ := (K:ℤ)-sideDist42 n primary A.w-lead-((x.z:ℤ)-A.z)
  have bySide := traceSlack89 line time side
  have cur := max.1.2
  have slack : ClockSlack88 n k a x.w x.b := by
    intro s e
    have d := max.2 s e
    dsimp [a]
    omega
  have low : -1≤a := by dsimp [a];omega
  have deep (s : Side42) : 2*a+3≤x.F s := by
    have h := (traceLayers89 line s).1
    have d := depth s
    dsimp [a]
    omega
  exact clockSlackCut88 board low deep (widthDown68 width fun s=>(traceLayers89 line s).2)
    slack hold st

def paidSeat89 (l : ℕ) (f : P45) : Seat87 :=
  ⟨loc72 l beforeW81,loc72 l newQ81,f,paidTwice81 l,book172,7,3,2⟩

local macro "g89t" : tactic =>
  `(tactic| (simp [paidSeat89,loc72,pt71,diagC69,add45,paidTwice81,paid81,frame172,frame072,
    uf71,dec68,sideDist42,width45,floors45,beforeW81,beforeB81,newQ81,firstLeft81,firstRight81] at * <;> omega))

theorem paidOvertake89 {l K k : ℕ} {x : Seat87} {f : P45} {r : Side42 → List Mark86} {s : Side42}
    (big : 13≤l) (limit : 2*K+19≤3*l)
    (same : Trace87 (2*l+1) (frame072 l) (paidSeat89 l f) x r)
    (time : x.j+x.z+k=7+3+K)
    (other : s≠.south) (max : maxLive89 (2*l+1) k x s)
    (st : Start (2*l+1) x.w x.q x.b)
    (hold : Keep45 (2*l+1) (floors45 (2*l+1) x.F) x.q k x.w x.b) :
    ¬Win (2*l+1) k x.w x.q x.b := by
  refine costOfOvertake89 (primary:=.south) (lead:=3) (by omega) same time ?_ ?_ max ?_ st hold
  · cases s <;> (first | contradiction | g89t)
  · intro s
    cases s <;> g89t
  · g89t

/-- At the earliest two-King tie from the actual paid entrance,
even arbitrary earlier Queen debits cannot create a second cold
face. If South is cold, White already stands five rows inwards.
No sample-board assumption is used here. -/
theorem earlyPaidTieStock89 {l : ℕ} {x : Seat87} {f : P45} {r : Side42 → List Mark86}
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f)
    (same : Trace87 (2*l+1) (frame072 l) (paidSeat89 l f) x r)
    (early : x.j≤9) (tie : x.w.1=x.w.2)
    (inside : floors45 (2*l+1) x.F x.b) :
    RunStock87 (2*l+1) x.F x.w x.b := by
  have high : (l:ℤ)-5≤x.w.2 := by
    have lane := (kingDistanceTrace89 same .west).1
    g89t
  have rest (s : Side42) (ne : s≠.south) : x.F s+1≤sideDist42 (2*l+1) s x.b := by
    have h := reserveTrace89 same s
    rcases finalMenu81 rep with hf|hf <;> rw [hf] at h <;> cases s <;> (first | contradiction | g89t)
  by_cases warm : x.F .south+1≤sideDist42 (2*l+1) .south x.b
  · left
    intro s
    by_cases eq : s=.south
    · exact eq ▸ warm
    · exact rest s eq
  · have h := inside .south
    have drop := (traceLayers89 same .south).2
    right
    refine ⟨.south,⟨inside,rest⟩,?_⟩
    g89t

#print axioms traceSlack89
#print axioms reserveTrace89
#print axioms costOfOvertake89
#print axioms paidOvertake89
#print axioms earlyPaidTieStock89
end OMA.S_oeis_a225551.SolLower89
