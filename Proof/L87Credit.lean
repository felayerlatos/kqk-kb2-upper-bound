import L87Mouth

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower86
open private apart41 changed41 from L41Rebate
open private kingWalk86 from L86Mouth

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2150000

/-- A genuine alternative to "ignore Queen moves while looking
ahead": when White interrupts, play the Queen as ordinary and
get all three units. Otherwise answer the King and recurse. -/
def FundPlan87 (n : ℕ) (F : R45) : ℕ → P45 → P45 → P45 → Prop
  | 0, _, _, _ => True
  | d+1, w,q,b => QuietSeed87 n F w q b ∧
      ∀ U,WMove n w q b U q →
        ∀ k,BMove n U q b q ∨ ∃ f,BMove n U q b f ∧ f≠q ∧ Keep45 n (floors45 n F) q k U f ∧
          FundPlan87 n F d U q f

/-- On the third King turn, all directions have already earned
three units as soon as any same-floor reply is played. Before
then the coherent old-mouth selector handles all new Queens. -/
theorem fundMouth87 {n : ℕ} {F : R45} {w q b : P45}
    (h : QuietWindow87 n F w q b) : FundPlan87 n F 3 w q b := by
  refine ⟨h.1,?_⟩
  intro U m k
  obtain ⟨f,r,no,held,quiet,next⟩ := h.2 U m
  refine Or.inr ⟨f,r,no,held k,quiet,?_⟩
  intro V mv k'
  obtain ⟨g,rg,ng,kg,qg⟩ := next V mv
  refine Or.inr ⟨g,rg,ng,kg k',qg,?_⟩
  intro Y my k''
  rcases my with km|qm
  · have away := apart41 km.2.2.2.2.1 km.2.2.2.2.2
    obtain ⟨p,rp,kp⟩ := keepKing45 (kg (k''+1)) km.2.2.1 km.2.2.2.1 away
    rcases kp with rfl|live
    · exact Or.inl rp
    · by_cases np : p≠q
      · exact Or.inr ⟨p,rp,np,live,True.intro⟩
      · have eq : p=q := by simpa using np
        exact Or.inl (eq ▸ rp)
  · exact (changed41 qm.2.2.2.2 rfl).elim

def mass87 (r : List Mark86) : ℕ := (r.map weight86).sum

theorem stitch87 {n : ℕ} {M : R45} {A x y : Seat87}
    {r s : Side42 → List Mark86}
    (old : Trace87 n M A x r) (new : Trace87 n M x y s) :
    Trace87 n M A y (fun a=>s a++r a) := by
  induction new with
  | nil => simpa using old
  | step prev t ih => exact .step ih t

theorem extendCredit87 {s r : List Mark86} {m : Meter87}
    (old : GatePath87 r m) (cheap : Mark86.paid∉s) :
    GatePath87 (s++r) (match m with | .empty => .empty | .openGap a p => .openGap (a+mass87 s) p) := by
  induction s with
  | nil => cases m <;> simpa [mass87] using old
  | cons hd tl ih =>
    have no : hd≠.paid := by intro eq; apply cheap; simp [eq]
    have previous := ih (fun mem=>cheap (List.mem_cons_of_mem _ mem))
    cases m with
    | empty => exact .step previous (Advance87.before no)
    | openGap a p =>
      have step := GatePath87.step previous (Advance87.grow no)
      change GatePath87 (hd::(tl++r)) (.openGap (a+mass87 (hd::tl)) p)
      have eq : a+mass87 (hd::tl)=a+mass87 tl+weight86 hd := by
        simp [mass87,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      rw [eq]
      exact step

theorem releaseCredit87 {s r : List Mark86} {m : Meter87}
    (old : GatePath87 r m) (cheap : Mark86.paid∉s) (filled : 3≤mass87 s) :
    ∃ m', GatePath87 (.paid::(s++r)) m' := by
  have p := extendCredit87 old cheap
  cases m with
  | empty => exact ⟨_,.step p .first⟩
  | openGap a t =>
    have ord : Neighbors87 t := (gateShape87 old).1
    have paired : NextHead87 (a+mass87 s) t := by
      cases ord with
      | nil => trivial
      | cons h _ _ => simp [NextHead87];omega
    exact ⟨_,.step p (.closeGap (by omega) paired)⟩

structure CreditExit87 (n k d : ℕ) (M : R45) (A : Seat87) where
  last : Seat87
  left : ℕ
  words : Side42 → List Mark86
  line : Trace87 n M A last words
  time : last.j+last.z+left=A.j+A.z+k
  spent : last.j+last.z≤A.j+A.z+d
  paidUnchanged : last.p=A.p
  start : Start n last.w last.q last.b
  kept : Keep45 n (floors45 n last.F) last.q left last.w last.b
  bill : Bill68 M last.F last.R last.z last.p
  win : Win n left last.w last.q last.b
  earn : ∀ a, Mark86.paid∉words a ∧ d≤mass87 (words a)

theorem earnClock87 {n k d : ℕ} {M : R45} {A : Seat87}
    (cap : d≤3) (plan : FundPlan87 n A.F d A.w A.q A.b)
    (book : Bill68 M A.F A.R A.z A.p) (st : Start n A.w A.q A.b)
    (keep : Keep45 n (floors45 n A.F) A.q k A.w A.b)
    (win : Win n k A.w A.q A.b) : Nonempty (CreditExit87 n k d M A) := by
  induction d generalizing A k with
  | zero => exact ⟨⟨A,k,fun _=>[],.nil,rfl,by omega,rfl,st,keep,book,win,by intro s;simp [mass87]⟩⟩
  | succ d ih =>
    cases k with
    | zero => exact win.elim
    | succ k =>
      obtain ⟨U,Q,m,_,all⟩ := win
      rcases m with km|qm
      · have e := km.1
        subst Q
        have m : WMove n A.w A.q A.b U A.q := Or.inl km
        rcases plan.2 U m k with take|⟨f,r,no,hold,lower⟩
        · exact ((all _ take).1 rfl).elim
        · let x := after87 A U A.q f .king
          have qt : Turn87 n M A U A.q f .king := ⟨m,r,no,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
          have one : Trace87 n M A x (fun s=>[mark87 n s A U .king]) := .step .nil qt
          obtain ⟨next⟩ := ih (A:=x) (by omega) lower qt.book (stateAfter87 qt st) hold (all _ r).2
          have T := next.time
          have S := next.spent
          change next.last.j+next.last.z+next.left=(A.j+1)+A.z+k at T
          change next.last.j+next.last.z≤(A.j+1)+A.z+d at S
          refine ⟨⟨next.last,next.left,_,stitch87 one next.line,by omega,by omega,next.paidUnchanged,
            next.start,next.kept,next.bill,next.win,?_⟩⟩
          intro a
          have z := next.earn a
          by_cases fwd : sideDist42 n a A.w=sideDist42 n a U+1
          all_goals
            simp [mark87,fwd,mass87,weight86,List.sum_append,z.1]
            have h := z.2
            unfold mass87 at h
            omega
      · have e := qm.1
        subst U
        have m : WMove n A.w A.q A.b A.w Q := Or.inr qm
        rcases plan.1 k Q m with take|⟨f,r,no,hold,_⟩
        · exact ((all _ take).1 rfl).elim
        · let x := after87 A A.w Q f .ordinary
          have qt : Turn87 n M A A.w Q f .ordinary := by
            refine ⟨m,r,no,⟨rfl,?_⟩,billFree68 book⟩
            intro same
            subst Q
            exact changed41 qm.2.2.2.2 rfl
          refine ⟨⟨x,k,_,.step .nil qt,by simp [x,after87];omega,
            by simp [x,after87];omega,rfl,stateAfter87 qt st,hold,qt.book,(all _ r).2,?_⟩⟩
          intro a
          simp [mark87,mass87,weight86]
          omega

#print axioms fundMouth87
#print axioms earnClock87
#print axioms releaseCredit87
end OMA.S_oeis_a225551.SolLower87
