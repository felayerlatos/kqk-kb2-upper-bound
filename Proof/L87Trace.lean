import L86Paired

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower86

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

/-- An actual three-piece seat and its current receipt. The initial
receipt need not be zero: traces keep differences from the same seat. -/
structure Seat87 where
  w : P45
  q : P45
  b : P45
  F : R45
  R : R45
  j : ℕ
  z : ℕ
  p : ℕ

inductive Debit87 where
  | king | ordinary | face (a : Side42) | four

def after87 (x : Seat87) (U Q f : P45) : Debit87 → Seat87
  | .king => ⟨U,Q,f,x.F,x.R,x.j+1,x.z,x.p⟩
  | .ordinary => ⟨U,Q,f,dec68 x.F none,x.R,x.j,x.z+1,x.p⟩
  | .face a => ⟨U,Q,f,dec68 x.F (some a),bump68 x.R a,x.j,x.z+1,x.p⟩
  | .four => ⟨U,Q,f,fun s=>x.F s-2,x.R,x.j,x.z+1,x.p+1⟩

def mark87 (n : ℕ) (s : Side42) (x : Seat87) (U : P45) : Debit87 → Mark86
  | .king => if sideDist42 n s x.w=sideDist42 n s U+1 then .forward else .off
  | .ordinary | .face _ => .ordinary
  | .four => .paid

def proper87 (x : Seat87) (U Q : P45) : Debit87 → Prop
  | .king => Q=x.q ∧ U≠x.w
  | _ => U=x.w ∧ Q≠x.q

/-- White chooses one real move, then Black chooses a legal reply
AND an affordable price. In particular an ordinary near remount
does not require the former BankLine hot/far tag. -/
structure Turn87 (n : ℕ) (M : R45) (x : Seat87) (U Q f : P45) (d : Debit87) : Prop where
  white : WMove n x.w x.q x.b U Q
  black : BMove n U Q x.b f
  no : f≠Q
  kind : proper87 x U Q d
  book : Bill68 M (after87 x U Q f d).F (after87 x U Q f d).R
    (after87 x U Q f d).z (after87 x U Q f d).p

theorem stateAfter87 {n : ℕ} {M : R45} {x : Seat87} {U Q f : P45} {d : Debit87}
    (h : Turn87 n M x U Q f d) (st : Start n x.w x.q x.b) :
    Start n (after87 x U Q f d).w (after87 x U Q f d).q (after87 x U Q f d).b := by
  cases d <;> exact stepStart st h.white h.black h.no

theorem eligibleBefore87 {n k : ℕ} {M : R45} {x : Seat87} {U Q f : P45} {d : Debit87} {s : Side42}
    (h : Turn87 n M x U Q f d)
    (can : Eligible42 n k (after87 x U Q f d).w (after87 x U Q f d).b s) :
    Eligible42 n (k+1) x.w x.b s := by
  cases d <;> exact eligibleBack42 h.white h.black can

theorem tick87 (x : Seat87) (U Q f : P45) (d : Debit87) :
    (after87 x U Q f d).j+(after87 x U Q f d).z=x.j+x.z+1 := by
  cases d <;> simp [after87] <;> omega

inductive Trace87 (n : ℕ) (M : R45) (A : Seat87) :
    Seat87 → (Side42 → List Mark86) → Prop where
  | nil : Trace87 n M A A (fun _=>[])
  | step {x : Seat87} {r : Side42 → List Mark86} {U Q f : P45} {d : Debit87} :
      Trace87 n M A x r → Turn87 n M x U Q f d →
      Trace87 n M A (after87 x U Q f d) (fun s=>mark87 n s x U d::r s)

theorem traceCounts87 {n : ℕ} {M : R45} {A x : Seat87} {r : Side42 → List Mark86}
    (line : Trace87 n M A x r) (s : Side42) :
    A.j+numKing86 (r s)=x.j ∧ A.z+numOrd86 (r s)+numPaid86 (r s)=x.z ∧ A.p+numPaid86 (r s)=x.p ∧
    (numOff86 (r s):ℤ)≤(numKing86 (r s):ℤ)+sideDist42 n s x.w-sideDist42 n s A.w := by
  induction line with
  | nil => simp [numKing86,numOrd86,numPaid86,numOff86]
  | @step x r U Q f d prev turn ih =>
    have move := whiteSide42 s turn.white
    have a := turn.kind
    obtain ⟨j,z,p,h⟩ := ih
    cases d with
    | king =>
      by_cases h2 : sideDist42 n s x.w=sideDist42 n s U+1
      · simp [mark87,after87,h2,numKing86,numOrd86,numPaid86,numOff86]
        omega
      · simp [mark87,after87,h2,numKing86,numOrd86,numPaid86,numOff86]
        omega
    | ordinary =>
      have eq : U=x.w := a.1
      simp [mark87,after87,eq,numKing86,numOrd86,numPaid86,numOff86]
      omega
    | face side =>
      have eq : U=x.w := a.1
      simp [mark87,after87,eq,numKing86,numOrd86,numPaid86,numOff86]
      omega
    | four =>
      have eq : U=x.w := a.1
      simp [mark87,after87,eq,numKing86,numOrd86,numPaid86,numOff86]
      omega

def NextHead87 (a : ℕ) : List ℕ → Prop
  | [] => True
  | b::_ => 5≤a+b

inductive Neighbors87 : List ℕ → Prop where
  | nil : Neighbors87 []
  | cons {a : ℕ} {b : List ℕ} : 2≤a → NextHead87 a b → Neighbors87 b → Neighbors87 (a::b)

theorem neighborPairs87 : ∀ {r}, Neighbors87 r → GapPairs86 r
  | [], _ => by trivial
  | [_], .cons h _ _ => h
  | _::_::_, .cons _ h (.cons _ _ tail) => ⟨h,neighborPairs87 tail⟩

inductive Meter87 where
  | empty
  | openGap (work : ℕ) (completed : List ℕ)

/-- Keep the current gap and the previous completed gap, not just
the length of this last King run. Ordinary Queens add credit but
never erase the previous paid event. -/
inductive Advance87 : Meter87 → Mark86 → Meter87 → Prop where
  | before {t : Mark86} : t≠.paid → Advance87 .empty t .empty
  | first : Advance87 .empty .paid (.openGap 0 [])
  | grow {a : ℕ} {r : List ℕ} {t : Mark86} :
      t≠.paid → Advance87 (.openGap a r) t (.openGap (a+weight86 t) r)
  | closeGap {a : ℕ} {r : List ℕ} :
      2≤a → NextHead87 a r → Advance87 (.openGap a r) .paid (.openGap 0 (a::r))

inductive GatePath87 : List Mark86 → Meter87 → Prop where
  | nil : GatePath87 [] .empty
  | step {r : List Mark86} {m m' : Meter87} {t : Mark86} :
      GatePath87 r m → Advance87 m t m' → GatePath87 (t::r) m'

theorem gateShape87 {r : List Mark86} {m : Meter87} (hist : GatePath87 r m) :
    match m with
    | .empty => ∀ c, gapWeights86 c r=[]
    | .openGap a ps => Neighbors87 ps ∧ ∀ c, gapWeights86 c r=(c+a)::ps := by
  induction hist with
  | nil => intro _; rfl
  | @step r m m' t old next ih =>
    cases next with
    | before h =>
      intro c
      cases t <;> simp [gapWeights86,weight86,ih] at *
    | first =>
      exact ⟨.nil,fun c=>by simp [gapWeights86,ih]⟩
    | grow h =>
      refine ⟨ih.1,fun c=>?_⟩
      cases t <;> simp [gapWeights86,weight86,ih.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *
    | closeGap a b =>
      exact ⟨.cons a b ih.1,fun c=>by simp [gapWeights86,ih.2]⟩

theorem gatePairs87 {r : List Mark86} {m : Meter87} (g : GatePath87 r m) :
    GapPairs86 (gapWeights86 3 r) := by
  have h := gateShape87 g
  cases m with
  | empty => rw [h 3];trivial
  | openGap a ps =>
    rw [h.2 3]
    apply neighborPairs87
    refine .cons (by omega) ?_ h.1
    cases h.1 with
    | nil => trivial
    | cons b _ _ =>
      simp [NextHead87]
      omega

#print axioms traceCounts87
#print axioms eligibleBefore87
#print axioms gatePairs87
end OMA.S_oeis_a225551.SolLower87

