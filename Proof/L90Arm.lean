import L89Link

namespace OMA.S_oeis_a225551.SolLower90
open KnightRun Shared SolLower45

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1900000

/-- Black to move. The queenside knight offset may be exchanged
without moving the queen when Black crosses between the seats. -/
structure Arm90 where
  i : ℤ
  h : ℤ
  u : ℤ
  v : ℤ
  south : Bool
deriving DecidableEq

def Arm90.w (a : Arm90) : P45 := (a.i,a.h)
def Arm90.q (a : Arm90) : P45 := (a.u,a.v)
def Arm90.b (a : Arm90) : P45 :=
  if a.south then (a.u-2,a.v-1) else (a.u-1,a.v-2)

def Arm90.cross (a : Arm90) : Arm90 := {a with i:=a.i+1,south:=!a.south}
def Arm90.copy (a : Arm90) (d e : ℤ) : Arm90 := {a with u:=a.u-d,v:=a.v-e}

def Arm90.fit (n : ℕ) (a : Arm90) : Prop :=
  OnBoard n a.w ∧ 3≤a.u ∧ a.u<n ∧ a.h+5≤a.v ∧ a.v<n

def Back90 (a : Arm90) (d e : ℤ) : Prop :=
  (d=1 ∧ e=1) ∨ (a.south=true ∧ d=1 ∧ e=0) ∨ (a.south=false ∧ d=0 ∧ e=1)

local macro "esc90" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.q,Arm90.b,Arm90.fit,Arm90.cross,Arm90.copy,Back90,
    OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

theorem backCoords90 {a : Arm90} {d e : ℤ} (h : Back90 a d e) :
    (d=1 ∨ d=0) ∧ (e=1 ∨ e=0) ∧ d+e≥1 := by esc90

theorem armedReplies90 {n : ℕ} {a : Arm90} {f : P45} (geo : a.fit n) :
    BMove n a.w a.q a.b f ↔ f=a.cross.b ∨ ∃ d e, Back90 a d e ∧ f=(a.copy d e).b := by
  rcases a with ⟨i,h,u,v,t⟩
  rcases f with ⟨x,y⟩
  cases t
  all_goals
    constructor
    · intro r
      have adj := r.2.1
      have ne : (x,y)≠(u,v) := by esc90
      have off : ¬DefenseLine (u,v) (x,y) := by
        intro l
        exact (r.2.2.2.2.resolve_left ne)
          (centre_attack_leftBelow l ne (Or.inr (by esc90)))
      simp [Arm90.b,Arm90.cross,Arm90.copy,Back90,Prod.ext_iff]
      first
      | by_cases eq : x=u-2 ∧ y=v-1
        · exact Or.inl eq
        · right
          refine ⟨u-1-x,v-2-y,?_⟩
          esc90
      | by_cases eq : x=u-1 ∧ y=v-2
        · exact Or.inl eq
        · right
          refine ⟨u-2-x,v-1-y,?_⟩
          esc90
    · intro geom
      rcases geom with eq|⟨d,e,back,eq⟩
      · have on : OnBoard n (x,y) := by esc90
        refine ⟨on,by esc90,by esc90,by esc90,Or.inr (centre_not_attacked ?_)⟩
        esc90
      · have on : OnBoard n (x,y) := by esc90
        refine ⟨on,by esc90,by esc90,by esc90,Or.inr (centre_not_attacked ?_)⟩
        esc90

theorem armedLive90 {n : ℕ} {a : Arm90} (geo : a.fit n) :
    ∃ f,BMove n a.w a.q a.b f := ⟨a.cross.b,(armedReplies90 geo).2 (Or.inl rfl)⟩

theorem armedKeepsQueen90 {n : ℕ} {a : Arm90} {f : P45} (geo : a.fit n)
    (r : BMove n a.w a.q a.b f) : f≠a.q := by
  rcases (armedReplies90 geo).1 r with eq|⟨d,e,back,eq⟩
  · rw [eq]
    rcases a with ⟨i,h,u,v,t⟩
    cases t <;> esc90
  · rw [eq]
    rcases a with ⟨i,h,u,v,t⟩
    cases t <;> esc90

theorem kingOnCross90 {n : ℕ} {a : Arm90} (geo : a.fit n) (on : a.i+1<n) :
    WMove n a.w a.q a.cross.b a.cross.w a.cross.q ∧ a.cross.fit n := by
  rcases a with ⟨i,h,u,v,t⟩
  cases t
  all_goals
    constructor
    · left
      refine ⟨rfl,by esc90,by esc90,by esc90,by esc90,by esc90⟩
    · esc90

theorem queenOnBack90 {n : ℕ} {a : Arm90} {d e : ℤ}
    (geo : a.fit n) (step : Back90 a d e) (u : 4≤a.u) (v : a.h+6≤a.v) :
    WMove n a.w a.q (a.copy d e).b (a.copy d e).w (a.copy d e).q ∧ (a.copy d e).fit n := by
  have possible := backCoords90 step
  constructor
  · right
    refine ⟨rfl,by esc90,by esc90,?_,?_⟩
    · rcases a with ⟨i,h,u,v,t⟩
      cases t <;> esc90
    · refine ⟨(-d,-e),?_,1,by decide,?_,?_⟩
      · rcases possible with ⟨rfl|rfl,rfl|rfl,min⟩
        · decide
        · decide
        · decide
        · omega
      · simp [Arm90.copy,Arm90.q,Prod.ext_iff]
        omega
      · intro j jt j1
        omega
  · esc90

#print axioms armedReplies90
#print axioms kingOnCross90
#print axioms queenOnBack90
end OMA.S_oeis_a225551.SolLower90
