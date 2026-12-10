module
public import L1Clock
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower2
open KnightRun Shared SolLower1
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge] <;> omega))

abbrev tr (s x y : ℤ) : SolLower1.Sq := (s+x,s+y)
abbrev Wc (s : ℤ) := tr s 3 3
abbrev Qc (s : ℤ) := tr s 1 0
abbrev Bc (s : ℤ) := tr s 4 5
abbrev checkQ (s : ℤ) := tr s 6 5

/-- At any two-square contact, the north-oriented guard can trigger
    before Black replies only on a king step farther north. -/
theorem meetGate {n : ℕ} {w q b W Q : SolLower1.Sq}
    (contact : spread w b≤2) (m : WMove n w q b W Q) :
    (b.2+3≤W.2) ↔ (w.2=b.2+2 ∧ W.2=w.2+1) := by
  have cap := (max_le_iff.mp contact).2
  have y := abs_le.mp cap
  rcases m with ⟨_,_,s,_⟩ | ⟨he,_⟩
  · simp [KAdj,abs_le] at s
    omega
  · rw [he] <;> omega

/-- If the guard actually triggers and the room is funded, select ONE
    reply and initialize the original high-phase account. -/
theorem enterOnTriggeredMove {n d R : ℕ} {w q b W Q : SolLower1.Sq}
    (r : 0<R) (room : HighRoom n d R b) (st : Start n w q b)
    (m : WMove n w q b W Q) (hi : b.2+3≤W.2) :
    ∃ f, BMove n W Q b f ∧
      (f=Q ∨ ∃ J Z, J+Z=1 ∧ Marked n d w q b J Z W Q f) := by
  have p : Marked n d w q b 0 0 w q b := ⟨.nil,st,Or.inl rfl⟩
  simpa using turnCovered room p r m hi

def NoHigh (w b : SolLower1.Sq) := spread w b≤2

theorem centered {n : ℕ} {s d : ℤ} {w b : SolLower1.Sq} (size : (n:ℤ)=2*s+9)
    (safeW : 2*s+6-d≤w.1 ∧ w.1≤d+2 ∧ 2*s+6-d≤w.2 ∧ w.2≤d+2)
    (held : Edge n d b) : NoHigh w b := by
  unfold NoHigh spread Edge at *
  rw [max_le_iff,abs_le,abs_le]
  omega

/-- At the full central depth, even one high-escort turn cannot meet
    the existing lower1 strip-room hypothesis, in any orientation. -/
theorem noFullRoom {n : ℕ} {s : ℤ} {d R : ℕ} (size : (n:ℤ)=2*s+9)
    (floor : (d:ℤ)=s+3) (pos : 1≤R) (b : SolLower1.Sq) :
    ¬HighRoom n d R b := by
  unfold HighRoom
  omega

def FirstKing (s : ℤ) (W : SolLower1.Sq) : Prop :=
  W=tr s 2 2 ∨ W=tr s 2 3 ∨ W=tr s 2 4 ∨
  W=tr s 3 2 ∨ W=tr s 4 2 ∨ W=tr s 4 3

theorem kingClass {n : ℕ} {s : ℤ} {W : SolLower1.Sq} (lo : 0≤s)
    (size : (n:ℤ)=2*s+9) (adj : KAdj (Wc s) W) (ok : ¬KAdj W (Bc s)) :
    FirstKing s W ∧ BMove n W (Qc s) (Bc s) (tr s 5 5) ∧
    Edge n (s+3) (tr s 5 5) := by
  obtain ⟨u,v⟩ := W
  simp [KAdj,abs_le,Prod.ext_iff,tr] at adj ok
  have clas : FirstKing s (u,v) := by
    unfold FirstKing
    simp [tr,Prod.ext_iff]
    omega
  refine ⟨clas,⟨by geo,by geo,?_,?_,Or.inr (centre_not_attacked (by geo))⟩,by geo⟩
  · simp [tr,Prod.ext_iff]
    omega
  · simp [KAdj,abs_le,Prod.ext_iff,tr]
    omega

private def Open (q f : SolLower1.Sq) : Prop := f=q ∨ ¬DefenseLine q f

private theorem closedLine {q f : SolLower1.Sq} (no : ¬Open q f) : f≠q ∧ DefenseLine q f :=
  ⟨fun e => no (Or.inl e),by by_contra a; exact no (Or.inr a)⟩

private theorem queenException {s : ℤ} {Q : SolLower1.Sq} (ray : DefenseLine (Qc s) Q)
    (a : ¬Open Q (tr s 3 5)) (b : ¬Open Q (tr s 5 4)) (c : ¬Open Q (tr s 5 5)) :
    Q=checkQ s := by
  obtain ⟨u,v⟩ := Q
  have A := closedLine a
  have B := closedLine b
  have C := closedLine c
  simp [DefenseLine,Prod.ext_iff,tr] at A B C ray ⊢
  omega

theorem queenOrdinary {n : ℕ} {s : ℤ} {Q : SolLower1.Sq} (lo : 0≤s) (size : (n:ℤ)=2*s+9)
    (ray : DefenseLine (Qc s) Q) (other : Q≠checkQ s) :
    ∃ f, BMove n (Wc s) Q (Bc s) f ∧ Edge n (s+3) f ∧ f.1≤s+5 ∧ NoHigh (Wc s) f := by
  have put (f : SolLower1.Sq) (adj : KAdj (Bc s) f) (ed : Edge n (s+3) f)
      (neq : f≠Wc s) (far : ¬KAdj f (Wc s)) (ok : Open Q f) :
      ∃ F, BMove n (Wc s) Q (Bc s) F ∧ Edge n (s+3) F ∧ F.1≤s+5 ∧ NoHigh (Wc s) F := by
    have room := ed
    unfold Edge at room
    exact ⟨f,⟨by unfold OnBoard;omega,adj,neq,far,ok.imp id centre_not_attacked⟩,
      ed,by omega,centered (d:=s+3) size (by dsimp [tr];omega) ed⟩
  by_cases a : Open Q (tr s 3 5)
  · exact put (tr s 3 5) (by geo) (by geo) (by geo) (by geo) a
  by_cases b : Open Q (tr s 5 4)
  · exact put (tr s 5 4) (by geo) (by geo) (by geo) (by geo) b
  by_cases c : Open Q (tr s 5 5)
  · exact put (tr s 5 5) (by geo) (by geo) (by geo) (by geo) c
  exact False.elim (other (queenException ray a b c))

theorem checkLegality {n : ℕ} {s : ℤ} (lo : 0≤s) (size : (n:ℤ)=2*s+9) :
    WMove n (Wc s) (Qc s) (Bc s) (Wc s) (checkQ s) := by
  right
  refine ⟨rfl,by geo,by geo,by geo,(1,1),by decide,5,by decide,by simp [tr];omega,?_⟩
  intro j low hi
  geo

theorem checkMask {n : ℕ} {s : ℤ} {f : SolLower1.Sq} (lo : 0≤s) (size : (n:ℤ)=2*s+9) :
    BMove n (Wc s) (checkQ s) (Bc s) f ↔ f=tr s 3 6 ∨ f=tr s 4 6 := by
  obtain ⟨u,v⟩ := f
  constructor
  · rintro ⟨_,adj,_,far,p⟩
    have a := adj
    simp [KAdj,abs_le,Prod.ext_iff,tr] at a far
    have nq : (u,v)≠checkQ s := by geo
    have off : ¬DefenseLine (checkQ s) (u,v) := fun h =>
      p.resolve_left nq (centre_attack_leftBelow h nq (Or.inr (by dsimp [tr];omega)))
    simp [tr,DefenseLine,Prod.ext_iff] at off ⊢
    omega
  · intro sf
    rcases sf with e|e <;>
      rw [e] <;> exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩

/-- Complete first-turn partition for the translated contact. All
    payable cases select one and the same reply for depth and file. -/
theorem classifyFirst {n : ℕ} {s : ℤ} {W Q : SolLower1.Sq} (lo : 0≤s) (size : (n:ℤ)=2*s+9)
    (m : WMove n (Wc s) (Qc s) (Bc s) W Q) :
    (Q=Qc s ∧ FirstKing s W ∧ BMove n W Q (Bc s) (tr s 5 5) ∧ Edge n (s+3) (tr s 5 5)) ∨
    (W=Wc s ∧ Q=checkQ s ∧ ∀ f, BMove n W Q (Bc s) f ↔ f=tr s 3 6 ∨ f=tr s 4 6) ∨
    (W=Wc s ∧ Q≠checkQ s ∧ ∃ f, BMove n W Q (Bc s) f ∧ Edge n (s+3) f ∧
      f.1≤s+5 ∧ NoHigh W f) := by
  have a := SolRim21.afterWhite (q:=Qc s) (by geo : OnBoard n (Qc s)) (by geo : Qc s≠Bc s) m
  rcases m with ⟨eq,_,adj,_,_,ok⟩ | ⟨eq,_⟩
  · subst Q
    exact Or.inl ⟨rfl,kingClass lo size adj ok⟩
  · subst W
    by_cases e : Q=checkQ s
    · subst Q
      exact Or.inr (Or.inl ⟨rfl,rfl,fun _ => checkMask lo size⟩)
    · have ray : DefenseLine (Qc s) Q := by
        rcases a.2.2.2 with eq|l
        · rw [eq]
          simp [DefenseLine]
        · exact l
      exact Or.inr (Or.inr ⟨rfl,e,queenOrdinary lo size ray e⟩)

#print axioms meetGate
#print axioms enterOnTriggeredMove
#print axioms noFullRoom
#print axioms classifyFirst
#print axioms checkMask
end OMA.S_oeis_a225551.SolLower2
