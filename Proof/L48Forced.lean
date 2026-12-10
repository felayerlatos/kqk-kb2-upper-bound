import L48Tile

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower46 SolLower47
open private rightRay47 from L47Trap
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def lipX48 (n r : ℕ) : ℤ := (n:ℤ)-(r:ℤ)-3
def lipW48 (n r : ℕ) (h : ℤ) (i : ℕ) : P45 := (lipX48 n r-2+(i:ℤ),h+2*(r:ℤ)+7)
def lipQ48 (n r : ℕ) (h : ℤ) : P45 := (lipX48 n r-2,h+1)
def eastBit48 (b B : P45) : ℕ := if b.1+1=B.1 then 1 else 0

local macro "lipGeo48" : tactic =>
  `(tactic| (simp [lipX48,lipW48,lipQ48,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- A horizontal checking wall on rank h+1, plus a diagonal plug in
rank h. At h=0 the side condition is true of every real Black move.
At a fictitious positive floor it means an artificially retained face. -/
theorem lipReply48 {n r i : ℕ} {h : ℤ} {b B : P45}
    (_space : 3*(r:ℤ)+9+h≤(n:ℤ)) (_hp : 0≤h)
    (brow : b.2=h) (xmin : lipX48 n r≤b.1)
    (rep : BMove n (lipW48 n r h (i+1)) (lipQ48 n r h) b B)
    (limit : h≤B.2) :
    B.2=h ∧ lipX48 n r≤B.1 ∧ (B.1=b.1-1 ∨ B.1=b.1+1) := by
  have adj := rep.2.1
  have box : b.1-1≤B.1 ∧ B.1≤b.1+1 ∧ B.2≤h+1 := by lipGeo48
  have nq : B≠lipQ48 n r h := by lipGeo48
  have free := rep.2.2.2.2.resolve_left nq
  have row : B.2≠h+1 := by
    intro eq
    have att : Attacked (lipW48 n r h (i+1)) (lipQ48 n r h) B :=
      rightRay47 (s:=0) (by decide) (by lipGeo48) (by lipGeo48) (by lipGeo48)
    exact free att
  have exactRow : B.2=h := by omega
  have out : B.1≠lipX48 n r-1 := by
    intro e
    exact free (nearQueen46 (by lipGeo48 : KAdj (lipQ48 n r h) B))
  have ne : b≠B := adj.1
  exact ⟨exactRow,by omega,by lipGeo48⟩

theorem lipWhite48 {n r i : ℕ} {h : ℤ} {b : P45}
    (space : 3*(r:ℤ)+9+h≤(n:ℤ)) (hp : 0≤h) (il : i<r)
    (brow : b.2=h) (lb : lipX48 n r≤b.1) (ub : b.1≤lipX48 n r+(i:ℤ)) :
    WMove n (lipW48 n r h i) (lipQ48 n r h) b
        (lipW48 n r h (i+1)) (lipQ48 n r h) ∧
    BMove n (lipW48 n r h (i+1)) (lipQ48 n r h) b (b.1+1,h) := by
  exact ⟨Or.inl ⟨rfl,by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48⟩,
    ⟨by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,Or.inr (centre_not_attacked (by lipGeo48))⟩⟩

theorem legalLip48 {n r : ℕ} {h : ℤ}
    (space : 3*(r:ℤ)+9+h≤(n:ℤ)) (hp : 0≤h) :
    Start n (lipW48 n r h 0) (lipQ48 n r h) (lipX48 n r,h) := by
  exact ⟨by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,
    by lipGeo48,centre_not_attacked (by lipGeo48)⟩

/-- The data of this piece of the real game. At h=0 the floor
constraint is automatic. For positive h we intentionally retain
an artificial floor to expose the problem with that rule. -/
inductive LipRun48 (n r : ℕ) (h : ℤ) : ℕ → ℕ → P45 → Prop
  | nil : LipRun48 n r h 0 0 (lipX48 n r,h)
  | next {i p : ℕ} {b B : P45} :
      LipRun48 n r h i p b → i<r →
      WMove n (lipW48 n r h i) (lipQ48 n r h) b (lipW48 n r h (i+1)) (lipQ48 n r h) →
      BMove n (lipW48 n r h (i+1)) (lipQ48 n r h) b B → h≤B.2 →
      LipRun48 n r h (i+1) (p+eastBit48 b B) B

theorem lipInvoice48 {n r i p : ℕ} {h : ℤ} {b : P45}
    (space : 3*(r:ℤ)+9+h≤(n:ℤ)) (hp : 0≤h)
    (path : LipRun48 n r h i p b) :
    i≤r ∧ b.2=h ∧ lipX48 n r≤b.1 ∧ b.1≤lipX48 n r+(i:ℤ) ∧
    b.1=lipX48 n r+2*(p:ℤ)-(i:ℤ) ∧ i≤2*p := by
  induction path with
  | nil => simp
  | @next i p b B t il mv rep guard ih =>
    obtain ⟨_,row,low,high,price,_⟩ := ih
    obtain ⟨nextRow,nextLow,steps⟩ := lipReply48 (i:=i) space hp row low rep guard
    have pn : (↑(p+eastBit48 b B):ℤ)=(p:ℤ)+(eastBit48 b B:ℤ) := by omega
    rcases steps with west|east
    · have bit : eastBit48 b B=0 := by simp [eastBit48,west] <;> omega
      refine ⟨by omega,nextRow,nextLow,by omega,by omega,?_⟩
      omega
    · have bit : eastBit48 b B=1 := by simp [eastBit48,east]
      refine ⟨by omega,nextRow,nextLow,by omega,by omega,?_⟩
      omega

theorem lipOnly48 {n r i p : ℕ} {h : ℤ} {b : P45}
    (space : 3*(r:ℤ)+9+h≤(n:ℤ)) (hp : 0≤h)
    (path : LipRun48 n r h i p b) :
    Eligible42 n (2*r+4-i) (lipW48 n r h i) b .east ∧
      Only46 n (2*r+4-i) (lipW48 n r h i) b .east := by
  obtain ⟨le,row,xb,Xb,_,_⟩ := lipInvoice48 space hp path
  have cast : (↑(2*r+4-i):ℤ)=2*(r:ℤ)+4-(i:ℤ) := by omega
  constructor
  · simp [Eligible42,sideDist42,cast]
    lipGeo48
  · intro s e
    cases s <;> simp [Eligible42,sideDist42,cast] at e ⊢ <;> lipGeo48

theorem lipRest48 {n r i p : ℕ} {h : ℤ} {b : P45}
    (space : 3*(r:ℤ)+9+h≤(n:ℤ)) (hp : 0≤h)
    (path : LipRun48 n r h i p b) (il : i<r) :
    WMove n (lipW48 n r h i) (lipQ48 n r h) b
        (lipW48 n r h (i+1)) (lipQ48 n r h) ∧
    ∃ B, BMove n (lipW48 n r h (i+1)) (lipQ48 n r h) b B ∧ B.2=h := by
  have h := lipInvoice48 space hp path
  have base := lipWhite48 space hp il h.2.1 h.2.2.1 h.2.2.2.1
  exact ⟨base.1,_,base.2,rfl⟩

/-- Every real reply on the true edge is represented in the
recursion. The usual forced-chase side condition is not artificial. -/
theorem realLipAll48 {n r i p : ℕ} {b : P45}
    (space : 3*(r:ℤ)+9≤(n:ℤ)) (path : LipRun48 n r 0 i p b) (il : i<r) :
    WMove n (lipW48 n r 0 i) (lipQ48 n r 0) b
        (lipW48 n r 0 (i+1)) (lipQ48 n r 0) ∧
    (∃ B, BMove n (lipW48 n r 0 (i+1)) (lipQ48 n r 0) b B) ∧
    ∀ B, (rep : BMove n (lipW48 n r 0 (i+1)) (lipQ48 n r 0) b B) →
      LipRun48 n r 0 (i+1) (p+eastBit48 b B) B ∧
      whiteCost47 n .east (lipW48 n r 0 i) (lipW48 n r 0 (i+1))=0 ∧
      jointStep47 n .east (lipW48 n r 0 i) (lipW48 n r 0 (i+1)) b B=(eastBit48 b B:ℤ) := by
  have sp : 3*(r:ℤ)+9+0≤(n:ℤ) := by omega
  obtain ⟨mv,F,repF,_⟩ := lipRest48 sp (by decide) path il
  refine ⟨mv,⟨F,repF⟩,?_⟩
  intro B rep
  have above := rep.1.2.2.1
  refine ⟨path.next il mv rep above,?_,?_⟩
  · unfold whiteCost47
    simp [sideDist42,lipW48] <;> omega
  · unfold jointStep47 eastBit48
    simp [sideDist42,lipW48]
    split <;> split <;> omega

theorem realLipForces48 {n r : ℕ} (space : 3*(r:ℤ)+9≤(n:ℤ)) :
    (∃ b p, LipRun48 n r 0 r p b) ∧
    (∀ b p, LipRun48 n r 0 r p b → r≤2*p) := by
  have sp : 3*(r:ℤ)+9+0≤(n:ℤ) := by omega
  have has (i : ℕ) (bound : i≤r) : ∃ b p, LipRun48 n r 0 i p b := by
    induction i with
    | zero => exact ⟨_,0,LipRun48.nil⟩
    | succ i ih =>
      obtain ⟨b,p,t⟩ := ih (by omega)
      obtain ⟨m,B,rep,y⟩ := lipRest48 sp (by decide) t (by omega)
      exact ⟨B,_,t.next (by omega) m rep (by omega)⟩
  exact ⟨has r (le_refl _),fun _ _ t => (lipInvoice48 sp (by decide) t).2.2.2.2.2⟩

/-- At an artificial floor of two the forced-P corridor above
vanishes as soon as the now-dead Southern floor is discarded.
The actual West/down reply re-enters the already checked 0/1 rail. -/
theorem leaveFakeLip48 {n r : ℕ} (space : 3*(r:ℤ)+11≤(n:ℤ)) (rpos : 1≤r) :
    let B : P45 := (lipX48 n r-1,1)
    BMove n (lipW48 n r 2 1) (lipQ48 n r 2) (lipX48 n r,2) B ∧
    jointStep47 n .east (lipW48 n r 2 0) (lipW48 n r 2 1) (lipX48 n r,2) B=0 ∧
    Only46 n (2*r+3) (lipW48 n r 2 1) B .east ∧
    (lipW48 n r 2 1).2≥((2*r+3:ℕ):ℤ)+2 ∧ B.2≤1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,rfl.le⟩
  · exact ⟨by lipGeo48,by lipGeo48,by lipGeo48,by lipGeo48,
      Or.inr (centre_not_attacked (by lipGeo48))⟩
  · unfold jointStep47
    simp [sideDist42,lipX48,lipW48] <;> omega
  · intro s eligible
    cases s <;> simp [Eligible42,sideDist42] at eligible ⊢ <;> lipGeo48
  · simp [lipW48] <;> omega

#print axioms lipReply48
#print axioms legalLip48
#print axioms lipInvoice48
#print axioms lipOnly48
#print axioms realLipAll48
#print axioms realLipForces48
#print axioms leaveFakeLip48
end OMA.S_oeis_a225551.SolLower48
