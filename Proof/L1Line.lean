module
public import L1Reply
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower1
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

/-- Clock starts at the local entry A, not at the original a1. -/
def spread (A w : Sq) : ℤ := max |w.1-A.1| |w.2-A.2|

def pathDebt (A w : Sq) (j : ℕ) : ℤ := (j:ℤ)-spread A w

def downDebt (A w : Sq) (j z : ℕ) : ℤ := (j:ℤ)+z-(A.2-w.2)

theorem spreadStep {A w W : Sq} (s : KAdj w W) : spread A W≤spread A w+1 := by
  have hx := abs_le.mp (le_max_left |w.1-A.1| |w.2-A.2|)
  have hy := abs_le.mp (le_max_right |w.1-A.1| |w.2-A.2|)
  simp [KAdj,abs_le] at s
  unfold spread
  rw [max_le_iff,abs_le,abs_le]
  omega

/-- One real line of replies; White king and genuine queen turns carry
    separate counts. Every selected Black square stays above the initial
    floor, even when Black alternates the two seats. -/
inductive HighLine (n : ℕ) (A Q0 O : Sq) : ℕ → ℕ → Sq → Sq → Sq → Prop
  | nil : HighLine n A Q0 O 0 0 A Q0 O
  | king {j z w q b W f} :
      HighLine n A Q0 O j z w q b → WMove n w q b W q → KAdj w W →
      BMove n W q b f → f≠q → O.2≤f.2 → HighLine n A Q0 O (j+1) z W q f
  | queen {j z w q b Q f} :
      HighLine n A Q0 O j z w q b → WMove n w q b w Q → Q≠q →
      BMove n w Q b f → f≠Q → O.2≤f.2 → HighLine n A Q0 O j (z+1) w Q f

theorem lineLimits {n : ℕ} {A Q0 O w q b : Sq} {j z : ℕ}
    (p : HighLine n A Q0 O j z w q b) :
    spread A w≤j ∧ |b.1-O.1|≤(j:ℤ)+z ∧ |b.2-O.2|≤(j:ℤ)+z ∧ O.2≤b.2 := by
  induction p with
  | nil => simp [spread]
  | king _ _ a m _ y ih =>
    have hs := spreadStep (A:=A) a
    have ba := m.2.1
    simp only [abs_le] at ih ⊢
    simp [KAdj,abs_le] at ba
    exact ⟨by omega,by omega,by omega,y⟩
  | queen _ _ _ m _ y ih =>
    have ba := m.2.1
    simp only [abs_le] at ih ⊢
    simp [KAdj,abs_le] at ba
    exact ⟨ih.1,by omega,by omega,y⟩

def HighRoom (n d R : ℕ) (O : Sq) : Prop :=
  (d:ℤ)+R+1≤O.1 ∧ O.1+(d:ℤ)+R<n ∧ (d:ℤ)≤O.2 ∧ O.2+(d:ℤ)+R<n

def Account (n d : ℕ) (O : Sq) (z : ℕ) (q b : Sq) : Prop :=
  ∃ x y f, O.2≤y ∧ x≤O.1+(z:ℤ) ∧ NorthSeat n d x y q b f

def Marked (n d : ℕ) (A Q0 O : Sq) (j z : ℕ) (w q b : Sq) : Prop :=
  HighLine n A Q0 O j z w q b ∧ Start n w q b ∧ (j+z=0 ∨ Account n d O z q b)

theorem markedFacts {n d R j z : ℕ} {A Q0 O w q b : Sq}
    (room : HighRoom n d R O) (p : Marked n d A Q0 O j z w q b) :
    Edge n d b ∧ b.1≤O.1+(z:ℤ)+1 := by
  rcases p.2.2 with zero | ⟨x,y,f,lo,cap,s⟩
  · have r := lineLimits p.1
    simp only [abs_le] at r
    unfold HighRoom at room
    constructor
    · unfold Edge
      omega
    · omega
  · exact ⟨s.edgeA,by have e := s.fileA;omega⟩

theorem afterPlacement {n : ℕ} {w q b W Q : Sq} (p : Start n w q b)
    (m : WMove n w q b W Q) :
    OnBoard n W ∧ OnBoard n Q ∧ W≠Q ∧ Q≠b ∧ W≠b ∧ ¬KAdj W b ∧
    w.2-1≤W.2 := by
  rcases p with ⟨wo,qo,_,wq,qb,wb,nk,_⟩
  rcases m with ⟨rfl,u,k,uq,ub,no⟩ | ⟨rfl,oq,qw,cb,_⟩
  · exact ⟨u,qo,uq,qb,ub,no,by simp [KAdj,abs_le] at k;omega⟩
  · exact ⟨wo,oq,Ne.symm qw,cb,wb,nk,by omega⟩

theorem stepStart {n : ℕ} {w q b W Q f : Sq} (p : Start n w q b)
    (m : WMove n w q b W Q) (r : BMove n W Q b f) (nc : f≠Q) :
    Start n W Q f := by
  obtain ⟨wok,qok,wq,_,_,_,_⟩ := afterPlacement p m
  obtain ⟨on,_,ne,nka,safe⟩ := r
  exact ⟨wok,qok,on,wq,Ne.symm nc,Ne.symm ne,
    fun k => nka (by simp [KAdj,abs_le,Prod.ext_iff] at k ⊢;omega),
    safe.resolve_left nc⟩

private theorem noNull {blk : Sq → Prop} {q : Sq} : ¬Reach blk q q := by
  rintro ⟨d,dd,k,kp,eq,_⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at eq <;> omega

private theorem resetAccount {n d j z : ℕ} {A Q0 O w q b W Q : Sq}
    (bounds : (d:ℤ)+2≤b.1 ∧ b.1+(d:ℤ)+1<n ∧ (d:ℤ)≤b.2 ∧ b.2+(d:ℤ)+1<n)
    (p : HighLine n A Q0 O j z w q b) (hi : b.2+3≤W.2)
    (ne : Q≠b) {z' : ℕ} (file : b.1≤O.1+(z':ℤ)) :
    ∃ f, BMove n W Q b f ∧ (f=Q ∨ Account n d O z' Q f) := by
  have bot := (lineLimits p).2.2.2
  obtain ⟨x,y⟩ := b
  obtain ⟨f,r,c⟩ := seatNorth (n:=n) (d:=(d:ℤ)) (x:=x) (y:=y) (by omega) bounds hi ne
  exact ⟨f,r,c.imp id (fun ⟨s,p⟩ => ⟨x,y,s,bot,file,p⟩)⟩

/-- Full one-turn quantification. Only height, not a constraint on the
    direction of White's step or the new queen square, limits the stage. -/
theorem turnCovered {n d R j z : ℕ} {A Q0 O w q b W Q : Sq}
    (room : HighRoom n d R O) (p : Marked n d A Q0 O j z w q b)
    (remain : j+z<R) (m : WMove n w q b W Q) (hi : b.2+3≤W.2) :
    ∃ f, BMove n W Q b f ∧ (f=Q ∨ ∃ J Z, J+Z=j+z+1 ∧ Marked n d A Q0 O J Z W Q f) := by
  have lim := lineLimits p.1
  simp only [abs_le] at lim
  have bnd : (d:ℤ)+2≤b.1 ∧ b.1+(d:ℤ)+1<n ∧ (d:ℤ)≤b.2 ∧ b.2+(d:ℤ)+1<n := by
    unfold HighRoom at room
    omega
  have pass := afterPlacement p.2.1 m
  have orig := m
  rcases m with ⟨eq,_,ka,_⟩ | ⟨eq,_,_,_,qmove⟩
  · subst Q
    have choice : ∃ f, BMove n W q b f ∧ (f=q ∨ Account n d O z q f) := by
      rcases p.2.2 with zero | ⟨x,y,g,lo,cap,seat⟩
      · exact resetAccount bnd p.1 hi pass.2.2.2.1 (z':=z) (by omega)
      · have rw := stayNorth (w:=W) (by omega) seat (by have a := seat.rankA.1;omega)
        exact ⟨g,rw.1,Or.inr ⟨x,y,b,lo,cap,rw.2⟩⟩
    obtain ⟨f,r,eq|ac⟩ := choice
    · exact ⟨f,r,Or.inl eq⟩
    · have nc : f≠q := by
        obtain ⟨x,y,g,l,h,v⟩ := ac
        rintro rfl
        exact v.offA (by simp [DefenseLine])
      have bot : O.2≤f.2 := by
        obtain ⟨x,y,g,l,h,v⟩ := ac
        have yy := v.rankA.1
        omega
      exact ⟨f,r,Or.inr ⟨j+1,z,by omega,
        .king p.1 orig ka r nc bot,stepStart p.2.1 orig r nc,Or.inr ac⟩⟩
  · subst W
    have maxx := (markedFacts room p).2
    obtain ⟨f,r,eq|ac⟩ := resetAccount bnd p.1 hi pass.2.2.2.1 (z':=z+1) (by omega)
    · exact ⟨f,r,Or.inl eq⟩
    · have nc : f≠Q := by
        obtain ⟨x,y,g,l,h,v⟩ := ac
        rintro rfl
        exact v.offA (by simp [DefenseLine])
      have bot : O.2≤f.2 := by
        obtain ⟨x,y,g,l,h,v⟩ := ac
        have yy := v.rankA.1
        omega
      have dQ : Q≠q := by rintro rfl; exact noNull qmove
      exact ⟨f,r,Or.inr ⟨j,z+1,by omega,
        .queen p.1 orig dQ r nc bot,stepStart p.2.1 orig r nc,Or.inr ac⟩⟩

/-- A later high-phase entry may be joined to a real contact history.
    Taking the two deficits cannot double-charge net displacement. -/
theorem pathDebtJoin (C A w : Sq) (j0 j : ℕ) :
    pathDebt C A j0 + pathDebt A w j ≤ pathDebt C w (j0+j) := by
  have xa := abs_le.mp (le_max_left |A.1-C.1| |A.2-C.2|)
  have ya := abs_le.mp (le_max_right |A.1-C.1| |A.2-C.2|)
  have xb := abs_le.mp (le_max_left |w.1-A.1| |w.2-A.2|)
  have yb := abs_le.mp (le_max_right |w.1-A.1| |w.2-A.2|)
  have tri : spread C w≤spread C A+spread A w := by
    unfold spread
    rw [max_le_iff,abs_le,abs_le]
    omega
  unfold pathDebt
  omega

#print axioms lineLimits
#print axioms pathDebtJoin
#print axioms markedFacts
#print axioms turnCovered
end OMA.S_oeis_a225551.SolLower1
