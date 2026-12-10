import L69Witness

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

/-- Normal queen cost never erases credit physically. A zero credit
need not turn positive: one outward step exactly cancels normal cost. -/
theorem queenDebt69 {n : ℕ} {F : R45} {b f : P45} {s : Side42} (hop : KAdj b f)
    (zero : sideDist42 n s b=F s) :
    (sideDist42 n s f=dec68 F none s ↔ sideDist42 n s f+1=sideDist42 n s b) ∧
    dec68 F (some s) s+1≤sideDist42 n s f := by
  have h := (abs_le.mp (kingSide42 (n:=n) s hop)).2
  simp [dec68]
  omega

/-- Extra cost on the actual one deficient face is sufficient
for physical restoration, provided the same reply can remount. -/
theorem singleDebtRepayment69 {n : ℕ} {F : R45} {b f : P45} {s : Side42}
    (hop : KAdj b f) (here : F s≤sideDist42 n s b)
    (other : ∀ i, i≠s → F i+1≤sideDist42 n i b) :
    Stock68 n (dec68 F (some s)) f := by
  intro i
  have move := (abs_le.mp (kingSide42 (n:=n) i hop)).2
  by_cases e : s=i
  · subst i
    simp [dec68]
    omega
  · have h := other i (Ne.symm e)
    simp [dec68,e]
    omega

def cornerQ69 : P45 := (0,1)
def priceSouth69 (s : Side42) : ℤ := twoMargin69 s+1+(if s=.south then 1 else 0)
def repayTile69 : List P45 := [(1,-2),(2,-2),(1,-3),(2,-3)]

theorem chargeFrame69 (n : ℕ) (O : P45) :
    frame69 n O priceSouth69=dec68 (frame69 n O twoMargin69) (some .south) := by
  funext s
  cases s <;> simp [frame69,priceSouth69,dec68] <;> omega

theorem cornerFollowMenu69 : replies69 (1,1) qTwo69 (0,-1) [(-1,-1),(1,-1)]=true := by decide
theorem cornerAgainMenu69 : replies69 (0,1) qTwo69 (-1,-1) [(-2,0),(0,-1)]=true := by decide
theorem cornerQMenu69 : replies69 (1,1) cornerQ69 (1,-1) [(1,-2),(2,-2)]=true := by decide

theorem legalCornerQueen69 {n : ℕ} {O : P45} (room : Room69 n O) :
    WMove n (add45 O (1,1)) (add45 O qTwo69) (add45 O (1,-1))
      (add45 O (1,1)) (add45 O cornerQ69) := by
  refine Or.inr ⟨rfl,placed69 room (by decide),?_,?_,(1,1),by decide,3,by decide,?_,?_⟩
  · simp [add45,cornerQ69,Prod.ext_iff]
  · simp [add45,cornerQ69,Prod.ext_iff]
  · simp [add45,cornerQ69,qTwo69,Prod.ext_iff] <;> omega
  · intro j lo hi block
    rcases block with W|B <;> simp [add45,qTwo69,Prod.ext_iff] at * <;> omega

/-- Selected S, then K(1,1). After the west alternative K(0,1)
prevents return; after the east alternative White must be allowed
to change the queen, and Q(0,1) prevents ordinary repayment. -/
theorem mixedDelay69 {n : ℕ} {O : P45} (room : Room69 n O) :
    WMove n (add45 O wNew69) (add45 O qTwo69) (add45 O (0,-1)) (add45 O (1,1)) (add45 O qTwo69) ∧
    ∀ f, BMove n (add45 O (1,1)) (add45 O qTwo69) (add45 O (0,-1)) f →
      (f=add45 O (-1,-1) ∧
        WMove n (add45 O (1,1)) (add45 O qTwo69) f (add45 O (0,1)) (add45 O qTwo69) ∧
        ∀ g, BMove n (add45 O (0,1)) (add45 O qTwo69) f g →
          ¬Stock68 n (frame69 n O twoMargin69) g) ∨
      (f=add45 O (1,-1) ∧
        WMove n (add45 O (1,1)) (add45 O qTwo69) f (add45 O (1,1)) (add45 O cornerQ69) ∧
        ∀ g, BMove n (add45 O (1,1)) (add45 O cornerQ69) f g →
          ¬Stock68 n (dec68 (frame69 n O twoMargin69) none) g) := by
  refine ⟨kingAt69 (w:=wNew69) (q:=qTwo69) (U:=(1,1)) (b:=(0,-1))
    (placed69 room (by decide)) (by decide) (by decide) (by decide) (by decide),?_⟩
  intro f r
  have labels := classifyLocal69 cornerFollowMenu69 r
  have h : sub45 O f=(-1,-1) ∨ sub45 O f=(1,-1) := by simpa using labels
  rcases h with h|h
  · have h := congrArg (add45 O) h
    rw [addSub61] at h
    subst f
    refine Or.inl ⟨rfl,kingAt69 (w:=(1,1)) (q:=qTwo69) (U:=(0,1)) (b:=(-1,-1))
      (placed69 room (by decide)) (by decide) (by decide) (by decide) (by decide),?_⟩
    intro g rep full
    have V := classifyLocal69 cornerAgainMenu69 rep
    have V : sub45 O g=(-2,0) ∨ sub45 O g=(0,-1) := by simpa using V
    rcases V with V|V
    · have V := congrArg (add45 O) V
      rw [addSub61] at V
      have cut := full .west
      simp [V,frame69,twoMargin69,sideDist42,add45] at cut
    · have V := congrArg (add45 O) V
      rw [addSub61] at V
      have cut := full .south
      simp [V,frame69,twoMargin69,sideDist42,add45] at cut
  · have h := congrArg (add45 O) h
    rw [addSub61] at h
    subst f
    refine Or.inr ⟨rfl,legalCornerQueen69 room,?_⟩
    intro g rep full
    have V := classifyLocal69 cornerQMenu69 rep
    have V : sub45 O g=(1,-2) ∨ sub45 O g=(2,-2) := by simpa using V
    rcases V with V|V <;> have V := congrArg (add45 O) V <;> rw [addSub61] at V <;>
      (have cut := full .south; simp [V,dec68,frame69,twoMargin69,sideDist42,add45] at cut <;> omega)

/-- At the east child, the old White King square is the only
possible screen blocking both non-outward options. A genuine next
King move cannot stay there. Thus replacing K by Q is essential in
the eastern branch of the displayed delay. -/
theorem kingWouldReturn69 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (changed : U≠add45 O (1,1)) (away : ¬close57 (add45 O (1,-1)) U) :
    ∃ f, BMove n U (add45 O qTwo69) (add45 O (1,-1)) f ∧
      Stock68 n (frame69 n O twoMargin69) f ∧
      Keep45 n (floors45 n (frame69 n O twoMargin69)) (add45 O qTwo69) k U f := by
  have options : ¬close57 (add45 O (0,0)) U ∨ ¬close57 (add45 O (2,0)) U := by
    by_contra! bad
    have eq : U=add45 O (1,1) := by
      simp [add45,close57,abs_le] at bad away
      simp [add45,Prod.ext_iff]
      omega
    exact changed eq
  have give (p : P45) (hp : p=(0,0) ∨ p=(2,0)) (far : ¬close57 (add45 O p) U) :
      BMove n U (add45 O qTwo69) (add45 O (1,-1)) (add45 O p) ∧
      Stock68 n (frame69 n O twoMargin69) (add45 O p) ∧
      Keep45 n (floors45 n (frame69 n O twoMargin69)) (add45 O qTwo69) k U (add45 O p) := by
    have on : OnBoard n (add45 O p) := placed69 room (by rcases hp with rfl|rfl <;> decide)
    have adj : KAdj (add45 O (1,-1)) (add45 O p) := by
      rcases hp with rfl|rfl <;> simp [add45,KAdj,Prod.ext_iff]
    have ray : ¬DefenseLine (add45 O qTwo69) (add45 O p) := by
      intro fail
      have x := (rayShift61 O (add45 O qTwo69) p).2 fail
      rw [subAdd61] at x
      rcases hp with rfl|rfl <;> exact (by decide : ¬DefenseLine qTwo69 _) x
    have keep := keepRelative69 (k:=k) (O:=O) (w:=sub45 O U) (b:=p) room
      (by decide : reserveCheck69 qTwo69 shelfTwo69=true)
      (by decide : roomCheck69 twoMargin69 shelfTwo69=true) (by rcases hp with rfl|rfl <;> decide)
    rw [addSub61] at keep
    refine ⟨(legalOff57 on adj far ray).1,?_,keep⟩
    intro s
    rcases hp with rfl|rfl <;> cases s <;> simp [twoMargin69,frame69,sideDist42,add45] <;> omega
  rcases options with l|r
  · exact ⟨_,give (0,0) (Or.inl rfl) l⟩
  · exact ⟨_,give (2,0) (Or.inr rfl) r⟩

/-- Charging only South is sufficient on the very same legal
response and fits a common four-cell reserve under the new queen. -/
theorem southRepay69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    BMove n (add45 O (1,1)) (add45 O cornerQ69) (add45 O (1,-1)) (add45 O (1,-2)) ∧
    Stock68 n (dec68 (frame69 n O twoMargin69) (some .south)) (add45 O (1,-2)) ∧
    Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) (some .south))) (add45 O cornerQ69) k
      (add45 O (1,1)) (add45 O (1,-2)) := by
  have mv := (allowedLocal69 cornerQMenu69 (f:=(1,-2)) (by decide) (placed69 room (by decide))).1
  rw [←chargeFrame69]
  refine ⟨mv,?_,keepRelative69 (w:=(1,1)) room (by decide : reserveCheck69 cornerQ69 repayTile69=true)
    (by decide : roomCheck69 priceSouth69 repayTile69=true) (by decide)⟩
  intro s
  cases s <;> simp [frame69,priceSouth69,twoMargin69,sideDist42,add45] <;> omega

/-- From the actual paid reply, any next white King move admits
the lateral move in the same reserve, retaining the restored layer. -/
theorem southRepayNextKing69 {n k : ℕ} {O U : P45} (room : Room69 n O)
    (king : KAdj (add45 O (1,1)) U) :
    BMove n U (add45 O cornerQ69) (add45 O (1,-2)) (add45 O (2,-2)) ∧
    Stock68 n (dec68 (frame69 n O twoMargin69) (some .south)) (add45 O (2,-2)) ∧
    Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) (some .south))) (add45 O cornerQ69) k
      U (add45 O (2,-2)) := by
  have w : ¬close57 (add45 O (2,-2)) U := by
    simp [KAdj,close57,add45,abs_le] at king ⊢
    omega
  have ray : ¬DefenseLine (add45 O cornerQ69) (add45 O (2,-2)) := by
    intro h
    have v := (rayShift61 O (add45 O cornerQ69) (2,-2)).2 h
    rw [subAdd61] at v
    exact (by decide : ¬DefenseLine cornerQ69 (2,-2)) v
  have adj : KAdj (add45 O (1,-2)) (add45 O (2,-2)) := by
    simp [KAdj,add45,Prod.ext_iff]
  have mv := (legalOff57 (placed69 room (by decide)) adj w ray).1
  have hold := keepRelative69 (k:=k) (w:=sub45 O U) (b:=(2,-2)) room
    (by decide : reserveCheck69 cornerQ69 repayTile69=true)
    (by decide : roomCheck69 priceSouth69 repayTile69=true) (by decide)
  rw [addSub61] at hold
  rw [←chargeFrame69]
  refine ⟨mv,?_,hold⟩
  intro s
  cases s <;> simp [frame69,priceSouth69,twoMargin69,sideDist42,add45] <;> omega

/-- This repayment has a mandatory price face. An optional extra layer
charged on any other face still leaves South cold. Hence the witness
does not by itself satisfy the balanced face-choice rule. -/
theorem southIsNecessary69 {n : ℕ} {O f : P45} {s : Side42}
    (rep : BMove n (add45 O (1,1)) (add45 O cornerQ69) (add45 O (1,-1)) f) :
    Stock68 n (dec68 (frame69 n O twoMargin69) (some s)) f ↔ s=.south := by
  constructor
  · intro stock
    have h := classifyLocal69 cornerQMenu69 rep
    have h : sub45 O f=(1,-2) ∨ sub45 O f=(2,-2) := by simpa using h
    rcases h with h|h <;> have h := congrArg (add45 O) h <;> rw [addSub61] at h <;>
      (have v := stock .south
       by_contra bad
       simp [h,bad,dec68,frame69,twoMargin69,sideDist42,add45] at v <;> omega)
  · rintro rfl
    refine singleDebtRepayment69 rep.2.1 ?_ ?_
    · simp [frame69,twoMargin69,sideDist42,add45]
    · intro s ne
      cases s <;> simp_all [frame69,twoMargin69,sideDist42,add45] <;> omega

#print axioms southIsNecessary69

#print axioms queenDebt69
#print axioms singleDebtRepayment69
#print axioms mixedDelay69
#print axioms kingWouldReturn69
#print axioms southRepay69
#print axioms southRepayNextKing69
end OMA.S_oeis_a225551.SolLower69