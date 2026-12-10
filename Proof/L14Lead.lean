module
public import L13First
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower14
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13
set_option linter.unusedSimpArgs false

inductive Heading where
  | xp | xm | yp | ym
  deriving DecidableEq

def along (h : Heading) (p : P) : ℤ :=
  match h with | .xp => p.1 | .xm => -p.1 | .yp => p.2 | .ym => -p.2

def lag (A w : P) (h : Heading) : ℤ :=
  spread A w - (along h w - along h A)

def Leads (A w : P) (h : Heading) : Prop := lag A w h = 0

theorem lagNonnegative (A w : P) (h : Heading) : 0 ≤ lag A w h := by
  have x := abs_le.mp (le_max_left |w.1-A.1| |w.2-A.2|)
  have y := abs_le.mp (le_max_right |w.1-A.1| |w.2-A.2|)
  cases h <;> simp [lag,along] <;> unfold spread <;> omega

theorem someLead (A w : P) : ∃ h, Leads A w h := by
  unfold Leads lag spread
  by_cases hi : |w.1-A.1| ≤ |w.2-A.2|
  · rw [max_eq_right hi]
    by_cases sz : 0 ≤ w.2-A.2
    · exact ⟨.yp, by simp [along,abs_of_nonneg sz]⟩
    · exact ⟨.ym, by rw [abs_of_nonpos (by omega)]; simp [along]; omega⟩
  · rw [max_eq_left (by omega)]
    by_cases sz : 0 ≤ w.1-A.1
    · exact ⟨.xp, by simp [along,abs_of_nonneg sz]⟩
    · exact ⟨.xm, by rw [abs_of_nonpos (by omega)]; simp [along]; omega⟩

theorem leadTranslate (o A w : P) (h : Heading) :
    Leads (tile o A) (tile o w) h ↔ Leads A w h := by
  have x : (tile o w).1-(tile o A).1=w.1-A.1 := by simp [tile]
  have y : (tile o w).2-(tile o A).2=w.2-A.2 := by simp [tile]
  cases h <;> simp [Leads,lag,spread,x,y,along,tile]

theorem kingAlong {w U : P} (adj : KAdj w U) (h : Heading) :
    along h U ≤ along h w+1 := by
  have x := abs_le.mp adj.2.1
  have y := abs_le.mp adj.2.2
  cases h <;> simp [along] <;> omega

theorem lagMonotone {A w U : P} (adj : KAdj w U)
    (free : spread A U = spread A w+1) (h : Heading) :
    lag A w h ≤ lag A U h := by
  have step := kingAlong adj h
  unfold lag
  omega

theorem leadStep {A w U : P} {h : Heading} (adj : KAdj w U)
    (free : spread A U = spread A w+1) (now : Leads A U h) :
    Leads A w h ∧ along h U=along h w+1 := by
  have mon := lagMonotone adj free h
  have lo := lagNonnegative A w h
  unfold Leads at *
  constructor
  · omega
  · unfold lag at *
    omega

def UniqueLead (A w : P) (h : Heading) : Prop :=
  Leads A w h ∧ ∀ k, Leads A w k → k=h

theorem uniqueStep {A w U : P} {h : Heading} (u : UniqueLead A w h)
    (adj : KAdj w U) (free : spread A U=spread A w+1) :
    UniqueLead A U h ∧ along h U=along h w+1 := by
  have all (k : Heading) (a : Leads A U k) : k=h := u.2 k (leadStep adj free a).1
  obtain ⟨k,live⟩ := someLead A U
  have eq := all k live
  subst k
  exact ⟨⟨live,all⟩,(leadStep adj free live).2⟩

theorem travelShape {s j : ℕ} {w q b U Q : P}
    (mv : WMove (N s) w q b U Q)
    (p : pathDebt (center s) U (jStep j w U)=pathDebt (center s) w j) :
    U=w ∨ KAdj w U ∧ spread (center s) U=spread (center s) w+1 := by
  rcases mv with ⟨_,_,adj,_⟩|⟨same,_⟩
  · have ne := Ne.symm adj.1
    right
    refine ⟨adj,?_⟩
    simp only [jStep,if_neg ne,pathDebt,Nat.cast_add,Nat.cast_one] at p
    omega
  · exact Or.inl same

/-- A genuinely leading gate cannot be breached for free without killing that lead. -/
theorem freeBreach {A w U : P} {h : Heading} {H : ℤ} (adj : KAdj w U)
    (free : spread A U=spread A w+1) (before : H+2≤along h w)
    (out : along h U<H+2) :
    ¬Leads A U h := by
  intro now
  have inc := (leadStep adj free now).2
  omega

private theorem sameSignOpposite {A w : P} (rad : 0 < spread A w) :
    (Leads A w .xp → ¬Leads A w .xm) ∧ (Leads A w .yp → ¬Leads A w .ym) := by
  unfold Leads lag
  simp [along]
  constructor <;> (intro a b; omega)

/-- At positive radius, after losing a live lead for free, the other
lead is unique. Further free king moves can never remove it. -/
theorem freeLossUnique {A w U : P} {h : Heading} (rad : 0 < spread A w)
    (adj : KAdj w U) (free : spread A U=spread A w+1)
    (old : Leads A w h) (lost : ¬Leads A U h) :
    ∃ k, k≠h ∧ UniqueLead A U k := by
  obtain ⟨k,lk⟩ := someLead A U
  have diff : k≠h := by rintro rfl; exact lost lk
  refine ⟨k,diff,lk,?_⟩
  intro l ll
  have lo := (leadStep adj free ll).1
  have ko := (leadStep adj free lk).1
  have ln : l≠h := by rintro rfl; exact lost ll
  obtain ⟨ox,oy⟩ := sameSignOpposite rad
  cases h <;> cases k <;> cases l <;> first
    | rfl
    | contradiction
    | exact (ox old ko).elim
    | exact (ox ko old).elim
    | exact (ox old lo).elim
    | exact (ox lo old).elim
    | exact (ox ko lo).elim
    | exact (ox lo ko).elim
    | exact (oy old ko).elim
    | exact (oy ko old).elim
    | exact (oy old lo).elim
    | exact (oy lo old).elim
    | exact (oy ko lo).elim
    | exact (oy lo ko).elim

def axisFrame (s : ℕ) (h : Heading) : Frame4 (N s) :=
  match h with | .xp => west s | .xm => east s | .yp => south s | .ym => north s

theorem axisDiff (s : ℕ) (h : Heading) (w U : P) :
    ((axisFrame s h).toFun U).2-((axisFrame s h).toFun w).2=along h U-along h w := by
  cases h <;> simp [axisFrame,along,west,east,south,north,Frame4.transpose,Frame4.mirror,
    Frame4.chain,Frame4.identity,coreFrame,DeepArrival.FileMirror.rot] <;> omega

def StrictFence (s : ℕ) (h : Heading) (H C m : ℤ) (j z : ℕ) (w q b : P) : Prop :=
  Fence s (axisFrame s h) H C m j z w q b ∧ UniqueLead (center s) w h

/-- Any queen move, and any king move which pays no actual travel debt,
stays inside the uniquely leading gate. A queen may pay one floor layer. -/
theorem strictStep {s j z : ℕ} {h : Heading} {H C m : ℤ} {w q b U Q : P}
    (g : StrictFence s h H C m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b U Q)
    (p : pathDebt (center s) U (jStep j w U)=pathDebt (center s) w j) :
    ∃ f, BMove (N s) U Q b f ∧ (f=Q ∨
      StrictFence s h H C (if U=w then m-1 else m) (jStep j w U) (zStep z w U) U Q f) := by
  have geom : UniqueLead (center s) U h ∧ H+2≤((axisFrame s h).toFun U).2 := by
    rcases travelShape mv p with rfl|⟨adj,rad⟩
    · exact ⟨g.2,g.1.sep⟩
    · obtain ⟨step,inc⟩ := uniqueStep g.2 adj rad
      have d := axisDiff s h w U
      exact ⟨step,by have a := g.1.sep; omega⟩
  obtain ⟨f,r,cap|stay⟩ := fenceStep g.1 pos st mv geom.2
  · exact ⟨f,r,Or.inl cap⟩
  · exact ⟨f,r,Or.inr ⟨stay,geom.1⟩⟩

#print axioms leadTranslate
#print axioms lagMonotone
#print axioms uniqueStep
#print axioms freeLossUnique
#print axioms strictStep
end OMA.S_oeis_a225551.SolLower14


