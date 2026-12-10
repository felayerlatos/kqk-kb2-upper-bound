module
public import L3Quiet
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower3
open KnightRun Shared SolLower1 SolLower2
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

def jStep (j : ℕ) (w W : Pos) := if W=w then j else j+1
def zStep (z : ℕ) (w W : Pos) := if W=w then z+1 else z

/-- One initial loss debit is enough when the actual king debt first
    becomes positive; later king steps do not incur further resets. -/
def charge (s : ℕ) (j z : ℕ) (w : Pos) : ℤ :=
  2*(z:ℤ)+(if 0<pathDebt (center s) w j then 2 else 0)

theorem charge_le {s j z : ℕ} {w : Pos} (travel : spread (center s) w≤j) :
    charge s j z w≤2*((z:ℤ)+pathDebt (center s) w j) := by
  unfold charge
  split <;> unfold pathDebt at * <;> omega

private theorem chargeMono {s j z J Z : ℕ} {w W : Pos} (q : z≤Z)
    (p : pathDebt (center s) w j≤pathDebt (center s) W J) :
    charge s j z w≤charge s J Z W := by
  unfold charge
  split <;> split <;> omega

theorem counterStep {n s j z : ℕ} {w q b W Q : Pos} (travel : spread (center s) w≤j)
    (m : WMove n w q b W Q) :
    jStep j w W+zStep z w W=j+z+1 ∧
    spread (center s) W≤jStep j w W ∧ charge s j z w≤charge s (jStep j w W) (zStep z w W) W := by
  rcases m with ⟨_,_,step,_⟩ | ⟨rfl,_⟩
  · have ne := Ne.symm step.1
    simp only [jStep,zStep,ne,if_false]
    have p := spreadStep (A:=center s) step
    refine ⟨by omega,by omega,chargeMono (by omega) ?_⟩
    unfold pathDebt
    omega
  · simp only [jStep,zStep,if_true]
    exact ⟨by omega,travel,chargeMono (by omega) (le_refl _)⟩

/-- Exact instance of the separately checked odd-cap.oddReset with
    h=s+4. This proof uses the interface without relinking historical cache. -/
def Fixed (n : ℕ) (m : ℤ) (q : Pos) : ℕ → Pos → Pos → Prop
  | 0,_,b => Edge n m b
  | r+1,w,b => Edge n m b ∧ ∀ u, KAdj w u → u≠q → Apart u b →
    ∃ f, BMove n u q b f ∧ (f=q ∨ Fixed n m q r u f)

def OddResetAt (s : ℕ) : Prop :=
  ∀ (k : ℕ) {m : ℤ} {W Q b : Pos}, 2≤m → m≤(s:ℤ)+3 →
    Edge (2*s+9) m b → Q≠b → Apart W b →
    ∃ f, BMove (2*s+9) W Q b f ∧ (f=Q ∨ Fixed (2*s+9) (m-2) Q k W f)

private theorem fixedEdge {n r : ℕ} {m : ℤ} {q w b : Pos} (p : Fixed n m q r w b) :
    Edge n m b := by cases r with | zero => exact p | succ _ => exact p.1

def Paid (s k j z : ℕ) (w q b : Pos) : Prop :=
  ∃ m : ℤ, 0≤m ∧ m≤(s:ℤ)+2 ∧ (s:ℤ)+2-m≤charge s j z w ∧
    (m=0 ∨ Fixed (2*s+9) m q k w b)

def Meter (s k j z : ℕ) (w q b : Pos) : Prop :=
  spread (center s) w≤j ∧
    ((z=0 ∧ pathDebt (center s) w j=0 ∧ q=checkQ s ∧ Quiet s j w b) ∨
      Paid s k j z w q b)

private theorem sourceDepth {s k j z : ℕ} {w q b : Pos}
    (on : OnBoard (2*s+9) b) (p : Meter s k j z w q b) :
    ∃ m : ℤ, 0≤m ∧ m≤(s:ℤ)+2 ∧ (s:ℤ)+2-m≤charge s j z w ∧ Edge (2*s+9) m b := by
  rcases p.2 with ⟨zero,_,_,u⟩ | ⟨m,ml,mh,bill,hm|held⟩
  · have ed := (quietDepth (n:=2*s+9) (by omega) u).1
    exact ⟨(s:ℤ)+2,by omega,by omega,by unfold charge; split <;> omega,ed⟩
  · subst m
    exact ⟨0,ml,mh,bill,by simpa [Edge,OnBoard] using on⟩
  · exact ⟨m,ml,mh,bill,fixedEdge held⟩

/-- Finite-segment, all-four-edges inequality for the one chosen
    branch; it is independent of which true edge is ultimately used. -/
theorem depthBill {s k j z : ℕ} {w q b : Pos}
    (on : OnBoard (2*s+9) b) (p : Meter s k j z w q b) :
    Edge (2*s+9) ((s:ℤ)+2-charge s j z w) b ∧
    Edge (2*s+9) ((s:ℤ)+2-2*((z:ℤ)+pathDebt (center s) w j)) b := by
  obtain ⟨m,lo,hi,fund,e⟩ := sourceDepth on p
  have t := charge_le (z:=z) p.1
  unfold Edge at e ⊢
  constructor <;> omega

private theorem buyReset {s k j z : ℕ} {m : ℤ} {W Q b : Pos}
    (reset : OddResetAt s) (lo : 0≤m) (hi : m≤(s:ℤ)+2) (d : Edge (2*s+9) m b)
    (ne : Q≠b) (far : Apart W b) (fund : (s:ℤ)+4-m≤charge s j z W)
    (more : ∃ f, BMove (2*s+9) W Q b f) :
    ∃ f, BMove (2*s+9) W Q b f ∧ (f=Q ∨ Paid s k j z W Q f) := by
  by_cases ready : 2≤m
  · obtain ⟨f,bm,hit|hold⟩ := reset k ready (by omega) d ne far
    · exact ⟨f,bm,Or.inl hit⟩
    · exact ⟨f,bm,Or.inr ⟨m-2,by omega,by omega,by omega,Or.inr hold⟩⟩
  · obtain ⟨f,bm⟩ := more
    exact ⟨f,bm,Or.inr ⟨0,by omega,by omega,by omega,Or.inl rfl⟩⟩

/-- All legal White turns in the chosen low regime. Anticipating the
    actual White move determines the branch and therefore one reply.
    The terminal no-reply case is dealt with separately at the true edge. -/
theorem progressStep {s k j z : ℕ} {w q b W Q : Pos} (reset : OddResetAt s)
    (st : Start (2*s+9) w q b) (p : Meter s (k+1) j z w q b)
    (m : WMove (2*s+9) w q b W Q) (low : NoHigh W b)
    (more : ∃ f, BMove (2*s+9) W Q b f) :
    ∃ f, BMove (2*s+9) W Q b f ∧
      (f=Q ∨ Meter s k (jStep j w W) (zStep z w W) W Q f) := by
  obtain ⟨_,travel,mon⟩ := counterStep (z:=z) p.1 m
  obtain ⟨_,_,_,qn,wb,sep,_⟩ := afterPlacement st m
  have far : Apart W b := by
    simp [Apart,KAdj,abs_le,Prod.ext_iff] at wb sep ⊢
    omega
  have orig := m
  have attach :
      (∃ f, BMove (2*s+9) W Q b f ∧
        (f=Q ∨ Paid s k (jStep j w W) (zStep z w W) W Q f)) →
      ∃ f, BMove (2*s+9) W Q b f ∧
        (f=Q ∨ Meter s k (jStep j w W) (zStep z w W) W Q f) := by
    rintro ⟨f,bm,h⟩
    exact ⟨f,bm,h.imp id (fun paid => ⟨travel,Or.inr paid⟩)⟩
  rcases m with ⟨eq,_,king,guard,_⟩ | ⟨eq,_⟩
  · subst Q
    have ne := Ne.symm king.1
    have js : jStep j w W=j+1 := by simp [jStep,ne]
    have zs : zStep z w W=z := by simp [zStep,ne]
    rcases p.2 with ⟨noQ,_,oldQ,quiet⟩ | ⟨m,ml,mh,bill,hm|fixed⟩
    · subst z
      subst q
      by_cases fresh : spread (center s) W=(j:ℤ)+1
      · obtain ⟨f,bm,_,nx⟩ := quietNext (n:=2*s+9) (by omega) (by omega) quiet orig low fresh
        refine ⟨f,bm,Or.inr ⟨travel,Or.inl ?_⟩⟩
        rw [js,zs]
        exact ⟨rfl,by unfold pathDebt;omega,rfl,nx⟩
      · have clock : charge s (jStep j w W) (zStep 0 w W) W=2 := by
          rw [js,zs]
          have v : spread (center s) W≤j+1 := by simpa [js] using travel
          have inc : 0<pathDebt (center s) W (j+1) := by unfold pathDebt;omega
          simp [charge,inc]
        apply attach
        exact buyReset reset (m:=(s:ℤ)+2) (by omega) (by omega)
          (quietDepth (n:=2*s+9) (by omega) quiet).1 qn far (by omega) more
    · subst m
      obtain ⟨f,bm⟩ := more
      have ready : Paid s k (jStep j w W) (zStep z w W) W q f :=
        ⟨0,by omega,by omega,by omega,Or.inl rfl⟩
      exact ⟨f,bm,Or.inr ⟨travel,Or.inr ready⟩⟩
    · obtain ⟨f,bm,hit|hold⟩ := fixed.2 W king guard far
      · exact ⟨f,bm,Or.inl hit⟩
      · have ready : Paid s k (jStep j w W) (zStep z w W) W q f :=
          ⟨m,ml,mh,by omega,Or.inr hold⟩
        exact ⟨f,bm,Or.inr ⟨travel,Or.inr ready⟩⟩
  · subst W
    obtain ⟨m,ml,mh,bill,ed⟩ := sourceDepth st.2.2.1 p
    have clock : charge s (jStep j w w) (zStep z w w) w=charge s j z w+2 := by
      simp only [jStep,zStep,if_true,charge]
      omega
    apply attach
    exact buyReset reset ml mh ed qn far (by omega) more

/-- All four real edges are measured together, rather than at a
    white-selected ultimate mating edge. -/
theorem edgeCosts {s k j z : ℕ} {w q b : Pos} (on : OnBoard (2*s+9) b)
    (p : Meter s k j z w q b) (edge : ¬Edge (2*s+9) 1 b) :
    (s:ℤ)+2≤charge s j z w := by
  have d := (depthBill on p).1
  by_contra mn
  exact edge (by unfold Edge at d ⊢;omega)

theorem returnReady {s : ℤ} {b : Pos} {n : ℕ} (lo : 0≤s) (size : (n:ℤ)=2*s+9)
    (fromCheck : b=tr s 3 6 ∨ b=tr s 4 6) :
    WMove n (Wc s) (checkQ s) b (center s) (checkQ s) ∧
      ∀ f, BMove n (center s) (checkQ s) b f → Edge n (s+2) f →
        Quiet s 0 (center s) f := by
  constructor
  · rcases fromCheck with rfl|rfl <;> left <;> geo
  · rintro ⟨x,y⟩ m ed
    have a := m.2.1
    have k := m.2.2.2.1
    have qn : (x,y)≠checkQ s := by
      rcases fromCheck with rfl|rfl <;>
        simp [KAdj,abs_le,tr,Prod.ext_iff] at a <;> geo
    have nong : ¬DefenseLine (checkQ s) (x,y) := by
      intro line
      have h := m.2.2.2.2.resolve_left qn
      have up : (center s).2<(checkQ s).2 ∧ (center s).2<(x,y).2 := by
        rcases fromCheck with rfl|rfl <;>
          simp [KAdj,abs_le,tr,Prod.ext_iff] at a ⊢ <;> omega
      exact h (centre_attack_leftBelow line qn (Or.inr up))
    have bounds : s+2≤x ∧ x≤s+4 ∧ y=s+6 := by
      unfold Edge at ed
      rcases fromCheck with rfl|rfl <;>
        simp [KAdj,abs_le,DefenseLine,tr,Prod.ext_iff] at a k nong ed <;> omega
    obtain ⟨l,r,y6⟩ := bounds
    rw [show (x,y)=tr s (x-s) 6 by geo]
    exact .start (by omega) (by omega)


/-- Either real response to the first central check permits a conserved-depth
    reply to the return. This picks one, while returnReady classifies all. -/
theorem returnKeeps {s : ℤ} {b : Pos} {n : ℕ} (lo : 0≤s) (size : (n:ℤ)=2*s+9)
    (fromCheck : b=tr s 3 6 ∨ b=tr s 4 6) :
    ∃ f, BMove n (center s) (checkQ s) b f ∧ f≠checkQ s ∧ Quiet s 0 (center s) f := by
  rcases fromCheck with rfl|rfl
  · refine ⟨tr s 2 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
      by geo,.start (by omega) (by omega)⟩
  · refine ⟨tr s 3 6,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
      by geo,.start (by omega) (by omega)⟩

#print axioms returnKeeps
#print axioms counterStep
#print axioms depthBill
#print axioms progressStep
#print axioms returnReady
end OMA.S_oeis_a225551.SolLower3
