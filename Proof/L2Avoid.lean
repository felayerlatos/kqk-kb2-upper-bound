module
public import L2Gate
public import DeepGeometry
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower2
open KnightRun Shared SolLower1
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge] <;> omega))

abbrev Pos := SolLower1.Sq
abbrev front (s : ℤ) := tr s 4 3
abbrev center (s : ℤ) := tr s 4 4

def spend (z : ℕ) (w u : Pos) : ℕ := if u=w then z+1 else z

/-- White's strategy against all real Black replies, for the indicated
    finite horizon. A capture or loss of the promised depth is terminal
    for the joint target, not an assertion of win or loss of the game. -/
def OffPlan (n : ℕ) (d L : ℤ) : ℕ → ℕ → Pos → Pos → Pos → Prop
  | 0,_,_,_,_ => True
  | k+1,z,w,q,b =>
    ∃ W Q, WMove n w q b W Q ∧ NoHigh W b ∧
      ∀ f, BMove n W Q b f →
        f=Q ∨ ¬Edge n d f ∨
        (NoHigh W f ∧ f.1≤L+(spend z w W:ℤ)+1 ∧ OffPlan n d L k (spend z w W) W Q f)

private theorem toggle {n : ℕ} {d L : ℤ} {W q0 q1 : Pos}
    (p0 : ∀ b, Edge n d b → WMove n W q0 b W q1)
    (p1 : ∀ b, Edge n d b → WMove n W q1 b W q0)
    (small : ∀ b, Edge n d b → NoHigh W b ∧ b.1≤L+1)
    (k z : ℕ) {b : Pos} (live : Edge n d b) :
    OffPlan n d L k z W q0 b ∧ OffPlan n d L k z W q1 b := by
  induction k generalizing b z with
  | zero => exact ⟨trivial,trivial⟩
  | succ t ih =>
    constructor
    · refine ⟨W,q1,p0 b live,(small b live).1,?_⟩
      intro f _
      by_cases nd : Edge n d f
      · exact Or.inr (Or.inr ⟨(small f nd).1,by have a := (small f nd).2; simp [spend] <;> omega,
          by simpa [spend] using (ih (z+1) nd).2⟩)
      · exact Or.inr (Or.inl nd)
    · refine ⟨W,q0,p1 b live,(small b live).1,?_⟩
      intro f _
      by_cases nd : Edge n d f
      · exact Or.inr (Or.inr ⟨(small f nd).1,by have a := (small f nd).2; simp [spend] <;> omega,
          by simpa [spend] using (ih (z+1) nd).1⟩)
      · exact Or.inr (Or.inl nd)

private theorem frontToggle {n : ℕ} {s : ℤ} {b : Pos} (sz : (n:ℤ)=2*s+9)
    (lo : 0≤s) (e : Edge n (s+3) b) (k : ℕ) :
    OffPlan n (s+3) (s+4) k 0 (front s) (Qc s) b := by
  have go (B : Pos) (h : Edge n (s+3) B) :
      WMove n (front s) (Qc s) B (front s) (tr s 0 0) := by
    unfold Edge at h
    right
    refine ⟨rfl,by geo,by geo,by geo,(-1,0),by decide,1,by decide,by geo,?_⟩
    intro j a b
    omega
  have back (B : Pos) (h : Edge n (s+3) B) :
      WMove n (front s) (tr s 0 0) B (front s) (Qc s) := by
    unfold Edge at h
    right
    refine ⟨rfl,by geo,by geo,by geo,(1,0),by decide,1,by decide,by geo,?_⟩
    intro j a b
    omega
  have keep (B : Pos) (h : Edge n (s+3) B) : NoHigh (front s) B ∧ B.1≤(s+4)+1 := by
    have u := h
    unfold Edge at u
    exact ⟨centered sz (by dsimp [tr];omega) h,by omega⟩
  exact (toggle go back keep k 0 e).1

/-- Even a genuine king move at the contact can evade the high gate.
    The same fixed king and alternating queen moves work for any
    prescribed number of further turns, while the full depth holds. -/
theorem fullDepthAvoid {n : ℕ} {s : ℤ} (sz : (n:ℤ)=2*s+9) (lo : 0≤s) (k : ℕ) :
    OffPlan n (s+3) (s+4) (k+1) 0 (Wc s) (Qc s) (Bc s) := by
  have mv : WMove n (Wc s) (Qc s) (Bc s) (front s) (Qc s) := by left;geo
  have be : Edge n (s+3) (Bc s) := by geo
  refine ⟨front s,Qc s,mv,centered sz (by dsimp [tr];omega) be,?_⟩
  intro f r
  by_cases nd : Edge n (s+3) f
  · have u := nd
    unfold Edge at u
    have ne : front s≠Wc s := by geo
    have ns : spend 0 (Wc s) (front s)=0 := by simp [spend,ne]
    rw [ns]
    exact Or.inr (Or.inr ⟨centered sz (by dsimp [tr];omega) nd,by omega,frontToggle sz lo nd k⟩)
  · exact Or.inr (Or.inl nd)

private theorem outsideToggle {n : ℕ} {s : ℤ} {b : Pos} (sz : (n:ℤ)=2*s+9)
    (lo : 0≤s) (e : Edge n (s+2) b) (k z : ℕ) :
    OffPlan n (s+2) (s+4) k (z+1) (center s) (tr s 8 5) b := by
  have go (B : Pos) (h : Edge n (s+2) B) :
      WMove n (center s) (tr s 8 5) B (center s) (tr s 8 4) := by
    unfold Edge at h
    right
    refine ⟨rfl,by geo,by geo,by geo,(0,-1),by decide,1,by decide,by geo,?_⟩
    intro j a b
    omega
  have back (B : Pos) (h : Edge n (s+2) B) :
      WMove n (center s) (tr s 8 4) B (center s) (tr s 8 5) := by
    unfold Edge at h
    right
    refine ⟨rfl,by geo,by geo,by geo,(0,1),by decide,1,by decide,by geo,?_⟩
    intro j a b
    omega
  have keep (B : Pos) (h : Edge n (s+2) B) : NoHigh (center s) B ∧ B.1≤(s+4)+2 := by
    have l := h
    unfold Edge at l
    exact ⟨centered sz (by dsimp [tr];omega) h,by omega⟩
  have relax (B : Pos) (h : Edge n (s+2) B) : NoHigh (center s) B ∧ B.1≤(s+5)+1 := ⟨(keep B h).1,by have l := (keep B h).2;omega⟩
  have shifted := (toggle go back relax k z e).1
  -- Reducing the account by one is allowed once one real queen turn
  -- has already been counted. This lemma is only called with z=2.
  have carry {z k : ℕ} {w q b : Pos} (p : OffPlan n (s+2) (s+5) k z w q b) :
      OffPlan n (s+2) (s+4) k (z+1) w q b := by
    induction k generalizing z w q b with
    | zero => trivial
    | succ k ih =>
      obtain ⟨W,Q,m,nh,tail⟩ := p
      refine ⟨W,Q,m,nh,?_⟩
      intro f bm
      have same : spend (z+1) w W=spend z w W+1 := by unfold spend;split <;> omega
      rcases tail f bm with eq|ed|⟨gate,file,next⟩
      · exact Or.inl eq
      · exact Or.inr (Or.inl ed)
      · exact Or.inr (Or.inr ⟨gate,by rw [same];omega,by rw [same];exact ih next⟩)
  exact carry (z:=z) shifted

private theorem moveOutside {n : ℕ} {s : ℤ} {b : Pos} (sz : (n:ℤ)=2*s+9)
    (lo : 0≤s) (e : Edge n (s+2) b) :
    WMove n (center s) (checkQ s) b (center s) (tr s 8 5) := by
  unfold Edge at e
  right
  refine ⟨rfl,by geo,by geo,by geo,(1,0),by decide,2,by decide,by geo,?_⟩
  intro j a b
  geo

/-- After the forced one-unit depth loss, the next king turn keeps
    the three-rank gate closed and reaches the center of the new box.
    It works for BOTH replies to the check. -/
theorem followCenter {n : ℕ} {s : ℤ} {b : Pos} (sz : (n:ℤ)=2*s+9) (lo : 0≤s)
    (arrival : b=tr s 3 6 ∨ b=tr s 4 6) (t : ℕ) :
    OffPlan n (s+2) (s+4) t 1 (Wc s) (checkQ s) b := by
  cases t with
  | zero => trivial
  | succ t =>
    have mv : WMove n (Wc s) (checkQ s) b (center s) (checkQ s) := by
      rcases arrival with rfl|rfl <;> left <;> geo
    have be : Edge n (s+2) b := by rcases arrival with rfl|rfl <;> geo
    have yne : center s≠Wc s := by geo
    refine ⟨center s,checkQ s,mv,centered sz (by dsimp [tr];omega) be,?_⟩
    intro f _
    by_cases ed : Edge n (s+2) f
    · have x := ed
      unfold Edge at x
      have z : spend 1 (Wc s) (center s)=1 := by simp [spend,yne]
      rw [z]
      refine Or.inr (Or.inr ⟨centered sz (by dsimp [tr];omega) ed,by omega,?_⟩)
      cases t with
      | zero => trivial
      | succ t =>
        refine ⟨center s,tr s 8 5,moveOutside sz lo ed,centered sz (by dsimp [tr];omega) ed,?_⟩
        intro F _
        by_cases ed' : Edge n (s+2) F
        · have x' := ed'
          unfold Edge at x'
          have z' : spend 1 (center s) (center s)=2 := by simp [spend]
          rw [z']
          exact Or.inr (Or.inr ⟨centered sz (by dsimp [tr];omega) ed',by omega,outsideToggle sz lo ed' t 1⟩)
        · exact Or.inr (Or.inl ed')
    · exact Or.inr (Or.inl ed)

/-- White need not waste the first turn. There is an actual check
    forcing the loss of exactly one of the full central margin, and
    then an avoiding policy for every finite horizon at the new floor. -/
theorem dropOnceAvoid {n : ℕ} {s : ℤ} (sz : (n:ℤ)=2*s+9) (lo : 0≤s) (t : ℕ) :
    WMove n (Wc s) (Qc s) (Bc s) (Wc s) (checkQ s) ∧ NoHigh (Wc s) (Bc s) ∧
    ∀ f, BMove n (Wc s) (checkQ s) (Bc s) f → Edge n (s+2) f ∧
      ¬Edge n (s+3) f ∧ f.1≤s+4 ∧ OffPlan n (s+2) (s+4) t 1 (Wc s) (checkQ s) f := by
  refine ⟨checkLegality lo sz,centered (d:=s+3) sz (by dsimp [tr];omega) (by geo),?_⟩
  intro f r
  have cases := (checkMask lo sz).1 r
  have rest := followCenter sz lo cases t
  rcases cases with rfl|rfl <;> exact ⟨by geo,by geo,by geo,rest⟩

/-- With one unit explicitly debited, one of the checked replies does
    fit lower1 after reflection. The old theorem still applies, but
    White need not trigger a legal guarded turn there. -/
theorem reflectedInterface (s T : ℕ)
    (win : Win (2*s+9) T (Wc s) (checkQ s) (tr s 4 6)) :
    ∃ c : Cut (2*s+9) (s+2) 1 T (tr s 3 5) (tr s 6 3) (tr s 4 2),
      Edge (2*s+9) (s+2:ℕ) c.b ∧ c.b.1≤(s:ℤ)+4+(c.z:ℤ)+1 ∧
      0≤pathDebt (tr s 3 5) c.w c.j ∧
      2*((s:ℤ)+2)+2+min 2 ((c.z:ℤ)+pathDebt (tr s 3 5) c.w c.j)≤2*(T:ℤ) := by
  have rotated := SolRim4.flipY win
  have W : ((Wc s).1,((2*s+9:ℕ):ℤ)-1-(Wc s).2)=tr s 3 5 := by geo
  have Q : ((checkQ s).1,((2*s+9:ℕ):ℤ)-1-(checkQ s).2)=tr s 6 3 := by geo
  have B : ((tr s 4 6).1,((2*s+9:ℕ):ℤ)-1-(tr s 4 6).2)=tr s 4 2 := by geo
  rw [W,Q,B] at rotated
  have room : HighRoom (2*s+9) (s+2) 1 (tr s 4 2) := by
    unfold HighRoom
    dsimp [tr]
    omega
  have st : Start (2*s+9) (tr s 3 5) (tr s 6 3) (tr s 4 2) :=
    ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩
  obtain ⟨c,e,x,p,line⟩ := guardedBill room st rotated
  refine ⟨c,e,x,p,?_⟩
  have h : (tr s 3 5).2-(tr s 4 2).2=3 := by dsimp [tr];omega
  rwa [h,show (3:ℤ)+(c.z:ℤ)+pathDebt (tr s 3 5) c.w c.j-3=(c.z:ℤ)+pathDebt (tr s 3 5) c.w c.j by omega] at line

#print axioms fullDepthAvoid
#print axioms followCenter
#print axioms dropOnceAvoid
#print axioms reflectedInterface
end OMA.S_oeis_a225551.SolLower2
