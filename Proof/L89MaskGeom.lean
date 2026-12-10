import L89MaskData

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
  SolLower69 SolLower71 SolLower72 SolLower84 SolLower86 SolLower87 SolLower88
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

def badRayQ89 : P45 := (3,2)
def rayFloor89 (l : ℕ) : R45 := uf71 ((l:ℤ)-5)

def tightRank89 (i : ℕ) (w : P45) : Prop := |w.1|=(i:ℤ) ∨ |w.2|=(i:ℤ)
instance (i : ℕ) (w : P45) : Decidable (tightRank89 i w) := by unfold tightRank89; infer_instance

def innerRay89 (b : P45) : Prop := |b.1|≤3 ∧ |b.2|≤3
instance (b : P45) : Decidable (innerRay89 b) := by unfold innerRay89;infer_instance

def rayLoose89 (w b : P45) : Prop := b∈rayCore89 ∨ (b=(-2,2) ∧ 1≤w.1)
instance (w b : P45) : Decidable (rayLoose89 w b) := by unfold rayLoose89;infer_instance

def rayFar89 : List P45 := [(-3,3),(-2,3),(-3,-1),(-3,-2)]
def stepOffsets89 : List P45 := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
def behindW89 (w b : P45) : Prop := b.2=2 ∧ w.2=2 ∧ b.1<w.1 ∧ w.1<3

def rayUsable89 (w b f : P45) : Prop :=
  KAdj b f ∧ ¬close57 f w ∧ (¬DefenseLine badRayQ89 f ∨ behindW89 w f)
instance (w b f : P45) : Decidable (rayUsable89 w b f) := by
  unfold rayUsable89 behindW89
  infer_instance

def rowMatch89 (i : ℕ) (w b : P45) (r : RayRow89) : Bool :=
  decide (r.i=i ∧ r.w=w ∧ r.b=b)

def nextEntry89 (i : ℕ) (w b : P45) : Bool :=
  if i=5 then decide (b∈rayFar89) else rayTable89.any (rowMatch89 i w b)

def checkedRow89 (r : RayRow89) : Bool :=
  decide (r.i<5 ∧ innerRay89 r.b ∧ rayLoose89 r.w r.b) &&
  stepOffsets89.all (fun d =>
    let U := add45 r.w d
    if U=badRayQ89 ∨ close57 U r.b ∨ ¬tightRank89 (r.i+1) U then true
    else r.next.any fun e =>
      decide (e.1=U ∧ rayUsable89 U r.b e.2) && nextEntry89 (r.i+1) U e.2)

theorem rowsChecked89 : rayTable89.all checkedRow89 = true := by decide

theorem startRayRow89 : nextEntry89 0 (0,0) (0,3)=true := by decide

theorem rayCoreStatic89 : Static61 badRayQ89 rayCore89 := reserveCertified69 (by decide)

local macro "g89r" : tactic =>
  `(tactic| (simp [badRayQ89,loc72,pt71,diagC69,add45,sub45,rayFloor89,uf71,
    innerRay89,behindW89,sideDist42,width45,floors45,OnBoard,KAdj,Apart,close57,abs_le,Prod.ext_iff,
    DefenseLine,rayFar89] at * <;> omega))

theorem horizontalBlock89 {q w b : P45}
    (y : w.2=q.2 ∧ b.2=q.2) (x : b.1<w.1 ∧ w.1<q.1) : ¬Attacked w q b := by
  rintro ⟨d,hd,k,k0,eq,free⟩
  have dl : d=(-1,0) := by
    simp [dirs] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | rfl | g89r)
  subst d
  let j := Int.toNat (q.1-w.1)
  have jj : (j:ℤ)=q.1-w.1 := Int.toNat_of_nonneg (by omega : 0≤q.1-w.1)
  have len : b.1=q.1-(k:ℤ) := by g89r
  apply free j (by omega) (by omega)
  g89r

theorem broadBoxFits89 {l : ℕ} {v : P45} (h : |v.1|≤5 ∧ |v.2|≤5) :
    floors45 (2*l+1) (rayFloor89 l) (loc72 l v) := by
  intro s
  cases s <;> g89r

theorem rayCoreKeep89 {l k : ℕ} {w b : P45} (big : 9≤l) (mem : b∈rayCore89) :
    Keep45 (2*l+1) (floors45 (2*l+1) (rayFloor89 l)) (loc72 l badRayQ89) k w (loc72 l b) := by
  have fit (x : P45) (h : x∈rayCore89) : floors45 (2*l+1) (rayFloor89 l) (loc72 l x) := by
    apply broadBoxFits89
    have all : rayCore89.all (fun p=>decide (|p.1|≤5 ∧ |p.2|≤5))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all x h)
  exact keepTranslated71 (by intro s;simp [rayFloor89,uf71];omega) rayCoreStatic89 fit mem

theorem rayUsableReal89 {l : ℕ} {u b f : P45} (big : 9≤l)
    (fitting : |f.1|≤5 ∧ |f.2|≤5) (rule : rayUsable89 u b f) :
    BMove (2*l+1) (loc72 l u) (loc72 l badRayQ89) (loc72 l b) (loc72 l f) ∧
      loc72 l f≠loc72 l badRayQ89 := by
  obtain ⟨adj,disj,ray⟩ := rule
  have on : OnBoard (2*l+1) (loc72 l f) := by g89r
  rcases ray with off|screen
  · exact legalOff57 on (by g89r) (by g89r) (by g89r)
  · have dif : loc72 l f≠loc72 l badRayQ89 := by g89r
    have together : ¬Attacked (loc72 l u) (loc72 l badRayQ89) (loc72 l f) := by
      apply horizontalBlock89 <;> g89r
    exact ⟨⟨on,by g89r,by g89r,by g89r,Or.inr together⟩,dif⟩

theorem rayLooseKeep89 {l k : ℕ} {w b : P45} (big : 9≤l) (h : rayLoose89 w b) :
    Keep45 (2*l+1) (floors45 (2*l+1) (rayFloor89 l)) (loc72 l badRayQ89) k
      (loc72 l w) (loc72 l b) := by
  rcases h with core|⟨eq,wx⟩
  · exact rayCoreKeep89 big core
  · subst b
    have old := broadBoxFits89 (l:=l) (v:=(-2,2)) (by decide)
    cases k with
    | zero => exact old
    | succ k =>
      refine ⟨old,?_⟩
      intro U step _ _
      let u := sub45 (diagC69 l) U
      have eq : loc72 l u=U := addSub61 _ _
      have r : rayUsable89 u (-2,2) (-3,1) := by
        refine ⟨by decide,?_,Or.inl (by decide)⟩
        dsimp [u]
        g89r
      have resp := rayUsableReal89 big (by decide) r
      exact ⟨loc72 l (-3,1),eq ▸ resp.1,Or.inr (rayCoreKeep89 big (by decide : ((-3,1):P45)∈rayCore89))⟩

theorem rayChild89 {i : ℕ} {w b U : P45} (h : nextEntry89 i w b=true) (small : i<5)
    (step : KAdj w U) (free : U≠badRayQ89 ∧ ¬close57 U b) (tight : tightRank89 (i+1) U) :
    ∃ f,rayUsable89 U b f ∧ nextEntry89 (i+1) U f=true := by
  have ne : i≠5 := by omega
  have tab : rayTable89.any (rowMatch89 i w b)=true := by simpa [nextEntry89,ne] using h
  obtain ⟨r,mem,mat⟩ := List.any_eq_true.mp tab
  obtain ⟨i0,w0,b0⟩ := of_decide_eq_true mat
  have row := List.all_eq_true.mp rowsChecked89 r mem
  have shifts := (Bool.and_eq_true_iff.mp row).2
  let d := sub45 w U
  have md : d∈stepOffsets89 := offset69 step
  have eq : add45 r.w d=U := by rw [w0];exact addSub61 _ _
  have seek := List.all_eq_true.mp shifts d md
  simp only [eq,b0,i0,free.1,free.2,tight,not_true_eq_false,or_false,if_false] at seek
  obtain ⟨p,_,check⟩ := List.any_eq_true.mp seek
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨p.2,(of_decide_eq_true x).2,y⟩

theorem rayEntryLoose89 {i : ℕ} {w b : P45}
    (h : nextEntry89 i w b=true) (small : i<5) : innerRay89 b ∧ rayLoose89 w b := by
  have ne : i≠5 := by omega
  have tab : rayTable89.any (rowMatch89 i w b)=true := by simpa [nextEntry89,ne] using h
  obtain ⟨r,mem,mat⟩ := List.any_eq_true.mp tab
  obtain ⟨_,w0,b0⟩ := of_decide_eq_true mat
  have row := List.all_eq_true.mp rowsChecked89 r mem
  have site : r.i<5 ∧ innerRay89 r.b ∧ rayLoose89 r.w r.b :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp row).1
  simpa only [w0,b0] using site.2

theorem farRayData89 {b : P45} (h : b∈rayFar89) : innerRay89 b ∧ b∈rayCore89 := by
  have all : rayFar89.all (fun z=>decide (innerRay89 z ∧ z∈rayCore89))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all b h)

theorem farRayMove89 {b U : P45} {i : ℕ} (h : b∈rayFar89) (deep : 5≤i)
    (tight : tightRank89 (i+1) U) :
    ∃ f∈rayFar89,rayUsable89 U b f := by
  have room : ∃ f∈rayFar89, KAdj b f ∧ ¬DefenseLine badRayQ89 f := by
    simp [rayFar89] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨(-2,3),by decide,by decide,by decide⟩
    · exact ⟨(-3,3),by decide,by decide,by decide⟩
    · exact ⟨(-3,-2),by decide,by decide,by decide⟩
    · exact ⟨(-3,-1),by decide,by decide,by decide⟩
  obtain ⟨f,mem,r,nq⟩ := room
  have bnd := (farRayData89 mem).1
  refine ⟨f,mem,r,?_,Or.inl nq⟩
  intro near
  have a := abs_le.mp bnd.1
  have c := abs_le.mp bnd.2
  have x := abs_le.mp near.1
  have y := abs_le.mp near.2
  have ux : |U.1|≤4 := by apply abs_le.mpr;omega
  have uy : |U.2|≤4 := by apply abs_le.mpr;omega
  rcases tight with u|v <;> omega

#print axioms startRayRow89
#print axioms rowsChecked89
#print axioms rayChild89
#print axioms rayLooseKeep89
#print axioms farRayMove89
end OMA.S_oeis_a225551.SolLower89
