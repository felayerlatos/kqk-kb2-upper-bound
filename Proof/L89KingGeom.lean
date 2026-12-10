import L89MaskClock

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower71 SolLower72 SolLower84 SolLower87 SolLower88
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def oldShelf89 : List P45 := [(-2,-1),(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),
  (0,-2),(0,0),(0,1),(0,2),(1,-2),(1,-1),(1,1),(1,2),(2,-2),(2,-1),(2,0)]
def micro89 : List P45 := [(-1,-1),(-1,0),(-1,1),(0,0),(0,1),(1,-1),(1,1)]
def kingFirst89 : List (P45 × P45) :=
  [((-1,-1),(0,1)),((-1,0),(1,1)),((-1,1),(1,1)),((0,-1),(0,1)),((1,-1),(0,1)),((1,0),(0,2))]
def oldGood89 (w b f : P45) : Prop := KAdj b f ∧ ¬close57 f w ∧ f.1-f.2≠1
instance (w b f : P45) : Decidable (oldGood89 w b f) := by unfold oldGood89;infer_instance
def kingPhase89 (i : ℕ) (w b : P45) : Prop :=
  (i=1 ∧ (w,b)∈kingFirst89) ∨ (2≤i ∧ b∈micro89)

theorem firstKingTable89 : stepOffsets89.all (fun U =>
    if close57 U (1,2) then true else kingFirst89.any (fun t=>decide (t.1=U ∧ oldGood89 U (1,2) t.2)))=true :=
  by decide

theorem secondKingTable89 : kingFirst89.all (fun r =>
    stepOffsets89.all (fun d =>
      let U := add45 r.1 d
      if close57 U r.2 ∨ ¬tightRank89 2 U then true
      else micro89.any (fun f=>decide (oldGood89 U r.2 f))))=true :=
  by decide

theorem microBuddy89 : micro89.all (fun b=>micro89.any (fun f=>decide (KAdj b f ∧ f.1-f.2≠1)))=true :=
  by decide

theorem coreMember89 {b : P45} (mem : b∈micro89) : |b.1|≤1 ∧ |b.2|≤1 ∧ b∈oldShelf89 := by
  have h : micro89.all (fun b=>decide (|b.1|≤1 ∧ |b.2|≤1 ∧ b∈oldShelf89))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h b mem)

theorem phaseSite89 {i : ℕ} {w b : P45} (h : kingPhase89 i w b) :
    b∈oldShelf89 ∧ (b∈micro89 ∨ (i=1 ∧ w=(1,0) ∧ b=(0,2))) := by
  rcases h with ⟨t,mem⟩|⟨_,mem⟩
  · have h : kingFirst89.all (fun r=>decide (r.2∈oldShelf89 ∧
          (r.2∈micro89 ∨ (r.1=(1,0) ∧ r.2=(0,2)))))=true := by decide
    have c : b∈oldShelf89 ∧ (b∈micro89 ∨ (w=(1,0) ∧ b=(0,2))) :=
      of_decide_eq_true (List.all_eq_true.mp h (w,b) mem)
    exact ⟨c.1,c.2.imp id (fun d=>⟨t,d⟩)⟩
  · exact ⟨(coreMember89 mem).2.2,Or.inl mem⟩

local macro "g89g" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,uf71,sideDist42,
    width45,floors45,OnBoard,KAdj,Apart,close57,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

theorem initialKingSeat89 {U : P45} (step : KAdj (0,0) U) (free : ¬close57 U (1,2)) :
    ∃ f,oldGood89 U (1,2) f ∧ kingPhase89 1 U f := by
  have eq : sub45 (0,0) U=U := by g89g
  have off : U∈stepOffsets89 := by rw [←eq];exact offset69 step
  have h := List.all_eq_true.mp firstKingTable89 U off
  simp only [free,if_false] at h
  obtain ⟨⟨u,f⟩,mem,ok⟩ := List.any_eq_true.mp h
  obtain ⟨eq,v⟩ := of_decide_eq_true ok
  have eq : u=U := eq
  subst u
  exact ⟨f,v,Or.inl ⟨rfl,mem⟩⟩

theorem keepKingPhase89 {i : ℕ} {w b U : P45} (plan : kingPhase89 i w b)
    (walk : KAdj w U) (free : ¬close57 U b) (tight : tightRank89 (i+1) U) :
    ∃ f,oldGood89 U b f ∧ kingPhase89 (i+1) U f := by
  rcases plan with ⟨rfl,mem⟩|⟨high,mem⟩
  · let d := sub45 w U
    have md : d∈stepOffsets89 := offset69 walk
    have he := List.all_eq_true.mp secondKingTable89 (w,b) mem
    have step := List.all_eq_true.mp he d md
    have eq : add45 w d=U := addSub61 _ _
    simp only [eq,free,tight,not_true_eq_false,or_false,if_false] at step
    obtain ⟨f,mf,r⟩ := List.any_eq_true.mp step
    exact ⟨f,of_decide_eq_true r,Or.inr ⟨by decide,mf⟩⟩
  · obtain ⟨f,mf,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp microBuddy89 b mem)
    have off : KAdj b f ∧ f.1-f.2≠1 := of_decide_eq_true v
    have gap : ¬close57 f U := by
      intro h
      have box := coreMember89 mf
      have x := abs_le.mp box.1
      have y := abs_le.mp box.2.1
      have a := abs_le.mp h.1
      have c := abs_le.mp h.2
      have ux : |U.1|≤2 := abs_le.mpr (by omega)
      have uy : |U.2|≤2 := abs_le.mpr (by omega)
      rcases tight with e|e <;> omega
    exact ⟨f,⟨off.1,gap,off.2⟩,Or.inr ⟨by omega,mf⟩⟩

theorem oldRay89 {l : ℕ} {p : P45} (big : 13≤l) (box : |p.1|≤2 ∧ |p.2|≤2) :
    DefenseLine (1,0) (loc72 l p) ↔ p.1-p.2=1 := by g89g

theorem shelfBox89 {p : P45} (mem : p∈oldShelf89) : |p.1|≤2 ∧ |p.2|≤2 := by
  have h : oldShelf89.all (fun p=>decide (|p.1|≤2 ∧ |p.2|≤2))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p mem)

theorem shelfKeep89 {l k : ℕ} {w b : P45} (big : 13≤l) (mem : b∈oldShelf89) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (1,0) k w (loc72 l b) := by
  let q := sub45 (diagC69 l) (1,0)
  have qeq : add45 (diagC69 l) q=(1,0) := addSub61 _ _
  have sample : Static61 (20,19) oldShelf89 := reserveCertified69 (by decide)
  have sta : Static61 q oldShelf89 := by
    refine ⟨?_,sample.2⟩
    intro f mf line
    have ab := shelfBox89 mf
    have none := sample.1 f mf
    dsimp [q] at line
    g89g
  rw [←qeq]
  refine keepTranslated71 (by intro s;g89g) sta ?_ mem
  intro f mf s
  have ab := shelfBox89 mf
  cases s <;> g89g

theorem oldGoodReal89 {l : ℕ} {u b f : P45} (big : 13≤l)
    (box : |f.1|≤2 ∧ |f.2|≤2) (h : oldGood89 u b f) :
    BMove (2*l+1) (loc72 l u) (1,0) (loc72 l b) (loc72 l f) ∧ loc72 l f≠(1,0) := by
  have on : OnBoard (2*l+1) (loc72 l f) := by g89g
  have adj := h.1
  have sep := h.2.1
  exact legalOff57 on (by g89g) (by g89g) (fun line=>h.2.2 ((oldRay89 big box).1 line))

#print axioms firstKingTable89
#print axioms keepKingPhase89
#print axioms shelfKeep89
end OMA.S_oeis_a225551.SolLower89
