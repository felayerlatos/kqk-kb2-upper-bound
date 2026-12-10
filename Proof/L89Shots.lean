import L89ShotData
import L89MaskGeom

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
  SolLower69 SolLower71 SolLower72 SolLower81 SolLower84 SolLower86 SolLower87 SolLower88
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def intBand89 (r : ℕ) : List ℤ := (List.range (2*r+1)).map (fun (j : ℕ)=>(j:ℤ)-r)
def farShots89 : List P45 :=
  [(20,101)] ++ (intBand89 3).map (fun i=>(i,(20:ℤ))) ++ (intBand89 3).map (fun i=>((20:ℤ),i)) ++
    (intBand89 6).map (fun i=>(20+i,(20:ℤ))) ++ (intBand89 6).map (fun i=>((20:ℤ),i-20))

def nearShots89 : List P45 := ((intBand89 9).filter (fun i=>i≠2)).map (fun i=>(i+1,i))
def shotNames89 : List P45 := farShots89 ++ nearShots89

def pane89 (b : P45) : Prop := |b.1|≤3 ∧ |b.2|≤3
instance (b : P45) : Decidable (pane89 b) := by unfold pane89;infer_instance

def farRep89 (q : P45) : P45 :=
  if |q.1|≤3 then (q.1,20)
  else if |q.2|≤3 then (20,q.2)
  else if |q.1-q.2|≤6 then (20+(q.1-q.2),20)
  else if |q.1+q.2|≤6 then (20,q.1+q.2-20)
  else (20,101)

theorem bandMem89 {r : ℕ} {x : ℤ} (h : |x|≤(r:ℤ)) : x∈intBand89 r := by
  unfold intBand89
  let j := Int.toNat (x+r)
  obtain ⟨a,b⟩ := abs_le.mp h
  have eq : (j:ℤ)=x+r := Int.toNat_of_nonneg (by omega : 0≤x+r)
  have mem : j∈List.range (2*r+1) := List.mem_range.mpr (by omega)
  have exp : (j:ℤ)-(r:ℤ)=x := by omega
  have got := List.mem_map_of_mem (f:=fun j : ℕ => (j:ℤ)-(r:ℤ)) mem
  rw [exp] at got
  exact got

theorem farRepName89 (q : P45) : farRep89 q∈shotNames89 := by
  have h : farRep89 q∈farShots89 := by
    unfold farRep89 farShots89
    split
    · rename_i hit
      have e : (q.1,20)∈(intBand89 3).map (fun i=>(i,(20:ℤ))) := List.mem_map.mpr ⟨_,bandMem89 hit,rfl⟩
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr e)))
    · split
      · rename_i hit
        have e : (20,q.2)∈(intBand89 3).map (fun i=>((20:ℤ),i)) := List.mem_map.mpr ⟨_,bandMem89 hit,rfl⟩
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr e))
      · split
        · rename_i hit
          have e : (20+(q.1-q.2),20)∈(intBand89 6).map (fun i=>(20+i,(20:ℤ))) :=
            List.mem_map.mpr ⟨_,bandMem89 hit,rfl⟩
          simp only [List.mem_append]
          exact Or.inl (Or.inr e)
        · split
          · rename_i hit
            have e : (20,q.1+q.2-20)∈(intBand89 6).map (fun i=>((20:ℤ),i-20)) :=
              List.mem_map.mpr ⟨_,bandMem89 hit,rfl⟩
            simp only [List.mem_append]
            exact Or.inr e
          · simp
  exact List.mem_append_left _ h

theorem farSameLines89 {q f : P45} (far : ¬(|q.1|≤9 ∧ |q.2|≤9)) (p : pane89 f) :
    DefenseLine q f ↔ DefenseLine (farRep89 q) f := by
  by_cases hx : |q.1|≤3 <;> by_cases hy : |q.2|≤3 <;>
    by_cases hd : |q.1-q.2|≤6 <;> by_cases hs : |q.1+q.2|≤6 <;>
    simp [DefenseLine,farRep89,hx,hy,hd,hs] <;>
    simp [abs_le,pane89] at * <;> omega

theorem farNotCapture89 (q : P45) : ¬KAdj (1,2) (farRep89 q) := by
  by_cases hx : |q.1|≤3 <;> by_cases hy : |q.2|≤3 <;>
    by_cases hd : |q.1-q.2|≤6 <;> by_cases hs : |q.1+q.2|≤6 <;>
    simp [KAdj,farRep89,hx,hy,hd,hs,abs_le]

def checkShot89 (q : P45) (r : ShotRow89) : Bool :=
  decide (r.q=q ∧ KAdj (1,2) r.b ∧ ¬close57 r.b (0,0)) &&
    (decide (r.b=q) || (decide (r.b∈r.wing) &&
      (r.wing.all (fun f=>decide (pane89 f)) && reserveCheck69 q r.wing)))

theorem shotsChecked89 : shotNames89.all (fun q=>shots89.any (checkShot89 q))=true := by decide

local macro "g89s" : tactic =>
  `(tactic| (simp [badRayQ89,loc72,pt71,diagC69,add45,sub45,rayFloor89,uf71,pane89,
    sideDist42,width45,floors45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine] at * <;> omega))

/-- The finite ray catalogue is valid on the actual board, not
on a cropped set of possible Queen destinations. -/
theorem representativeShot89 {l k : ℕ} {q name : P45} (size : 13≤l)
    (on : OnBoard (2*l+1) (loc72 l q))
    (known : name∈shotNames89)
    (same : ∀ f,pane89 f → (DefenseLine q f ↔ DefenseLine name f))
    (capture : KAdj (1,2) name → name=q) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-3)) (loc72 l (0,0)) (loc72 l q) (loc72 l (1,2)) := by
  have s := List.all_eq_true.mp shotsChecked89 name known
  obtain ⟨r,_,valid⟩ := List.any_eq_true.mp s
  obtain ⟨hd,e⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨qn,step,sep⟩ := of_decide_eq_true hd
  rcases Bool.or_eq_true_iff.mp e with take|quiet
  · have eq : r.b=name := of_decide_eq_true take
    have r0 : name=q := capture (eq ▸ step)
    have r1 : r.b=q := eq.trans r0
    have adj : KAdj (loc72 l (1,2)) (loc72 l q) := by rw [←r1];g89s
    have space : ¬close57 (loc72 l q) (loc72 l (0,0)) := by rw [←r1];g89s
    exact ⟨_,⟨on,adj,by intro h;apply space;simp [h,close57],
      by intro h;apply space;simpa [KAdj,close57] using h.2,Or.inl rfl⟩,Or.inl rfl⟩
  · obtain ⟨mem,c⟩ := Bool.and_eq_true_iff.mp quiet
    obtain ⟨fit,sta⟩ := Bool.and_eq_true_iff.mp c
    have box (f : P45) (in' : f∈r.wing) : pane89 f := of_decide_eq_true (List.all_eq_true.mp fit f in')
    have hold0 := reserveCertified69 sta
    have hold1 : Static61 q r.wing :=
      ⟨fun f h off=>hold0.1 f h ((same f (box f h)).1 off),hold0.2⟩
    have member : r.b∈r.wing := of_decide_eq_true mem
    have space : OnBoard (2*l+1) (loc72 l r.b) := by have f := box _ member;g89s
    have off : ¬DefenseLine (loc72 l q) (loc72 l r.b) := by
      have h := hold1.1 _ member
      g89s
    have out := legalOff57 (w:=loc72 l (0,0)) (b:=loc72 l (1,2)) space (by g89s) (by g89s) off
    refine ⟨_,out.1,Or.inr (keepTranslated71 (by intro s;g89s) hold1 ?_ member)⟩
    intro f h a
    have b := box f h
    cases a <;> g89s

theorem nearShotLine89 {l : ℕ} {r : P45} (size : 13≤l)
    (h : Reach (fun s=>s=loc72 l (0,0) ∨ s=loc72 l (1,2)) (1,0) (loc72 l r))
    (near : |r.1|≤9 ∧ |r.2|≤9) : r.1=r.2+1 := by
  obtain ⟨d,md,k,p,eq,_⟩ := h
  simp [dirs] at md
  rcases md with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g89s

theorem allOtherShots89 {l k : ℕ} {Q : P45} (size : 13≤l)
    (m : WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,0)) Q)
    (other : Q≠loc72 l (3,2)) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-3)) (loc72 l (0,0)) Q (loc72 l (1,2)) := by
  rcases m with km|qm
  · exact (km.2.2.1.1 rfl).elim
  · let r := sub45 (diagC69 l) Q
    have eq : loc72 l r=Q := addSub61 _ _
    have on : OnBoard (2*l+1) (loc72 l r) := eq ▸ qm.2.1
    rw [←eq]
    by_cases near : |r.1|≤9 ∧ |r.2|≤9
    · have line := nearShotLine89 size (by simpa only [eq] using qm.2.2.2.2) near
      have diff : r.2≠2 := by
        intro h
        apply other
        rw [←eq]
        congr 1
        g89s
      have mem : r∈nearShots89 := by
        unfold nearShots89
        refine List.mem_map.mpr ⟨r.2, List.mem_filter.mpr ⟨bandMem89 near.2,by simpa using diff⟩,?_⟩
        exact Prod.ext (by omega) rfl
      exact representativeShot89 size on (List.mem_append_right _ mem) (fun _ _=>Iff.rfl) (fun _=>rfl)
    · exact representativeShot89 size on (farRepName89 r)
        (fun _ fit=>farSameLines89 near fit) (fun h=>(farNotCapture89 r h).elim)

#print axioms farSameLines89
#print axioms shotsChecked89
#print axioms allOtherShots89
end OMA.S_oeis_a225551.SolLower89
