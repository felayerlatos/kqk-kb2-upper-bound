import L69Geom

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private attackShift45 adjSub45 from L45Rect
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

def walkRay69 (q d : P45) (z : ℕ) : P45 := (q.1+(z:ℤ)*d.1,q.2+(z:ℤ)*d.2)

def rayCert69 (w q f : P45) : Bool :=
  dirs.any fun d => (List.range 10).any fun l =>
    decide (0<l ∧ f=walkRay69 q d l) &&
      (List.range l).all (fun i => decide (i=0 ∨ walkRay69 q d i≠w))

theorem rayCertified69 {w q f : P45} (h : rayCert69 w q f=true) : Attacked w q f := by
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp h
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp ok
  obtain ⟨place,clear⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨pos,eq⟩ := of_decide_eq_true place
  refine ⟨d,hd,l,pos,?_,?_⟩
  · simpa [walkRay69] using eq
  · intro i lo hi bad
    have v := of_decide_eq_true ((List.all_eq_true.mp clear) i (List.mem_range.mpr hi))
    rcases v with zero|ne
    · omega
    · exact ne (by simpa [walkRay69] using bad)

def blocked69 (w q f : P45) : Bool :=
  decide (f=w ∨ KAdj f w) || (decide (f≠q) && rayCert69 w q f)

theorem blockedSound69 {w q f : P45} (h : blocked69 w q f=true) :
    (f=w ∨ KAdj f w) ∨ (f≠q ∧ Attacked w q f) := by
  rcases Bool.or_eq_true_iff.mp h with near|ray
  · exact Or.inl (of_decide_eq_true near)
  · have v := Bool.and_eq_true_iff.mp ray
    exact Or.inr ⟨of_decide_eq_true v.1,rayCertified69 v.2⟩

def kingOffsets69 : List P45 := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

theorem offset69 {b f : P45} (k : KAdj b f) : sub45 b f ∈ kingOffsets69 := by
  simp [kingOffsets69,sub45,Prod.ext_iff]
  simp [KAdj,abs_le,Prod.ext_iff] at k
  omega

instance (f w : P45) : Decidable (close57 f w) := by unfold close57; infer_instance

def goodLocal69 (w q b f : P45) : Bool :=
  decide (KAdj b f ∧ ¬close57 f w ∧ ¬DefenseLine q f)

def replies69 (w q b : P45) (R : List P45) : Bool :=
  (kingOffsets69.all (fun z =>
    let f := add45 b z
    R.contains f || blocked69 w q f)) &&
  R.all (fun f => goodLocal69 w q b f)

theorem classifyLocal69 {n : ℕ} {O w q b f : P45} {R : List P45}
    (cert : replies69 w q b R=true) (r : BMove n (add45 O w) (add45 O q) (add45 O b) f) :
    sub45 O f∈R := by
  let z := sub45 O f
  have adj : KAdj b z := by
    have j := adjSub45 (o:=O) r.2.1
    rw [subAdd61] at j
    exact j
  have o := offset69 adj
  have listed := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).1) _ o
  rw [addSub61] at listed
  rcases Bool.or_eq_true_iff.mp listed with yes|no
  · exact List.contains_iff_mem.mp yes
  · exfalso
    have same : add45 O z=f := addSub61 O f
    rcases blockedSound69 no with ⟨ne|nei⟩|⟨neq,attack⟩
    · exact r.2.2.1 (by rw [←same,ne])
    · have shifted : KAdj (add45 O z) (add45 O w) := by
        simpa [KAdj,add45,Prod.ext_iff,abs_le] using nei
      exact r.2.2.2.1 (same ▸ shifted)
    · have nq : f≠add45 O q := by
        intro h
        apply neq
        have eq := congrArg (sub45 O) h
        rwa [subAdd61] at eq
      have atF := attackShift45 O attack
      rw [same] at atF
      exact (r.2.2.2.2.resolve_left nq) atF

theorem allowedLocal69 {n : ℕ} {O w q b f : P45} {R : List P45}
    (cert : replies69 w q b R=true) (mem : f∈R) (on : OnBoard n (add45 O f)) :
    BMove n (add45 O w) (add45 O q) (add45 O b) (add45 O f) ∧ add45 O f≠add45 O q := by
  have good : KAdj b f ∧ ¬close57 f w ∧ ¬DefenseLine q f := of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2) f mem)
  apply legalOff57 on
  · simpa [KAdj,add45,Prod.ext_iff,abs_le] using good.1
  · simpa [close57,add45,abs_le] using good.2.1
  · intro attack
    have h := (rayShift61 O (add45 O q) f).mpr attack
    rw [subAdd61] at h
    exact good.2.2 h

/-- Off-ray / spanning test without a size-specific pane restriction. -/
def reserveCheck69 (q : P45) (R : List P45) : Bool :=
  R.all fun z => decide (¬DefenseLine q z) &&
    R.any (fun a => R.any (fun c => decide (KAdj z a ∧ KAdj z c ∧ spans57 z a c)))

theorem reserveCertified69 {q : P45} {R : List P45} (h : reserveCheck69 q R=true) :
    Static61 q R := by
  have atR (z : P45) (hz : z∈R) := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) z hz)
  refine ⟨fun z hz => of_decide_eq_true (atR z hz).1,?_⟩
  intro z hz
  obtain ⟨a,ha,pa⟩ := List.any_eq_true.mp (atR z hz).2
  obtain ⟨c,hc,pc⟩ := List.any_eq_true.mp pa
  exact ⟨a,ha,c,hc,of_decide_eq_true pc⟩

#print axioms rayCertified69
#print axioms classifyLocal69
#print axioms allowedLocal69
#print axioms reserveCertified69
end OMA.S_oeis_a225551.SolLower69