import L68Break

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private legalOff57 from L57Vane
open private keepStatic68 from L68Moves
set_option linter.unnecessarySeqFocus false

def coversBox69 (b : P45) (R : List P45) : Prop :=
  (∃ f ∈ R, f.1≤b.1) ∧ (∃ f ∈ R, b.1≤f.1) ∧
    (∃ f ∈ R, f.2≤b.2) ∧ (∃ f ∈ R, b.2≤f.2)

def screen69 (b : P45) (R : List P45) : Prop :=
  ∀ w, ¬close57 b w → ∃ f ∈ R, ¬close57 f w

/-- Exact geometric test for a fixed list of candidate neighbors.
The four extreme witnesses describe the menu, not four black
replies to one White move. After W is known one candidate suffices. -/
theorem screenIff69 {b : P45} {R : List P45} (only : ∀ f ∈ R, KAdj b f) :
    screen69 b R ↔ coversBox69 b R := by
  constructor
  · intro h
    have hh := h
    unfold coversBox69
    refine ⟨?_,?_,?_,?_⟩
    · let w : P45 := (b.1+2,b.2)
      obtain ⟨f,hf,clear⟩ := hh w (by simp [w,close57])
      refine ⟨f,hf,?_⟩
      have d := only f hf
      simp [w,close57,KAdj,abs_le] at clear d
      omega
    · let w : P45 := (b.1-2,b.2)
      obtain ⟨f,hf,clear⟩ := hh w (by simp [w,close57])
      refine ⟨f,hf,?_⟩
      have d := only f hf
      simp [w,close57,KAdj,abs_le] at clear d
      omega
    · let w : P45 := (b.1,b.2+2)
      obtain ⟨f,hf,clear⟩ := hh w (by simp [w,close57])
      refine ⟨f,hf,?_⟩
      have d := only f hf
      simp [w,close57,KAdj,abs_le] at clear d
      omega
    · let w : P45 := (b.1,b.2-2)
      obtain ⟨f,hf,clear⟩ := hh w (by simp [w,close57])
      refine ⟨f,hf,?_⟩
      have d := only f hf
      simp [w,close57,KAdj,abs_le] at clear d
      omega
  · rintro ⟨⟨a,ha,xl⟩,⟨c,hc,xr⟩,⟨d,hd,yl⟩,⟨e,he,yr⟩⟩ w far
    classical
    by_contra! none
    have aa := none a ha
    have cc := none c hc
    have dd := none d hd
    have ee := none e he
    simp only [close57,abs_le] at aa cc dd ee far
    omega

theorem screenCorner69 {b : P45} {R : List P45}
    (adj : ∀ f ∈ R, KAdj b f) (corner : ∀ f ∈ R, b.1≤f.1 ∧ b.2≤f.2) :
    screen69 b R ↔ add45 b (1,0)∈R ∧ add45 b (0,1)∈R := by
  rw [screenIff69 adj]
  constructor
  · rintro ⟨⟨u,um,ul⟩,_,⟨l,lm,ll⟩,_⟩
    have uu := adj u um
    have lu := adj l lm
    have uc := corner u um
    have lc := corner l lm
    have north : u=add45 b (0,1) := by
      simp [KAdj,abs_le,Prod.ext_iff] at uu
      simp [add45,Prod.ext_iff]
      omega
    have east : l=add45 b (1,0) := by
      simp [KAdj,abs_le,Prod.ext_iff] at lu
      simp [add45,Prod.ext_iff]
      omega
    exact ⟨east ▸ lm,north ▸ um⟩
  · rintro ⟨east,north⟩
    exact ⟨⟨_,north,by simp [add45]⟩,⟨_,east,by simp [add45]⟩,
      ⟨_,east,by simp [add45]⟩,⟨_,north,by simp [add45]⟩⟩

theorem screenWest69 {b : P45} {R : List P45} (adj : ∀ f ∈ R, KAdj b f)
    (half : ∀ f ∈ R, b.1≤f.1) :
    screen69 b R ↔
      (∃ f ∈ R, f.1=b.1) ∧ (∃ f ∈ R, f.2≤b.2) ∧ (∃ f ∈ R, b.2≤f.2) := by
  rw [screenIff69 adj]
  constructor
  · rintro ⟨⟨f,hf,lo⟩,_,l,r⟩
    exact ⟨⟨f,hf,by have h := half f hf; omega⟩,l,r⟩
  · rintro ⟨⟨f,hf,e⟩,lo,hi⟩
    exact ⟨⟨f,hf,by rw [e]⟩,⟨f,hf,by rw [e]⟩,lo,hi⟩

theorem screenOpposite69 {b : P45} {R : List P45} (adj : ∀ f ∈ R, KAdj b f)
    (same : ∀ f ∈ R, f.1=b.1) :
    screen69 b R ↔ add45 b (0,-1)∈R ∧ add45 b (0,1)∈R := by
  rw [screenWest69 adj (fun f hf => by rw [same f hf])]
  constructor
  · rintro ⟨_,⟨d,hd,dn⟩,⟨u,hu,up⟩⟩
    have du := adj d hd
    have uu := adj u hu
    have dx := same d hd
    have ux := same u hu
    have south : d=add45 b (0,-1) := by
      simp [KAdj,abs_le,Prod.ext_iff] at du
      simp [add45,Prod.ext_iff]
      omega
    have north : u=add45 b (0,1) := by
      simp [KAdj,abs_le,Prod.ext_iff] at uu
      simp [add45,Prod.ext_iff]
      omega
    exact ⟨south ▸ hd,north ▸ hu⟩
  · rintro ⟨south,north⟩
    exact ⟨⟨_,north,by simp [add45]⟩,⟨_,south,by simp [add45]⟩,⟨_,north,by simp [add45]⟩⟩

/-- Practical sufficient condition at a King step. Every candidate
must be in the SAME off-ray reserve and individually pass the
critical-face constraints. The result is one actual legal reply
retaining both stock and arbitrary-King continuation. -/
theorem holdingStock69 {n k : ℕ} {F : R45} {b w q : P45} {R S : List P45}
    (full : Stock68 n F b) (far : ¬close57 b w)
    (shape : Static61 q R) (on : ∀ f ∈ R, OnBoard n f)
    (within : ∀ f ∈ R, floors45 n F f)
    (menu : ∀ f ∈ S, f∈R ∧ KAdj b f ∧
      (∀ s, sideDist42 n s b=F s+1 → sideDist42 n s b≤sideDist42 n s f))
    (box : coversBox69 b S) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ Stock68 n F f ∧
      Keep45 n (floors45 n F) q k w f := by
  obtain ⟨f,hf,hfar⟩ := (screenIff69 (fun f hf => (menu f hf).2.1)).mpr box w far
  obtain ⟨m,nq⟩ := legalOff57 (on f (menu f hf).1) (menu f hf).2.1 hfar (shape.1 f (menu f hf).1)
  exact ⟨f,m,nq,(kingStockIff68 full m.2.1).mpr (menu f hf).2.2,keepStatic68 shape on within (menu f hf).1⟩

#print axioms screenIff69
#print axioms screenCorner69
#print axioms screenWest69
#print axioms screenOpposite69
#print axioms holdingStock69
end OMA.S_oeis_a225551.SolLower69