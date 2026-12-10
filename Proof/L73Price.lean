import L73Trap

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
open private legalOff57 from L57Vane
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "num73" : tactic =>
  `(tactic| (simp [at73,O73,loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68,white73,queen73] at * <;> omega))

def safeRay73 (q u f : P45) : Prop :=
  ¬DefenseLine q f ∨ (q=(-1,-2) ∧ u=(-1,-1) ∧ f=(-1,1))

instance (q u f : P45) : Decidable (safeRay73 q u f) := by unfold safeRay73; infer_instance

private theorem shortShield73 (O : P45) :
    ¬Attacked (add45 O (-1,-1)) (add45 O (-1,-2)) (add45 O (-1,1)) := by
  rintro ⟨d,dir,k,pos,hit,clear⟩
  simp [dirs] at dir
  rcases dir with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [add45,Prod.ext_iff] at hit
  all_goals
    first
    | omega
    | exact clear 1 (by decide) (by omega) (by simp [add45,Prod.ext_iff]; omega)

theorem safeRaySound73 {q u f : P45} (O : P45) (ray : safeRay73 q u f) :
    add45 O f≠add45 O q ∧ ¬Attacked (add45 O u) (add45 O q) (add45 O f) := by
  rcases ray with off|⟨rfl,rfl,rfl⟩
  · have h : ¬DefenseLine (add45 O q) (add45 O f) := by
      intro hit
      have dir := (rayShift61 O (add45 O q) f).mpr hit
      rw [subAdd61] at dir
      exact off dir
    refine ⟨?_,centre_not_attacked h⟩
    intro same
    apply h
    simp [same,DefenseLine]
  · exact ⟨by simp [add45,Prod.ext_iff],shortShield73 O⟩

def finiteKeep73 (q : P45) (R : List P45) : ℕ → P45 → P45 → Bool
  | 0, _, b => R.contains b
  | k+1, w, b => R.contains b && kingOffsets69.all (fun d =>
    let u := add45 w d
    decide (u=q ∨ close57 u b) || R.any (fun f =>
      decide (KAdj b f ∧ ¬close57 f u ∧ safeRay73 q u f) && finiteKeep73 q R k u f))

/-- A geometric four-turn positive certificate, with no assumption
on which King move White chooses, or on White choosing to stay near. -/
theorem finiteSound73 {n k : ℕ} {F : R45} {O q w b : P45} {R : List P45}
    (fit : ∀ f∈R, floors45 n F (add45 O f))
    (on : ∀ f∈R, OnBoard n (add45 O f))
    (proof : finiteKeep73 q R k w b=true) :
    Keep45 n (floors45 n F) (add45 O q) k (add45 O w) (add45 O b) := by
  induction k generalizing w b with
  | zero =>
    exact fit b (List.contains_iff_mem.mp proof)
  | succ k ih =>
    obtain ⟨inR,next⟩ := Bool.and_eq_true_iff.mp proof
    refine ⟨fit b (List.contains_iff_mem.mp inR),?_⟩
    intro U step diff apart
    let d := sub45 (add45 O w) U
    have mem : d∈kingOffsets69 := offset69 step
    let u := add45 w d
    have eq : add45 O u=U := by
      simp [u,d,add45,sub45,Prod.ext_iff] <;> omega
    have neq : u≠q := by intro h; exact diff (by rw [←eq,h])
    have safe : ¬close57 u b := by
      change OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart U (add45 O b) at apart
      rw [←eq] at apart
      simp [OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,close57,add45,abs_le] at apart ⊢
      omega
    have raw := List.all_eq_true.mp next d mem
    rcases Bool.or_eq_true_iff.mp raw with no|allow
    · exact ((of_decide_eq_true no).elim neq safe).elim
    · obtain ⟨f,has,good⟩ := List.any_eq_true.mp allow
      obtain ⟨geom,tail⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨adj,sep,off⟩ := of_decide_eq_true geom
      obtain ⟨noc,clear⟩ := safeRaySound73 O off
      have ae : KAdj (add45 O b) (add45 O f) := by simpa [KAdj,add45,abs_le,Prod.ext_iff] using adj
      have gap : ¬close57 (add45 O f) (add45 O u) := by
        change ¬close57 f u at sep
        simpa [close57,abs_le,add45] using sep
      have r : BMove n (add45 O u) (add45 O q) (add45 O b) (add45 O f) :=
        ⟨on f has,ae,by intro h; exact gap (by simp [h,close57]),
          by intro h; exact gap h.2,Or.inr clear⟩
      refine ⟨add45 O f,eq ▸ r,Or.inr ?_⟩
      rw [←eq]
      exact ih tail

def shortShelf73 : List P45 := [(0,0),(0,1),(1,-1),(1,1),(-1,1),(-2,0),(-2,1)]
def eastShelf73 : List P45 := [(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]
def northShelf73 : List P45 := [(0,1),(0,2),(1,1),(1,2)]

theorem openCorner73 {l k : ℕ} (size : 9≤l) :
    Mount68 (2*l+1) k (dec68 (baseF73 l) none) (at73 l white73) (at73 l queen73) (at73 l (0,0)) ↔ k≤4 := by
  constructor
  · intro h
    by_contra! past
    exact noMountCorner73 size (by omega) (by num73) (by num73) h
  · intro h
    have fit (p : P45) (hp : p∈shortShelf73) :
        floors45 (2*l+1) (dec68 (baseF73 l) none) (at73 l p) := by
      simp [shortShelf73] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num73
    have nn (s : Side42) : 0≤dec68 (baseF73 l) none s := by num73
    have on (p : P45) (hp : p∈shortShelf73) := boardFrom45 nn (fit p hp)
    have keep := finiteSound73 (O:=O73 l) fit on
      (by decide : finiteKeep73 queen73 shortShelf73 4 white73 (0,1)=true)
    have r := allowedLocal69 (by decide : replies69 white73 queen73 (0,0) [(0,1),(1,-1),(1,1)]=true)
      (by decide : ((0,1):P45)∈[(0,1),(1,-1),(1,1)]) (on (0,1) (by decide))
    exact ⟨_,r.1,Or.inr (shortenKeep73 h keep)⟩

theorem twoWarm73 {l k : ℕ} (size : 9≤l) {a : Side42} (aOnly : a=.east ∨ a=.north) :
    ∃ f, BMove (2*l+1) (at73 l white73) (at73 l queen73) (at73 l (0,0)) f ∧ f≠at73 l queen73 ∧
      Warm70 (2*l+1) k (dec68 (baseF73 l) (some a)) (at73 l white73) (at73 l queen73) f := by
  have menu : replies69 white73 queen73 (0,0) [(0,1),(1,-1),(1,1)]=true := by decide
  rcases aOnly with rfl|rfl
  · have r := allowedLocal69 menu (by decide : ((1,-1):P45)∈[(0,1),(1,-1),(1,1)])
      (by num73 : OnBoard (2*l+1) (at73 l (1,-1)))
    have shape := reserveCertified69 (by decide : reserveCheck69 queen73 eastShelf73=true)
    have fit (p : P45) (inR : p∈eastShelf73) :
        floors45 (2*l+1) (dec68 (baseF73 l) (some .east)) (at73 l p) := by
      simp [eastShelf73] at inR
      rcases inR with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num73
    refine ⟨_,r.1,r.2,⟨by intro s; cases s <;> num73,?_⟩⟩
    exact keepTranslated71 (by intro s; cases s <;> num73) shape fit (by decide : ((1,-1):P45)∈eastShelf73)
  · have r := allowedLocal69 menu (by decide : ((0,1):P45)∈[(0,1),(1,-1),(1,1)])
      (by num73 : OnBoard (2*l+1) (at73 l (0,1)))
    have shape := reserveCertified69 (by decide : reserveCheck69 queen73 northShelf73=true)
    have fit (p : P45) (inR : p∈northShelf73) :
        floors45 (2*l+1) (dec68 (baseF73 l) (some .north)) (at73 l p) := by
      simp [northShelf73] at inR
      rcases inR with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num73
    refine ⟨_,r.1,r.2,⟨by intro s; cases s <;> num73,?_⟩⟩
    exact keepTranslated71 (by intro s; cases s <;> num73) shape fit (by decide : ((0,1):P45)∈northShelf73)

theorem priceExact73 {l k : ℕ} (size : 9≤l) (long : 5≤k) (a : Side42) :
    Mount68 (2*l+1) k (dec68 (baseF73 l) (some a)) (at73 l white73) (at73 l queen73) (at73 l (0,0)) ↔
    a=.east ∨ a=.north := by
  constructor
  · intro h
    by_contra! bad
    exact noMountCorner73 size long (by simp [dec68,baseF73,uf71,bad.1]) (by simp [dec68,baseF73,uf71,bad.2]) h
  · intro h
    obtain ⟨f,r,_,hold⟩ := twoWarm73 (k:=k) size h
    exact ⟨f,r,Or.inr hold.2⟩

#print axioms finiteSound73
#print axioms openCorner73
#print axioms twoWarm73
#print axioms priceExact73
end OMA.S_oeis_a225551.SolLower73