import L76Map
import L75Kernel

namespace OMA.S_oeis_a225551.SolLower77
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower71 SolLower73 SolLower74 SolLower75 SolLower76
open private legalOff57 from L57Vane
open private adjSub45 attackShift45 from L45Rect
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

abbrev box77 (l : ℕ) (b : P45) := localBox75 1 (centered75 l b)
abbrev floor77 (l : ℕ) := floors45 (2*l+1) (plus75 (freshBook76 l) 3)

theorem boxEq77 {l : ℕ} {b : P45} : box77 l b ↔ floor77 l b := by
  constructor
  · intro h s
    cases s <;> simp [localBox75,centered75,sub45,sideDist42,uf71,freshBook76,plus75] at h ⊢ <;> omega
  · intro h
    have e := h .east
    have w := h .west
    have s := h .south
    have n := h .north
    simp [localBox75,centered75,sub45,sideDist42,uf71,freshBook76,plus75] at e w s n ⊢
    omega

theorem localBox77 {l : ℕ} {p : P45} : box77 l (atL74 l p) ↔ localBox75 1 p := by
  change localBox75 1 (sub45 ((l:ℤ),(l:ℤ)) (add45 ((l:ℤ),(l:ℤ)) p)) ↔ _
  rw [subAdd61]

theorem translateInject77 (l : ℕ) {p q : P45} : atL74 l p=atL74 l q ↔ p=q := by
  constructor
  · intro h
    simpa only [atL74,subAdd61] using congrArg (centered75 l) h
  · exact congrArg (atL74 l)

theorem atCentered77 (l : ℕ) (b : P45) : atL74 l (centered75 l b)=b :=
  addSub61 ((l:ℤ),(l:ℤ)) b

local macro "g77" : tactic =>
  `(tactic| (simp [atL74,orig38,localBox75,centered75,add45,sub45,OnBoard,DefenseLine,
    KAdj,close57,abs_le,Prod.ext_iff,pairPoint74,Cap38] at * <;> omega))

/-- Changing the blocker to a row strictly below both endpoints
cannot intercept the ray. The premise attack can come from a
tiny prechecked menu with an arbitrary surrogate blocker. -/
theorem rayBelow77 {w v q f : P45} (hQ : w.2<q.2) (hF : w.2<f.2)
    (a : Attacked v q f) : Attacked w q f := by
  obtain ⟨d,hd,k,hk,eq,_⟩ := a
  refine ⟨d,hd,k,hk,eq,?_⟩
  have d2 : d.2= -1 ∨ d.2=0 ∨ d.2=1 := by
    simp [dirs] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro j j0 jk hit
  have ef := congrArg Prod.snd eq
  have ew := congrArg Prod.snd hit
  rcases d2 with h|h|h <;> simp [h] at ef ew <;> omega

theorem replaceBlocker77 {l : ℕ} {w q b f : P45}
    (hQ : w.2<q.2+(l:ℤ)) (hF : w.2<f.2) (away : (l:ℤ)-5≤f.2)
    (r : BMove (2*l+1) w (atL74 l q) b f) :
    BMove (2*l+1) (atL74 l (0,-7)) (atL74 l q) b f := by
  refine ⟨r.1,r.2.1,by g77,by g77,?_⟩
  rcases r.2.2.2.2 with hit|ok
  · exact Or.inl hit
  · right
    intro a
    exact ok (rayBelow77 (by g77) hF a)

theorem coverFar77 {l : ℕ} {w q b f : P45} {R : List P45}
    (hQ : w.2<q.2+(l:ℤ)) (hB : w.2+1<b.2+(l:ℤ)) (y : -4≤b.2)
    (cert : cover73 (0,-7) q b R=true)
    (r : BMove (2*l+1) w (atL74 l q) (atL74 l b) f) : centered75 l f∈R := by
  have adj := r.2.1
  have h := replaceBlocker77 hQ (by g77) (by g77) r
  exact coverSound73 cert h

/-- Covers only stock replies. An actual reply outside the square
is reported separately, not discarded as though illegal. -/
def stockCover77 (q b : P45) (R : List P45) : Bool :=
  kingOffsets69.all fun z =>
    let f := add45 b z
    decide (¬localBox75 1 f) || R.contains f || blocked69 (0,-7) q f

theorem stockCoverSound77 {l : ℕ} {w q b f : P45} {R : List P45}
    (qlo : w.2<q.2+(l:ℤ)) (wlo : w.2≤(l:ℤ)-2)
    (cert : stockCover77 q b R=true)
    (r : BMove (2*l+1) w (atL74 l q) (atL74 l b) f) (stock : box77 l f) :
    centered75 l f∈R := by
  have rp := replaceBlocker77 qlo (by g77) (by g77) r
  let O : P45 := ((l:ℤ),(l:ℤ))
  let z := sub45 O f
  have adj : KAdj b z := by
    have j := adjSub45 (o:=O) rp.2.1
    rw [subAdd61] at j
    exact j
  have listed := List.all_eq_true.mp cert _ (offset69 adj)
  rw [addSub61] at listed
  rcases Bool.or_eq_true_iff.mp listed with small|blocked
  · rcases Bool.or_eq_true_iff.mp small with out|ok
    · exact (of_decide_eq_true out stock).elim
    · exact List.contains_iff_mem.mp ok
  · have same : atL74 l z=f := addSub61 O f
    rcases blockedSound69 blocked with ⟨ne|nei⟩|⟨neq,attack⟩
    · exact (rp.2.2.1 (by rw [←same,ne])).elim
    · have adjW : KAdj (atL74 l z) (atL74 l (0,-7)) := by
        simpa [KAdj,add45,Prod.ext_iff,abs_le] using nei
      exact (rp.2.2.2.1 (same ▸ adjW)).elim
    · have nq : f≠atL74 l q := by
        intro h
        exact neq ((translateInject77 l).mp (same.trans h))
      have att : Attacked (atL74 l (0,-7)) (atL74 l q) (atL74 l z) := attackShift45 O attack
      exact ((rp.2.2.2.2.resolve_left nq) (same ▸ att)).elim

def firstMenu77 : List P45 := [(0,0),(0,1),(2,0)]

theorem firstComplete77 {l : ℕ} (big : 9≤l) {f : P45}
    (r : BMove (2*l+1) (0,0) (qFirst74 l) (orig38 (l:ℤ)) f) :
    centered75 l f∈firstMenu77 := by
  have eq : orig38 (l:ℤ)=atL74 l (1,1) := by simp [orig38,atL74,add45]
  rw [eq] at r
  exact coverFar77 (by g77) (by g77) (by decide)
    (by decide : cover73 (0,-7) (3,2) (1,1) firstMenu77=true) r

theorem firstNorth77 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (qFirst74 l) (orig38 (l:ℤ)) (inwardPartner76 l) ∧
      inwardPartner76 l≠qFirst74 l :=
  legalOff57 (by g77) (by g77) (by g77) (by g77)

theorem firstCenter77 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (qFirst74 l) (orig38 (l:ℤ)) (atL74 l (0,0)) ∧
      atL74 l (0,0)≠qFirst74 l :=
  legalOff57 (by g77) (by g77) (by g77) (by g77)

theorem northFirstPair77 {l : ℕ} (big : 9≤l) :
    OneHotPair76 l (qFirst74 l) (diagFirst76 l) (inwardPartner76 l) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 (3,2) diagShelf76=true)
  have fit (p : P45) (hp : p∈diagShelf76) : floor77 l (atL74 l p) := by
    apply boxEq77.mp
    rw [localBox77]
    simp [diagShelf76,square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  refine ⟨by g77,by g77,by g77,by g77,by g77,by g77,by g77,?_⟩
  intro k w
  exact keepTranslated71 (by intro s; simp [plus75,freshBook76,uf71]; omega) geom fit (by decide)

#print axioms boxEq77
#print axioms rayBelow77
#print axioms stockCoverSound77
#print axioms firstComplete77
#print axioms northFirstPair77
end OMA.S_oeis_a225551.SolLower77
