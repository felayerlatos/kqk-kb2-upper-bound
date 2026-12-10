import L82Settle
import L80Gate

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower80
open private prefixStart68 uniform68 from L68Root
open private rootQueenRays38 from L38AllQ
open private changed41 from L41Rebate
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g82r" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,outer38,shift38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74,width45] at * <;> omega))

structure FundedCut82 (n T : ℕ) (A Q B : P45) (M : R45) where
  cut : BankCut68 n T A Q B M
  funded : total68 cut.R+1≤(cut.z:ℤ)-(cut.p:ℤ)

/-- One ordinary quote is no longer available to repay a later
face. This extra budget is not implied by P+1 ≤ Z alone. -/
theorem fundOne82 {n T : ℕ} {A Q B : P45} {M : R45}
    (deep : ∀ s, 2≤M s) (room : width45 n M)
    (hot : Keep45 n (floors45 n (fun s => M s+1)) Q T A B)
    (st : Start n A Q B) (win : Win n T A Q B) :
    Nonempty (FundedCut82 n T A Q B M) := by
  have zero : Bill68 M M (fun _=>0) 0 0 := by simp [Bill68,total68]
  obtain ⟨r⟩ := sponsorExit71 deep room hot zero st win
  have le (s : Side42) : dec68 M none s≤M s := by simp [dec68]
  obtain ⟨c⟩ := traceBank68 (widthDown68 room le) r.warm.2 r.warm.1 r.start r.win
  have hist := appendBank82 (ordinaryTrace82 r.line) c.line
  have h := c.budget
  have spare : total68 c.R+1≤((1+c.z:ℕ):ℤ)-(c.p:ℤ) := by have ht := h.2.2.1; omega
  have books : Bill68 M c.F c.R (1+c.z) c.p := by
    refine ⟨by have t := h.1; omega,?_,by omega,?_⟩
    · intro s
      have hs := h.2.1 s
      exact ⟨hs.1,by omega⟩
    · intro s
      have eq := h.2.2.2 s
      simp [dec68] at eq
      omega
  have t := r.time
  have u := c.time
  let endCut : BankCut68 n T A Q B M :=
    {j:=r.j+c.j,z:=1+c.z,p:=c.p,k:=c.k,hot:=c.hot,w:=c.w,q:=c.q,b:=c.b,F:=c.F,R:=c.R,
     line:=by simpa using hist,time:=by omega,budget:=books,travel:=traceTravel76 (bankRoot72 hist),
     cell:=c.cell,thin:=c.thin,st:=c.st,win:=c.win}
  exact ⟨⟨endCut,spare⟩⟩

theorem fundedFaceClock82 {n T u : ℕ} {A Q B : P45} {M : R45} {e m : ℤ}
    (nn : 2≤n) (front : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤M s)
    (c : BankCut68 n T A Q B M) (reserve : total68 c.R+(u:ℤ)≤(c.z:ℤ)-(c.p:ℤ)) :
    2*e+m+(u:ℤ)-3≤2*(T:ℤ) := by
  obtain ⟨a,thin⟩ := c.thin
  obtain ⟨s,eligible⟩ := hasEligible42 nn c.st c.win
  have pay := c.budget.2.2.2 a
  have nn (s : Side42) := (c.budget.2.1 s).1
  have share : c.R a≤total68 c.R := by
    have w := nn .west
    have e := nn .east
    have n := nn .north
    have s := nn .south
    cases a <;> simp only [total68] <;> omega
  have start := front s
  have arrive := eligible.2
  have go := c.travel s
  have base := depth a
  have time := c.time
  omega

structure FirstFunded82 (n : ℕ) (L d c t : ℤ) (k : ℕ) (W Q B : P45) where
  cut : EarlyCut74 n L d c W Q B k
  endCut : FundedCut82 n cut.k cut.w cut.q cut.b (frame74 L (c+(cut.z:ℤ)))
  residue : 5*L+2*d-c-10-2*t+(cut.z:ℤ)≤2*((k+1:ℕ):ℤ)
  rootTrace : RootLine38 n (0,0) (1,0) (orig38 L)
    ((if W=(0,0) then 0 else 1)+cut.kingCount+endCut.cut.j)
    ((if W=(0,0) then 1 else 0)+cut.z+endCut.cut.z)
    endCut.cut.w endCut.cut.q endCut.cut.b
  rootClock : 1+cut.kingCount+cut.z+endCut.cut.j+endCut.cut.z+endCut.cut.k=k+1

/-- Replace only the end accounting of the universal one-donor
gate. The successful first reply and every intervening ply are
the ones in the threshold, ordinary remount and actual tail. -/
theorem reserveAfterFirst82 {n k : ℕ} {L d c t : ℤ} {W Q B : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (score : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t))
    (lead : W.1≤t ∧ W.2≤t) (m : WMove n (0,0) (1,0) (orig38 L) W Q)
    (rep : BMove n W Q (orig38 L) B) (nq : B≠Q)
    (pair : Pair38 n (2*L+d) (L+c) Q B) (win : Win n k W Q B) :
    3*L-7≤((k+1:ℕ):ℤ) ∨ Nonempty (FirstFunded82 n L d c t k W Q B) := by
  have low : below74 L d W := by g82r
  have pp : Pair38 n (2*L+d) (L+(c+((0:ℕ):ℤ))) Q B := by simpa using pair
  have exactCut := followThreshold74 board big score.1.1 lead
    (LowLine74.nil low : LowLine74 n L d W Q B 0 0 W Q B) rep.1 pp win
  rcases exactCut with wall|result
  · exact Or.inl (by omega)
  obtain ⟨y⟩ := result
  have x : EarlyCut74 n L d c W Q B k := by simpa only [Nat.zero_add] using y
  have path := earlyPath74 x
  have caps := rootLineCaps38 path
  have time : x.kingCount+x.z+x.k=k := x.spent
  have cross := x.above
  let e : ℤ := 2*L+d-4-t-(x.kingCount:ℤ)
  have edge : Edge n e x.w := by dsimp [e]; g82r
  have white : ∀ s, e≤sideDist42 n s x.w := uniform68.mp edge
  have st := prefixStart68 (stepStart (originalStart74 board big) m rep nq) path
  by_cases z : 4≤L-c-(x.z:ℤ)
  · let F := frame74 L (c+(x.z:ℤ))
    have ff (s : Side42) : F s=L-c-2-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have deep (s : Side42) : 2≤F s := by rw [ff]; omega
    have room : width45 n F := by simp [width45,F,frame74,uf71]; omega
    have eq : hot74 L (c+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨r⟩ := fundOne82 deep room hold st x.tail
    have w := fundedFaceClock82 (u:=1) (by omega : 2≤n) white (fun s => (ff s).ge)
      r.cut r.funded
    have rt := r.cut.time
    have suff := joinTrace70 path (bankRoot72 r.cut.line)
    have one : RootLine38 n (0,0) (1,0) (orig38 L)
        (if W=(0,0) then 0 else 1) (if W=(0,0) then 1 else 0) W Q B := by
      rcases m with K|qm
      · have nw : W≠(0,0) := fun e => K.2.2.1.1 e.symm
        have same := K.1
        subst Q
        have line : RootLine38 n (0,0) (1,0) (orig38 L) 1 0 W (1,0) B := .king .nil (Or.inl K) rep nq
        simpa only [if_neg nw] using line
      · have same := qm.1
        subst W
        have line : RootLine38 n (0,0) (1,0) (orig38 L) 0 1 (0,0) Q B :=
          .queen .nil (Or.inr qm) (changed41 qm.2.2.2.2) rep nq
        simpa using line
    exact Or.inr ⟨⟨x,r,by dsimp [e] at w; omega,
      by simpa only [←Nat.add_assoc] using joinTrace70 one suff,by omega⟩⟩
  · have dist := approachEnd42 (by omega : 2≤n) st (fun s _ => white s) x.tail
    dsimp [e] at dist
    exact Or.inl (by omega)

def strongQueen82 (L : ℤ) (Q : P45) : Prop :=
  (2≤Q.1 ∧ Q.2=0 ∧ Q.1≠L+2) ∨
  (Q.1=1 ∧ 2≤Q.2 ∧ Q.2≠L+2) ∨ Q=(0,1) ∨
  (Q.1=Q.2+1 ∧ 1≤Q.2 ∧ Q.2≠L+1 ∧ Q.2≠L+2)

theorem strongPair82 {n : ℕ} {L : ℤ} {Q : P45} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (on : OnBoard n Q) (group : strongQueen82 L Q) :
    BMove n (0,0) Q (orig38 L) (shift38 L (2,2)) ∧
    Pair38 n (2*L+4) (L+3) Q (shift38 L (2,2)) := by
  have seeds {p : P45} (nb : OnBoard n (shift38 L p)) (adj : KAdj (shift38 L (2,2)) (shift38 L p))
      (sum : 2*L+4≤(shift38 L p).1+(shift38 L p).2) (cap : Cap38 (L+3) (shift38 L p))
      (off : ¬DefenseLine Q (shift38 L (2,2))) (safe : ¬DefenseLine Q (shift38 L p)) :
      BMove n (0,0) Q (orig38 L) (shift38 L (2,2)) ∧
      Pair38 n (2*L+4) (L+3) Q (shift38 L (2,2)) := by
    exact ⟨⟨by g82r,by g82r,by g82r,by g82r,Or.inr (centre_not_attacked off)⟩,
      ⟨_,nb,adj,off,safe,by g82r,sum,by g82r,cap⟩⟩
  rcases group with bottom|file|rfl|diagonal
  · exact seeds (p:=(2,3)) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r)
  · exact seeds (p:=(3,2)) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r)
  · exact seeds (p:=(3,2)) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r)
  · by_cases jump : Q.2=L+3
    · exact seeds (p:=(3,1)) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r)
    · exact seeds (p:=(2,3)) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r) (by g82r)

theorem strongQueenBound82 {n k : ℕ} {L : ℤ} {Q : P45}
    (board : (n:ℤ)=2*L+1) (big : 9≤L)
    (m : WMove n (0,0) (1,0) (orig38 L) (0,0) Q) (group : strongQueen82 L Q)
    (all : ∀ f, BMove n (0,0) Q (orig38 L) f → f≠Q ∧ Win n k (0,0) Q f) :
    5*L-5≤2*((k+1:ℕ):ℤ) := by
  obtain ⟨rep,pair⟩ := strongPair82 board (by omega) (rootQueenRays38 m).1 group
  obtain ⟨no,win⟩ := all _ rep
  rcases reserveAfterFirst82 (t:=0) board (by omega) (by decide) (by decide) m rep no pair win with wall|haveCut
  · omega
  · obtain ⟨c⟩ := haveCut
    have h := c.residue
    omega

def stillOpen82 (L : ℤ) (W Q : P45) : Prop :=
  (Q=(1,0) ∧ (W=(0,1) ∨ W=(1,1))) ∨
  (W=(0,0) ∧ (Q=(L+2,0) ∨ Q=(1,1) ∨ Q=(1,L+2) ∨ Q=(L+3,L+2)))

/-- Any White win beating the strengthened threshold must begin
with one of these six *specific* moves. This is not a whole-root
bound until those cases are ruled out at the same target clock. -/
theorem reduceRoot82 {n k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 9≤L) (short : 2*((k+1:ℕ):ℤ)<5*L-5)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ W Q, stillOpen82 L W Q ∧ WMove n (0,0) (1,0) (orig38 L) W Q ∧
      ∀ f, BMove n W Q (orig38 L) f → f≠Q ∧ Win n k W Q f := by
  obtain ⟨W,Q,m,_,all⟩ := win
  refine ⟨W,Q,?_,m,all⟩
  rcases m with king|queen
  · have e := king.1
    subst Q
    left
    refine ⟨rfl,?_⟩
    have adj := king.2.2.1
    have on := king.2.1
    have no := king.2.2.2.1
    rcases W with ⟨u,v⟩
    simp [KAdj,OnBoard,abs_le,Prod.ext_iff] at adj on no ⊢
    omega
  · have e := queen.1
    subst W
    right
    refine ⟨rfl,?_⟩
    have gm : WMove n (0,0) (1,0) (orig38 L) (0,0) Q := Or.inr queen
    have ng : ¬strongQueen82 L Q := fun h => (not_le_of_gt short (strongQueenBound82 board big gm h all))
    obtain ⟨on,rays⟩ := rootQueenRays38 gm
    rcases rays with h|h|rfl|h
    · have r : Q.1=L+2 := by by_contra e; exact ng (Or.inl ⟨h.1,h.2,e⟩)
      exact Or.inl (by simp [Prod.ext_iff,r,h.2])
    · by_cases lo : Q.2=1
      · exact Or.inr (Or.inl (by simp [Prod.ext_iff,h.1,lo]))
      · have r : Q.2=L+2 := by
          by_contra e
          exact ng (Or.inr (Or.inl ⟨h.1,by omega,e⟩))
        exact Or.inr (Or.inr (Or.inl (by simp [Prod.ext_iff,h.1,r])))
    · exact (ng (Or.inr (Or.inr (Or.inl rfl)))).elim
    · by_cases take : Q.2=L+1
      · have b : BMove n (0,0) Q (orig38 L) Q :=
          ⟨on,by g82r,by g82r,by g82r,Or.inl rfl⟩
        exact ((all _ b).1 rfl).elim
      · have r : Q.2=L+2 := by
          by_contra e
          exact ng (Or.inr (Or.inr (Or.inr ⟨h.1,h.2,take,e⟩)))
        exact Or.inr (Or.inr (Or.inr (by simp [Prod.ext_iff,r,h.1] <;> omega)))

#print axioms fundedFaceClock82
#print axioms reserveAfterFirst82
#print axioms strongQueenBound82
#print axioms reduceRoot82
end OMA.S_oeis_a225551.SolLower82
