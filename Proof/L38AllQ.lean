module
public import L38Rank
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))
local macro "num" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] <;> decide))

private theorem rootQueenRays38 {n : ℕ} {L : ℤ} {Q : Pt}
    (m : WMove n (0,0) (1,0) (orig38 L) (0,0) Q) :
    OnBoard n Q ∧
      ((2≤Q.1 ∧ Q.2=0) ∨ (Q.1=1 ∧ 1≤Q.2) ∨ Q=(0,1) ∨ (Q.1=Q.2+1 ∧ 1≤Q.2)) := by
  rcases m with king|queen
  · exact (king.2.2.1.1 rfl).elim
  · obtain ⟨_,on,notW,_,d,dd,k,kpos,eq,_⟩ := queen
    refine ⟨on,?_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
    rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OnBoard,Prod.ext_iff] at eq notW on ⊢ <;> omega

abbrev WindowSeat38 (p : Pt) : Prop :=
  0≤p.1 ∧ p.1≤3 ∧ 0≤p.2 ∧ p.2≤3

def RootPair38 (n : ℕ) (L : ℤ) (w q : Pt) : Prop :=
  ∃ (b : Pt) (d c : ℤ), (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ 2≤2*d-c ∧
    BMove n w q (orig38 L) b ∧ Pair38 n (2*L+d) (L+c) q b

private theorem localRootSeed38 {n : ℕ} {L : ℤ} {Q b f : Pt} {d c : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (bound : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ 2≤2*d-c)
    (seat : WindowSeat38 b ∧ WindowSeat38 f)
    (adj : KAdj (1,1) b ∧ KAdj b f)
    (score : d≤b.1+b.2 ∧ d≤f.1+f.2 ∧ Cap38 c b ∧ Cap38 c f)
    (safe : ¬DefenseLine Q (shift38 L b) ∧ ¬DefenseLine Q (shift38 L f)) :
    RootPair38 n L (0,0) Q := by
  rcases seat with ⟨⟨b1,b2,b3,b4⟩,⟨f1,f2,f3,f4⟩⟩
  obtain ⟨bAdj,fAdj⟩ := adj
  obtain ⟨bSum,fSum,bCap,fCap⟩ := score
  refine ⟨shift38 L b,d,c,bound.1,bound.2.1,bound.2.2,?_,?_⟩
  · exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked safe.1)⟩
  · exact ⟨shift38 L f,by geo,by geo,safe.1,safe.2,by geo,by geo,by geo,by geo⟩

/-- Every first queen move on the actual root is either capturable
or gives one of three levels of the same online diagonal reserve. -/
theorem allQueenSeeds38 {n : ℕ} {L : ℤ} {Q : Pt}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (m : WMove n (0,0) (1,0) (orig38 L) (0,0) Q) :
    BMove n (0,0) Q (orig38 L) Q ∨ RootPair38 n L (0,0) Q := by
  obtain ⟨on,cases⟩ := rootQueenRays38 m
  rcases cases with ⟨file,rank⟩|⟨file,rank⟩|rfl|⟨file,rank⟩
  · right
    by_cases s : Q.1=L+2
    · apply localRootSeed38 (b:=(1,2)) (f:=(1,3)) (d:=3) (c:=3) board big
      · num
      · decide
      · num
      · num
      · geo
    · apply localRootSeed38 (b:=(2,2)) (f:=(2,3)) (d:=4) (c:=3) board big
      · num
      · decide
      · num
      · num
      · geo
  · right
    by_cases s : Q.2=1
    · apply localRootSeed38 (b:=(2,1)) (f:=(1,2)) (d:=3) (c:=2) board big
      · num
      · decide
      · num
      · num
      · geo
    · by_cases t : Q.2=L+2
      · apply localRootSeed38 (b:=(2,1)) (f:=(3,1)) (d:=3) (c:=3) board big
        · num
        · decide
        · num
        · num
        · geo
      · apply localRootSeed38 (b:=(2,2)) (f:=(3,2)) (d:=4) (c:=3) board big
        · num
        · decide
        · num
        · num
        · geo
  · right
    apply localRootSeed38 (b:=(2,2)) (f:=(3,2)) (d:=4) (c:=3) board big
    · num
    · decide
    · num
    · num
    · geo
  · by_cases s : Q.2=L+1
    · left
      exact ⟨on,by geo,by geo,by geo,Or.inl rfl⟩
    · right
      by_cases t : Q.2=L+2
      · apply localRootSeed38 (b:=(2,0)) (f:=(1,1)) (d:=2) (c:=2) board big
        · num
        · decide
        · num
        · num
        · geo
      · by_cases v : Q.2=L+3
        · apply localRootSeed38 (b:=(2,2)) (f:=(3,1)) (d:=4) (c:=3) board big
          · num
          · decide
          · num
          · num
          · geo
        · apply localRootSeed38 (b:=(2,2)) (f:=(2,3)) (d:=4) (c:=3) board big
          · num
          · decide
          · num
          · num
          · geo

/-- A one-unit initial King lead may be used on either axis.
The first move is charged only by the caller. -/
theorem seedChoice38 {n k : ℕ} {L t : ℤ} {W Q : Pt}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (wc : W.1≤t ∧ W.2≤t) (on : OnBoard n Q)
    (seed : RootPair38 n L W Q)
    (all : ∀ f, BMove n W Q (orig38 L) f → f≠Q ∧ Win n k W Q f) :
    ∃ d c : ℤ, (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ 2≤2*d-c ∧
      5*L+2*d-c-11-2*t≤2*((1+k:ℕ):ℤ) := by
  obtain ⟨b,d,c,ds,cs,weight,rep,pair⟩ := seed
  have init : Pair38 n (2*L+d) (L+c+((0:ℕ):ℤ)) Q b := by simpa using pair
  have gap : Apart W b := by
    have ne := rep.2.2.1
    have apart := rep.2.2.2.1
    geo
  have out : Nonempty (PairExitWide38 n L d c W Q b k) := by
    simpa only [Nat.zero_add] using followWide38 board big (by omega)
      RootLine38.nil rep.1 on gap init (all b rep).2
  obtain ⟨e⟩ := out
  have hd := rootLineCaps38 e.path
  have time := e.time
  have hi : e.w.1≤t+(e.j:ℤ) ∧ e.w.2≤t+(e.j:ℤ) := by omega
  refine ⟨d,c,ds,cs,weight,?_⟩
  rcases e.stop with high|close
  · have bill := highCredit38 wall board big hi high e.onB e.pair e.tail
    omega
  · have bill := contactWide38 inside board big (by omega) (by omega)
      hi close e.onB e.onQ e.gap e.pair e.tail
    omega

theorem allQueenChoice38 {n k : ℕ} {L : ℤ} {Q : Pt}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (m : WMove n (0,0) (1,0) (orig38 L) (0,0) Q)
    (all : ∀ f, BMove n (0,0) Q (orig38 L) f → f≠Q ∧ Win n k (0,0) Q f) :
    5*L-9≤2*((1+k:ℕ):ℤ) := by
  rcases allQueenSeeds38 board big m with hit|seed
  · exact ((all Q hit).1 rfl).elim
  · have q := (rootQueenRays38 m).1
    obtain ⟨d,c,_,_,v,bill⟩ := seedChoice38 (t:=0) inside wall board big (by num) q seed all
    omega

private theorem kingSeed38 {n : ℕ} {L : ℤ} {W : Pt}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (kin : W.1≤1 ∧ W.2≤1) :
    BMove n W (1,0) (orig38 L) (outer38 L) ∧
    Pair38 n (2*L+4) (L+3) (1,0) (outer38 L) := by
  exact ⟨⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
    outerPair38 board big (by decide)⟩

theorem originalRootBudget38 {n T : ℕ} {L : ℤ}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n T (0,0) (1,0) (orig38 L)) :
    5*L-9≤2*(T:ℤ) := by
  cases T with
  | zero => exact win.elim
  | succ k =>
    obtain ⟨W,Q,m,_,all⟩ := win
    rcases m with K|Qm
    · have same := K.1
      subst Q
      have adj := K.2.2.1
      have kin : W.1≤1 ∧ W.2≤1 := by geo
      obtain ⟨rep,pair⟩ := kingSeed38 board big kin
      have time : (1+k:ℕ)=k+1 := by omega
      have out : Nonempty (PairExit38 n L 3 W (1,0) (outer38 L) k) := by
        simpa using followPair38 board big RootLine38.nil rep.1 (by geo) (by geo)
          (by simpa using pair) (all _ rep).2
      obtain ⟨e⟩ := out
      have cap := rootLineCaps38 e.path
      have hc : e.w.1≤1+(e.j:ℤ) ∧ e.w.2≤1+(e.j:ℤ) := by omega
      have bill := e.time
      rcases e.stop with high|close
      · have cut := highCredit38 wall board big hc high e.onB e.pair e.tail
        omega
      · have cut := contactCredit38 inside board big (by omega) hc close e.onB e.onQ e.gap e.pair e.tail
        omega
    · have same := Qm.1
      subst W
      have bill := allQueenChoice38 inside wall board big (Or.inr Qm) all
      omega

#print axioms allQueenSeeds38
#print axioms seedChoice38
#print axioms allQueenChoice38
#print axioms originalRootBudget38
end OMA.S_oeis_a225551.SolLower38
