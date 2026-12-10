import L74Threshold

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private prefixStart68 uniform68 from L68Root
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "at74" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,outer38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74] at * <;> omega))

theorem originalStart74 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    Start n (0,0) (1,0) (orig38 L) := by
  have safe : ¬DefenseLine (1,0) (orig38 L) := by at74
  refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked safe⟩ <;> at74

structure RootHot74 (n : ℕ) (L : ℤ) (k : ℕ) where
  W : P45
  Q : P45
  B : P45
  d : ℤ
  c : ℤ
  t : ℤ
  score : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t)
  lead : W.1≤t ∧ W.2≤t
  first : WMove n (0,0) (1,0) (orig38 L) W Q
  firstReply : BMove n W Q (orig38 L) B
  keepsQueen : B≠Q
  cut : EarlyCut74 n L d c W Q B k
  thick : 4≤L-c-(cut.z:ℤ)

private theorem afterFirst74 {n k : ℕ} {L d c t : ℤ} {W Q B : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (score : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t))
    (lead : W.1≤t ∧ W.2≤t) (m : WMove n (0,0) (1,0) (orig38 L) W Q)
    (rep : BMove n W Q (orig38 L) B) (nq : B≠Q)
    (pair : Pair38 n (2*L+d) (L+c) Q B) (win : Win n k W Q B) :
    3*L-7≤((k+1:ℕ):ℤ) ∨ Nonempty (RootHot74 n L k) := by
  have bound := score.2.2
  have del := score.1
  have fee := score.2.1
  have low : below74 L d W := by at74
  have pp : Pair38 n (2*L+d) (L+(c+((0:ℕ):ℤ))) Q B := by simpa using pair
  have exactCut := followThreshold74 board big del.1 lead
    (LowLine74.nil low : LowLine74 n L d W Q B 0 0 W Q B) rep.1 pp win
  rcases exactCut with wall|result
  · exact Or.inl (by omega)
  · obtain ⟨y⟩ := result
    have x : EarlyCut74 n L d c W Q B k := by simpa only [Nat.zero_add] using y
    by_cases depth : 4≤L-c-(x.z:ℤ)
    · exact Or.inr ⟨⟨W,Q,B,d,c,t,score,lead,m,rep,nq,x,depth⟩⟩
    · left
      have tr := earlyPath74 x
      have caps := rootLineCaps38 tr
      have time : x.kingCount+x.z+x.k=k := x.spent
      have cross := x.above
      let e : ℤ := 2*L+d-4-t-(x.kingCount:ℤ)
      have edge : Edge n e x.w := by
        dsimp [e]
        at74
      have white : ∀ s, e≤sideDist42 n s x.w := uniform68.mp edge
      have st := prefixStart68 (stepStart (originalStart74 board big) m rep nq) tr
      have dist := approachEnd42 (by omega : 2≤n) st (fun s _ => white s) x.tail
      dsimp [e] at dist
      omega

/-- Uniform first root choice. Before the threshold all of the
old Queen resets remain legal and actually charged. The root
may instead already have paid at least 3L−7 White moves. -/
theorem rootEarly74 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    3*L-7≤((k+1:ℕ):ℤ) ∨ Nonempty (RootHot74 n L k) := by
  obtain ⟨W,Q,m,_,all⟩ := win
  rcases m with king|queen
  · have eq := king.1
    subst Q
    have adj := king.2.2.1
    have cap : W.1≤1 ∧ W.2≤1 := by at74
    have rep : BMove n W (1,0) (orig38 L) (outer38 L) :=
      ⟨by at74,by at74,by at74,by at74,Or.inr (centre_not_attacked (by at74))⟩
    obtain ⟨nq,next⟩ := all _ rep
    exact afterFirst74 (d:=4) (c:=3) (t:=1) board big (by decide) cap (Or.inl king) rep nq
      (outerPair38 (c:=1) board big (by decide)) next
  · have eq := queen.1
    subst W
    rcases allQueenSeeds38 board big (Or.inr queen) with take|⟨B,d,c,dOk,cOk,cost,rep,pair⟩
    · exact ((all _ take).1 rfl).elim
    · obtain ⟨nq,next⟩ := all _ rep
      exact afterFirst74 (t:=0) board big ⟨dOk,cOk,by omega⟩ (by simp) (Or.inr queen) rep nq pair next

abbrev rootFrame74 {n : ℕ} {L : ℤ} {k : ℕ} (x : RootHot74 n L k) : R45 :=
  frame74 L (x.c+(x.cut.z:ℤ))

structure RootOrdinary74 (n : ℕ) (L : ℤ) (k : ℕ) where
  firstBlock : RootHot74 n L k
  donor : DonorExit71 n firstBlock.cut.k firstBlock.cut.w firstBlock.cut.q firstBlock.cut.b
    (rootFrame74 firstBlock) (rootFrame74 firstBlock) (fun _ => 0) 0 0
  originalTime : 1+firstBlock.cut.kingCount+firstBlock.cut.z+donor.j+1+donor.k=k+1
  originalLine : RootLine38 n (0,0) (1,0) (orig38 L)
    (firstBlock.cut.kingCount+donor.j+if firstBlock.W=(0,0) then 0 else 1)
    (firstBlock.cut.z+1+if firstBlock.W=(0,0) then 1 else 0)
    donor.w donor.q donor.b

/-- At the original clock the first actual post-threshold Queen
turn is ordinary on this defence, regardless of the length of
King pursuit. This is not a claim about subsequent Queen turns. -/
theorem rootOrdinary74 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    3*L-7≤((k+1:ℕ):ℤ) ∨ Nonempty (RootOrdinary74 n L k) := by
  rcases rootEarly74 board big win with long|hot
  · exact Or.inl long
  · obtain ⟨x⟩ := hot
    right
    have tr := earlyPath74 x.cut
    have start := stepStart (originalStart74 board big) x.first x.firstReply x.keepsQueen
    have st := prefixStart68 start tr
    have depth := x.thick
    have c := x.score.2.1.1
    let F := rootFrame74 x
    have deep : ∀ s, 2≤F s := by intro s; simp [F,frame74,uf71]; omega
    have width : width45 n F := by simp [width45,F,frame74,uf71]; omega
    have bill : Bill68 F F (fun _ => 0) 0 0 := by simp [Bill68,total68]
    have eq : hot74 L (x.c+(x.cut.z:ℤ))=(fun s => F s+1) := by
      funext s
      simp [F,frame74,hot74,uf71]
      omega
    have warm := x.cut.hot depth
    rw [eq] at warm
    obtain ⟨donor⟩ := sponsorExit71 deep width warm bill st x.cut.tail
    have time : x.cut.kingCount+x.cut.z+x.cut.k=k := x.cut.spent
    have dt := donor.time
    have line := joinTrace70 tr donor.line
    refine ⟨⟨x,donor,by omega,?_⟩⟩
    rcases x.first with m|m
    · have nw : x.W≠(0,0) := fun e => m.2.2.1.1 e.symm
      have eq := m.1
      have w0 : WMove n (0,0) (1,0) (orig38 L) x.W (1,0) := by simpa only [eq] using x.first
      have b0 : BMove n x.W (1,0) (orig38 L) x.B := by simpa only [eq] using x.firstReply
      have n0 : x.B≠(1,0) := by simpa only [eq] using x.keepsQueen
      have first : RootLine38 n (0,0) (1,0) (orig38 L) 1 0 x.W x.Q x.B := by
        rw [eq]
        exact .king .nil w0 b0 n0
      have full := joinTrace70 first line
      simpa [nw,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using full
    · have pw := m.1
      have cw : x.Q≠(1,0) := changed41 m.2.2.2.2
      have w0 : WMove n (0,0) (1,0) (orig38 L) (0,0) x.Q := by simpa only [pw] using x.first
      have b0 : BMove n (0,0) x.Q (orig38 L) x.B := by simpa only [pw] using x.firstReply
      have first : RootLine38 n (0,0) (1,0) (orig38 L) 0 1 x.W x.Q x.B := by
        rw [pw]
        exact .queen .nil w0 cw b0 x.keepsQueen
      have full := joinTrace70 first line
      simpa [pw,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using full

#print axioms originalStart74
#print axioms rootEarly74
#print axioms rootOrdinary74
end OMA.S_oeis_a225551.SolLower74
