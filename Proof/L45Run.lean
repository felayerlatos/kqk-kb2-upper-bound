import L45Meter

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def head45 (last : Bool) : ℕ := if last then 0 else 1

theorem bitHead45 (b : Bool) : bit41 b+head45 b=1 := by cases b <;> decide

structure RectCut45 (n T : ℕ) (A P C : P45) (M : R45) where
  j : ℕ
  z : ℕ
  adjQ : ℕ
  heads : ℕ
  remains : ℕ
  w : P45
  q : P45
  b : P45
  last : Bool
  repairs : R45
  F : R45
  trace : Tape41 n A P C j z adjQ last w q b
  time : j+z+remains=T
  count : adjQ+heads=z
  separated : heads≤j+bit41 last
  debit : ∀ s, 0≤repairs s ∧ repairs s≤(heads:ℤ)
  budget : ∀ s, F s=M s-(z:ℤ)-repairs s
  travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w
  cell : floors45 n F b
  thin : ∃ s, F s≤1
  st : Start n w q b
  win : Win n remains w q b

private theorem followRect45 {n j z d a k : ℕ} {A P C w q b : P45} {M F R : R45} {last : Bool}
    (path : Tape41 n A P C j z d last w q b) (count : d+a=z)
    (rank : a≤j+bit41 last)
    (budget : ∀ s, F s=M s-(z:ℤ)-R s) (debit : ∀ s, 0≤R s ∧ R s≤(a:ℤ))
    (travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w)
    (room : width45 n F) (fresh : last=true → ∀ s, F s+1≤sideDist42 n s b)
    (hold : Keep45 n (floors45 n F) q k w b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (RectCut45 n (j+z+k) A P C M) := by
  induction k generalizing j z d a w q b F R last with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases thin : ∃ s, F s≤1
    · exact ⟨⟨j,z,d,a,k+1,w,q,b,last,R,F,path,rfl,count,rank,debit,budget,travel,
        keepAt45 hold,thin,st,win⟩⟩
    have deep : ∀ s, 2≤F s := by
      intro s
      by_contra! h
      exact thin ⟨s,by omega⟩
    obtain ⟨U,Q,v,_,all⟩ := win
    rcases v with km|qm
    · have eq := km.1; subst Q
      have mv : WMove n w q b U q := Or.inl km
      obtain ⟨B,r,hold'⟩ := keepKing45 hold km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all B r
      have bill : ∀ s, sideDist42 n s A-((j+1:ℕ):ℤ)≤sideDist42 n s U := by
        intro s
        have h := travel s
        have v := whiteSide42 s mv
        omega
      have head : a≤j+1+bit41 false := by cases last <;> simp [bit41] at rank ⊢ <;> omega
      have next := ih (path.king mv r noc) count head budget debit bill room
        (by simp) (hold'.resolve_left noc) (stepStart st mv r noc) tail
      have time : (j+1)+z+k=j+z+(k+1) := by omega
      exact time ▸ next
    · have eq := qm.1; subst U
      have mv : WMove n w q b w Q := Or.inr qm
      obtain ⟨B,r,keep⟩ := queenFrame45 deep room (keepAt45 hold) qm.2.2.2.1
        (apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1)
      obtain ⟨noc,tail⟩ := all B r
      have ans := keep.resolve_left noc
      let rNew : R45 := fun s => R s + repair45 n F b s
      have books : ∀ s, afterQueen45 n F b s=M s-((z+1:ℕ):ℤ)-rNew s := by
        intro s
        have x := budget s
        simp [afterQueen45,rNew]
        omega
      have rd : ∀ s, 0≤rNew s ∧ rNew s≤((a+head45 last:ℕ):ℤ) := by
        intro s
        have h := debit s
        have one := repairRange45 n F b s
        cases last
        · simp [head45,rNew]
          omega
        · have f := noRepair45 (fresh rfl s)
          simp [head45,rNew,f]
          exact h
      have rank' : a+head45 last≤j+bit41 true := by
        cases last <;> simp [head45,bit41] at rank ⊢ <;> omega
      have equal : (d+bit41 last)+(a+head45 last)=z+1 := by
        have h := bitHead45 last
        omega
      have next := ih (path.queen mv (changed41 qm.2.2.2.2) r noc) equal rank'
        books rd travel (widthQueen45 room) (fun _ => ans.2) ans.1
        (stepStart st mv r noc) tail
      have time : j+(z+1)+k=j+z+(k+1) := by omega
      exact time ▸ next

theorem traceRect45 {n k : ℕ} {w q b : P45} {M : R45}
    (room : width45 n M) (hold : Keep45 n (floors45 n M) q k w b)
    (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (RectCut45 n k w q b M) := by
  simpa only [Nat.zero_add] using followRect45
    (j:=0) (z:=0) (d:=0) (a:=0) (R:=fun _ => 0) (last:=false)
    (Tape41.nil : Tape41 n w q b 0 0 0 false w q b) (by simp) (by simp)
    (by simp) (by simp) (by simp) room (by simp) hold st win

/-- The cut is on one real line. The face whose Black floor thinned
and the physical candidate for a later mate need not agree. Keeping
them separate is necessary; there is no sum of minima reset here. -/
theorem thinVectorBill45 {n T : ℕ} {A P B : P45} {M : R45} {e : ℤ}
    (nn : 2≤n) (all : ∀ s, e≤sideDist42 n s A) (t : RectCut45 n T A P B M) :
    ∃ thinSide mateSide, t.F thinSide≤1 ∧ Eligible42 n t.remains t.w t.b mateSide ∧
      e+M thinSide-2≤(T:ℤ)+t.repairs thinSide := by
  obtain ⟨s,thin⟩ := t.thin
  obtain ⟨a,can⟩ := hasEligible42 nn t.st t.win
  have init := all a
  have law := t.budget s
  have clock := t.time
  have arrive := t.travel a
  have last := can.2
  exact ⟨s,a,thin,can,by omega⟩

theorem fiveFrame45 {n k : ℕ} {L : ℤ} {w b : P45}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (b0 : Five44 L b) :
    Keep45 n (floors45 n (fun _=>L-5)) (checkQ43 L) k w b := by
  have face (x : P45) (p : Five44 L x) : floors45 n (fun _=>L-5) x := by
    have h := fiveDepth44 board p
    intro side
    cases side <;> simp [sideDist42,Edge] at h ⊢ <;> omega
  induction k generalizing w b with
  | zero => exact face b b0
  | succ k ih =>
    refine ⟨face b b0,?_⟩
    intro U _ _ gap
    have apt : Apart U b := gap
    obtain ⟨f,r,_,p⟩ := fiveReply44 board big b0 apt
    exact ⟨f,r,Or.inr (ih p)⟩

/-- Real smallest early rise. If the original root prep costs L+4,
the full clock plus at most one repair per separated Queen block
is at least 3L-4. Adjacency rebates are counted on the actual tape. -/
theorem earlyVectorBill45 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n k (lowWhite43 L) (checkQ43 L) (westSeat43 L)) :
    ∃ c : RectCut45 n k (lowWhite43 L) (checkQ43 L) (westSeat43 L) (fun _=>L-5),
      3*L-4≤L+4+(k:ℤ)+(c.heads:ℤ) := by
  have st : Start n (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by
    have sep : ¬DefenseLine (checkQ43 L) (westSeat43 L) := by simp [DefenseLine] <;> omega
    exact ⟨by simp [OnBoard]; omega,by simp [OnBoard]; omega,by simp [OnBoard]; omega,
      by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      by simp [KAdj,abs_le,Prod.ext_iff],centre_not_attacked sep⟩
  obtain ⟨c⟩ := traceRect45 (by simp [width45]; omega) (fiveFrame45 board big namedFive44.1) st win
  obtain ⟨s,a,_,_,bb⟩ := thinVectorBill45 (e:=L-1) (by omega : 2≤n)
    (by intro s; cases s <;> simp [sideDist42] <;> omega) c
  have pay := (c.debit s).2
  exact ⟨c,by omega⟩

#check earlyVectorBill45
#print axioms traceRect45
#print axioms thinVectorBill45
#print axioms earlyVectorBill45
end OMA.S_oeis_a225551.SolLower45
