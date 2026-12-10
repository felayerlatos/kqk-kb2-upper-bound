import L73Root

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
open private away68 fitLarge68 from L68Moves
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- The two-layer box on one face is also an ordinary-price box
whenever that SAME face already has a spare layer at the old seat. -/
private theorem boxOrdinary73 {n : ℕ} {F : R45} {b z : P45} {a : Side42}
    (front : floors45 n F b) (extra : F a+1≤sideDist42 n a b)
    (pane : box68 a 2 z) :
    floors45 n (dec68 F none) (add45 b z) := by
  intro s
  have h := front s
  cases a <;> cases s <;>
    simp [box68,sideDist42,add45,dec68] at * <;> omega

theorem quotedFaceFree73 {n k : ℕ} {F : R45} {w q b : P45} {a : Seat68}
    (far : farK68 w b) (deep : ∀ s, 2≤F s)
    (front : floors45 n F b) (good : SeatGood68 (sub45 b q) 2 a)
    (extra : F a.dir+1≤sideDist42 n a.dir b) :
    Mount68 n k (dec68 F none) w q b := by
  have nonneg (s : Side42) : 0≤dec68 F none s := by
    have h := deep s
    simp [dec68]
    omega
  have r := playSeatAt68 (k:=k) (a:=a) (away68 far good.1) nonneg good (fun _ hz => boxOrdinary73 front extra hz)
  exact ⟨_,r.1,Or.inr r.2.2⟩

/-- Whenever a regular FAR relocation really has no ordinary
mount, both independently available quote directions must be
exactly tight at the old Black square. No chess search is needed
for this implication. -/
theorem twoColdNecessary73 {n k : ℕ} {F : R45} {w q b : P45}
    (far : farK68 w b) (deep : ∀ s, 2≤F s) (front : floors45 n F b)
    (regular : reg68 (sub45 b q)) (hard : ¬Mount68 n k (dec68 F none) w q b) :
    ∃ a c : Seat68, a.dir≠c.dir ∧ SeatGood68 (sub45 b q) 2 a ∧ SeatGood68 (sub45 b q) 2 c ∧
      sideDist42 n a.dir b=F a.dir ∧ sideDist42 n c.dir b=F c.dir := by
  obtain ⟨a,c,ne,A,B⟩ := regularSeats68 regular
  have cold (s : Seat68) (ok : SeatGood68 (sub45 b q) 2 s) :
      sideDist42 n s.dir b=F s.dir := by
    have lo := front s.dir
    by_contra! no
    exact hard (quotedFaceFree73 far deep front ok (by omega))
  exact ⟨a,c,ne,A,B,cold a A,cold c B⟩

/-- Preserve just "at most one truly cold face" when preparing the
next far regular Queen; that move then always has ordinary price. -/
theorem oneDebtOrdinary73 {n k : ℕ} {F : R45} {w q b : P45} {a : Side42}
    (far : farK68 w b) (deep : ∀ s, 2≤F s) (debt : OneDebt70 n F a b) (regular : reg68 (sub45 b q)) :
    Mount68 n k (dec68 F none) w q b := by
  by_contra h
  obtain ⟨u,v,diff,_,_,p,r⟩ := twoColdNecessary73 far deep debt.1 regular h
  by_cases eq : u.dir=a
  · have qv := debt.2 v.dir (by intro e; exact diff (eq.trans e.symm))
    omega
  · have qu := debt.2 u.dir eq
    omega

/-- On axis shots the old wider seat already gives a free mount,
and an adjacent unprotected relocation loses the Queen. Thus
the one-cold-face protection actually covers all far relocations. -/
theorem oneDebtFar73 {n k : ℕ} {F : R45} {w q b : P45} {a : Side42}
    (far : farK68 w b) (deep : ∀ s, 2≤F s) (room : width45 n F)
    (debt : OneDebt70 n F a b) (nq : q≠b) :
    Mount68 n k (dec68 F none) w q b := by
  have front := debt.1
  by_cases near : farVec68 (sub45 b q)
  · have large (u : Seat68) (shape : SeatGood68 (sub45 b q) 3 u)
        (stock : F u.dir+2≤sideDist42 n u.dir b) : Mount68 n k (dec68 F none) w q b := by
      obtain ⟨r,_,held⟩ := playSeatAt68 (k:=k) (away68 far shape.1)
        (by intro s; have h := deep s; simp [dec68]; omega)
        shape (fun _ h => fitLarge68 front stock h)
      exact ⟨_,r,Or.inr held⟩
    by_cases ax : axisH68 (sub45 b q)
    · obtain ⟨u,v,su,sv,hu,hv⟩ := axisSeatsH68 ax
      by_cases opt : F .south+2≤sideDist42 n .south b
      · exact large u hu (by rwa [su])
      · apply large v hv
        rw [sv]
        have h := room.2
        simp [sideDist42] at opt ⊢
        omega
    · by_cases vx : axisV68 (sub45 b q)
      · obtain ⟨u,v,su,sv,hu,hv⟩ := axisSeatsV68 vx
        by_cases opt : F .west+2≤sideDist42 n .west b
        · exact large u hu (by rwa [su])
        · apply large v hv
          rw [sv]
          have h := room.1
          simp [sideDist42] at opt ⊢
          omega
      · exact oneDebtOrdinary73 far deep debt ⟨near,ax,vx⟩
  · have adj : KAdj b q := by
      simp [farVec68,sub45,KAdj,abs_le] at near ⊢
      exact ⟨Ne.symm nq,by omega⟩
    have away : ¬close57 q w := by
      simp [farK68,KAdj,close57,abs_le] at far adj ⊢ <;> omega
    have on : OnBoard n q := by
      apply boardFrom45 (F:=dec68 F none) (fun s => by have h := deep s; simp [dec68]; omega)
      intro s
      have m := (abs_le.mp (kingSide42 (n:=n) s adj)).2
      have h := front s
      simp [dec68]
      omega
    refine ⟨q,⟨on,adj,?_,fun h => away h.2,Or.inl rfl⟩,Or.inl rfl⟩
    intro h
    apply away
    simp [h,close57]

structure BranchExit73 (l T : ℕ) where
  j : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  line : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+j) 2 w q b
  clock : l+j+2+k=l+1+T
  bill : Bill68 (baseF73 l) (dec68 (baseF73 l) none) (fun _=>0) 1 0
  warm : Warm70 (2*l+1) k (dec68 (baseF73 l) none) w q b
  start : Start (2*l+1) w q b
  win : Win (2*l+1) k w q b

/-- The five voluntary corner replies are not forced. On this
same fixed contact branch, with the old Queen still on its row,
a hot low shelf defends against ANY King pursuit and any next
actual White Queen move, without selecting a face in advance. -/
theorem preventCorner73 {l T : ℕ} (big : 9≤l)
    (win : Win (2*l+1) T (contactW73 l) (old73 l) (contactB73 l)) :
    Nonempty (BranchExit73 l T) := by
  have base : Bill68 (baseF73 l) (baseF73 l) (fun _=>0) 0 0 := by simp [Bill68,total68]
  have member : seat73 l∈lowShelf73 := by
    by_cases h : l%2=0 <;> simp [seat73,lowShelf73,h]
  have shelf := lowHot73 (k:=T) (w:=contactW73 l) big member
  have deep : ∀ s, 2≤baseF73 l s := by intro s; simp [uf71]; omega
  have wide : width45 (2*l+1) (baseF73 l) := by simp [width45,uf71]; omega
  obtain ⟨m⟩ := sponsorExit71 deep wide shelf base (startContact73 big) win
  have pre := (contact73 big).1
  have path := joinTrace70 pre m.line
  have ts := m.time
  exact ⟨⟨m.j,m.k,m.w,m.q,m.b,path,by omega,m.bill,m.warm,m.start,m.win⟩⟩

theorem namedClock73 {l T : ℕ} (big : 9≤l) :
    Mount68 (2*l+1) (T-(l+7)) (dec68 (baseF73 l) none) (at73 l white73) (at73 l queen73) (at73 l (0,0)) ↔
    T≤l+11 := by
  rw [openCorner73 big]
  omega

#print axioms quotedFaceFree73
#print axioms twoColdNecessary73
#print axioms oneDebtOrdinary73
#print axioms oneDebtFar73
#print axioms preventCorner73
#print axioms namedClock73
end OMA.S_oeis_a225551.SolLower73