import L89MaskGeom
import L89Reserve

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower71 SolLower72 SolLower81 SolLower84 SolLower86 SolLower87 SolLower88
open private apart41 changed41 from L41Rebate
open private kingWalk86 from L86Mouth
open private adjSub45 from L45Rect

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1800000

def rayPhase89 (i : ℕ) (w b : P45) : Prop :=
  (i<5 ∧ nextEntry89 i w b=true) ∨ (5≤i ∧ b∈rayFar89)

theorem phaseData89 {i : ℕ} {w b : P45} (h : rayPhase89 i w b) :
    innerRay89 b ∧ rayLoose89 w b := by
  rcases h with ⟨a,b⟩|⟨_,mem⟩
  · exact rayEntryLoose89 b a
  · exact ⟨(farRayData89 mem).1,Or.inl (farRayData89 mem).2⟩

theorem phaseChild89 {i : ℕ} {w b U : P45}
    (h : rayPhase89 i w b) (step : KAdj w U) (free : U≠badRayQ89 ∧ ¬close57 U b)
    (tight : tightRank89 (i+1) U) :
    ∃ f,rayUsable89 U b f ∧ rayPhase89 (i+1) U f := by
  rcases h with ⟨bound,hh⟩|⟨leg,far⟩
  · obtain ⟨f,reply,next⟩ := rayChild89 hh bound step free tight
    by_cases finish : i+1=5
    · exact ⟨f,reply,Or.inr ⟨by omega,of_decide_eq_true (by simpa [nextEntry89,finish] using next)⟩⟩
    · exact ⟨f,reply,Or.inl ⟨by omega,next⟩⟩
  · obtain ⟨f,mem,reply⟩ := farRayMove89 far leg tight
    exact ⟨f,reply,Or.inr ⟨by omega,mem⟩⟩

local macro "g89c" : tactic =>
  `(tactic| (simp [badRayQ89,loc72,pt71,diagC69,add45,sub45,rayFloor89,uf71,
    innerRay89,tightRank89,behindW89,sideDist42,width45,floors45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine] at * <;> omega))

private theorem subLoc89 (l : ℕ) (w : P45) : sub45 (diagC69 l) (loc72 l w)=w := by g89c

private theorem fitRayFloor89 {l : ℕ} (big : 9≤l) :
    (∀ s,0≤rayFloor89 l s) ∧ width45 (2*l+1) (rayFloor89 l) := by
  constructor
  · intro s;g89c
  · g89c

private theorem localFree89 {l : ℕ} {u b : P45}
    (nq : loc72 l u≠loc72 l badRayQ89) (sep : Apart (loc72 l u) (loc72 l b)) :
    u≠badRayQ89 ∧ ¬close57 u b := by
  refine ⟨fun h=>nq (congrArg (loc72 l) h),?_⟩
  intro h
  g89c

private theorem stepBox89 {i : ℕ} {w u : P45} (a : |w.1|≤(i:ℤ) ∧ |w.2|≤(i:ℤ))
    (b : KAdj w u) : |u.1|≤((i+1:ℕ):ℤ) ∧ |u.2|≤((i+1:ℕ):ℤ) := by
  simp only [KAdj,abs_le,Nat.cast_add,Nat.cast_one] at *
  omega

private theorem interruptBox89 {i : ℕ} {u : P45}
    (box : |u.1|≤((i+1:ℕ):ℤ) ∧ |u.2|≤((i+1:ℕ):ℤ)) (nt : ¬tightRank89 (i+1) u) :
    |u.1|≤(i:ℤ) ∧ |u.2|≤(i:ℤ) := by
  rcases not_or.mp nt with ⟨a,b⟩
  have ax : |u.1|≤(i:ℤ) := by omega
  have bx : |u.2|≤(i:ℤ) := by omega
  exact ⟨ax,bx⟩

private theorem interruptSlack89 {l K k i : ℕ} {w f : P45}
    (time : i+(k+1)=K) (whereW : |w.1|≤(i:ℤ) ∧ |w.2|≤(i:ℤ)) :
    ClockSlack88 (2*l+1) k (((K:ℤ)-l)-1) (loc72 l w) f := by
  intro s _
  cases s <;> g89c

private theorem innerReserve89 {l : ℕ} {b : P45} (box : innerRay89 b) :
    floors45 (2*l+1) (fun s=>rayFloor89 l s+2) (loc72 l b) := by
  intro s
  cases s <;> g89c

private theorem looseDepth89 {l K : ℕ} (floor : 2*((K:ℤ)-l)+1≤(l:ℤ)-5) :
    ∀ s,2*((K:ℤ)-l)+1≤rayFloor89 l s := by
  intro s
  exact floor

/-- For the entire bad-ray segment KEEP the actual clock. Once
White fails to advance on any still-tight edge, the physical
floor may be released by two; it is not necessary to prove the
stronger all-horizon Keep on that floor. If White instead
changes queen, the narrow holding site supplies two real layers
for a remount on the existing loose floor. -/
theorem clockedRay89 {l K k i j z p : ℕ} {M R : R45} {w b : P45}
    (big : 9≤l) (time : i+k=K)
    (allow : -1≤((K:ℤ)-l))
    (floor : 2*((K:ℤ)-l)+1≤(l:ℤ)-5)
    (whereW : |w.1|≤(i:ℤ) ∧ |w.2|≤(i:ℤ))
    (plan : rayPhase89 i w b)
    (start : Start (2*l+1) (loc72 l w) (loc72 l badRayQ89) (loc72 l b))
    (book : Bill68 M (rayFloor89 l) R z p) (g : Side42 → Meter88) :
    CheapClosed88 (2*l+1) M k ⟨loc72 l w,loc72 l badRayQ89,loc72 l b,rayFloor89 l,R,j,z,p⟩ g := by
  induction k generalizing i j z p R w b g with
  | zero => exact .terminal (fun win=>win.elim)
  | succ k ih =>
    let x : Seat87 := ⟨loc72 l w,loc72 l badRayQ89,loc72 l b,rayFloor89 l,R,j,z,p⟩
    obtain ⟨W0,width⟩ := fitRayFloor89 big
    have bd : 2≤2*l+1 := by omega
    have physical := phaseData89 plan
    have held := rayLooseKeep89 (k:=k+1) big physical.2
    apply CheapClosed88.descend (x:=x)
    intro U Q m
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove (2*l+1) x.w x.q x.b U x.q := Or.inl km
      let u := sub45 (diagC69 l) U
      have translate : loc72 l u=U := addSub61 _ _
      have near : KAdj w u := by
        have adj : KAdj (loc72 l w) U := km.2.2.1
        have a := adjSub45 (o:=diagC69 l) adj
        simpa only [subLoc89] using a
      have hbox := stepBox89 whereW near
      let g' := fun s=>nextCheap88 (g s) (mark87 (2*l+1) s x U .king)
      have tick (s : Side42) : tick88 (g s) (mark87 (2*l+1) s x U .king)=some (g' s) := by
        apply tickCheap88
        simp [mark87] <;> split <;> decide
      have nk : Debit87.king≠Debit87.four := by intro h;cases h
      by_cases tight : tightRank89 (i+1) u
      · have free : u≠badRayQ89 ∧ ¬close57 u b := by
          apply localFree89 (l:=l)
          · simpa only [translate] using km.2.2.2.1
          · simpa only [translate] using apart41 km.2.2.2.2.1 km.2.2.2.2.2
        obtain ⟨f,go,cont⟩ := phaseChild89 plan near free tight
        have f0 := (phaseData89 cont).1
        have fbox : |f.1|≤5 ∧ |f.2|≤5 :=
          ⟨le_trans f0.1 (by decide),le_trans f0.2 (by decide)⟩
        have pp := rayUsableReal89 big fbox go
        have r : BMove (2*l+1) U x.q x.b (loc72 l f) := by simpa only [translate] using pp.1
        have turn : Turn87 (2*l+1) M x U x.q (loc72 l f) .king :=
          ⟨mv,r,pp.2,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
        have keep := rayLooseKeep89 (k:=k) big (phaseData89 cont).2
        have nxt : Start (2*l+1) (loc72 l u) (loc72 l badRayQ89) (loc72 l f) := by
          simpa only [translate,x,after87] using stateAfter87 turn start
        have h := ih (i:=i+1) (j:=j+1) (w:=u) (b:=f) (by omega)
          hbox cont nxt book g'
        exact Or.inr ⟨loc72 l f,.king,g',nk,turn,by simpa only [translate,after87,x] using keep,
          fun s _=>tick s,by simpa only [translate,x,after87] using h⟩
      · obtain ⟨f,r,pane⟩ := keepKing45 held km.2.2.1 km.2.2.2.1
          (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
        by_cases no : f=x.q
        · have capture : BMove (2*l+1) U x.q x.b x.q := by rwa [no] at r
          exact Or.inl capture
        · have turn : Turn87 (2*l+1) M x U x.q f .king :=
            ⟨mv,r,no,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
          have clk : ClockSlack88 (2*l+1) k (((K:ℤ)-l)-1) U f := by
            simpa only [translate] using (interruptSlack89 (l:=l) (f:=f) time (interruptBox89 hbox tight))
          have safe := pane.resolve_left no
          have endgame : ¬Win (2*l+1) k U x.q f := afterInterruption88 bd allow
            (looseDepth89 floor) width clk safe (stateAfter87 turn start)
          exact Or.inr ⟨f,.king,g',nk,turn,safe,fun s _=>tick s,CheapClosed88.terminal endgame⟩
    · have qeq := qm.1
      subst U
      have mv : WMove (2*l+1) x.w x.q x.b x.w Q := Or.inr qm
      have clear : floors45 (2*l+1) (fun s=>rayFloor89 l s+2) x.b := innerReserve89 physical.1
      obtain ⟨f,r,kept⟩ := remount45 (k:=k) W0 width clear (noBQueen84 mv) (apartStart84 start)
      by_cases no : f=Q
      · have capture : BMove (2*l+1) x.w Q x.b Q := by rwa [no] at r
        exact Or.inl capture
      · have diff : Q≠x.q := by intro same;subst Q;exact changed41 qm.2.2.2.2 rfl
        have turn : Turn87 (2*l+1) M x x.w Q f .ordinary :=
          ⟨mv,r,no,⟨rfl,diff⟩,billFree68 book⟩
        have last := kept.resolve_left no
        have slack : ClockSlack88 (2*l+1) k (((K:ℤ)-l)-1) x.w f := interruptSlack89 time whereW
        have finish : ¬Win (2*l+1) k x.w Q f := afterInterruption88 bd allow
          (looseDepth89 floor) width slack last (stateAfter87 turn start)
        let g' := fun s=>nextCheap88 (g s) .ordinary
        have tick (s : Side42) : tick88 (g s) (mark87 (2*l+1) s x x.w .ordinary)=some (g' s) :=
          tickCheap88 (m:=g s) (t:=.ordinary) (by decide)
        have nq : Debit87.ordinary≠Debit87.four := by intro h;cases h
        have modest := keepWeaken89 last (fun s=>by simp [dec68] : ∀ s,dec68 (rayFloor89 l) none s≤rayFloor89 l s)
        exact Or.inr ⟨f,.ordinary,g',nq,turn,modest,fun s _=>tick s,CheapClosed88.terminal finish⟩

/-- This choice is made while the Queen is still on the actual
checking ray. The apparent all-reply loss of the old uniform
floor is not an all-reply loss at the original clock. -/
theorem replayBadRay89 {l k j z p : ℕ} {M R : R45} (big : 9≤l)
    (allow : -1≤((k:ℤ)-l)) (enough : 2*((k:ℤ)-l)+1≤(l:ℤ)-5)
    (book : Bill68 M (uf71 ((l:ℤ)-3)) R z p)
    (start : Start (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)))
    (shot : WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,0)) (loc72 l badRayQ89)) :
    let x : Seat87 := ⟨loc72 l (0,0),(1,0),loc72 l (1,2),uf71 ((l:ℤ)-3),R,j,z,p⟩
    let u := loc72 l (0,0)
    let Q := loc72 l badRayQ89
    let f := loc72 l (0,3)
    Turn87 (2*l+1) M x u Q f .four ∧
    CheapClosed88 (2*l+1) M k (after87 x u Q f .four) (fun _=>.active none (cap88 0)) := by
  dsimp only
  let x : Seat87 := ⟨loc72 l (0,0),(1,0),loc72 l (1,2),uf71 ((l:ℤ)-3),R,j,z,p⟩
  let u := loc72 l (0,0)
  let Q := loc72 l badRayQ89
  let f := loc72 l (0,3)
  have rr : rayUsable89 (0,0) (1,2) (0,3) := by decide
  have rp := rayUsableReal89 big (by decide) rr
  have floorEq : (fun s=>uf71 ((l:ℤ)-3) s-2)=rayFloor89 l := by
    funext s
    simp [uf71,rayFloor89]
    omega
  have pay : Bill68 M (rayFloor89 l) R (z+1) (p+1) := by
    simpa only [floorEq] using billClose68 book
  have newQ : Q≠x.q := by
    intro h
    have a := congrArg Prod.fst h
    simp [x,Q,badRayQ89,loc72,pt71,diagC69,add45] at a
    omega
  have turn : Turn87 (2*l+1) M x u Q f .four :=
    ⟨shot,rp.1,rp.2,⟨rfl,newQ⟩,by simpa only [after87,x,floorEq] using pay⟩
  have post := stateAfter87 turn start
  have cell : rayPhase89 0 (0,0) (0,3) := Or.inl ⟨by decide,startRayRow89⟩
  have win := clockedRay89 big (K:=k) (i:=0) (k:=k) (j:=j) (by simp) allow enough
    (by decide : |(0:ℤ)|≤(0:ℤ) ∧ |(0:ℤ)|≤(0:ℤ)) cell post pay (fun _=>.active none (cap88 0))
  exact ⟨turn,by simpa only [after87,x,u,Q,f,floorEq] using win⟩

#print axioms clockedRay89
#print axioms replayBadRay89
end OMA.S_oeis_a225551.SolLower89
