import U93Wide
import U92Pivot
import R20Depth

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun Shared SolLower45 SolLower90 SolUpper92

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5500000

/-- The remaining White clock is part of the actual chosen line.
A quiet move here spends one unit of D+v, never a diagonal two-unit gain. -/
inductive TightTrace93 (n : ℕ) : ℕ → Belt92 → ℕ → Belt92 → Prop
  | nil (k a) : TightTrace93 n k a k a
  | step {k j a c z} : BMove n a.w a.q a.b c.b → WMove n a.w a.q c.b c.w c.q →
      c.cost+1=a.cost → TightTrace93 n k c j z → TightTrace93 n (k+1) a j z

theorem tightJoin93 {n k j m : ℕ} {a b c : Belt92}
    (p : TightTrace93 n k a j b) (q : TightTrace93 n j b m c) :
    TightTrace93 n k a m c := by
  induction p with
  | nil _ _ => exact q
  | step bm wm eq _ ih => exact .step bm wm eq (ih q)

theorem tightBill93 {n k j : ℕ} {a c : Belt92} (p : TightTrace93 n k a j c) :
    (j:ℤ)-c.cost=(k:ℤ)-a.cost := by
  induction p with
  | nil _ _ => rfl
  | step _ _ e _ ih => omega

local macro "clock93" : tactic =>
  `(tactic| (simp [Belt92.w,Belt92.q,Belt92.b,Belt92.D,Belt92.cost,Belt92.cross,
    Belt92.copy,Belt92.fit,WideBank93,Copy92,BayRoom92,OnBoard,KAdj,abs_le,Prod.ext_iff,
    stage92,stageLeft92,Arm90.w,Arm90.q,Arm90.b] at * <;> omega))

theorem takeCross93 {n j : ℕ} {a : Belt92} (pay : WideBank93 n (j+1) a)
    (far : 8≤a.D) (high : 4≤a.v) :
    TightTrace93 n (j+1) a j a.cross ∧ WideBank93 n j a.cross := by
  have rep := (beltReplies92 pay.1).2
    (show OnBoard n a.cross.b ∧ _ from ⟨by rcases a with ⟨i,x,v,s⟩; cases s <;> clock93,Or.inl rfl⟩)
  obtain ⟨wm,next,cost⟩ := wideCross93 pay far (by rcases a with ⟨i,x,v,s⟩; cases s <;> clock93)
  exact ⟨.step rep wm cost (.nil _ _),next⟩

theorem takeSlide93 {n j : ℕ} {a : Belt92} {d e : ℤ}
    (pay : WideBank93 n (j+1) a) (far : 8≤a.D) (high : 4≤a.v)
    (way : Copy92 a d e) (one : d+e=1) :
    TightTrace93 n (j+1) a j (a.copy d e) ∧ WideBank93 n j (a.copy d e) := by
  have de := copyCoords92 way
  have rep : BMove n a.w a.q a.b (a.copy d e).b :=
    (beltReplies92 pay.1).2 ⟨by rcases a with ⟨i,x,v,s⟩; cases s <;> clock93,Or.inr ⟨d,e,way,rfl⟩⟩
  obtain ⟨wm,next,cost⟩ := wideSlide93 pay far way (by rcases a with ⟨i,x,v,s⟩; cases s <;> clock93)
  exact ⟨.step rep wm (by omega) (.nil _ _),next⟩

theorem straightTrace93 {n j m : ℕ} {a : Belt92}
    (pay : WideBank93 n (j+m) a) (high : 4≤a.v) (face : a.face=true)
    (dist : 7+(m:ℤ)≤a.D) :
    TightTrace93 n (j+m) a j (a.copy (m:ℤ) 0) ∧ WideBank93 n j (a.copy (m:ℤ) 0) := by
  induction m generalizing a with
  | zero =>
    have eq : a.copy (0:ℤ) 0=a := by rcases a; simp [Belt92.copy]
    simpa [eq] using And.intro (TightTrace93.nil (n:=n) j a) pay
  | succ m ih =>
    let c := a.copy 1 0
    have start : WideBank93 n ((j+m)+1) a := by
      change WideBank93 n (j+Nat.succ m) a at pay
      rw [Nat.add_succ] at pay
      exact pay
    have first := takeSlide93 start (by omega : 8≤a.D) high (Or.inr (Or.inl ⟨face,rfl,rfl⟩)) (by decide)
    have tail := ih (a:=c) first.2 (by simpa [c,Belt92.copy] using high)
      (by simpa only [c,Belt92.copy] using face) (by dsimp [c];clock93)
    have comp := tightJoin93 first.1 tail.1
    have eq : c.copy (m:ℤ) 0=a.copy ((m+1:ℕ):ℤ) 0 := by
      rcases a with ⟨i,x,v,s⟩
      simp [c,Belt92.copy,add_assoc] <;> omega
    exact ⟨by simpa only [eq, Nat.add_succ] using comp,by simpa only [eq] using tail.2⟩

/-- At separation 7 both orientations at height 13 can have exactly
30 White moves left. The short suffix after the lateral run is empty or a cross. -/
theorem tight13atSeven93 {n k : ℕ} {a : Belt92} (pay : WideBank93 n k a)
    (height : a.v=13) (face : a.face=true) (reserve : (k:ℤ)=a.cost+10)
    (dist : 10≤a.D) (s : Bool) :
    ∃ z,TightTrace93 n k a 30 z ∧ WideBank93 n 30 z ∧ z.D=7 ∧ z.v=13 ∧ z.face=s := by
  cases s
  · let m := (a.D-8).toNat
    have h : (m:ℤ)=a.D-8 := by dsimp [m];omega
    have kk : 31+m=k := by simp [Belt92.cost,height] at reserve;omega
    have pp : WideBank93 n (31+m) a := kk.symm ▸ pay
    obtain ⟨path,ctx⟩ := straightTrace93 pp (by omega) face (by omega)
    let c := a.copy (m:ℤ) 0
    obtain ⟨turn,good⟩ := takeCross93 (a:=c) (j:=30) ctx (by dsimp [c];clock93) (by dsimp [c];clock93)
    exact ⟨c.cross,kk ▸ tightJoin93 path turn,good,by dsimp [c];clock93,
      by simp [c,Belt92.cross,Belt92.copy,height],by simp [c,Belt92.cross,Belt92.copy,face]⟩
  · let m := (a.D-7).toNat
    have h : (m:ℤ)=a.D-7 := by dsimp [m];omega
    have kk : 30+m=k := by simp [Belt92.cost,height] at reserve;omega
    have pp : WideBank93 n (30+m) a := kk.symm ▸ pay
    obtain ⟨path,ctx⟩ := straightTrace93 pp (by omega) face (by omega)
    exact ⟨a.copy (m:ℤ) 0,kk ▸ path,ctx,by clock93,by simp [Belt92.copy,height],face⟩

/-- For height 12 the same minimum has one vertical White reply
between crosses, not a diagonal, so no extra clock is created. -/
theorem tight12atSeven93 {n k : ℕ} {a : Belt92} (pay : WideBank93 n k a)
    (height : a.v=13) (face : a.face=true) (reserve : (k:ℤ)=a.cost+10)
    (dist : 10≤a.D) (s : Bool) :
    ∃ z,TightTrace93 n k a 29 z ∧ WideBank93 n 29 z ∧ z.D=7 ∧ z.v=12 ∧ z.face=s := by
  cases s
  · let m := (a.D-10).toNat
    have h : (m:ℤ)=a.D-10 := by dsimp [m];omega
    have kk : 33+m=k := by simp [Belt92.cost,height] at reserve;omega
    have pp : WideBank93 n (33+m) a := kk.symm ▸ pay
    obtain ⟨path,ctx⟩ := straightTrace93 pp (by omega) face (by omega)
    let b := a.copy (m:ℤ) 0
    let c := b.cross
    let e := c.copy 0 1
    have cf : c.face=false := by simp [c,b,Belt92.cross,Belt92.copy,face]
    obtain ⟨move1,p1⟩ := takeCross93 (a:=b) (j:=32) ctx (by dsimp [b];clock93) (by dsimp [b];clock93)
    obtain ⟨move2,p2⟩ := takeSlide93 (a:=c) (j:=31) p1
      (by dsimp [c,b];clock93) (by dsimp [c,b];clock93) (Or.inr (Or.inr ⟨cf,rfl,rfl⟩)) (by decide)
    obtain ⟨move3,p3⟩ := takeCross93 (a:=e) (j:=30) p2 (by dsimp [e,c,b];clock93) (by dsimp [e,c,b];clock93)
    obtain ⟨move4,p4⟩ := takeCross93 (a:=e.cross) (j:=29) p3 (by dsimp [e,c,b];clock93) (by dsimp [e,c,b];clock93)
    refine ⟨e.cross.cross,kk ▸ tightJoin93 path (tightJoin93 move1 (tightJoin93 move2 (tightJoin93 move3 move4))),
      p4,?_,?_,?_⟩ <;> dsimp [e,c,b] <;> clock93
  · let m := (a.D-9).toNat
    have h : (m:ℤ)=a.D-9 := by dsimp [m];omega
    have kk : 32+m=k := by simp [Belt92.cost,height] at reserve;omega
    have pp : WideBank93 n (32+m) a := kk.symm ▸ pay
    obtain ⟨path,ctx⟩ := straightTrace93 pp (by omega) face (by omega)
    let b := a.copy (m:ℤ) 0
    let c := b.cross
    let e := c.copy 0 1
    have cf : c.face=false := by simp [c,b,Belt92.cross,Belt92.copy,face]
    obtain ⟨move1,p1⟩ := takeCross93 (a:=b) (j:=31) ctx (by dsimp [b];clock93) (by dsimp [b];clock93)
    obtain ⟨move2,p2⟩ := takeSlide93 (a:=c) (j:=30) p1
      (by dsimp [c,b];clock93) (by dsimp [c,b];clock93) (Or.inr (Or.inr ⟨cf,rfl,rfl⟩)) (by decide)
    obtain ⟨move3,p3⟩ := takeCross93 (a:=e) (j:=29) p2 (by dsimp [e,c,b];clock93) (by dsimp [e,c,b];clock93)
    refine ⟨e.cross,kk ▸ tightJoin93 path (tightJoin93 move1 (tightJoin93 move2 move3)),p3,?_,?_,?_⟩ <;>
      dsimp [e,c,b] <;> clock93

/-- The far policy by itself cannot force a height drop. An all-lateral
line reaches any allowed separation with the same roof, and its Black
reply can still keep the one-below-Queen rank. -/
theorem lateralHighAtCut93 {n k : ℕ} {a : Belt92} {d : ℤ}
    (pay : WideBank93 n k a) (high : 4≤a.v) (face : a.face=true) (dist : 7≤d ∧ d≤a.D) :
    ∃ z j,TightTrace93 n k a j z ∧ WideBank93 n j z ∧ z.D=d ∧ z.v=a.v ∧
      z.face=true ∧ BMove n z.w z.q z.b (z.x+3,z.v-1) := by
  let m := (a.D-d).toNat
  let j := k-m
  have cm : (m:ℤ)=a.D-d := by dsimp [m];omega
  have age : j+m=k := by have h := pay.2; dsimp [j];simp [Belt92.cost] at h;omega
  have pay' : WideBank93 n (j+m) a := age.symm ▸ pay
  obtain ⟨line,credit⟩ := straightTrace93 pay' high face (by omega)
  let z := a.copy (m:ℤ) 0
  have y : z.v=a.v := by simp [z,Belt92.copy]
  have s : z.face=true := by simpa [z,Belt92.copy] using face
  have menu : BMove n z.w z.q z.b (z.x+3,z.v-1) := by
    have move : (z.copy 1 0).b=(z.x+3,z.v-1) := by simp [Belt92.copy,Belt92.b,s,add_assoc]
    have legal : OnBoard n (z.x+3,z.v-1) := by
      have room : z.fit n := credit.1
      dsimp [z,Belt92.copy,Belt92.fit,Belt92.D,OnBoard] at room ⊢
      omega
    exact (beltReplies92 credit.1).2 ⟨legal,Or.inr ⟨1,0,Or.inr (Or.inl ⟨s,rfl,rfl⟩),move.symm⟩⟩
  exact ⟨z,j,age ▸ line,credit,by dsimp [z];clock93,y,s,menu⟩

/-- The hostile horizontal reply at the old last affordable file
can be flipped into reserve ten for variable V, not just V=12. -/
theorem originalWideSeed93 {r V : ℕ} (size : 14≤r) (height : 9≤V ∧ V≤2*r+6) :
    let a := stage92 r V (r-3)
    let c : Belt92 := ⟨2*(r:ℤ)+5,(r:ℤ)+9,(V:ℤ)+1,true⟩
    BMove (4*r+15) a.w a.q a.b c.b ∧ WMove (4*r+15) a.w a.q c.b c.w c.q ∧
    stageLeft92 r V (r-3)=r+V+8 ∧ WideBank93 (4*r+15) (r+V+7) c ∧
    ((r+V+7:ℕ):ℤ)=c.cost+10 ∧ 10≤c.D := by
  dsimp only
  have bn := (stageMenu92 (r:=r) (V:=V) (m:=r-3) height (by omega)
    ((⟨2*(r:ℤ)+5,(r:ℤ)+9,(V:ℤ)+1,true⟩ : Belt92).b)).2 (Or.inl (by clock93))
  refine ⟨bn,?_,?_,?_,?_,?_⟩
  · right
    refine ⟨rfl,by clock93,by clock93,by clock93,(-1,0),by decide,5,by decide,by clock93,?_⟩
    intro j _ _
    clock93
  all_goals clock93

theorem originalHighSeed93 {r : ℕ} (size : 14≤r) :
    let a := stage92 r 12 (r-3)
    let c : Belt92 := ⟨2*(r:ℤ)+5,(r:ℤ)+9,13,true⟩
    BMove (4*r+15) a.w a.q a.b c.b ∧ WMove (4*r+15) a.w a.q c.b c.w c.q ∧
    stageLeft92 r 12 (r-3)=r+20 ∧ WideBank93 (4*r+15) (r+19) c ∧
    ((r+19:ℕ):ℤ)=c.cost+10 ∧ 10≤c.D :=
  originalWideSeed93 size (by omega)

/-- Scale-height stress test from the actual old path, even for
V≈r/2. At the growing separation bound Black can still be on the
one-below-Queen rank at precisely the reserve-ten clock. -/
theorem rootedSlopedHold93 {r V : ℕ} (size : 14≤r) (height : 9≤V ∧ V≤r) :
    let a := stage92 r V (r-3)
    let c : Belt92 := ⟨2*(r:ℤ)+5,(r:ℤ)+9,(V:ℤ)+1,true⟩
    let d : ℤ := max 7 ((V:ℤ)-4)
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (stageTime92 r V (r-3))
      (earlyArm90 (2*r+8)) a ∧
    BMove (4*r+15) a.w a.q a.b c.b ∧ WMove (4*r+15) a.w a.q c.b c.w c.q ∧
    ∃ z, TightTrace93 (4*r+15) (r+V+7) c (d.toNat+V+11) z ∧
      z.D=d ∧ z.v=(V:ℤ)+1 ∧ z.face=true ∧
      BMove (4*r+15) z.w z.q z.b (z.x+3,z.v-1) := by
  dsimp only
  let a := stage92 r V (r-3)
  let c : Belt92 := ⟨2*(r:ℤ)+5,(r:ℤ)+9,(V:ℤ)+1,true⟩
  let d : ℤ := max 7 ((V:ℤ)-4)
  have seed := originalWideSeed93 size (by omega : 9≤V ∧ V≤2*r+6)
  have width : 7≤d ∧ d≤c.D := by
    dsimp [d,c,Belt92.D]
    refine ⟨le_max_left _ _,max_le ?_ ?_⟩ <;> omega
  obtain ⟨z,j,path,_,dist,roof,face,side⟩ := lateralHighAtCut93 (a:=c) (d:=d) seed.2.2.2.1
    (by dsimp [c];omega) rfl width
  have bill := tightBill93 path
  have clock : j=d.toNat+V+11 := by
    have paid := seed.2.2.2.2.1
    change ((r+V+7:ℕ):ℤ)=c.cost+10 at paid
    have shape : z.cost=d+(V:ℤ)+1 := by
      rw [show z.cost=z.D+z.v from rfl,dist,roof]
      dsimp [c]
      omega
    rw [shape] at bill
    have nonneg := width.1
    omega
  exact ⟨stageTrace92 (by omega) (by omega),seed.1,seed.2.1,z,
         clock ▸ path,dist,roof,face,side⟩

/-- Shifting a bottom diagram up does not shift the physical bottom.
Every purported mating check in the real interior still has a reply. -/
theorem virtualBottom93 {n : ℕ} {w q : ℤ×ℤ} {x lift : ℤ}
    (rows : 1≤lift ∧ lift+1<n) (cols : 1≤x ∧ x+1<n)
    (on : OnBoard n q) (nq : q≠(x,lift)) (sep : ¬SolRim20.covers w.1 w.2 x lift)
    (check : Attacked w q (x,lift)) : ∃ f,BMove n w q (x,lift) f := by
  rcases w with ⟨i,h⟩
  rcases q with ⟨u,v⟩
  exact SolRim20.interiorCheckEscape on nq sep (⟨cols.1,cols.2,rows.1,rows.2⟩) check

#print axioms tightBill93
#print axioms tight13atSeven93
#print axioms tight12atSeven93
#print axioms lateralHighAtCut93
#print axioms originalWideSeed93
#print axioms originalHighSeed93
#print axioms rootedSlopedHold93
#print axioms virtualBottom93
end OMA.S_oeis_a225551.SolUpper93
