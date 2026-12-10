import L90RootedArm

namespace OMA.S_oeis_a225551.SolLower90
open KnightRun Shared SolLower42 SolLower45 SolLower88

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2850000

/- Played paths of the PARTICULAR escort policy, not all White play. -/
inductive PlayedEscort90 (n : ℕ) (I U V : ℤ) : ℕ → Arm90 → Arm90 → Prop where
  | nil (a) : PlayedEscort90 n I U V 0 a a
  | step {m a c z} : ¬Dock90 I U V a →
      BMove n a.w a.q a.b c.b → WMove n a.w a.q c.b c.w c.q →
      (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) →
      PlayedEscort90 n I U V m c z → PlayedEscort90 n I U V (m+1) a z

theorem appendPlayed90 {n r s : ℕ} {I U V : ℤ} {a b c : Arm90}
    (p : PlayedEscort90 n I U V r a b) (q : PlayedEscort90 n I U V s b c) :
    PlayedEscort90 n I U V (r+s) a c := by
  induction p with
  | nil _ => simpa using q
  | @step m a z b no black white sel prior ih =>
    rw [show m+1+s=m+s+1 by omega]
    exact .step no black white sel (ih q)

private theorem pairPlayed90 {n r : ℕ} {I U V : ℤ} {a : Arm90}
    (fit : a.fit n) (iroom : I<n) (horizontal : a.i+2*(r:ℤ)≤I) (u : U<a.u) (v : V<a.v) :
    PlayedEscort90 n I U V (2*r) a {a with i:=a.i+2*(r:ℤ)} := by
  induction r generalizing a with
  | zero => simpa using PlayedEscort90.nil (n:=n) (I:=I) (U:=U) (V:=V) a
  | succ r ih =>
    have no : ¬Dock90 I U V a := by simp [Dock90];omega
    have fit1 := (kingOnCross90 fit (by omega : a.i+1<n)).2
    have no1 : ¬Dock90 I U V a.cross := by simp [Dock90,Arm90.cross];omega
    have fit2 := (kingOnCross90 fit1 (by simp [Arm90.cross];omega : a.cross.i+1<n)).2
    have part : PlayedEscort90 n I U V (2*r) a.cross.cross
      {a.cross.cross with i:=a.cross.cross.i+2*(r:ℤ)} :=
      ih fit2 (by simp [Arm90.cross];omega) u v
    have next := PlayedEscort90.step no1 ((armedReplies90 fit1).2 (Or.inl rfl))
      (kingOnCross90 fit1 (by simp [Arm90.cross];omega)).1 (Or.inl rfl) part
    have both := PlayedEscort90.step no ((armedReplies90 fit).2 (Or.inl rfl))
      (kingOnCross90 fit (by omega)).1 (Or.inl rfl) next
    rw [show 2*(r+1)=2*r+1+1 by omega]
    have eq : {a.cross.cross with i:=a.cross.cross.i+2*(r:ℤ)} =
        {a with i:=a.i+2*((r+1:ℕ):ℤ)} := by
      rcases a with ⟨i,h,x,y,t⟩
      cases t <;> simp [Arm90.cross] <;> omega
    simpa only [eq] using both

private theorem xPlayed90 {n r : ℕ} {I U V : ℤ} {a : Arm90}
    (fit : a.fit n) (south : a.south=true) (guard : a.i<I ∧ 3≤U ∧ a.h+5≤V ∧ V<a.v)
    (inset : U+(r:ℤ)≤a.u) :
    PlayedEscort90 n I U V r a (a.copy (r:ℤ) 0) := by
  induction r generalizing a with
  | zero =>
    have eq : a.copy 0 0=a := by rcases a with ⟨i,h,x,y,t⟩;simp [Arm90.copy]
    simpa only [Nat.cast_zero,eq] using PlayedEscort90.nil (n:=n) (I:=I) (U:=U) (V:=V) a
  | succ r ih =>
    have reuse : Back90 a 1 0 := Or.inr (Or.inl ⟨south,rfl,rfl⟩)
    have u : 4≤a.u := by omega
    have v : a.h+6≤a.v := by omega
    have no : ¬Dock90 I U V a := by simp [Dock90];omega
    obtain ⟨wm,geo⟩ := queenOnBack90 fit reuse u v
    have rest : PlayedEscort90 n I U V r (a.copy 1 0) ((a.copy 1 0).copy (r:ℤ) 0) :=
      ih geo south (by simpa [Arm90.copy]) (by simp [Arm90.copy];omega)
    have same : (a.copy 1 0).copy (r:ℤ) 0=a.copy ((r+1:ℕ):ℤ) 0 := by
      simp [Arm90.copy]
      omega
    simpa only [same] using PlayedEscort90.step no ((armedReplies90 fit).2 (Or.inr ⟨1,0,reuse,rfl⟩))
      wm (Or.inr ⟨1,0,reuse,rfl⟩) rest

private theorem yPlayed90 {n r : ℕ} {I U V : ℤ} {a : Arm90}
    (fit : a.fit n) (south : a.south=false) (guard : a.i<I ∧ 3≤U ∧ U<a.u ∧ a.h+5≤V)
    (inset : V+(r:ℤ)≤a.v) :
    PlayedEscort90 n I U V r a (a.copy 0 (r:ℤ)) := by
  induction r generalizing a with
  | zero =>
    have eq : a.copy 0 0=a := by rcases a with ⟨i,h,x,y,t⟩;simp [Arm90.copy]
    simpa only [Nat.cast_zero,eq] using PlayedEscort90.nil (n:=n) (I:=I) (U:=U) (V:=V) a
  | succ r ih =>
    have reuse : Back90 a 0 1 := Or.inr (Or.inr ⟨south,rfl,rfl⟩)
    have u : 4≤a.u := by omega
    have v : a.h+6≤a.v := by omega
    have no : ¬Dock90 I U V a := by simp [Dock90];omega
    obtain ⟨wm,geo⟩ := queenOnBack90 fit reuse u v
    have rest : PlayedEscort90 n I U V r (a.copy 0 1) ((a.copy 0 1).copy 0 (r:ℤ)) :=
      ih geo south (by simpa [Arm90.copy]) (by simp [Arm90.copy];omega)
    have same : (a.copy 0 1).copy 0 (r:ℤ)=a.copy 0 ((r+1:ℕ):ℤ) := by
      simp [Arm90.copy]
      omega
    simpa only [same] using PlayedEscort90.step no ((armedReplies90 fit).2 (Or.inr ⟨0,1,reuse,rfl⟩))
      wm (Or.inr ⟨0,1,reuse,rfl⟩) rest

def lateWest90 (r : ℕ) : Arm90 := ⟨2*(r:ℤ)+5,4,3,10,true⟩
def beforeJam90 (r : ℕ) : Arm90 := ⟨2*(r:ℤ)+4,4,2*(r:ℤ)+11,10,false⟩

local macro "jam90" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.q,Arm90.b,Arm90.cross,Arm90.copy,Arm90.fit,upperBoard90,upperT90,
    earlyArm90,lateWest90,beforeJam90,OnBoard,Dock90,Prod.ext_iff,KAdj,abs_le,DefenseLine,
    Eligible42,sideDist42] at * <;> omega))

theorem earlyRoofPath90 {r : ℕ} {V : ℤ} (big : 2≤r) (height : 9≤V ∧ V≤10) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 V (4*r) (earlyArm90 (2*r+8)) (beforeJam90 r) := by
  let a := earlyArm90 (2*r+8)
  let b : Arm90 := {a with i:=a.i+2*(r:ℤ)}
  have p : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 V (2*r) a b :=
    pairPlayed90 (by dsimp [a];jam90) (by omega) (by dsimp [a];jam90)
      (by dsimp [a];jam90) (by dsimp [a];jam90)
  have q : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 V (2*r) b (b.copy 0 ((2*r:ℕ):ℤ)) :=
    yPlayed90 (by dsimp [b,a];jam90) (by rfl) (by dsimp [b,a];jam90) (by dsimp [b,a];jam90)
  have last : b.copy 0 ((2*r:ℕ):ℤ)=beforeJam90 r := by dsimp [b,a];jam90
  simpa only [last,show 2*r+2*r=4*r by omega] using appendPlayed90 p q

theorem earlyJamPath90 {r : ℕ} (big : 2≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 9 (4*r) (earlyArm90 (2*r+8)) (beforeJam90 r) :=
  earlyRoofPath90 big (by decide)

/-- On a real adversarial line of this *upper* steering policy, the
king-file allowance is largely spent before Black retreats on the
other axis. Black then reaches the West wall while White is too far.
This does not give Black a defence against other White policies. -/
theorem lateWestPath90 {r : ℕ} (big : 2≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 9 (6*r+9) (earlyArm90 (2*r+8)) (lateWest90 r) := by
  let b := beforeJam90 r
  have fit : b.fit (4*r+15) := by dsimp [b];jam90
  have no : ¬Dock90 (2*(r:ℤ)+6) 3 9 b := by dsimp [b];jam90
  obtain ⟨mv,geo⟩ := kingOnCross90 fit (by dsimp [b];jam90)
  have rest : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 9 (2*r+8)
    b.cross (b.cross.copy (((2*r+8:ℕ):ℤ)) 0) :=
    xPlayed90 geo rfl (by dsimp [b];jam90) (by dsimp [b];jam90)
  have tail := PlayedEscort90.step no ((armedReplies90 fit).2 (Or.inl rfl))
    mv (Or.inl rfl) rest
  have last : b.cross.copy (((2*r+8:ℕ):ℤ)) 0=lateWest90 r := by dsimp [b];jam90
  simpa only [last,show 4*r+(2*r+8+1)=6*r+9 by omega] using appendPlayed90 (earlyJamPath90 big) tail

theorem lateWestDead90 {r : ℕ} (big : 2≤r) :
    upperT90 (4*r+15)-5=(6*r+9)+6 ∧
    BMove (4*r+15) (lateWest90 r).w (lateWest90 r).q (lateWest90 r).b (0,9) ∧
    ¬Win (4*r+15) 6 (lateWest90 r).w (lateWest90 r).q (0,9) := by
  have fit : (lateWest90 r).fit (4*r+15) := by jam90
  have wall : BMove (4*r+15) (lateWest90 r).w (lateWest90 r).q (lateWest90 r).b (0,9) :=
    (armedReplies90 fit).2 (Or.inr ⟨1,0,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),rfl⟩)
  have st : Start (4*r+15) (lateWest90 r).w (lateWest90 r).q (0,9) := by
    refine ⟨by jam90,by jam90,by jam90,by jam90,by jam90,by jam90,by jam90,centre_not_attacked (by jam90)⟩
  refine ⟨by jam90,wall,noLiveNoWin88 (by omega) st ?_⟩
  intro s bad
  cases s <;> jam90

#print axioms earlyRoofPath90
#print axioms earlyJamPath90
#print axioms lateWestPath90
#print axioms lateWestDead90
end OMA.S_oeis_a225551.SolLower90
