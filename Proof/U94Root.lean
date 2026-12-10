import U91West
import U94Ingress
import U93Clock

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun Shared SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

private theorem join94 {n i j : ℕ} {a b c : Arm90}
    (p : WestTrace91 n i a b) (q : WestTrace91 n j b c) :
    WestTrace91 n (i+j) a c := by
  induction p with
  | nil _ => simpa using q
  | step h w _ ih =>
    simpa only [Nat.succ_add] using WestTrace91.step h w (ih q)

def rampCross94 (a : Arm90) (d : ℤ) : Arm90 :=
    {a with i:=a.i+1,h:=a.h+d,south:=!a.south}

def raise94 (r V j : ℕ) : Arm90 :=
    ⟨4+(j:ℤ),4+(min j (V-2):ℕ),2*(r:ℤ)+11,2*(r:ℤ)+10,decide (j%2=1)⟩

def copies94 (m : ℕ) (a : Arm90) : Arm90 :=
    if a.south then a.copy (m:ℤ) 0 else a.copy 0 (m:ℤ)

def ready94 (r V : ℕ) : Arm90 :=
    ⟨2*(r:ℤ)+5,(V:ℤ)+2,2*(r:ℤ)+7,(V:ℤ)+1,true⟩

local macro "prefix94" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.q,Arm90.b,Arm90.copy,earlyArm90,rampCross94,
    raise94,copies94,ready94,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

private theorem crossRaised94 {n : ℕ} {a : Arm90} {d : ℤ}
    (delta : 0≤d ∧ d≤1) (files : a.i+5≤a.u) (pieces : 3≤a.u ∧ a.u<n ∧ 3≤a.v ∧ a.v<n)
    (on : OnBoard n (a.i+1,a.h+d)) :
    WestTrace91 n 1 a (rampCross94 a d) := by
  rcases a with ⟨i,h,u,v,s⟩
  cases s
  all_goals
    apply WestTrace91.step _ _ (WestTrace91.nil _)
    · exact ⟨by prefix94,by prefix94,by prefix94,by prefix94,
        Or.inr (centre_not_attacked (by prefix94))⟩
    · left
      exact ⟨rfl,on,by prefix94,by prefix94,by prefix94,by prefix94⟩

private theorem copyOne94 {n : ℕ} {a : Arm90}
    (pieces : 4≤a.u ∧ a.u<n ∧ 4≤a.v ∧ a.v<n)
    (safe : a.i+5≤a.u ∨ a.v+1≤a.h) :
    WestTrace91 n 1 a (copies94 1 a) := by
  rcases a with ⟨i,h,u,v,s⟩
  cases s
  · apply WestTrace91.step _ _ (WestTrace91.nil _)
    · exact ⟨by prefix94,by prefix94,by prefix94,by prefix94,
        Or.inr (centre_not_attacked (by prefix94))⟩
    · right
      exact ⟨rfl,by prefix94,by prefix94,by prefix94,
        (0,-1),by decide,1,by decide,by prefix94,by intro j lo hi;omega⟩
  · apply WestTrace91.step _ _ (WestTrace91.nil _)
    · exact ⟨by prefix94,by prefix94,by prefix94,by prefix94,
        Or.inr (centre_not_attacked (by prefix94))⟩
    · right
      exact ⟨rfl,by prefix94,by prefix94,by prefix94,
        (-1,0),by decide,1,by decide,by prefix94,by intro j lo hi;omega⟩

private theorem copyRun94 {n m : ℕ} {a : Arm90}
    (pieces : 4≤(copies94 m a).u ∧ a.u<n ∧ 4≤(copies94 m a).v ∧ a.v<n)
    (safe : a.i+5≤(copies94 m a).u ∨ a.v+1≤a.h) :
    WestTrace91 n m a (copies94 m a) := by
  induction m generalizing a with
  | zero =>
    have eq : copies94 0 a=a := by rcases a with ⟨i,h,u,v,s⟩; cases s <;> simp [copies94,Arm90.copy]
    rw [eq]
    exact WestTrace91.nil _
  | succ m ih =>
    let c := copies94 1 a
    have joined : copies94 m c=copies94 (m+1) a := by
      rcases a with ⟨i,h,u,v,s⟩
      cases s <;> dsimp [c,copies94,Arm90.copy] <;> congr 1 <;> omega
    have p : 4≤a.u ∧ a.u<n ∧ 4≤a.v ∧ a.v<n := by
      rcases a with ⟨i,h,u,v,s⟩; cases s <;> prefix94
    have q : a.i+5≤a.u ∨ a.v+1≤a.h := by
      rcases a with ⟨i,h,u,v,s⟩; cases s <;> prefix94
    have last : 4≤(copies94 m c).u ∧ c.u<n ∧ 4≤(copies94 m c).v ∧ c.v<n := by
      rw [joined]
      rcases a with ⟨i,h,u,v,s⟩; cases s <;> dsimp [c] <;> prefix94
    have clear : c.i+5≤(copies94 m c).u ∨ c.v+1≤c.h := by
      rw [joined]
      rcases a with ⟨i,h,u,v,s⟩; cases s <;> dsimp [c] <;> prefix94
    have zz := join94 (copyOne94 p q) (ih last clear)
    change WestTrace91 n (1+m) a (copies94 m c) at zz
    rw [joined,Nat.add_comm 1] at zz
    exact zz

private theorem raiseRun94 {r V j : ℕ} (_band : 3*V+10≤2*r) (bound : j≤2*r) :
    WestTrace91 (4*r+15) j (earlyArm90 (2*r+8)) (raise94 r V j) := by
  induction j with
  | zero =>
    have eq : raise94 r V 0=earlyArm90 (2*r+8) := by
      simp [raise94,earlyArm90]
      omega
    rw [eq]
    exact WestTrace91.nil _
  | succ j ih =>
    let d : ℤ := (min (j+1) (V-2):ℕ)-(min j (V-2):ℕ)
    have delta : 0≤d ∧ d≤1 := by dsimp [d];omega
    have a : raise94 r V (j+1)=rampCross94 (raise94 r V j) d := by
      simp [raise94,rampCross94,d]
      by_cases p : j%2=1 <;> by_cases q : (j+1)%2=1 <;>
        simp [p,q] <;> omega
    have last : WestTrace91 (4*r+15) 1 (raise94 r V j) (raise94 r V (j+1)) := by
      rw [a]
      exact crossRaised94 delta (by prefix94) (by prefix94) (by dsimp [d];prefix94)
    exact join94 (ih (by omega)) last

def raisedSeat94 (r V m : ℕ) : Arm90 :=
    ⟨2*(r:ℤ)+5,(V:ℤ)+2,2*(r:ℤ)+11-m,(V:ℤ)+1,true⟩

/-- The legal shared prefix and its budget at any of the first four copies. -/
theorem raisedPrelude94 {r V m : ℕ} (high : 9≤V) (band : 3*V+10≤2*r) (hm : m≤4) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (stageTime92 r V m) a (raisedSeat94 r V m) ∧
    upperT90 n=5+stageTime92 r V m+stageLeft92 r V m := by
  dsimp only
  let n := 4*r+15
  let j := 2*r+9-V
  let b : Arm90 := ⟨2*(r:ℤ)+4,(V:ℤ)+2,2*(r:ℤ)+11,2*(r:ℤ)+10,false⟩
  let next : Arm90 := ⟨b.i,b.h,b.u,(V:ℤ)+1,false⟩
  let cross : Arm90 := rampCross94 next 0
  have bEq : raise94 r V (2*r)=b := by
    simp [raise94,b,min_eq_right (show V-2≤2*r by omega)]
    omega
  have stage1 : WestTrace91 n (2*r) (earlyArm90 (2*r+8)) b := by
    simpa only [bEq] using (raiseRun94 band (j:=2*r) (by omega))
  have nextEq : copies94 j b=next := by
    dsimp [next,b,j]
    prefix94
  have stage2 : WestTrace91 n j b next := by
    rw [←nextEq]
    exact copyRun94 (by rw [nextEq];dsimp [b,next,n];prefix94)
      (by rw [nextEq];dsimp [b,next,n];prefix94)
  have stage3 : WestTrace91 n 1 next cross :=
    crossRaised94 (by decide) (by dsimp [b,next,n];prefix94)
      (by dsimp [b,next,n];prefix94) (by dsimp [b,next,n];prefix94)
  have finish : copies94 m cross=raisedSeat94 r V m := by
    dsimp [cross,b,next]
    simp [copies94,rampCross94,raisedSeat94,Arm90.copy] <;> omega
  have stage4 : WestTrace91 n m cross (raisedSeat94 r V m) := by
    rw [←finish]
    exact copyRun94 (by rw [finish];dsimp [cross,b,next,n];simp [raisedSeat94,rampCross94];omega)
      (by rw [finish];dsimp [cross,b,next,n];simp [raisedSeat94,rampCross94] <;> omega)
  have complete := join94 (join94 (join94 stage1 stage2) stage3) stage4
  have count : 2*r+j+1+m=stageTime92 r V m := by dsimp [j,stageTime92];omega
  rw [count] at complete
  have clock : upperT90 n=5+stageTime92 r V m+stageLeft92 r V m := by
    simp [upperT90,n,stageTime92,stageLeft92]
    omega
  have p := actualArmPrefix90 (n:=n) (t:=2*r+8) (by omega) (by dsimp [n];omega)
  exact ⟨p.1,p.2,complete,clock⟩

/-- Black's three replies are covered already after the second
horizontal copy, two White moves before the centered formation. -/
theorem raisedFlankActual94 {r V m : ℕ} (high : 9≤V) (band : 3*V+10≤2*r)
    (before : 2≤m ∧ m≤4) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let z := raisedSeat94 r V m
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (stageTime92 r V m) a z ∧
    upperT90 n=5+stageTime92 r V m+stageLeft92 r V m ∧
    After n (stageLeft92 r V m) z.w z.q z.b := by
  dsimp only
  have pre := raisedPrelude94 high band before.2
  let x : ℤ := 2*(r:ℤ)+9-m
  have coe : ((3*(V:ℤ)+1).toNat:ℤ)=3*(V:ℤ)+1 := by omega
  have room : wide94 (4*r+15) (3*(V:ℤ)+1).toNat (margin94+1) (x,(V:ℤ)) := by
    simp [wide94,margin94,x,coe]
    omega
  have a := flankGuide94 (k:=stageLeft92 r V m) (l:=(m:ℤ)-4)
    (by omega) (by omega) (by simp [stageLeft92];omega) room
  have eqW : x+((m:ℤ)-4)=2*(r:ℤ)+5 := by dsimp [x];omega
  have eqQ : x+2=2*(r:ℤ)+11-m := by dsimp [x];omega
  have eqB : 2*(r:ℤ)+11-m-2=x := by dsimp [x];omega
  exact ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2,by
    simpa [raisedSeat94,Arm90.w,Arm90.q,Arm90.b,eqW,eqQ,eqB] using a⟩

/-- Two height-increasing tasks (advancing and gaining royal altitude)
are paid once, on the very same east-going king turns. The final
formation uses the first four, not the old whole run of west copies. -/
theorem raisedActual94 {r V : ℕ} (high : 9≤V) (band : 3*V+10≤2*r) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let z := ready94 r V
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+14-V) a z ∧
    upperT90 n=(4*r+19-V)+(2*r+V+1) ∧
    After n (2*r+V+1) z.w z.q z.b := by
  dsimp only
  have q := raisedFlankActual94 high band (m:=4) (by decide)
  have z : raisedSeat94 r V 4=ready94 r V := by simp [raisedSeat94,ready94] <;> omega
  have j : stageTime92 r V 4=4*r+14-V := by simp [stageTime92] <;> omega
  have k : stageLeft92 r V 4=2*r+V+1 := by simp [stageLeft92] <;> omega
  have j' : 5+(4*r+14-V)=4*r+19-V := by omega
  rw [z,j,k] at q
  exact ⟨q.1,q.2.1,q.2.2.1,by simpa [←Nat.add_assoc,j'] using q.2.2.2.1,q.2.2.2.2⟩

#print axioms raisedPrelude94
#print axioms raisedFlankActual94
#print axioms raisedActual94
end OMA.S_oeis_a225551.SolUpper94
