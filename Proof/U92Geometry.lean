import U91Early

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun Shared SolLower45 SolLower90 SolUpper91
open private pairPlayed90 xPlayed90 yPlayed90 from L90Jam

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000

def roof11Station92 : Station91 := ⟨4,7,11,false,⟨-14,19,12⟩,27⟩
def stations92 : List Station91 := roof11Station92::stations91
def lowStation92 : Station91 := ⟨3,6,8,false,⟨-7,11,8⟩,17⟩

/-- Optimistic White turns to the old, unreflected South receiver,
then its certified cost. Each preparation turn moves only one piece. -/
def southCost92 (a : Arm90) (s : Station91) (j : ℤ) : ℤ :=
  max (a.u-(j+s.gap)) (a.v-s.roof) + max |a.i-j| |a.h-s.h| + s.ticks

def westCost92 (a : Arm90) (y : ℤ) : ℤ :=
  max (a.u-3) (a.v-(y+6)) + max |a.i-5| |a.h-y| + max 7 (y+1)

theorem stationToll92 {s : Station91} (mem : s∈stations92) :
    15≤s.gap+(s.ticks:ℤ)-s.roof := by
  simp only [stations92,stations91,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem southFloor92 {a : Arm90} {s : Station91} {j : ℤ}
    (mem : s∈stations92) (monotone : j+s.gap≤a.u) :
    a.v+a.i-a.u+15≤southCost92 a s j := by
  have queen := le_max_right (a.u-(j+s.gap)) (a.v-s.roof)
  have king := (le_abs_self (a.i-j)).trans (le_max_left |a.i-j| |a.h-s.h|)
  have toll := stationToll92 mem
  unfold southCost92
  omega

theorem westFloor92 (a : Arm90) (y : ℤ) : a.u+a.i-1≤westCost92 a y := by
  have queen := le_max_left (a.u-3) (a.v-(y+6))
  have king := (le_abs_self (a.i-5)).trans (le_max_left |a.i-5| |a.h-y|)
  have rail := le_max_left (7:ℤ) (y+1)
  unfold westCost92
  omega

def stage92 (r V m : ℕ) : Arm90 := ⟨2*(r:ℤ)+5,4,2*(r:ℤ)+11-m,(V:ℤ)+1,true⟩
def stageTime92 (r V m : ℕ) : ℕ := 4*r+10-V+m
def stageLeft92 (r V m : ℕ) : ℕ := 2*r+5+V-m

local macro "shape92" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.q,Arm90.b,Arm90.cross,Arm90.copy,Arm90.fit,
    upperBoard90,upperT90,earlyArm90,stage92,stageTime92,stageLeft92,OnBoard,Dock90,
    Prod.ext_iff,KAdj,abs_le] at * <;> omega))

theorem stageClock92 {r V m : ℕ} (size : 9≤V ∧ V≤2*r+6) (width : m≤2*r+8) :
    upperT90 (4*r+15)-5=stageTime92 r V m+stageLeft92 r V m ∧
    (stageLeft92 r V m:ℤ)=(stage92 r V m).u+(stage92 r V m).v-7 := by
  simp [upperT90,stageTime92,stageLeft92,stage92] <;> omega

theorem stageTrace92 {r V m : ℕ} (size : 9≤V ∧ V≤2*r+6) (width : m≤2*r+8) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (stageTime92 r V m)
      (earlyArm90 (2*r+8)) (stage92 r V m) := by
  let a := earlyArm90 (2*r+8)
  let b : Arm90 := {a with i:=a.i+2*(r:ℤ)}
  let j : ℕ := 2*r+9-V
  let c := b.copy 0 (j:ℤ)
  let x := c.cross
  let y := x.copy (m:ℤ) 0
  have p : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (2*r) a b :=
    pairPlayed90 (by dsimp [a];shape92) (by omega) (by dsimp [a];shape92)
      (by dsimp [a];shape92) (by dsimp [a];shape92)
  have q : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) j b c :=
    yPlayed90 (by dsimp [b,a];shape92) rfl (by dsimp [b,a];shape92) (by dsimp [j,b,a];shape92)
  have cp : c=⟨2*(r:ℤ)+4,4,2*(r:ℤ)+11,(V:ℤ)+1,false⟩ := by dsimp [c,b,a,j];shape92
  have cf : c.fit (4*r+15) := by rw [cp];shape92
  have noC : ¬Dock90 (2*(r:ℤ)+6) 3 (V:ℤ) c := by rw [cp];shape92
  obtain ⟨wm,xf⟩ := kingOnCross90 cf (by rw [cp];shape92)
  have goX : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) 1 c x :=
    .step noC ((armedReplies90 cf).2 (Or.inl rfl)) wm (Or.inl rfl) (.nil _)
  have xp : x=⟨2*(r:ℤ)+5,4,2*(r:ℤ)+11,(V:ℤ)+1,true⟩ := by dsimp [x];rw [cp];shape92
  have goY : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) m x y :=
    xPlayed90 xf (by rw [xp]) (by rw [xp];shape92) (by rw [xp];shape92)
  have yy : y=stage92 r V m := by dsimp [y];rw [xp];shape92
  have elapsed : 2*r+j+1+m=stageTime92 r V m := by dsimp [j,stageTime92];omega
  have all := appendPlayed90 (appendPlayed90 (appendPlayed90 p q) goX) goY
  simpa only [yy,elapsed] using all

/-- Every point of the original horizontal segment strictly before the
crossing still has an *optimistically* affordable old South station. -/
theorem horizontalBefore92 {r V m : ℕ} (large : 4≤r) (size : 9≤V ∧ V≤2*r+6)
    (pre : m≤r-3) :
    ∃ s∈stations92, ∃ j,Room91 (4*r+15) j s.hull ∧ j+s.gap=(stage92 r V m).u ∧
      southCost92 (stage92 r V m) s j ≤ (stageLeft92 r V m:ℤ) := by
  let j := (stage92 r V m).u-6
  refine ⟨lowStation92,by decide,j,?_,?_,?_⟩
  · simp [j,lowStation92,Room91,stage92];omega
  · simp [j,lowStation92]
  · have hm : (stage92 r V m).i-j=m := by simp [stage92,j];omega
    have queen : (stage92 r V m).u-(j+lowStation92.gap)=0 := by simp [j,lowStation92]
    have high : (stage92 r V m).v-lowStation92.roof=(V:ℤ)+1-8 := rfl
    have king : |(stage92 r V m).h-lowStation92.h|=(1:ℤ) := by simp [stage92,lowStation92]
    have hy : max (0:ℤ) ((V:ℤ)+1-8)=(V:ℤ)+1-8 := by omega
    have read := (stageClock92 size (by omega : m≤2*r+8)).2
    simp only [southCost92,queen,high,hy,hm,abs_of_nonneg (by omega : (0:ℤ)≤m),king]
    change (V:ℤ)+1-8+max (m:ℤ) 1+17≤(stageLeft92 r V m:ℤ)
    simp only [stage92] at read
    by_cases h : (1:ℤ)≤m
    · rw [max_eq_left h]
      omega
    · rw [max_eq_right (by omega : (m:ℤ)≤1)]
      omega

/-- At the very next horizontal square no translated old South
station or old West band is affordable even under the optimistic bill. -/
theorem horizontalMiss92 {r V : ℕ} (large : 4≤r) (size : 9≤V ∧ V≤2*r+6) :
    let a := stage92 r V (r-2)
    let k := stageLeft92 r V (r-2)
    a.u=(r:ℤ)+13 ∧ (k:ℤ)+1=a.v+a.i-a.u+15 ∧
      (∀ s∈stations92, ∀ j, j+s.gap≤a.u → (k:ℤ)<southCost92 a s j) ∧
      (∀ y,(k:ℤ)<westCost92 a y) := by
  dsimp only
  have read := (stageClock92 size (by omega : r-2≤2*r+8)).2
  have eq : (stageLeft92 r V (r-2):ℤ)+1 =
      (stage92 r V (r-2)).v+(stage92 r V (r-2)).i-(stage92 r V (r-2)).u+15 := by shape92
  refine ⟨by shape92,eq,?_,?_⟩
  · intro s ms j ok
    have h := southFloor92 ms ok
    omega
  · intro y
    have poor : (stageLeft92 r V (r-2):ℤ) < (stage92 r V (r-2)).u+(stage92 r V (r-2)).i-1 := by shape92
    exact poor.trans_le (westFloor92 (stage92 r V (r-2)) y)

#print axioms stageClock92
#print axioms stageTrace92
#print axioms horizontalBefore92
#print axioms horizontalMiss92
end OMA.S_oeis_a225551.SolUpper92
