import L89Face
import L89KingGeom

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
  SolLower69 SolLower71 SolLower72 SolLower84 SolLower85 SolLower87 SolLower88
open private apart41 from L41Rebate
open private adjSub45 from L45Rect
open private subLoc89 stepBox89 interruptBox89 interruptSlack89 from L89MaskClock

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000

local macro "g89k" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,uf71,sideDist42,floors45,
    width45,OnBoard,KAdj,Apart,close57,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

private theorem kingLocalGap89 {l : ℕ} {u b : P45}
    (gap : Apart (loc72 l u) (loc72 l b)) : ¬close57 u b := by
  intro h
  g89k

private theorem centreRoom89 {l : ℕ} (big : 13≤l) :
    (∀ s,0≤uf71 ((l:ℤ)-3) s) ∧ width45 (2*l+1) (uf71 ((l:ℤ)-3)) := by
  constructor
  · intro s;g89k
  · g89k

private theorem microRemount89 {l : ℕ} {b : P45} (mem : b∈micro89) :
    floors45 (2*l+1) (fun s=>uf71 ((l:ℤ)-3) s+2) (loc72 l b) := by
  have h := coreMember89 mem
  intro s
  cases s <;> g89k

def eastFloor89 (l : ℕ) (s : Side42) : ℤ := if s=.north then (l:ℤ)-4 else (l:ℤ)-3

/-- The first east King really needs a distinct reply. A one-layer
shallower North rectangle suffices: North is one clock behind,
while East retains exactly as many physical layers as were paid for. -/
theorem eastRemountClock89 {l k K : ℕ} {Q f : P45}
    (big : 13≤l) (time : 1+(k+1)=K) (lo : -1≤(K:ℤ)-l)
    (limit : 2*((K:ℤ)-l)+1≤(l:ℤ)-3)
    (held : Keep45 (2*l+1) (floors45 (2*l+1) (eastFloor89 l)) Q k (loc72 l (1,0)) f)
    (st : Start (2*l+1) (loc72 l (1,0)) Q f) :
    ¬Win (2*l+1) k (loc72 l (1,0)) Q f := by
  let a : ℤ := (K:ℤ)-l
  have bd : 2≤2*l+1 := by omega
  have sl : ClockSlack88 (2*l+1) k (a-1) (loc72 l (1,0)) f :=
    interruptSlack89 time (by decide : |(1:ℤ)|≤(1:ℤ) ∧ |(0:ℤ)|≤(1:ℤ))
  by_cases last : a= -1
  · apply noLiveNoWin88 bd st
    intro s e
    have v := sl s e
    unfold Eligible42 at e
    omega
  · have enough : -1≤a-1 := by dsimp [a] at *;omega
    have room : width45 (2*l+1) (eastFloor89 l) := by simp [width45,eastFloor89];omega
    have stock (s : Side42) : 2*(a-1)+2≤eastFloor89 l s := by
      dsimp [a]
      cases s <;> simp [eastFloor89] <;> omega
    have face : FaceClock89 (2*l+1) k (eastFloor89 l) (loc72 l (1,0)) := by
      intro s
      cases s <;> simp [eastFloor89,sideDist42,loc72,pt71,diagC69,add45] <;> omega
    exact faceClockCut89 bd enough stock room sl face held st

/-- A productive King segment preserves an active tight face exactly
until the White King falls one global rank behind. Queens are covered
at every node, with the East one-step seat using eastRemountClock89. -/
theorem kingRunClock89 {l K k i : ℕ} {w b : P45}
    (big : 13≤l) (time : i+k=K)
    (lo : -1≤(K:ℤ)-l)
    (limit : 2*((K:ℤ)-l)+1≤(l:ℤ)-3)
    (whereW : |w.1|≤(i:ℤ) ∧ |w.2|≤(i:ℤ))
    (plan : kingPhase89 i w b)
    (st : Start (2*l+1) (loc72 l w) (1,0) (loc72 l b)) :
    ¬Win (2*l+1) k (loc72 l w) (1,0) (loc72 l b) := by
  induction k generalizing i w b with
  | zero => exact fun h=>h.elim
  | succ k ih =>
    intro win
    obtain ⟨U,Q,m,_,all⟩ := win
    have bd : 2≤2*l+1 := by omega
    obtain ⟨nn,room⟩ := centreRoom89 big
    have depth (s : Side42) : 2*((K:ℤ)-l)+1≤uf71 ((l:ℤ)-3) s := limit
    have data := phaseSite89 plan
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove (2*l+1) (loc72 l w) (1,0) (loc72 l b) U (1,0) := Or.inl km
      let u := sub45 (diagC69 l) U
      have translate : loc72 l u=U := addSub61 _ _
      have adj : KAdj w u := by
        have x := adjSub45 (o:=diagC69 l) km.2.2.1
        simpa only [subLoc89] using x
      have box := stepBox89 whereW adj
      have away := apart41 km.2.2.2.2.1 km.2.2.2.2.2
      by_cases tight : tightRank89 (i+1) u
      · have free : ¬close57 u b := kingLocalGap89 (l:=l) (by simpa only [translate] using away)
        obtain ⟨f,r,following⟩ := keepKingPhase89 plan adj free tight
        have use := oldGoodReal89 big (shelfBox89 (phaseSite89 following).1) r
        have rep : BMove (2*l+1) U (1,0) (loc72 l b) (loc72 l f) := by simpa only [translate] using use.1
        obtain ⟨no,tail⟩ := all _ rep
        have post : Start (2*l+1) (loc72 l u) (1,0) (loc72 l f) := by
          simpa only [translate] using stepStart st mv rep no
        have next : ¬Win (2*l+1) k (loc72 l u) (1,0) (loc72 l f) :=
          ih (i:=i+1) (by omega) box following post
        exact next (by simpa only [translate] using tail)
      · have held := shelfKeep89 (k:=k+1) (w:=loc72 l w) big data.1
        obtain ⟨f,rep,new⟩ := keepKing45 held km.2.2.1 km.2.2.2.1 away
        obtain ⟨no,tail⟩ := all f rep
        have sl : ClockSlack88 (2*l+1) k (((K:ℤ)-l)-1) U f := by
          simpa only [translate] using (interruptSlack89 (l:=l) (f:=f) time (interruptBox89 box tight))
        exact afterInterruption88 bd lo depth room sl (new.resolve_left no) (stepStart st mv rep no) tail
    · have eq := qm.1
      subst U
      have mv : WMove (2*l+1) (loc72 l w) (1,0) (loc72 l b) (loc72 l w) Q := Or.inr qm
      rcases data.2 with micro|⟨rfl,rfl,rfl⟩
      · obtain ⟨f,rep,held⟩ := remount45 (k:=k) nn room (microRemount89 micro) (noBQueen84 mv) (apartStart84 st)
        obtain ⟨no,tail⟩ := all f rep
        have sl : ClockSlack88 (2*l+1) k (((K:ℤ)-l)-1) (loc72 l w) f := interruptSlack89 time whereW
        exact afterInterruption88 bd lo depth room sl (held.resolve_left no) (stepStart st mv rep no) tail
      · have nonneg (s : Side42) : 0≤eastFloor89 l s := by cases s <;> simp [eastFloor89] <;> omega
        have width : width45 (2*l+1) (eastFloor89 l) := by simp [width45,eastFloor89];omega
        have reserve : floors45 (2*l+1) (fun s=>eastFloor89 l s+2) (loc72 l (0,2)) := by
          intro s
          cases s <;> simp [eastFloor89,sideDist42,loc72,pt71,diagC69,add45] <;> omega
        obtain ⟨f,rep,held⟩ := remount45 (k:=k) nonneg width reserve (noBQueen84 mv) (apartStart84 st)
        obtain ⟨no,tail⟩ := all f rep
        exact eastRemountClock89 big time lo limit (held.resolve_left no) (stepStart st mv rep no) tail

/-- The complete reached centre (all first Kings and all first
Queens), at the actual extended clock. No new root quantifier. -/
theorem centreClosed89 {l K : ℕ} (big : 13≤l) (low : l≤K)
    (guard : 2*(K:ℤ)+4≤3*(l:ℤ)) :
    ¬Win (2*l+1) K (loc72 l (0,0)) (1,0) (loc72 l (1,2)) := by
  cases K with
  | zero => omega
  | succ k =>
    intro win
    obtain ⟨U,Q,m,_,all⟩ := win
    have st := centreStart89 big
    rcases m with km|qm
    · have eq := km.1
      subst Q
      have mv : WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) U (1,0) := Or.inl km
      let u := sub45 (diagC69 l) U
      have translate : loc72 l u=U := addSub61 _ _
      have adj : KAdj (0,0) u := by simpa only [subLoc89] using adjSub45 (o:=diagC69 l) km.2.2.1
      have away := apart41 km.2.2.2.2.1 km.2.2.2.2.2
      have gap : ¬close57 u (1,2) := kingLocalGap89 (l:=l) (by simpa only [translate] using away)
      obtain ⟨f,r,next⟩ := initialKingSeat89 adj gap
      have rp := oldGoodReal89 big (shelfBox89 (phaseSite89 next).1) r
      have rep : BMove (2*l+1) U (1,0) (loc72 l (1,2)) (loc72 l f) := by simpa only [translate] using rp.1
      obtain ⟨no,tail⟩ := all _ rep
      have box := stepBox89 (i:=0) (w:=(0,0)) (by decide) adj
      have post : Start (2*l+1) (loc72 l u) (1,0) (loc72 l f) := by
        simpa only [translate] using stepStart st mv rep no
      have dead := kingRunClock89 (K:=k+1) (i:=1) (k:=k) big (by omega) (by omega) (by omega) box next post
      exact dead (by simpa only [translate] using tail)
    · have eq := qm.1
      subst U
      have mv : WMove (2*l+1) (loc72 l (0,0)) (1,0) (loc72 l (1,2)) (loc72 l (0,0)) Q := Or.inr qm
      have emptyBook : Bill68 (uf71 ((l:ℤ)-3)) (uf71 ((l:ℤ)-3)) (uf71 0) 0 0 := by
        simp [Bill68,total68,uf71]
      obtain ⟨f,r,cont⟩ := centreEveryQueen89 (l:=l) (k:=k) (j:=l) big (by omega) (by omega) st emptyBook Q mv
      obtain ⟨no,tail⟩ := all f r
      exact cont.resolve_left no tail

theorem realCentreCut89 {l K T : ℕ} (big : 13≤l) (spent : T=l+K)
    (low : l≤K) (guard : 2*(T:ℤ)+4≤5*(l:ℤ)) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) l 0
      ((l:ℤ),(l:ℤ)) (1,0) (loc72 l deepB85) ∧
    ¬Win (2*l+1) K (loc72 l (0,0)) (1,0) (loc72 l (1,2)) :=
  ⟨diagRealCross89 (by omega),centreClosed89 big low (by omega)⟩

theorem centre26589 :
    RootLine38 265 (0,0) (1,0) (orig38 132) 132 0 (132,132) (1,0) (133,134) ∧
    ¬Win 265 196 (132,132) (1,0) (133,134) :=
  realCentreCut89 (l:=132) (K:=196) (T:=328) (by decide) rfl (by decide) (by decide)

#print axioms eastRemountClock89
#print axioms kingRunClock89
#print axioms realCentreCut89
#print axioms centre26589
end OMA.S_oeis_a225551.SolLower89
