import U111Use

namespace OMA.S_oeis_a225551.SolUpper111
open KnightRun SolUpper98 SolUpper100 SolUpper103 SolUpper109 SolUpper110
open EdgeBridge (neighbor_ok near)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000

inductive Side111 | north | west | mirroredWest
deriving DecidableEq

def sideVec111 (a : Side111) (p : P) : P :=
  match a with
  | .north => p
  | .west => (p.2,p.1)
  | .mirroredWest => (-p.2,p.1)

structure SideReply111 where
  d : P
  side : Side111
  i : ℕ

structure ThirdRow111 where
  lag : ℤ
  cut : ℕ
  dest : P
  bs : List SideReply111

def waitThird111 (r : ThirdRow111) : P := (r.lag,4)
def optionsThird111 (r : ThirdRow111) : List P :=
  menu110 1 1 (waitThird111 r) r.dest zero110

def branchThird111 (r : ThirdRow111) (d : P) (b : SideReply111) : Bool :=
  let s := (axisRows111 b.i).r
  decide (b.d=d ∧ b.i<NAxis111 ∧ d≠r.dest ∧
    s.w=sideVec111 b.side (minus110 (waitThird111 r) d) ∧
    s.q=sideVec111 b.side (minus110 r.dest d) ∧
    (if b.side=.north then 1+2*d.2+(s.rank:ℤ)≤12
     else 1+2*d.1+(s.rank:ℤ)≤2*(r.cut:ℤ)))

def checkThird111 (r : ThirdRow111) : Bool :=
  fit110 (-3) 3 r.dest &&
  decide (r.cut=8 → r.dest=(-3,3)) &&
  geomWhite110 (waitThird111 r) (r.cut,3) zero110 (waitThird111 r) r.dest &&
  (! (optionsThird111 r).isEmpty) &&
  (optionsThird111 r).all (fun d => r.bs.any (branchThird111 r d))

theorem checkedThird111 {t : ℕ} (big : 38≤t) {x i : ℤ} (r : ThirdRow111)
    (id : i-x=r.lag) (near : |i-x|≤1)
    (left : 8≤x) (dist : (r.cut:ℤ)≤(t:ℤ)+1-x)
    (fixed : r.cut=8 ∨ (r.cut:ℤ)=(t:ℤ)+1-x)
    (ok : checkThird111 r=true) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-5) := by
  let n := board98 t
  let y : ℤ := (t:ℤ)-5
  let k : ℕ := 2*t-5
  have nb : (n:ℤ)=2*(t:ℤ)-1 := by simp [n,board98];omega
  have cash : 2*t-4=k+1 := by dsimp [k];omega
  have size : 75≤n := by omega
  have u0 : 0≤i ∧ i<n := by simp [abs_le] at near;omega
  simp only [checkThird111,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨guard,wide⟩,geom⟩,live⟩,all⟩
  have fd := of_decide_eq_true guard
  have align : shift110 x y (waitThird111 r)=(i,(t:ℤ)-1) := by
    simp [waitThird111,shift110,y,Prod.ext_iff];omega
  have kingOn : OnBoard n (shift110 x y (waitThird111 r)) := by rw [align];simp [OnBoard];omega
  have newOn : OnBoard n (shift110 x y r.dest) := by simp [OnBoard,shift110,y];omega
  have b0 : shift110 x y zero110=(x,y) := by simp [shift110,zero110]
  have mv : WMove n (shift110 x y (waitThird111 r)) ((t:ℤ)+1,(t:ℤ)-2) (shift110 x y zero110)
      (shift110 x y (waitThird111 r)) (shift110 x y r.dest) := by
    by_cases h : r.cut=8
    · rw [wide h,align,b0]
      have Q : shift110 x y ((-3,3):P)=(x-3,(t:ℤ)-2) := by
        simp [shift110,y,Prod.ext_iff];omega
      rw [Q]
      exact slideRank103 (n:=n) (i:=i) (h:=(t:ℤ)-1) (x:=x) (y:=y)
        (u:=(t:ℤ)+1) (v:=(t:ℤ)-2) (z:=x-3)
        (by simp [OnBoard];omega) (by omega) (by dsimp [y];omega) (by omega)
    · have e : shift110 x y (r.cut,3)=((t:ℤ)+1,(t:ℤ)-2) := by
        have b := fixed.resolve_left h
        simp [shift110,y,Prod.ext_iff];omega
      rw [←e]
      exact whiteShift110 kingOn newOn geom
  have menus (d : P) : d∈optionsThird111 r ↔
      BMove n (shift110 x y (waitThird111 r)) (shift110 x y r.dest) (shift110 x y zero110) (shift110 x y d) := by
    rw [←blackShift110 (by simp [zero110];dsimp [y];omega)]
    exact menuSat110 (by simp [zero110];dsimp [y];omega)
  change Win n (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y)
  rw [cash,←align,←b0]
  refine ⟨_,_,mv,?_,?_⟩
  · obtain ⟨d,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
    exact Or.inr ⟨shift110 x y d,(menus d).1 mem⟩
  · intro z bm
    obtain ⟨d,rfl⟩ := unshift110 x y z
    have md := (menus d).2 bm
    have adj : -1≤d.1 ∧ d.1≤1 ∧ -1≤d.2 ∧ d.2≤1 := by
      have e := bm.2.1
      simp [KAdj,shift110,zero110,abs_le] at e
      omega
    have hit := List.all_eq_true.mp all d md
    obtain ⟨b,_,row⟩ := List.any_eq_true.mp hit
    simp only [branchThird111,decide_eq_true_eq] at row
    obtain ⟨_,idx,nocap,ww,qq,pay⟩ := row
    refine ⟨fun e=>nocap (shiftInj110.mp e),?_⟩
    let bx := x+d.1
    let by_ := y+d.2
    let m : ℤ := (n:ℤ)-1
    have paper : k≤n-3 := by dsimp [k];omega
    have goodX : 7≤bx ∧ bx≤(n:ℤ)-8 := by dsimp [bx];omega
    have goodY : 7≤by_ ∧ by_≤(n:ℤ)-8 := by dsimp [by_,y];omega
    have wb (mode : Side111) (shape : b.side=mode) :=
      show (axisRows111 b.i).r.w=sideVec111 mode (minus110 (waitThird111 r) d) ∧
        (axisRows111 b.i).r.q=sideVec111 mode (minus110 r.dest d) by rw [←shape];exact ⟨ww,qq⟩
    have axis (X Y : ℤ) := axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111
      verifiedAxis111 verifiedAxisTail111 size k (i:=b.i) (x:=X) (y:=Y) idx paper
    cases mode : b.side with
    | north =>
      obtain ⟨hW,hQ⟩ := wb .north mode
      simp [mode] at pay
      have w := axis bx by_ goodX.1 goodX.2 goodY.1 (by dsimp [by_,y,k];omega)
      rw [hW,hQ] at w
      convert w using 1 <;> simp [sideVec111,bx,by_,minus110,shift110,Prod.ext_iff] <;> omega
    | west =>
      obtain ⟨hW,hQ⟩ := wb .west mode
      simp [mode] at pay
      have w := axis by_ bx goodY.1 goodY.2 goodX.1 (by dsimp [bx,k];omega)
      rw [hW,hQ] at w
      have w2 := swapWin w
      convert w2 using 1 <;> simp [sideVec111,shift110,minus110,bx,by_,Prod.swap,Prod.ext_iff] <;> omega
    | mirroredWest =>
      obtain ⟨hW,hQ⟩ := wb .mirroredWest mode
      simp [mode] at pay
      have w := axis (m-by_) bx (by dsimp [m];omega) (by dsimp [m];omega)
        goodX.1 (by dsimp [bx,k];omega)
      rw [hW,hQ] at w
      have w2 := swapWin (DeepArrival.FileMirror.rotateWin w)
      convert w2 using 1 <;>
        simp [sideVec111,shift110,minus110,bx,by_,m,Prod.swap,DeepArrival.FileMirror.rot,Prod.ext_iff] <;> omega

#print axioms checkedThird111
end OMA.S_oeis_a225551.SolUpper111
