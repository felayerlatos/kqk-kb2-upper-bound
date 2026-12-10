import SwitchFlat

namespace OMA.S_oeis_a225551.SixthEastFlat
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

/-- Tactical menu with all four squares present; the horizontal reply is
not a true-board boundary artifact. Coordinates have north on row zero. -/
theorem westSisterOfRejoin {n d : ℕ} {x : ℤ}
    (D : 9≤d) (L : (d:ℤ)+6≤x) (R : x+d+9≤(n:ℤ))
    (rejoin : Win n (2*d+1) (x-1,(d:ℤ)+2) (x+1,(d:ℤ)+3) (x,d)) :
    Win n (2*d+2) (x-2,(d:ℤ)+3) (x+1,(d:ℤ)+3) (x-1,d) := by
  have deepW : Win n (2*d+1) (x-1,(d:ℤ)+2) (x+1,(d:ℤ)+3) (x-2,(d:ℤ)-1) := by
    let z : P45 := ((n:ℤ)-1-(x-2),(d:ℤ)-1)
    have I : lane104_56∈topBook104.toList := by decide
    have room : room96 n z lane104_56 := by simp [room96,z,lane104_56];omega
    have h := topWin104 (n:=n) (z:=z) (k:=2*d+1) (by omega) I
      (by simp [z];omega) room (by simp [z,lane104_56];omega) (by omega)
    have hw := DeepArrival.FileMirror.rotateWin h
    convert hw using 1 <;>
      (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_56,Prod.ext_iff]) <;> omega
  have deepC : Win n (2*d+1) (x-1,(d:ℤ)+2) (x+1,(d:ℤ)+3) (x-1,(d:ℤ)-1) := by
    let z : P45 := (x-1,(d:ℤ)-1)
    have I : lane96_30∈topBook96.toList := by decide
    have room : room96 n z lane96_30 := by simp [room96,z,lane96_30];omega
    have h := topWin96 (n:=n) (z:=z) (k:=2*d+1) (by omega) I
      (by simp [z];omega) room (by simp [z,lane96_30];omega) (by omega)
    convert h using 1 <;> (try simp [z,add45,lane96_30,Prod.ext_iff]) <;> omega
  have deepE : Win n (2*d+1) (x-1,(d:ℤ)+2) (x+1,(d:ℤ)+3) (x,(d:ℤ)-1) := by
    have h := shortNorth232 (n:=n) (d:=d-1) (x:=x) (by omega) (by omega) (by omega)
    have hh := liftBudget h (show 2*(d-1)+2≤2*d+1 by omega)
    convert hh using 1 <;> (try simp [Prod.ext_iff]) <;> omega
  let z : P45 := (x-1,d)
  have h : Win n (2*d+1+1) (add45 z (-1,3)) (add45 z (2,3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(2,3)) (u:=(0,2)) (v:=(2,3))
      (f₀:=(-1,-1)) (by decide)
      (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
      (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,2) (2,3)) [(-1,-1),(0,-1),(1,0),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert deepW using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert deepC using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rejoin using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert deepE using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

/-- The rejoin itself costs one extra move with the registered single-face
book. This is a positive contract, not a lower bound on the true DTM. -/
theorem rejoinStockPlusOne {n d : ℕ} {x : ℤ}
    (D : 9≤d) (L : (d:ℤ)+6≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+2) (x-1,(d:ℤ)+2) (x+1,(d:ℤ)+3) (x,d) := by
  let z : P45 := (x,d)
  have I : lane96_56∈topBook96.toList := by decide
  have room : room96 n z lane96_56 := by simp [room96,z,lane96_56];omega
  have h := topWin96 (n:=n) (z:=z) (k:=2*d+2) (by omega) I
    (by simp [z];omega) room (by simp [z,lane96_56] <;> omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_56,Prod.ext_iff]) <;> omega

theorem flatOfRejoin {n a : ℕ} {x : ℤ}
    (D : 9≤a) (L : (a:ℤ)+6≤x) (R : x+a+9≤(n:ℤ))
    (rejoin : Win n (2*a+1) (x-1,(a:ℤ)+2) (x+1,(a:ℤ)+3) (x,a)) :
    Win n (2*a+3) (x-2,(a:ℤ)+3) (x+1,(a:ℤ)+5) (x,(a:ℤ)+1) := by
  have west := westSisterOfRejoin D L R rejoin
  have h := flatOfOne (n:=n) (d:=a+1) (x:=x) (by omega) (by omega) (by omega) ?_
  · convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega
  · convert west using 1 <;> (try simp [Prod.ext_iff]) <;> omega

#print axioms westSisterOfRejoin
#print axioms rejoinStockPlusOne
#print axioms flatOfRejoin
#check @flatOfRejoin
end OMA.S_oeis_a225551.SixthEastFlat


