import North232

namespace OMA.S_oeis_a225551.SixthEastFlat
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- If Black could move toward the target wall by one on every preparation
round except for a net debit e, a stock contract with nonnegative intercept
still cannot be entered before this many White turns. -/
theorem stockSwitchDelay {k m d d' p e : ℤ}
    (walk : d-m+e≤d') (nonnegative : 0≤p) (pay : 2*d'+p≤k-m) :
    2*d+2*e-k≤m := by omega

theorem flatNorthEastOnClock {n d : ℕ} {x : ℤ}
    (D : 10≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d) (x-2,(d:ℤ)+2) (x+1,(d:ℤ)+2) (x,(d:ℤ)-1) := by
  have leftFlat : Win n (2*d-1) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+2) (x-1,(d:ℤ)-1) := by
    let z : P45 := (x-1,(d:ℤ)-1)
    have id : lane96_36∈topBook96.toList := by decide
    have room : room96 n z lane96_36 := by simp [room96,z,lane96_36];omega
    have h := topWin96 (n:=n) (z:=z) (k:=2*d-1) (by omega) id
      (by simp [z];omega) room (by simp [z,lane96_36];omega) (by omega)
    convert h using 1 <;> (try simp [z,add45,lane96_36,Prod.ext_iff]) <;> omega
  have leftDrop : Win n (2*d-1) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+2) (x-1,(d:ℤ)-2) := by
    let z : P45 := (x-1,(d:ℤ)-2)
    have id : lane96_30∈topBook96.toList := by decide
    have room : room96 n z lane96_30 := by simp [room96,z,lane96_30];omega
    have h := topWin96 (n:=n) (z:=z) (k:=2*d-1) (by omega) id
      (by simp [z];omega) room (by simp [z,lane96_30];omega) (by omega)
    convert h using 1 <;> (try simp [z,add45,lane96_30,Prod.ext_iff]) <;> omega
  have sameDrop : Win n (2*d-1) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+2) (x,(d:ℤ)-2) := by
    have h := shortNorth232 (n:=n) (d:=d-2) (x:=x) (by omega) (by omega) (by omega)
    have hh := liftBudget h (show 2*(d-2)+2≤2*d-1 by omega)
    convert hh using 1 <;> (try simp [Prod.ext_iff]) <;> omega
  let z : P45 := (x,(d:ℤ)-1)
  have h : Win n ((2*d-1)+1) (add45 z (-2,3)) (add45 z (1,3)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,3)) (q:=(1,3)) (u:=(-1,2)) (v:=(1,3))
      (f₀:=(-1,0)) (by decide)
      (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
      (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,2) (1,3)) [(-1,0),(-1,-1),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert leftFlat using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert leftDrop using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sameDrop using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

/-- Switch Q to the checking rank. Only the west-diagonal reply is open. -/
theorem flatOfOne {n d : ℕ} {x : ℤ}
    (D : 10≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ))
    (west : Win n (2*d) (x-2,(d:ℤ)+2) (x+1,(d:ℤ)+2) (x-1,(d:ℤ)-1)) :
    Win n (2*d+1) (x-2,(d:ℤ)+2) (x+1,(d:ℤ)+4) (x,d) := by
  let z : P45 := (x,d)
  have h : Win n (2*d+1) (add45 z (-2,2)) (add45 z (1,4)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,2)) (q:=(1,4)) (u:=(-2,2)) (v:=(1,2))
      (f₀:=(-1,-1)) (by decide)
      (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
      (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,2) (1,2)) [(-1,-1),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert west using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert flatNorthEastOnClock D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem flatNorthEastTrue {n d : ℕ} {x : ℤ}
    (D : 10≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d) (x-2,(n:ℤ)-3-d) (x+1,(n:ℤ)-3-d) (x,(n:ℤ)-d) := by
  have h := swapWin (DeepArrival.FileMirror.rotateWin (swapWin (flatNorthEastOnClock D L R)))
  convert h using 1 <;> try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff] <;> omega

theorem flatEast103 : Win 103 90 (48,55) (51,55) (50,58) :=
  flatNorthEastTrue (d:=45) (x:=50) (by decide) (by decide) (by decide)

theorem flatEast109 : Win 109 96 (51,58) (54,58) (53,61) :=
  flatNorthEastTrue (d:=48) (x:=53) (by decide) (by decide) (by decide)

#print axioms stockSwitchDelay
#print axioms flatOfOne
#print axioms flatEast103
#print axioms flatEast109
#check @flatOfOne
end OMA.S_oeis_a225551.SixthEastFlat

