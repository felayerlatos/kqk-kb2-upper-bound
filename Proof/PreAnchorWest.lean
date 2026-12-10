import WestSister

namespace OMA.S_oeis_a225551.SixthEastFlat
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

/-- Rotate to the true west file, not to a fictitious interior boundary.
The king move has one reply; after the queen move both replies use the
two proved real-west routes with the original two moves already charged. -/
theorem bypassPreAnchorWest {n d : ℕ} {u : ℤ}
    (D : 7≤d) (L : (d:ℤ)+6≤u) (R : u+d≤(n:ℤ)+1) :
    Win n (2*d) (u-3,(d:ℤ)+1) (u+1,(d:ℤ)+2) (u,d) := by
  have a₁ : Win n (2*d-2) (u-2,d) (u+1,(d:ℤ)+1) (u-1,(d:ℤ)-2) := by
    let z : P45 := (u-1,(d:ℤ)-2)
    have I : lane104_516∈topBook104.toList := by decide
    have room : room96 n z lane104_516 := by simp [room96,z,lane104_516];omega
    have h := topWin104 (n:=n) (z:=z) (k:=2*d-2) (by omega) I
      (by simp [z];omega) room (by simp [z,lane104_516];omega) (by omega)
    convert h using 1 <;> (try simp [z,add45,lane104_516,Prod.ext_iff]) <;> omega
  have a₂ : Win n (2*d-2) (u-2,d) (u+1,(d:ℤ)+1) (u,(d:ℤ)-2) := by
    let z : P45 := (u,(d:ℤ)-2)
    have I : lane104_518∈topBook104.toList := by decide
    have room : room96 n z lane104_518 := by simp [room96,z,lane104_518];omega
    have h := topWin104 (n:=n) (z:=z) (k:=2*d-2) (by omega) I
      (by simp [z];omega) room (by simp [z,lane104_518];omega) (by omega)
    convert h using 1 <;> (try simp [z,add45,lane104_518,Prod.ext_iff]) <;> omega
  have mid : Win n (2*d-1) (u-2,d) (u+1,(d:ℤ)+2) (u,(d:ℤ)-1) := by
    let z : P45 := (u,(d:ℤ)-1)
    have h : Win n ((2*d-2)+1) (add45 z (-2,1)) (add45 z (1,3)) z := by
      refine stepBridge102 (z:=z) (w:=(-2,1)) (q:=(1,3)) (u:=(-2,1)) (v:=(1,2))
        (f₀:=(-1,-1)) (by decide)
        (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
        (by decide) (by simp [z,add45,OnBoard];omega) ?_
      intro f hf
      have H : List.Perm (replies94 (-2,1) (1,2)) [(-1,-1),(0,-1)] := by decide
      have E := H.mem_iff.mp hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at E
      rcases E with rfl|rfl
      · refine ⟨by decide,?_⟩
        convert a₁ using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
      · refine ⟨by decide,?_⟩
        convert a₂ using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  let z : P45 := (u,d)
  have h : Win n ((2*d-1)+1) (add45 z (-3,1)) (add45 z (1,2)) z := by
    refine stepBridge102 (z:=z) (w:=(-3,1)) (q:=(1,2)) (u:=(-2,0)) (v:=(1,2))
      (f₀:=(0,-1)) (by decide)
      (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
      (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,0) (1,2)) [(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst f
    refine ⟨by decide,?_⟩
    convert mid using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem bypassPreAnchorBoard {n d : ℕ} {u : ℤ}
    (D : 7≤d) (L : (d:ℤ)+6≤u) (R : u+d≤(n:ℤ)+1) :
    Win n (2*d) ((d:ℤ)+1,u-3) ((d:ℤ)+2,u+1) (d,u) := by
  simpa [Prod.swap] using (swapWin (bypassPreAnchorWest D L R))

theorem bypassPreAnchor103 : Win 103 96 (49,53) (50,57) (48,56) :=
  bypassPreAnchorBoard (d:=48) (u:=56) (by decide) (by decide) (by decide)

theorem bypassPreAnchor109 : Win 109 102 (52,56) (53,60) (51,59) :=
  bypassPreAnchorBoard (d:=51) (u:=59) (by decide) (by decide) (by decide)

#print axioms bypassPreAnchorWest
#print axioms bypassPreAnchorBoard
#print axioms bypassPreAnchor103
#print axioms bypassPreAnchor109
#check @bypassPreAnchorBoard
end OMA.S_oeis_a225551.SixthEastFlat

