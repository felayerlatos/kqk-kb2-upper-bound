import SwitchCap

namespace OMA.S_oeis_a225551.Round10Seam1New
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104 SixthEastFlat SixthLive49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

private theorem symInv0 {n k : ℕ} {w q b : P45} (h : Win n k w q b) : Win n k w q b := h
private theorem symInv1 {n k : ℕ} {w q b : P45}
    (h : Win n k ((n:ℤ)-1-w.1, w.2) ((n:ℤ)-1-q.1, q.2) ((n:ℤ)-1-b.1, b.2)) : Win n k w q b := by
  have r := DeepArrival.FileMirror.rotateWin h
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.ext_iff]) <;> omega
private theorem symInv2 {n k : ℕ} {w q b : P45}
    (h : Win n k (w.1, (n:ℤ)-1-w.2) (q.1, (n:ℤ)-1-q.2) (b.1, (n:ℤ)-1-b.2)) : Win n k w q b := by
  have r := swapWin (DeepArrival.FileMirror.rotateWin (swapWin h))
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega
private theorem symInv3 {n k : ℕ} {w q b : P45}
    (h : Win n k ((n:ℤ)-1-w.1, (n:ℤ)-1-w.2) ((n:ℤ)-1-q.1, (n:ℤ)-1-q.2) ((n:ℤ)-1-b.1, (n:ℤ)-1-b.2)) : Win n k w q b := by
  have r := DeepArrival.FileMirror.rotateWin (swapWin (DeepArrival.FileMirror.rotateWin (swapWin h)))
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega
private theorem symInv4 {n k : ℕ} {w q b : P45}
    (h : Win n k (w.2, w.1) (q.2, q.1) (b.2, b.1)) : Win n k w q b := by
  have r := swapWin h
  convert r using 1 <;> (try simp [Prod.swap,Prod.ext_iff]) <;> omega
private theorem symInv5 {n k : ℕ} {w q b : P45}
    (h : Win n k (w.2, (n:ℤ)-1-w.1) (q.2, (n:ℤ)-1-q.1) (b.2, (n:ℤ)-1-b.1)) : Win n k w q b := by
  have r := DeepArrival.FileMirror.rotateWin (swapWin h)
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega
private theorem symInv6 {n k : ℕ} {w q b : P45}
    (h : Win n k ((n:ℤ)-1-w.2, w.1) ((n:ℤ)-1-q.2, q.1) ((n:ℤ)-1-b.2, b.1)) : Win n k w q b := by
  have r := swapWin (DeepArrival.FileMirror.rotateWin h)
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega
private theorem symInv7 {n k : ℕ} {w q b : P45}
    (h : Win n k ((n:ℤ)-1-w.2, (n:ℤ)-1-w.1) ((n:ℤ)-1-q.2, (n:ℤ)-1-q.1) ((n:ℤ)-1-b.2, (n:ℤ)-1-b.1)) : Win n k w q b := by
  have r := DeepArrival.FileMirror.rotateWin (swapWin (DeepArrival.FileMirror.rotateWin h))
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega


private theorem nd_2 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-2,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-4)
  have I : lane96_242∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_242 := by simp [room96,z,lane96_242]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_242]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_242,Prod.ext_iff]) <;> omega

private theorem nd_1 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+1) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+1)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (0,-2)) (add45 z (2,3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(2,3)) (u:=(0,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_2 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_10 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+7) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane104_582∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_582 := by simp [room96,z,lane104_582]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_582]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_582,Prod.ext_iff]) <;> omega

private theorem nd_9 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-13)+1) (add45 z (-1,-2)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(1,-3)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_10 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_13 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-7,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane104_671∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_671 := by simp [room96,z,lane104_671]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_671]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_671,Prod.ext_iff]) <;> omega

private theorem nd_14 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-7,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-9)
  have I : lane104_665∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_665 := by simp [room96,z,lane104_665]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_665]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_665,Prod.ext_iff]) <;> omega

private theorem nd_15 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-7,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane104_271∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_271 := by simp [room96,z,lane104_271]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_271]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_271,Prod.ext_iff]) <;> omega

private theorem nd_12 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-14)+1) (add45 z (1,-2)) (add45 z (3,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(3,-4)) (u:=(1,-2)) (v:=(-1,-4))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-1,-4)) [(1,0),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_13 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_14 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_15 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_17 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-7,(t:ℤ)-9)
  have I : lane104_845∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_845 := by simp [room96,z,lane104_845]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_845]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_845,Prod.ext_iff]) <;> omega

private theorem nd_18 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+8) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-7,(t:ℤ)-10)
  have I : lane104_413∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_413 := by simp [room96,z,lane104_413]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_413]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_413,Prod.ext_iff]) <;> omega

private theorem nd_19 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+8) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-10)
  have I : lane104_237∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_237 := by simp [room96,z,lane104_237]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_237]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_237,Prod.ext_iff]) <;> omega

private theorem nd_20 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+6) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane104_342∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_342 := by simp [room96,z,lane104_342]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_342]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_342,Prod.ext_iff]) <;> omega

private theorem nd_16 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+7) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+7)
  have h : Win (2*t-1) ((2*t-14)+1) (add45 z (1,-3)) (add45 z (3,-5)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(3,-5)) (u:=(1,-3)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_17 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_18 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_19 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_20 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_22 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+8) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane96_58∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_58 := by simp [room96,z,lane96_58]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_58]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_58,Prod.ext_iff]) <;> omega

private theorem nd_21 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-14)+1) (add45 z (-1,-2)) (add45 z (1,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(1,-4)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_22 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_23 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane104_234∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_234 := by simp [room96,z,lane104_234]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_234]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_234,Prod.ext_iff]) <;> omega

private theorem nd_24 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-9)
  have I : lane104_836∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_836 := by simp [room96,z,lane104_836]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_836]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_836,Prod.ext_iff]) <;> omega

private theorem nd_11 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-13)+1) (add45 z (0,-3)) (add45 z (2,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,-4)) (u:=(0,-2)) (v:=(2,-4))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-4)) [(-1,0),(-1,1),(1,0),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_12 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_16 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_21 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_23 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_24 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_26 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+5) ((t:ℤ)-3,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-8)
  have I : lane96_380∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_380 := by simp [room96,z,lane96_380]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_380]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_380,Prod.ext_iff]) <;> omega

private theorem nd_27 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+5) ((t:ℤ)-3,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-9)
  have I : lane96_154∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_154 := by simp [room96,z,lane96_154]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_154]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_154,Prod.ext_iff]) <;> omega

private theorem nd_28 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane96_91∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_91 := by simp [room96,z,lane96_91]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-13) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_91]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_91,Prod.ext_iff]) <;> omega

private theorem nd_25 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-13)+1) (add45 z (-1,-3)) (add45 z (1,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(1,-4)) (u:=(-1,-3)) (v:=(-2,-1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (-2,-1)) [(1,0),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_26 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_27 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_28 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_29 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+6) := by
  apply symInv2
  have h := newNorthHandoff (n:=2*t-1) (d:=t-8) (x:=(t:ℤ)-6) (by omega) (by omega) (by omega)
  refine liftBudget (k:=2*(t-8)+3) ?_ (by omega)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

private theorem nd_8 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-12)+1) (add45 z (1,-3)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(2,-3)) (u:=(0,-2)) (v:=(2,-3))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-3)) [(1,0),(0,1),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_9 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_11 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_25 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_29 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_33 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-8,(t:ℤ)+5) ((t:ℤ)-7,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-7,(t:ℤ)-9)
  have I : lane96_367∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_367 := by simp [room96,z,lane96_367]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_367]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_367,Prod.ext_iff]) <;> omega

private theorem nd_34 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-8,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane96_79∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_79 := by simp [room96,z,lane96_79]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_79]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_79,Prod.ext_iff]) <;> omega

private theorem nd_35 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-8,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane96_365∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_365 := by simp [room96,z,lane96_365]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_365]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_365,Prod.ext_iff]) <;> omega

private theorem nd_32 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-6,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-14)+1) (add45 z (1,-3)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(3,-1)) (u:=(1,-3)) (v:=(-2,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (-2,-1)) [(-1,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_33 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_34 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_35 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_37 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-6,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-8)
  have I : lane104_1029∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1029 := by simp [room96,z,lane104_1029]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1029]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1029,Prod.ext_iff]) <;> omega

private theorem nd_38 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-6,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-9)
  have I : lane104_1027∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1027 := by simp [room96,z,lane104_1027]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1027]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1027,Prod.ext_iff]) <;> omega

private theorem nd_39 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-14) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-4,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-9)
  have I : lane104_52∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_52 := by simp [room96,z,lane104_52]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-14) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_52]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_52,Prod.ext_iff]) <;> omega

private theorem nd_36 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-13) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-14)+1) (add45 z (0,-3)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,-1)) (u:=(1,-2)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_37 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_38 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_39 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_31 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-13)+1) (add45 z (0,-2)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(2,-3)) (u:=(0,-2)) (v:=(2,0))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,0)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_32 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_36 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_30 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-12)+1) (add45 z (0,-3)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(1,-3)) (u:=(-1,-2)) (v:=(1,-3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,-3)) [(-1,0),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_31 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_11 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_25 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_7 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (1,-3)) (add45 z (1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(1,-2)) (u:=(0,-2)) (v:=(1,-2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,-2)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_8 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_30 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_40 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-2,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-6)
  have I : lane104_70∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_70 := by simp [room96,z,lane104_70]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_70]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_70,Prod.ext_iff]) <;> omega

private theorem nd_6 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-2)) (add45 z (-2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(-2,-3)) (u:=(0,-2)) (v:=(0,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (0,-1)) [(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_7 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_40 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_41 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_409∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_409 := by simp [room96,z,lane104_409]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_409]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_409,Prod.ext_iff]) <;> omega

private theorem nd_42 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-6)
  have I : lane104_669∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_669 := by simp [room96,z,lane104_669]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_669]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_669,Prod.ext_iff]) <;> omega

private theorem nd_5 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (1,-2)) (add45 z (3,1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(3,1)) (u:=(1,-2)) (v:=(-1,-3))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-1,-3)) [(1,0),(1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_6 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_41 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_42 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_4 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-3,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (0,-3)) (add45 z (2,1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,1)) (u:=(0,-2)) (v:=(2,1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,1)) [(-1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_5 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_3 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-2,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (-1,-3)) (add45 z (1,2)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(1,2)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_4 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem seam1_policy_orig {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+1) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+1)
  have h : Win (2*t-1) ((2*t-6)+1) (add45 z (-1,-2)) (add45 z (5,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(5,-1)) (u:=(-1,-2)) (v:=(1,3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,3)) [(-1,0),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_1 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_3 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_44 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-2,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+2) ((t:ℤ)-2,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-5)
  have I : lane104_244∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_244 := by simp [room96,z,lane104_244]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_244]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_244,Prod.ext_iff]) <;> omega

private theorem nd_45 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-2,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-5)
  have I : lane104_238∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_238 := by simp [room96,z,lane104_238]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_238]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_238,Prod.ext_iff]) <;> omega

private theorem nd_43 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-2,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-1,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (-1,-2)) (add45 z (4,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(4,-2)) (u:=(-1,-2)) (v:=(2,0))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (2,0)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_44 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_45 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_46 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-2,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ),(t:ℤ)+2) := by
  apply symInv2
  let z : P45 := ((t:ℤ),(t:ℤ)-4)
  have I : lane104_252∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_252 := by simp [room96,z,lane104_252]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_252]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_252,Prod.ext_iff]) <;> omega

private theorem nd_47 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-2,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+1) := by
  apply symInv2
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-3)
  have I : lane104_828∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_828 := by simp [room96,z,lane104_828]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_828]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_828,Prod.ext_iff]) <;> omega

theorem new_h1_policy_orig {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ),(t:ℤ)+1) := by
  let z : P45 := ((t:ℤ),(t:ℤ)+1)
  have h : Win (2*t-1) ((2*t-6)+1) (add45 z (-2,-2)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-2)) (q:=(3,-1)) (u:=(-2,-1)) (v:=(3,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-1) (3,-1)) [(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_43 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_46 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_47 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_49 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ),(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-5)
  have I : lane104_231∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_231 := by simp [room96,z,lane104_231]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_231]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_231,Prod.ext_iff]) <;> omega

private theorem nd_50 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ),(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-5)
  have I : lane104_72∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_72 := by simp [room96,z,lane104_72]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_72]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_72,Prod.ext_iff]) <;> omega

private theorem nd_48 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-1,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (0,-2)) (add45 z (4,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(4,-2)) (u:=(0,-2)) (v:=(1,-2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,-2)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_49 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_50 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_52 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+2,(t:ℤ)+2) := by
  apply symInv2
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-4)
  have I : lane96_242∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_242 := by simp [room96,z,lane96_242]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_242]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_242,Prod.ext_iff]) <;> omega

private theorem nd_51 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+1) := by
  let z : P45 := ((t:ℤ)+1,(t:ℤ)+1)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (-2,-1)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-1)) (q:=(2,-1)) (u:=(-2,0)) (v:=(2,-1))
      (f₀:=(1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,0) (2,-1)) [(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_52 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_53 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-5)
  have I : lane104_106∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_106 := by simp [room96,z,lane104_106]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_106]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_106,Prod.ext_iff]) <;> omega

private theorem nd_54 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+3) := by
  apply symInv2
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-5)
  have I : lane104_726∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_726 := by simp [room96,z,lane104_726]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_726]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_726,Prod.ext_iff]) <;> omega

theorem new_h2_policy_orig {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ),(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ),(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-6)+1) (add45 z (-2,-3)) (add45 z (3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-3)) (q:=(3,-2)) (u:=(-1,-2)) (v:=(3,-2))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (3,-2)) [(-1,0),(1,-1),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_48 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_51 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_53 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_54 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_55 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-7)
  have I : lane104_220∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_220 := by simp [room96,z,lane104_220]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_220]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_220,Prod.ext_iff]) <;> omega

private theorem nd_56 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ),(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ),(t:ℤ)-7)
  have I : lane104_292∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_292 := by simp [room96,z,lane104_292]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_292]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_292,Prod.ext_iff]) <;> omega

private theorem nd_57 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-6)
  have I : lane104_724∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_724 := by simp [room96,z,lane104_724]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_724]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_724,Prod.ext_iff]) <;> omega

private theorem nd_58 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)+1,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-7)
  have I : lane104_356∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_356 := by simp [room96,z,lane104_356]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-6) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_356]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_356,Prod.ext_iff]) <;> omega

theorem new_h4_policy_orig {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ),(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ),(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-6)+1) (add45 z (-2,-5)) (add45 z (3,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-5)) (q:=(3,-4)) (u:=(-1,-4)) (v:=(3,-4))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-4) (3,-4)) [(-1,-1),(1,-1),(-1,1),(0,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_53 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_54 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_55 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_56 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_57 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_58 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

#print axioms seam1_policy_orig
#print axioms new_h1_policy_orig
#print axioms new_h2_policy_orig
#print axioms new_h4_policy_orig
end OMA.S_oeis_a225551.Round10Seam1New
