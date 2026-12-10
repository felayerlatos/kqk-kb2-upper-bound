import SwitchCap

namespace OMA.S_oeis_a225551.Round10Seam2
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
    Win (2*t-1) (2*t-7) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+1) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-4)
  have I : lane96_236∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_236 := by simp [room96,z,lane96_236]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-7) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_236]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_236,Prod.ext_iff]) <;> omega

private theorem nd_1 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+1) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+1)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (0,-2)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(2,-1)) (u:=(0,-2)) (v:=(2,1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,1)) [(-1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_2 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_6 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+5) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_582∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_582 := by simp [room96,z,lane104_582]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_582]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_582,Prod.ext_iff]) <;> omega

private theorem nd_5 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-2)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(1,-3)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_6 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_9 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_671∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_671 := by simp [room96,z,lane104_671]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_671]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_671,Prod.ext_iff]) <;> omega

private theorem nd_10 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_665∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_665 := by simp [room96,z,lane104_665]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_665]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_665,Prod.ext_iff]) <;> omega

private theorem nd_11 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_271∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_271 := by simp [room96,z,lane104_271]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_271]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_271,Prod.ext_iff]) <;> omega

private theorem nd_8 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-2)) (add45 z (3,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(3,-4)) (u:=(1,-2)) (v:=(-1,-4))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-1,-4)) [(1,0),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_9 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_10 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_11 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_13 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-7)
  have I : lane104_845∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_845 := by simp [room96,z,lane104_845]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_845]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_845,Prod.ext_iff]) <;> omega

private theorem nd_14 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane104_413∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_413 := by simp [room96,z,lane104_413]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_413]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_413,Prod.ext_iff]) <;> omega

private theorem nd_15 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-8)
  have I : lane104_237∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_237 := by simp [room96,z,lane104_237]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_237]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_237,Prod.ext_iff]) <;> omega

private theorem nd_16 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_342∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_342 := by simp [room96,z,lane104_342]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_342]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_342,Prod.ext_iff]) <;> omega

private theorem nd_12 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-3)) (add45 z (3,-5)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(3,-5)) (u:=(1,-3)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_13 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_14 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_15 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_16 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_18 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+6) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane96_58∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_58 := by simp [room96,z,lane96_58]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_58]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_58,Prod.ext_iff]) <;> omega

private theorem nd_17 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-1,-2)) (add45 z (1,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(1,-4)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_18 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_19 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_234∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_234 := by simp [room96,z,lane104_234]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_234]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_234,Prod.ext_iff]) <;> omega

private theorem nd_20 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-7)
  have I : lane104_836∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_836 := by simp [room96,z,lane104_836]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_836]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_836,Prod.ext_iff]) <;> omega

private theorem nd_7 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-3)) (add45 z (2,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,-4)) (u:=(0,-2)) (v:=(2,-4))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-4)) [(-1,0),(-1,1),(1,0),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_8 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_12 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_17 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_19 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_20 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_22 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-1,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-6)
  have I : lane96_380∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_380 := by simp [room96,z,lane96_380]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_380]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_380,Prod.ext_iff]) <;> omega

private theorem nd_23 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-1,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-1,(t:ℤ)-7)
  have I : lane96_154∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_154 := by simp [room96,z,lane96_154]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_154]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_154,Prod.ext_iff]) <;> omega

private theorem nd_24 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane96_91∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_91 := by simp [room96,z,lane96_91]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_91]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_91,Prod.ext_iff]) <;> omega

private theorem nd_21 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-3)) (add45 z (1,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(1,-4)) (u:=(-1,-3)) (v:=(-2,-1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (-2,-1)) [(1,0),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_22 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_23 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_24 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_25 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) := by
  apply symInv2
  have h := newNorthHandoff (n:=2*t-1) (d:=t-6) (x:=(t:ℤ)-4) (by omega) (by omega) (by omega)
  refine liftBudget (k:=2*(t-6)+3) ?_ (by omega)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

private theorem nd_4 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (-1,-3)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(2,-3)) (u:=(0,-2)) (v:=(2,-3))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-3)) [(1,0),(0,1),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_5 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_7 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_21 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_25 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_29 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-2,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-6)
  have I : lane104_596∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_596 := by simp [room96,z,lane104_596]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_596]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_596,Prod.ext_iff]) <;> omega

private theorem nd_30 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_542∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_542 := by simp [room96,z,lane104_542]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_542]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_542,Prod.ext_iff]) <;> omega

private theorem nd_31 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_57∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_57 := by simp [room96,z,lane104_57]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_57]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_57,Prod.ext_iff]) <;> omega

private theorem nd_32 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-2,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-7)
  have I : lane104_232∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_232 := by simp [room96,z,lane104_232]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_232]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_232,Prod.ext_iff]) <;> omega

private theorem nd_28 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-1,-3)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(2,-3)) (u:=(0,-2)) (v:=(2,-3))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-3)) [(1,0),(0,1),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_29 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_30 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_31 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_32 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_34 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_544∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_544 := by simp [room96,z,lane104_544]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_544]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_544,Prod.ext_iff]) <;> omega

private theorem nd_33 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+1) ((t:ℤ)-2,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-2,-3)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-3)) (q:=(1,-3)) (u:=(-1,-2)) (v:=(1,-3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,-3)) [(-1,0),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_34 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_30 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_32 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_27 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-2,-2)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-2)) (q:=(1,-3)) (u:=(-2,-2)) (v:=(1,-2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-2) (1,-2)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_28 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_33 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_37 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-6)
  have I : lane104_1025∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1025 := by simp [room96,z,lane104_1025]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1025]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1025,Prod.ext_iff]) <;> omega

private theorem nd_38 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-7)
  have I : lane96_181∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_181 := by simp [room96,z,lane96_181]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_181]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_181,Prod.ext_iff]) <;> omega

private theorem nd_39 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_983∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_983 := by simp [room96,z,lane104_983]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_983]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_983,Prod.ext_iff]) <;> omega

private theorem nd_40 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_68∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_68 := by simp [room96,z,lane104_68]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_68]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_68,Prod.ext_iff]) <;> omega

private theorem nd_36 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-3)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(3,-1)) (u:=(1,-2)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_37 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_38 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_39 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_40 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_43 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_335∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_335 := by simp [room96,z,lane104_335]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_335]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_335,Prod.ext_iff]) <;> omega

private theorem nd_44 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_227∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_227 := by simp [room96,z,lane104_227]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_227]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_227,Prod.ext_iff]) <;> omega

private theorem nd_45 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-7)
  have I : lane104_345∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_345 := by simp [room96,z,lane104_345]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_345]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_345,Prod.ext_iff]) <;> omega

private theorem nd_42 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (1,-2)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(3,-1)) (u:=(1,-2)) (v:=(-2,-1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-2,-1)) [(1,0),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_43 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_44 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_45 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_46 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-7)
  have I : lane104_1008∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1008 := by simp [room96,z,lane104_1008]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1008]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1008,Prod.ext_iff]) <;> omega

private theorem nd_41 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-1,-3)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(2,-1)) (u:=(0,-2)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_42 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_39 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_46 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_35 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-2)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-2)) (q:=(2,-3)) (u:=(-1,-2)) (v:=(2,0))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (2,0)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_36 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_41 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_26 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (-2,-2)) (add45 z (1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-2)) (q:=(1,-2)) (u:=(-2,-1)) (v:=(1,-2))
      (f₀:=(0,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-1) (1,-2)) [(0,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_27 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_35 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_49 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-6)
  have I : lane104_50∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_50 := by simp [room96,z,lane104_50]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_50]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_50,Prod.ext_iff]) <;> omega

private theorem nd_50 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-8)
  have I : lane104_305∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_305 := by simp [room96,z,lane104_305]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_305]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_305,Prod.ext_iff]) <;> omega

private theorem nd_51 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-8)
  have I : lane104_36∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_36 := by simp [room96,z,lane104_36]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_36]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_36,Prod.ext_iff]) <;> omega

private theorem nd_48 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-5)) (add45 z (-1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-5)) (q:=(-1,-2)) (u:=(0,-4)) (v:=(-1,-2))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-4) (-1,-2)) [(1,-1),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_49 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_50 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_51 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_53 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ),(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ),(t:ℤ)-6)
  have I : lane104_158∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_158 := by simp [room96,z,lane104_158]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_158]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_158,Prod.ext_iff]) <;> omega

private theorem nd_54 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ),(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ),(t:ℤ)-7)
  have I : lane104_100∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_100 := by simp [room96,z,lane104_100]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_100]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_100,Prod.ext_iff]) <;> omega

private theorem nd_52 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-1,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-1,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-3,-4)) (add45 z (-3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-3,-4)) (q:=(-3,-1)) (u:=(-2,-3)) (v:=(-3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-3) (-3,-1)) [(-1,0),(0,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_49 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_23 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_53 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_54 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_56 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ),(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ),(t:ℤ)-8)
  have I : lane104_86∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_86 := by simp [room96,z,lane104_86]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_86]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_86,Prod.ext_iff]) <;> omega

private theorem nd_55 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+3) ((t:ℤ)-1,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-1,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-3,-5)) (add45 z (-3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-3,-5)) (q:=(-3,-2)) (u:=(-2,-4)) (v:=(-3,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-4) (-3,-2)) [(-1,-1),(0,-1),(1,-1),(1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_49 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_22 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_53 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_54 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_51 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_56 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_47 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (-2,-4)) (add45 z (1,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-4)) (q:=(1,-4)) (u:=(-2,-4)) (v:=(-2,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-4) (-2,-1)) [(-1,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_48 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_52 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_55 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_60 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-7)
  have I : lane104_267∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_267 := by simp [room96,z,lane104_267]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_267]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_267,Prod.ext_iff]) <;> omega

private theorem nd_61 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-6)
  have I : lane104_265∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_265 := by simp [room96,z,lane104_265]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_265]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_265,Prod.ext_iff]) <;> omega

private theorem nd_62 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_263∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_263 := by simp [room96,z,lane104_263]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_263]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_263,Prod.ext_iff]) <;> omega

private theorem nd_59 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-3)) (add45 z (4,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(4,-1)) (u:=(1,-3)) (v:=(-2,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (-2,-1)) [(-1,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_60 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_61 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_62 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_64 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (0,-3)) (add45 z (-2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(-2,-1)) (u:=(1,-2)) (v:=(-2,-1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-2,-1)) [(1,0),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_43 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_44 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_45 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_66 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane104_459∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_459 := by simp [room96,z,lane104_459]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_459]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_459,Prod.ext_iff]) <;> omega

private theorem nd_67 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane104_455∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_455 := by simp [room96,z,lane104_455]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_455]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_455,Prod.ext_iff]) <;> omega

private theorem nd_68 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-9)
  have I : lane104_447∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_447 := by simp [room96,z,lane104_447]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_447]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_447,Prod.ext_iff]) <;> omega

private theorem nd_69 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-9)
  have I : lane104_355∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_355 := by simp [room96,z,lane104_355]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_355]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_355,Prod.ext_iff]) <;> omega

private theorem nd_65 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (0,-5)) (add45 z (-2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-5)) (q:=(-2,-3)) (u:=(1,-4)) (v:=(-2,-3))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (-2,-3)) [(1,-1),(-1,-1),(-1,0),(-1,1),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_44 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_45 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_66 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_67 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_68 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_69 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_70 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane104_913∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_913 := by simp [room96,z,lane104_913]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_913]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_913,Prod.ext_iff]) <;> omega

private theorem nd_63 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-4)) (add45 z (4,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-4)) (q:=(4,-2)) (u:=(1,-4)) (v:=(-1,-2))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (-1,-2)) [(1,-1),(1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_64 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_65 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_70 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_72 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane96_161∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_161 := by simp [room96,z,lane96_161]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_161]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_161,Prod.ext_iff]) <;> omega

private theorem nd_73 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-8)
  have I : lane104_138∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_138 := by simp [room96,z,lane104_138]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_138]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_138,Prod.ext_iff]) <;> omega

private theorem nd_71 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-4)) (add45 z (3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(3,-2)) (u:=(1,-3)) (v:=(3,-2))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (3,-2)) [(0,-1),(-1,-1),(-1,0),(-1,1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_42 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_37 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_38 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_72 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_40 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_73 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_58 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-4)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(3,-1)) (u:=(0,-3)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_59 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_63 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_71 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_41 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_76 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-7)
  have I : lane104_1001∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1001 := by simp [room96,z,lane104_1001]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1001]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1001,Prod.ext_iff]) <;> omega

private theorem nd_77 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-8)
  have I : lane104_999∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_999 := by simp [room96,z,lane104_999]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_999]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_999,Prod.ext_iff]) <;> omega

private theorem nd_78 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-6,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-9)
  have I : lane104_987∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_987 := by simp [room96,z,lane104_987]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_987]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_987,Prod.ext_iff]) <;> omega

private theorem nd_79 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-9)
  have I : lane104_89∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_89 := by simp [room96,z,lane104_89]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_89]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_89,Prod.ext_iff]) <;> omega

private theorem nd_75 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-5)) (add45 z (4,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-5)) (q:=(4,-3)) (u:=(2,-4)) (v:=(4,-3))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-4) (4,-3)) [(-1,-1),(0,-1),(1,-1),(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_76 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_38 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_39 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_77 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_78 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_79 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_81 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-9)
  have I : lane104_650∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_650 := by simp [room96,z,lane104_650]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_650]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_650,Prod.ext_iff]) <;> omega

private theorem nd_82 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-8)
  have I : lane104_140∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_140 := by simp [room96,z,lane104_140]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_140]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_140,Prod.ext_iff]) <;> omega

private theorem nd_83 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-9)
  have I : lane104_924∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_924 := by simp [room96,z,lane104_924]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_924]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_924,Prod.ext_iff]) <;> omega

private theorem nd_80 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-1,-5)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-5)) (q:=(2,-3)) (u:=(0,-4)) (v:=(2,-3))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-4) (2,-3)) [(-1,-1),(-1,1),(0,1),(1,-1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_39 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_79 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_81 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_46 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_82 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_83 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_74 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-5)) (add45 z (3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-5)) (q:=(3,-2)) (u:=(0,-4)) (v:=(3,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-4) (3,-2)) [(-1,-1),(-1,0),(-1,1),(0,-1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_59 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_63 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_75 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_36 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_41 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_80 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_85 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-2,-5)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-5)) (q:=(1,-3)) (u:=(-1,-4)) (v:=(1,-3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-4) (1,-3)) [(-1,0),(-1,1),(0,-1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_73 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_81 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_46 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_83 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_84 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-2,-5)) (add45 z (1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-5)) (q:=(1,-2)) (u:=(-2,-4)) (v:=(1,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-4) (1,-2)) [(-1,-1),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_41 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_80 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_85 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_57 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (-1,-4)) (add45 z (2,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-4)) (q:=(2,-4)) (u:=(-1,-4)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-4) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_58 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_74 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_84 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_3 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (-1,-4)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-4)) (q:=(1,-3)) (u:=(-2,-3)) (v:=(1,-3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-3) (1,-3)) [(-1,0),(0,-1),(0,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_4 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_26 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_47 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_57 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_91 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-6,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-6)
  have I : lane96_236∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_236 := by simp [room96,z,lane96_236]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_236]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_236,Prod.ext_iff]) <;> omega

private theorem nd_90 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-5,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (0,-3)) (add45 z (2,1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,1)) (u:=(0,-2)) (v:=(2,1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,1)) [(-1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_91 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_89 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-2)) (add45 z (1,2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(1,2)) (u:=(-1,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_90 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_93 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-7,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-7)
  have I : lane104_726∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_726 := by simp [room96,z,lane104_726]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_726]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_726,Prod.ext_iff]) <;> omega

private theorem nd_94 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-7,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-7)
  have I : lane104_1080∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1080 := by simp [room96,z,lane104_1080]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1080]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1080,Prod.ext_iff]) <;> omega

private theorem nd_95 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-5)
  have I : lane96_558∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_558 := by simp [room96,z,lane96_558]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_558]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_558,Prod.ext_iff]) <;> omega

private theorem nd_92 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-6,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (2,-3)) (add45 z (3,1)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-3)) (q:=(3,1)) (u:=(2,-3)) (v:=(2,1))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-3) (2,1)) [(-1,-1),(-1,0),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_93 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_94 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_95 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_96 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-6,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-6)
  have I : lane96_504∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_504 := by simp [room96,z,lane96_504]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_504]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_504,Prod.ext_iff]) <;> omega

private theorem nd_88 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)) ((t:ℤ)-5,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (1,-3)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(2,-3)) (u:=(1,-3)) (v:=(2,1))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (2,1)) [(1,-1),(-1,0),(-1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_89 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_92 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_96 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_101 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+2) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+5) := by
  apply symInv0
  have h := bypassPreAnchorBoard (n:=2*t-1) (d:=t-6) (u:=(t:ℤ)+5) (by omega) (by omega) (by omega)
  refine liftBudget (k:=2*(t-6)) ?_ (by omega)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

private theorem nd_100 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-5,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-12)+1) (add45 z (0,-3)) (add45 z (1,2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(1,2)) (u:=(0,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_101 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_103 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-8,(t:ℤ)+4) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+4,(t:ℤ)-8)
  have I : lane96_278∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_278 := by simp [room96,z,lane96_278]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-12) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_278]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_278,Prod.ext_iff]) <;> omega

private theorem nd_104 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-8,(t:ℤ)+5) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+5,(t:ℤ)-8)
  have I : lane96_280∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_280 := by simp [room96,z,lane96_280]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-12) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_280]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_280,Prod.ext_iff]) <;> omega

private theorem nd_105 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-12) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+4) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+4,(t:ℤ)-6)
  have I : lane96_240∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_240 := by simp [room96,z,lane96_240]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-12) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_240]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_240,Prod.ext_iff]) <;> omega

private theorem nd_102 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-7,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-12)+1) (add45 z (2,-4)) (add45 z (3,1)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-4)) (q:=(3,1)) (u:=(2,-4)) (v:=(2,1))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-4) (2,1)) [(-1,-1),(-1,0),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_103 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_104 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_105 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_106 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+4) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+4,(t:ℤ)-7)
  have I : lane96_560∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_560 := by simp [room96,z,lane96_560]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_560]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_560,Prod.ext_iff]) <;> omega

private theorem nd_99 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (2,-5)) (add45 z (2,1)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-5)) (q:=(2,1)) (u:=(1,-4)) (v:=(2,1))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (2,1)) [(1,-1),(-1,0),(-1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_100 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_102 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_106 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_108 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-5,(t:ℤ)+1) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-6)
  have I : lane96_536∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_536 := by simp [room96,z,lane96_536]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_536]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_536,Prod.ext_iff]) <;> omega

private theorem nd_107 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-5,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (1,-3)) (add45 z (1,3)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(1,3)) (u:=(0,-2)) (v:=(1,3))
      (f₀:=(0,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,3)) [(0,1),(-1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_100 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_108 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_109 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-6)
  have I : lane96_528∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_528 := by simp [room96,z,lane96_528]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_528]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_528,Prod.ext_iff]) <;> omega

private theorem nd_98 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-4)) (add45 z (2,1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-4)) (q:=(2,1)) (u:=(1,-4)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (1,2)) [(-1,1),(0,-1),(-1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_99 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_107 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_109 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_111 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-5)
  have I : lane96_242∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_242 := by simp [room96,z,lane96_242]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_242]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_242,Prod.ext_iff]) <;> omega

private theorem nd_110 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-4,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-2)) (add45 z (1,3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(1,3)) (u:=(0,-2)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,2)) [(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    subst E
    refine ⟨by decide, ?_⟩
    convert nd_111 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_112 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) ((t:ℤ)-5,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-5)
  have I : lane96_536∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_536 := by simp [room96,z,lane96_536]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-9) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_536]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_536,Prod.ext_iff]) <;> omega

private theorem nd_97 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-3)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(1,-3)) (u:=(0,-3)) (v:=(1,2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (1,2)) [(-1,1),(0,-1),(-1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_98 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_110 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_112 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_87 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (0,-2)) (add45 z (3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(3,-2)) (u:=(0,-2)) (v:=(1,-2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (1,-2)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_88 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_97 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_116 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane104_580∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_580 := by simp [room96,z,lane104_580]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_580]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_580,Prod.ext_iff]) <;> omega

private theorem nd_117 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_578∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_578 := by simp [room96,z,lane104_578]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_578]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_578,Prod.ext_iff]) <;> omega

private theorem nd_118 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-5,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-7)
  have I : lane104_513∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_513 := by simp [room96,z,lane104_513]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_513]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_513,Prod.ext_iff]) <;> omega

private theorem nd_119 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_585∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_585 := by simp [room96,z,lane104_585]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_585]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_585,Prod.ext_iff]) <;> omega

private theorem nd_115 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-3)) (add45 z (-3,2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(-3,2)) (u:=(0,-2)) (v:=(-3,2))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (-3,2)) [(1,0),(1,1),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_116 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_117 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_118 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_119 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_121 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+5) ((t:ℤ)-6,(t:ℤ)+1) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+1,(t:ℤ)-6)
  have I : lane96_52∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_52 := by simp [room96,z,lane96_52]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_52]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_52,Prod.ext_iff]) <;> omega

private theorem nd_122 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+5) ((t:ℤ)-6,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-6)
  have I : lane104_568∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_568 := by simp [room96,z,lane104_568]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_568]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_568,Prod.ext_iff]) <;> omega

private theorem nd_120 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (2,-1)) (add45 z (-1,4)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-1,4)) (u:=(2,-1)) (v:=(-1,3))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-1) (-1,3)) [(0,-1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_121 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_122 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_124 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+2) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+2,(t:ℤ)-6)
  have I : lane96_52∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_52 := by simp [room96,z,lane96_52]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_52]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_52,Prod.ext_iff]) <;> omega

private theorem nd_125 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+4) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+4,(t:ℤ)-6)
  have I : lane104_604∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_604 := by simp [room96,z,lane104_604]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_604]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_604,Prod.ext_iff]) <;> omega

private theorem nd_123 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (2,-2)) (add45 z (-1,3)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-2)) (q:=(-1,3)) (u:=(2,-1)) (v:=(-1,3))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-1) (-1,3)) [(0,-1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_124 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_125 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_127 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-7)
  have I : lane96_132∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_132 := by simp [room96,z,lane96_132]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_132]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_132,Prod.ext_iff]) <;> omega

private theorem nd_128 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+3) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+3,(t:ℤ)-6)
  have I : lane96_530∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_530 := by simp [room96,z,lane96_530]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_530]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_530,Prod.ext_iff]) <;> omega

private theorem nd_129 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-5,(t:ℤ)+6) ((t:ℤ)-7,(t:ℤ)+5) := by
  apply symInv4
  let z : P45 := ((t:ℤ)+5,(t:ℤ)-7)
  have I : lane96_532∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_532 := by simp [room96,z,lane96_532]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_532]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_532,Prod.ext_iff]) <;> omega

private theorem nd_126 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-6,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-6,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (2,-3)) (add45 z (-1,2)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-3)) (q:=(-1,2)) (u:=(2,-3)) (v:=(1,2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-3) (1,2)) [(-1,-1),(0,-1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_127 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_128 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_129 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_114 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-5,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (1,-2)) (add45 z (4,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(4,-3)) (u:=(1,-2)) (v:=(-2,3))
      (f₀:=(1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (-2,3)) [(1,1),(-1,-1),(-1,0),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_115 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_120 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_123 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_126 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_132 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-4,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-6)
  have I : lane96_337∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_337 := by simp [room96,z,lane96_337]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_337]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_337,Prod.ext_iff]) <;> omega

private theorem nd_131 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-7,(t:ℤ)+6) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-4)) (add45 z (-3,1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(-3,1)) (u:=(0,-3)) (v:=(-3,1))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (-3,1)) [(1,-1),(1,0),(-1,0),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_116 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_117 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_118 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_132 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_130 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-5,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (1,-4)) (add45 z (4,-5)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-4)) (q:=(4,-5)) (u:=(1,-4)) (v:=(-2,1))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (-2,1)) [(1,-1),(1,0),(-1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_115 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_131 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_126 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_134 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-2,-4)) (add45 z (1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-4)) (q:=(1,-2)) (u:=(-1,-3)) (v:=(1,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (1,-2)) [(-1,-1),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_40 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_73 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_82 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_133 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-3)) (add45 z (2,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(2,-4)) (u:=(-1,-3)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_36 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_71 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_134 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_137 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-6,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-7)
  have I : lane104_779∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_779 := by simp [room96,z,lane104_779]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_779]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_779,Prod.ext_iff]) <;> omega

private theorem nd_138 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-6,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-6,(t:ℤ)-8)
  have I : lane104_777∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_777 := by simp [room96,z,lane104_777]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_777]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_777,Prod.ext_iff]) <;> omega

private theorem nd_139 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane96_177∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_177 := by simp [room96,z,lane96_177]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_177]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_177,Prod.ext_iff]) <;> omega

private theorem nd_136 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-4)) (add45 z (4,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-4)) (q:=(4,-1)) (u:=(2,-3)) (v:=(4,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-3) (4,-1)) [(-1,0),(-1,1),(0,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_137 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_138 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_14 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_139 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_15 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_142 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane96_74∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_74 := by simp [room96,z,lane96_74]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_74]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_74,Prod.ext_iff]) <;> omega

private theorem nd_143 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-8)
  have I : lane96_42∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_42 := by simp [room96,z,lane96_42]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_42]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_42,Prod.ext_iff]) <;> omega

private theorem nd_144 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane96_449∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_449 := by simp [room96,z,lane96_449]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_449]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_449,Prod.ext_iff]) <;> omega

private theorem nd_141 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (0,-4)) (add45 z (-2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(-2,-1)) (u:=(0,-3)) (v:=(-2,-1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (-2,-1)) [(1,0),(1,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_142 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_143 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_144 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_145 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-9)
  have I : lane104_923∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_923 := by simp [room96,z,lane104_923]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_923]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_923,Prod.ext_iff]) <;> omega

private theorem nd_146 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-9)
  have I : lane104_19∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_19 := by simp [room96,z,lane104_19]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_19]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_19,Prod.ext_iff]) <;> omega

private theorem nd_140 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-5)) (add45 z (4,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-5)) (q:=(4,-2)) (u:=(1,-5)) (v:=(-1,-2))
      (f₀:=(1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-5) (-1,-2)) [(1,-1),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_141 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_145 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_146 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_149 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+9) ((t:ℤ)-5,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-8)
  have I : lane96_683∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_683 := by simp [room96,z,lane96_683]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_683]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_683,Prod.ext_iff]) <;> omega

private theorem nd_150 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+9) ((t:ℤ)-4,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-8)
  have I : lane96_679∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_679 := by simp [room96,z,lane96_679]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_679]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_679,Prod.ext_iff]) <;> omega

private theorem nd_151 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-11) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-6,(t:ℤ)+9) ((t:ℤ)-4,(t:ℤ)+8) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-10)
  have I : lane104_733∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_733 := by simp [room96,z,lane104_733]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-11) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_733]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_733,Prod.ext_iff]) <;> omega

private theorem nd_148 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-5,(t:ℤ)+7) := by
  let z : P45 := ((t:ℤ)-5,(t:ℤ)+7)
  have h : Win (2*t-1) ((2*t-11)+1) (add45 z (2,-5)) (add45 z (4,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(2,-5)) (q:=(4,-3)) (u:=(2,-5)) (v:=(-1,2))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (2,-5) (-1,2)) [(0,-1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_149 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_150 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_151 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_152 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-9)
  have I : lane104_444∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_444 := by simp [room96,z,lane104_444]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_444]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_444,Prod.ext_iff]) <;> omega

private theorem nd_147 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-5)) (add45 z (3,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-5)) (q:=(3,-2)) (u:=(1,-4)) (v:=(3,-2))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-4) (3,-2)) [(-1,1),(-1,-1),(-1,0),(0,-1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_148 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_13 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_14 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_139 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_16 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_152 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_154 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-2,(t:ℤ)+6) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-8)
  have I : lane104_832∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_832 := by simp [room96,z,lane104_832]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_832]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_832,Prod.ext_iff]) <;> omega

private theorem nd_153 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-1,-4)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-4)) (q:=(2,-1)) (u:=(0,-3)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_139 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_15 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_154 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_135 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-4)) (add45 z (3,-5)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(3,-5)) (u:=(0,-4)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-4) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_136 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_140 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_147 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_153 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_156 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-4,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-4)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(3,-1)) (u:=(1,-3)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (3,-1)) [(-1,0),(-1,1),(0,1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_13 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_14 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_15 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_16 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_158 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane104_238∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_238 := by simp [room96,z,lane104_238]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_238]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_238,Prod.ext_iff]) <;> omega

private theorem nd_159 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-3,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-9)
  have I : lane104_142∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_142 := by simp [room96,z,lane104_142]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_142]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_142,Prod.ext_iff]) <;> omega

private theorem nd_160 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-4,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-2,(t:ℤ)+7) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-9)
  have I : lane104_738∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_738 := by simp [room96,z,lane104_738]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_738]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_738,Prod.ext_iff]) <;> omega

private theorem nd_157 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+4) ((t:ℤ)-2,(t:ℤ)+6) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+6)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (-2,-5)) (add45 z (1,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-5)) (q:=(1,-2)) (u:=(-2,-4)) (v:=(1,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-2,-4) (1,-2)) [(-1,-1),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_158 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_159 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_160 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_155 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-4,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+5) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+5)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (-1,-4)) (add45 z (2,-5)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-4)) (q:=(2,-5)) (u:=(-1,-4)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-4) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_156 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_147 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_157 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_113 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (0,-4)) (add45 z (3,-4)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(3,-4)) (u:=(0,-3)) (v:=(3,-4))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-3) (3,-4)) [(-1,-1),(-1,1),(1,-1),(1,0),(0,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_114 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_130 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_35 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_133 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_135 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_155 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_164 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-5,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-5,(t:ℤ)-7)
  have I : lane96_367∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_367 := by simp [room96,z,lane96_367]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_367]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_367,Prod.ext_iff]) <;> omega

private theorem nd_165 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-6)
  have I : lane96_79∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_79 := by simp [room96,z,lane96_79]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_79]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_79,Prod.ext_iff]) <;> omega

private theorem nd_166 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-6,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-3,(t:ℤ)-7)
  have I : lane96_365∈topBook96.toList := by decide
  have fit : room96 (2*t-1) z lane96_365 := by simp [room96,z,lane96_365]; omega
  have h := topWin96 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane96_365]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane96_365,Prod.ext_iff]) <;> omega

private theorem nd_163 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-4,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (1,-3)) (add45 z (3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(1,-3)) (q:=(3,-1)) (u:=(1,-3)) (v:=(-2,-1))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-3) (-2,-1)) [(-1,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_164 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_165 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_166 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_168 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-2,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+4) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-6)
  have I : lane104_1029∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1029 := by simp [room96,z,lane104_1029]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1029]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1029,Prod.ext_iff]) <;> omega

private theorem nd_169 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-2,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-4,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-4,(t:ℤ)-7)
  have I : lane104_1027∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_1027 := by simp [room96,z,lane104_1027]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_1027]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_1027,Prod.ext_iff]) <;> omega

private theorem nd_170 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-10) ((t:ℤ)-2,(t:ℤ)+2) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-2,(t:ℤ)+5) := by
  apply symInv2
  let z : P45 := ((t:ℤ)-2,(t:ℤ)-7)
  have I : lane104_52∈topBook104.toList := by decide
  have fit : room96 (2*t-1) z lane104_52 := by simp [room96,z,lane104_52]; omega
  have h := topWin104 (n:=2*t-1) (z:=z) (k:=2*t-10) (by omega)
    I (by simp [z]; omega) fit (by simp [z,lane104_52]; omega) (by omega)
  convert h using 1 <;> (try simp [z,add45,lane104_52,Prod.ext_iff]) <;> omega

private theorem nd_167 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-9) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)+3) ((t:ℤ)-3,(t:ℤ)+4) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+4)
  have h : Win (2*t-1) ((2*t-10)+1) (add45 z (0,-3)) (add45 z (2,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-3)) (q:=(2,-1)) (u:=(1,-2)) (v:=(2,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,-2) (2,-1)) [(-1,0),(-1,1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_168 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_169 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_170 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_162 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-8) ((t:ℤ)-3,(t:ℤ)+1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-9)+1) (add45 z (0,-2)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-2)) (q:=(2,-3)) (u:=(0,-2)) (v:=(2,0))
      (f₀:=(-1,1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,-2) (2,0)) [(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_163 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_167 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_161 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-7) ((t:ℤ)-4,(t:ℤ)) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-8)+1) (add45 z (-2,-3)) (add45 z (1,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(-2,-3)) (q:=(1,-3)) (u:=(-1,-2)) (v:=(1,-3))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-2) (1,-3)) [(-1,0),(-1,1),(0,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_162 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_7 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_21 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem nd_86 {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-6) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)-1,(t:ℤ)) ((t:ℤ)-3,(t:ℤ)+3) := by
  let z : P45 := ((t:ℤ)-3,(t:ℤ)+3)
  have h : Win (2*t-1) ((2*t-7)+1) (add45 z (0,-4)) (add45 z (2,-3)) z := by
    refine stepBridge102 (z:=z) (w:=(0,-4)) (q:=(2,-3)) (u:=(-1,-3)) (v:=(2,-3))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (2,-3)) [(-1,-1),(-1,1),(0,1),(1,-1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_87 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_113 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_57 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_26 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_161 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_47 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem seam2_policy_orig {t : ℕ} (T : 38≤t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-3,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)) ((t:ℤ)-2,(t:ℤ)+2) := by
  let z : P45 := ((t:ℤ)-2,(t:ℤ)+2)
  have h : Win (2*t-1) ((2*t-6)+1) (add45 z (-1,-3)) (add45 z (5,-2)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,-3)) (q:=(5,-2)) (u:=(-1,-3)) (v:=(1,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard]; omega)
      (by simp [z,add45,OnBoard]; omega) (by decide) (by simp [z,add45,OnBoard]; omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,-3) (1,-2)) [(-1,-1),(0,1),(-1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      convert nd_1 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_3 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert nd_86 T using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

#print axioms seam2_policy_orig
end OMA.S_oeis_a225551.Round10Seam2
