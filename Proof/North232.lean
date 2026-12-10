import FlatBridge

namespace OMA.S_oeis_a225551.SixthEastFlat
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

private theorem northExtra22 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-1) (x+1,(d:ℤ)-3) := by
  let z : P45 := (x+1,(d:ℤ)-3)
  have I : lane104_398∈topBook104.toList := by decide
  have fit : room96 n z lane104_398 := by simp [room96,z,lane104_398]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane104_398];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_398,Prod.ext_iff]) <;> omega

private theorem northExtra21 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-1) (x,(d:ℤ)-3) := by
  let z : P45 := (x,(d:ℤ)-3)
  have I : lane96_456∈topBook96.toList := by decide
  have fit : room96 n z lane96_456 := by simp [room96,z,lane96_456]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_456];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_456,Prod.ext_iff]) <;> omega

private theorem northExtra20 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-1) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane96_364∈topBook96.toList := by decide
  have fit : room96 n z lane96_364 := by simp [room96,z,lane96_364]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_364];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_364,Prod.ext_iff]) <;> omega

private theorem northExtra19 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-1) (x-1,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-2)
  have I : lane96_78∈topBook96.toList := by decide
  have fit : room96 n z lane96_78 := by simp [room96,z,lane96_78]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_78];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_78,Prod.ext_iff]) <;> omega

private theorem northExtra18 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-1) (x+1,(d:ℤ)-2) := by
  let z : P45 := (x+1,(d:ℤ)-2)
  have I : lane104_400∈topBook104.toList := by decide
  have fit : room96 n z lane104_400 := by simp [room96,z,lane104_400]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane104_400];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_400,Prod.ext_iff]) <;> omega

private theorem northExtra17 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+4) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have h : Win n ((2*d+2-3)+1) (add45 z (-1,3)) (add45 z (1,6)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(1,6)) (u:=(-1,3)) (v:=(-4,1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,3) (-4,1)) [(1,0),(-1,0),(-1,-1),(0,-1),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra18 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra19 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra20 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra21 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra22 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra16 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x,(d:ℤ)-3) := by
  let z : P45 := (x,(d:ℤ)-3)
  have I : lane96_290∈topBook96.toList := by decide
  have fit : room96 n z lane96_290 := by simp [room96,z,lane96_290]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_290];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_290,Prod.ext_iff]) <;> omega

private theorem northExtra15 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane96_20∈topBook96.toList := by decide
  have fit : room96 n z lane96_20 := by simp [room96,z,lane96_20]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_20];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_20,Prod.ext_iff]) <;> omega

private theorem northExtra14 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane96_498∈topBook96.toList := by decide
  have fit : room96 n z lane96_498 := by simp [room96,z,lane96_498]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_498];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_498,Prod.ext_iff]) <;> omega

private theorem northExtra13 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have I : lane96_54∈topBook96.toList := by decide
  have fit : room96 n z lane96_54 := by simp [room96,z,lane96_54]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_54];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_54,Prod.ext_iff]) <;> omega

private theorem northExtra12 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+4) (x-1,(d:ℤ)-2) := by
  let z : P45 := (x-1,(d:ℤ)-2)
  have h : Win n ((2*d+2-3)+1) (add45 z (0,3)) (add45 z (2,6)) z := by
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(2,6)) (u:=(0,3)) (v:=(-1,3))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,3) (-1,3)) [(1,0),(0,1),(0,-1),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra13 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra14 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra15 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra16 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra11 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have I : lane96_54∈topBook96.toList := by decide
  have fit : room96 n z lane96_54 := by simp [room96,z,lane96_54]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_54];omega) (by simp [z];omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_54,Prod.ext_iff]) <;> omega

private theorem northExtra10 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)+1) (x-1,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-2)
  have I : lane96_34∈topBook96.toList := by decide
  have fit : room96 n z lane96_34 := by simp [room96,z,lane96_34]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-3)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_34];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_34,Prod.ext_iff]) <;> omega

private theorem northExtra9 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x-1,(d:ℤ)+1) (x+1,(d:ℤ)+4) (x-1,(d:ℤ)-1) := by
  let z : P45 := (x-1,(d:ℤ)-1)
  have h : Win n ((2*d+2-3)+1) (add45 z (0,2)) (add45 z (2,5)) z := by
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(2,5)) (u:=(0,2)) (v:=(-1,2))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,2) (-1,2)) [(0,-1),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra10 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra11 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra8 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-1) (x,(d:ℤ)+2) (x+1,(d:ℤ)+4) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have h : Win n ((2*d+2-2)+1) (add45 z (0,3)) (add45 z (1,5)) z := by
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(1,5)) (u:=(-1,2)) (v:=(1,5))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,2) (1,5)) [(-1,0),(-1,-1),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra9 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra12 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra17 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra7 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x,(d:ℤ)+2) (x-3,(d:ℤ)) (x,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-2)
  have I : lane96_364∈topBook96.toList := by decide
  have fit : room96 n z lane96_364 := by simp [room96,z,lane96_364]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-2)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_364];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_364,Prod.ext_iff]) <;> omega

private theorem northExtra6 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x,(d:ℤ)+2) (x-3,(d:ℤ)) (x-2,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-2),(d:ℤ)-2)
  have I : lane96_366∈topBook96.toList := by decide
  have fit : room96 n z lane96_366 := by simp [room96,z,lane96_366]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-2)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_366];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_366,Prod.ext_iff]) <;> omega

private theorem northExtra5 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x,(d:ℤ)+2) (x-3,(d:ℤ)) (x,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-1)
  have I : lane96_78∈topBook96.toList := by decide
  have fit : room96 n z lane96_78 := by simp [room96,z,lane96_78]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-2)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_78];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_78,Prod.ext_iff]) <;> omega

private theorem northExtra4 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-1) (x,(d:ℤ)+2) (x+1,(d:ℤ)+4) (x-1,(d:ℤ)-1) := by
  let z : P45 := (x-1,(d:ℤ)-1)
  have h : Win n ((2*d+2-2)+1) (add45 z (1,3)) (add45 z (2,5)) z := by
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(2,5)) (u:=(1,3)) (v:=(-2,1))
      (f₀:=(1,0)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,3) (-2,1)) [(1,0),(-1,-1),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra5 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra6 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra7 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra3 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x,(d:ℤ)+2) (x-3,(d:ℤ)) (x,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-1)
  have I : lane96_78∈topBook96.toList := by decide
  have fit : room96 n z lane96_78 := by simp [room96,z,lane96_78]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-2)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_78];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_78,Prod.ext_iff]) <;> omega

private theorem northExtra2 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-2) (x,(d:ℤ)+2) (x-3,(d:ℤ)) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane96_110∈topBook96.toList := by decide
  have fit : room96 n z lane96_110 := by simp [room96,z,lane96_110]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+2-2)) (by simp [z];omega)
    I (by simp [z];omega) fit (by simp [z,lane96_110];omega) (by simp [z];omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_110,Prod.ext_iff]) <;> omega

private theorem northExtra1 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2-1) (x,(d:ℤ)+2) (x+1,(d:ℤ)+4) (x-1,(d:ℤ)) := by
  let z : P45 := (x-1,(d:ℤ))
  have h : Win n ((2*d+2-2)+1) (add45 z (1,2)) (add45 z (2,4)) z := by
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(2,4)) (u:=(1,2)) (v:=(-2,0))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,2) (-2,0)) [(0,-1),(1,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra2 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra3 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem shortNorth232 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+5≤x) (R : x+d+8≤(n:ℤ)) :
    Win n (2*d+2) (x-1,(d:ℤ)+3) (x+1,(d:ℤ)+4) (x,(d:ℤ)) := by
  let z : P45 := (x,(d:ℤ))
  have h : Win n ((2*d+2-1)+1) (add45 z (-1,3)) (add45 z (1,4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(1,4)) (u:=(0,2)) (v:=(1,4))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard];omega)
      (by simp [z,add45,OnBoard];omega) (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,2) (1,4)) [(-1,0),(-1,-1),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra1 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra4 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra8 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

#check @shortNorth232
#print axioms shortNorth232
end OMA.S_oeis_a225551.SixthEastFlat
