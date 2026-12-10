import FlatBridge

namespace OMA.S_oeis_a225551.SixthLive49
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

private theorem northExtra41 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x+1,(d:ℤ)-1) := by
  let z : P45 := (x+1,(d:ℤ)-1)
  have I : lane104_238∈topBook104.toList := by decide
  have fit : room96 n z lane104_238 := by simp [room96,z,lane104_238]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_238] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_238,Prod.ext_iff]) <;> omega

private theorem northExtra40 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have I : lane104_244∈topBook104.toList := by decide
  have fit : room96 n z lane104_244 := by simp [room96,z,lane104_244]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_244] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_244,Prod.ext_iff]) <;> omega

private theorem northExtra39 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-1) (x,(d:ℤ)+2) (x+3,(d:ℤ)+4) (x+1,(d:ℤ)) := by
  let z : P45 := (x+1,(d:ℤ))
  have h : Win n ((2*d+3-2)+1) (add45 z (-1,2)) (add45 z (2,4)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(2,4)) (u:=(-1,2)) (v:=(2,0))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,2) (2,0)) [(-1,-1),(0,-1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra40 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra41 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra38 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x-1,(d:ℤ)) (x+2,(d:ℤ)-1) := by
  let z : P45 := (x+2,(d:ℤ)-1)
  have I : lane96_380∈topBook96.toList := by decide
  have fit : room96 n z lane96_380 := by simp [room96,z,lane96_380]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_380] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_380,Prod.ext_iff]) <;> omega

private theorem northExtra37 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x-1,(d:ℤ)) (x+2,(d:ℤ)-2) := by
  let z : P45 := (x+2,(d:ℤ)-2)
  have I : lane96_154∈topBook96.toList := by decide
  have fit : room96 n z lane96_154 := by simp [room96,z,lane96_154]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_154] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_154,Prod.ext_iff]) <;> omega

private theorem northExtra36 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x-1,(d:ℤ)) (x,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-2)
  have I : lane96_90∈topBook96.toList := by decide
  have fit : room96 n z lane96_90 := by simp [room96,z,lane96_90]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_90] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_90,Prod.ext_iff]) <;> omega

private theorem northExtra35 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-1) (x,(d:ℤ)+2) (x+3,(d:ℤ)+4) (x+1,(d:ℤ)-1) := by
  let z : P45 := (x+1,(d:ℤ)-1)
  have h : Win n ((2*d+3-2)+1) (add45 z (-1,3)) (add45 z (2,5)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(2,5)) (u:=(-1,3)) (v:=(-2,1))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,3) (-2,1)) [(-1,-1),(1,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra36 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra37 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra38 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra34 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x+1,(d:ℤ)-1) := by
  let z : P45 := (x+1,(d:ℤ)-1)
  have I : lane104_238∈topBook104.toList := by decide
  have fit : room96 n z lane104_238 := by simp [room96,z,lane104_238]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_238] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_238,Prod.ext_iff]) <;> omega

private theorem northExtra33 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x+1,(d:ℤ)-1) := by
  let z : P45 := (x+1,(d:ℤ)-1)
  have I : lane104_250∈topBook104.toList := by decide
  have fit : room96 n z lane104_250 := by simp [room96,z,lane104_250]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_250] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_250,Prod.ext_iff]) <;> omega

private theorem northExtra32 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x+1,(d:ℤ)-3) := by
  let z : P45 := (x+1,(d:ℤ)-3)
  have I : lane104_916∈topBook104.toList := by decide
  have fit : room96 n z lane104_916 := by simp [room96,z,lane104_916]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_916] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_916,Prod.ext_iff]) <;> omega

private theorem northExtra31 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have I : lane104_334∈topBook104.toList := by decide
  have fit : room96 n z lane104_334 := by simp [room96,z,lane104_334]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_334] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_334,Prod.ext_iff]) <;> omega

private theorem northExtra30 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane104_248∈topBook104.toList := by decide
  have fit : room96 n z lane104_248 := by simp [room96,z,lane104_248]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_248] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_248,Prod.ext_iff]) <;> omega

private theorem northExtra29 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x-1,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-2)
  have I : lane104_246∈topBook104.toList := by decide
  have fit : room96 n z lane104_246 := by simp [room96,z,lane104_246]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_246] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_246,Prod.ext_iff]) <;> omega

private theorem northExtra28 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+1) (x+3,(d:ℤ)) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane96_66∈topBook96.toList := by decide
  have fit : room96 n z lane96_66 := by simp [room96,z,lane96_66]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_66] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_66,Prod.ext_iff]) <;> omega

private theorem northExtra27 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have h : Win n ((2*d+3-3)+1) (add45 z (0,4)) (add45 z (3,2)) z := by
    refine stepBridge102 (z:=z) (w:=(0,4)) (q:=(3,2)) (u:=(0,3)) (v:=(3,2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,3) (3,2)) [(-1,-1),(-1,0),(-1,1),(0,1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra28 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra29 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra30 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra31 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra32 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra33 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra26 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane104_892∈topBook104.toList := by decide
  have fit : room96 n z lane104_892 := by simp [room96,z,lane104_892]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-2)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_892] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_892,Prod.ext_iff]) <;> omega

private theorem northExtra25 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+2) (x-2,(d:ℤ)) (x,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-1)
  have I : lane104_342∈topBook104.toList := by decide
  have fit : room96 n z lane104_342 := by simp [room96,z,lane104_342]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_342] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_342,Prod.ext_iff]) <;> omega

private theorem northExtra24 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+2) (x-2,(d:ℤ)) (x,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x),(d:ℤ)-3)
  have I : lane104_444∈topBook104.toList := by decide
  have fit : room96 n z lane104_444 := by simp [room96,z,lane104_444]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_444] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_444,Prod.ext_iff]) <;> omega

private theorem northExtra23 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x,(d:ℤ)+2) (x-2,(d:ℤ)) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane104_912∈topBook104.toList := by decide
  have fit : room96 n z lane104_912 := by simp [room96,z,lane104_912]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_912] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_912,Prod.ext_iff]) <;> omega

private theorem northExtra22 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x,(d:ℤ)+2) (x+3,(d:ℤ)) (x-1,(d:ℤ)-2) := by
  let z : P45 := (x-1,(d:ℤ)-2)
  have h : Win n ((2*d+3-3)+1) (add45 z (1,4)) (add45 z (4,2)) z := by
    refine stepBridge102 (z:=z) (w:=(1,4)) (q:=(4,2)) (u:=(1,4)) (v:=(-1,2))
      (f₀:=(0,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,4) (-1,2)) [(0,-1),(1,-1),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra23 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra24 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra25 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra21 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-1) (x,(d:ℤ)+2) (x+3,(d:ℤ)+4) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have h : Win n ((2*d+3-2)+1) (add45 z (0,3)) (add45 z (3,5)) z := by
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(3,5)) (u:=(0,3)) (v:=(3,1))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,3) (3,1)) [(-1,-1),(-1,0),(0,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra22 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra26 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra27 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra34 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra20 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)-2) (x+1,(d:ℤ)-1) := by
  let z : P45 := (x+1,(d:ℤ)-1)
  have I : lane104_1106∈topBook104.toList := by decide
  have fit : room96 n z lane104_1106 := by simp [room96,z,lane104_1106]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_1106] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_1106,Prod.ext_iff]) <;> omega

private theorem northExtra19 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)-2) (x-1,(d:ℤ)-1) := by
  let z : P45 := (x-1,(d:ℤ)-1)
  have I : lane104_1104∈topBook104.toList := by decide
  have fit : room96 n z lane104_1104 := by simp [room96,z,lane104_1104]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_1104] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_1104,Prod.ext_iff]) <;> omega

private theorem northExtra18 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)+4) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have h : Win n ((2*d+3-3)+1) (add45 z (-1,2)) (add45 z (3,5)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(3,5)) (u:=(-1,2)) (v:=(3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,2) (3,-1)) [(-1,0),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra19 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra20 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra17 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)-1) (x+1,(d:ℤ)-2) := by
  let z : P45 := (x+1,(d:ℤ)-2)
  have I : lane96_380∈topBook96.toList := by decide
  have fit : room96 n z lane96_380 := by simp [room96,z,lane96_380]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_380] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_380,Prod.ext_iff]) <;> omega

private theorem northExtra16 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)-1) (x+1,(d:ℤ)-3) := by
  let z : P45 := (x+1,(d:ℤ)-3)
  have I : lane96_154∈topBook96.toList := by decide
  have fit : room96 n z lane96_154 := by simp [room96,z,lane96_154]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_154] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_154,Prod.ext_iff]) <;> omega

private theorem northExtra15 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-2,(d:ℤ)-1) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane96_90∈topBook96.toList := by decide
  have fit : room96 n z lane96_90 := by simp [room96,z,lane96_90]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_90] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_90,Prod.ext_iff]) <;> omega

private theorem northExtra14 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)+4) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have h : Win n ((2*d+3-3)+1) (add45 z (-1,3)) (add45 z (3,6)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,3)) (q:=(3,6)) (u:=(-1,3)) (v:=(-2,1))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,3) (-2,1)) [(-1,-1),(1,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra15 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra16 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra17 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra13 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-3) (x,(d:ℤ)-1) := by
  let z : P45 := (x,(d:ℤ)-1)
  have I : lane104_580∈topBook104.toList := by decide
  have fit : room96 n z lane104_580 := by simp [room96,z,lane104_580]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_580] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_580,Prod.ext_iff]) <;> omega

private theorem northExtra12 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-3) (x,(d:ℤ)-2) := by
  let z : P45 := (x,(d:ℤ)-2)
  have I : lane104_578∈topBook104.toList := by decide
  have fit : room96 n z lane104_578 := by simp [room96,z,lane104_578]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_578] <;> omega) (by simp [z] <;> omega)
  convert h using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_578,Prod.ext_iff]) <;> omega

private theorem northExtra11 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-3) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane96_336∈topBook96.toList := by decide
  have fit : room96 n z lane96_336 := by simp [room96,z,lane96_336]; omega
  have h := topWin96 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane96_336] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane96_336,Prod.ext_iff]) <;> omega

private theorem northExtra10 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-4,(d:ℤ)-3) (x-2,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-2),(d:ℤ)-2)
  have I : lane104_512∈topBook104.toList := by decide
  have fit : room96 n z lane104_512 := by simp [room96,z,lane104_512]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_512] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_512,Prod.ext_iff]) <;> omega

private theorem northExtra9 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)+4) (x-1,(d:ℤ)-2) := by
  let z : P45 := (x-1,(d:ℤ)-2)
  have h : Win n ((2*d+3-3)+1) (add45 z (0,3)) (add45 z (4,6)) z := by
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(4,6)) (u:=(0,3)) (v:=(-3,-1))
      (f₀:=(-1,0)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,3) (-3,-1)) [(-1,0),(0,1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra10 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra11 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra12 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra13 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra8 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-1,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-1)
  have I : lane104_684∈topBook104.toList := by decide
  have fit : room96 n z lane104_684 := by simp [room96,z,lane104_684]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_684] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_684,Prod.ext_iff]) <;> omega

private theorem northExtra7 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-1,(d:ℤ)-2) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-2)
  have I : lane104_546∈topBook104.toList := by decide
  have fit : room96 n z lane104_546 := by simp [room96,z,lane104_546]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_546] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_546,Prod.ext_iff]) <;> omega

private theorem northExtra6 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-1,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-1),(d:ℤ)-3)
  have I : lane104_672∈topBook104.toList := by decide
  have fit : room96 n z lane104_672 := by simp [room96,z,lane104_672]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_672] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_672,Prod.ext_iff]) <;> omega

private theorem northExtra5 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-2,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-2),(d:ℤ)-3)
  have I : lane104_480∈topBook104.toList := by decide
  have fit : room96 n z lane104_480 := by simp [room96,z,lane104_480]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_480] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_480,Prod.ext_iff]) <;> omega

private theorem northExtra4 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-3,(d:ℤ)-1) := by
  let z : P45 := ((n:ℤ)-1-(x-3),(d:ℤ)-1)
  have I : lane104_700∈topBook104.toList := by decide
  have fit : room96 n z lane104_700 := by simp [room96,z,lane104_700]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_700] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_700,Prod.ext_iff]) <;> omega

private theorem northExtra3 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-3) (x-1,(d:ℤ)+1) (x-5,(d:ℤ)-4) (x-3,(d:ℤ)-3) := by
  let z : P45 := ((n:ℤ)-1-(x-3),(d:ℤ)-3)
  have I : lane104_690∈topBook104.toList := by decide
  have fit : room96 n z lane104_690 := by simp [room96,z,lane104_690]; omega
  have h := topWin104 (n:=n) (z:=z) (k:=(2*d+3-3)) (by simp [z] <;> omega)
    I (by simp [z] <;> omega) fit (by simp [z,lane104_690] <;> omega) (by simp [z] <;> omega)
  have hh := DeepArrival.FileMirror.rotateWin h
  convert hh using 1 <;> (try simp [z,add45,DeepArrival.FileMirror.rot,lane104_690,Prod.ext_iff]) <;> omega

private theorem northExtra2 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-2) (x-1,(d:ℤ)+1) (x+3,(d:ℤ)+4) (x-2,(d:ℤ)-2) := by
  let z : P45 := (x-2,(d:ℤ)-2)
  have h : Win n ((2*d+3-3)+1) (add45 z (1,3)) (add45 z (5,6)) z := by
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(5,6)) (u:=(1,3)) (v:=(-3,-2))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (1,3) (-3,-2)) [(-1,-1),(-1,1),(0,-1),(1,-1),(1,0),(1,1)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra3 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra4 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra5 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra6 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra7 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra8 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

private theorem northExtra1 {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3-1) (x,(d:ℤ)+2) (x+3,(d:ℤ)+4) (x-1,(d:ℤ)-1) := by
  let z : P45 := (x-1,(d:ℤ)-1)
  have h : Win n ((2*d+3-2)+1) (add45 z (1,3)) (add45 z (4,5)) z := by
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(4,5)) (u:=(0,2)) (v:=(4,5))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,2) (4,5)) [(-1,-1),(0,-1),(1,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra2 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra9 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra14 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra18 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

theorem newNorthHandoff {n d : ℕ} {x : ℤ} (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3) (x+1,(d:ℤ)+3) (x+3,(d:ℤ)+4) (x,(d:ℤ)) := by
  let z : P45 := (x,(d:ℤ))
  have h : Win n ((2*d+3-1)+1) (add45 z (1,3)) (add45 z (3,4)) z := by
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(3,4)) (u:=(0,2)) (v:=(3,4))
      (f₀:=(-1,-1)) (by decide) (by simp [z,add45,OnBoard] <;> omega)
      (by simp [z,add45,OnBoard] <;> omega) (by decide) (by simp [z,add45,OnBoard] <;> omega) ?_
    intro f hf
    have H : List.Perm (replies94 (0,2) (3,4)) [(-1,-1),(0,-1),(1,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl|rfl|rfl
    · refine ⟨by decide, ?_⟩
      convert northExtra1 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra21 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra35 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide, ?_⟩
      convert northExtra39 D L R using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega


/-- The same actual-board North rotation, with the full preparatory
king move and all Black replies in the generated theorem. -/
theorem trueNorthHandoff {n d : ℕ} {x : ℤ}
    (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3) (x+1,(n:ℤ)-4-d) (x+3,(n:ℤ)-5-d) (x,(n:ℤ)-1-d) := by
  have h := swapWin (DeepArrival.FileMirror.rotateWin (swapWin (newNorthHandoff D L R)))
  convert h using 1 <;> try simp [DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff] <;> omega

theorem handoff103 : Win 103 95 (49,53) (51,52) (48,56) :=
  trueNorthHandoff (d:=46) (x:=48) (by decide) (by decide) (by decide)

theorem handoff109 : Win 109 101 (52,56) (54,55) (51,59) :=
  trueNorthHandoff (d:=49) (x:=51) (by decide) (by decide) (by decide)

#check @trueNorthHandoff
#print axioms newNorthHandoff
#print axioms trueNorthHandoff
#print axioms handoff103
#print axioms handoff109
end OMA.S_oeis_a225551.SixthLive49
