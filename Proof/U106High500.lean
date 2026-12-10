import U102Bridge
import U104ZoneTop
import U106High600
import U106High601

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem high106_27 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s) (s-3,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-5) (1,3)) (add45 (s-3,s-5) (4,5)) (s-3,s-5) := by
    refine stepBridge102 (z:=(s-3,s-5)) (w:=(1,3)) (q:=(4,5))
      (u:=(1,3)) (v:=(-3,-2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-3,-2)=[(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_4 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_2 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_5 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_3 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_1 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_0 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_28 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s) (s-2,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-5) (0,3)) (add45 (s-2,s-5) (3,5)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(0,3)) (q:=(3,5))
      (u:=(0,3)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,3) (-3,-1)=[(1,0),(-1,0),(0,1),(1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_8 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_6 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_7 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_9 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_29 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s) (s-1,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-5) (-1,3)) (add45 (s-1,s-5) (2,5)) (s-1,s-5) := by
    refine stepBridge102 (z:=(s-1,s-5)) (w:=(-1,3)) (q:=(2,5))
      (u:=(-1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_12 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_11 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_10 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_30 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s+1,s) (s-1,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-4) (-1,2)) (add45 (s-1,s-4) (2,4)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(-1,2)) (q:=(2,4))
      (u:=(-1,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (2,0)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_14 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_13 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_31 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-5) := by
  have id : lane104_234∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_234 := by simp [room96,lane104_234];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_234.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_234];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_234,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_32 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-4) := by
  have id : lane104_834∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_834 := by simp [room96,lane104_834];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_834.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_834];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_834,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_33 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s,s-5) := by
  have id : lane104_836∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_836 := by simp [room96,lane104_836];omega
  have pay : 2*((s,s-5):P45).2+lane104_836.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_836];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_836,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_34 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-3,s-6) := by
  have id : lane104_455∈topBook104.toList := by decide
  have room : room96 n (s-3,s-6) lane104_455 := by simp [room96,lane104_455];omega
  have pay : 2*((s-3,s-6):P45).2+lane104_455.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_455];omega
  have got := topWin104 (z:=(s-3,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_455,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_35 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-3,s-5) := by
  have id : lane104_459∈topBook104.toList := by decide
  have room : room96 n (s-3,s-5) lane104_459 := by simp [room96,lane104_459];omega
  have pay : 2*((s-3,s-5):P45).2+lane104_459.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_459];omega
  have got := topWin104 (z:=(s-3,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_459,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_36 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-3,s-4) := by
  have id : lane104_919∈topBook104.toList := by decide
  have room : room96 n (s-3,s-4) lane104_919 := by simp [room96,lane104_919];omega
  have pay : 2*((s-3,s-4):P45).2+lane104_919.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_919];omega
  have got := topWin104 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_919,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_37 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-2,s-6) := by
  have id : lane104_915∈topBook104.toList := by decide
  have room : room96 n (s-2,s-6) lane104_915 := by simp [room96,lane104_915];omega
  have pay : 2*((s-2,s-6):P45).2+lane104_915.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_915];omega
  have got := topWin104 (z:=(s-2,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_915,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_38 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-1,s-6) := by
  have id : lane104_355∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_355 := by simp [room96,lane104_355];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_355.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_355];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_355,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_39 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-4,s-2) (s-1,s-4) := by
  have id : lane104_227∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_227 := by simp [room96,lane104_227];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_227.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_227];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_40 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-3,s-6) (s-2,s-4) := by
  have id : lane96_445∈topBook96.toList := by decide
  have room : room96 n (s-2,s-4) lane96_445 := by simp [room96,lane96_445];omega
  have pay : 2*((s-2,s-4):P45).2+lane96_445.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_445];omega
  have got := topWin96 (z:=(s-2,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_445,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_41 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-3,s-6) (s,s-5) := by
  have id : lane96_24∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_24 := by simp [room96,lane96_24];omega
  have pay : 2*((s,s-5):P45).2+lane96_24.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_24];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_24,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_42 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-3,s-6) (s,s-4) := by
  have id : lane96_146∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_146 := by simp [room96,lane96_146];omega
  have pay : 2*((s,s-4):P45).2+lane96_146.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_146];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_146,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_43 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s-2,s-5) (s,s-4) := by
  have id : lane96_198∈topBook96.toList := by decide
  have room : room96 n (s,s-4) lane96_198 := by simp [room96,lane96_198];omega
  have pay : 2*((s,s-4):P45).2+lane96_198.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_198];omega
  have got := topWin96 (z:=(s,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_198,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_44 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-5) (s-1,s-4) := by
  have id : lane104_582∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_582 := by simp [room96,lane104_582];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_582.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_582];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_582,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_45 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-2,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-5) (1,4)) (add45 (s-2,s-5) (3,2)) (s-2,s-5) := by
    refine stepBridge102 (z:=(s-2,s-5)) (w:=(1,4)) (q:=(3,2))
      (u:=(1,4)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_22 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_23 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_21 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_46 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-2,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-2,s-4) (1,3)) (add45 (s-2,s-4) (3,1)) (s-2,s-4) := by
    refine stepBridge102 (z:=(s-2,s-4)) (w:=(1,3)) (q:=(3,1))
      (u:=(1,3)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_20 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_19 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_18 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_47 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s-1,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-1,s-4) (0,3)) (add45 (s-1,s-4) (2,1)) (s-1,s-4) := by
    refine stepBridge102 (z:=(s-1,s-4)) (w:=(0,3)) (q:=(2,1))
      (u:=(1,2)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_25 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_26 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_24 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_48 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-3) (s,s-5) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s,s-5) (-1,4)) (add45 (s,s-5) (1,2)) (s,s-5) := by
    refine stepBridge102 (z:=(s,s-5)) (w:=(-1,4)) (q:=(1,2))
      (u:=(-1,3)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,3) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert high106_17 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert high106_15 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem high106_49 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+3,s-4) (s-1,s-6) := by
  have id : lane104_468∈topBook104.toList := by decide
  have room : room96 n (s-1,s-6) lane104_468 := by simp [room96,lane104_468];omega
  have pay : 2*((s-1,s-6):P45).2+lane104_468.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_468];omega
  have got := topWin104 (z:=(s-1,s-6)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_468,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem high106_50 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+3,s-4) (s-1,s-5) := by
  have id : lane104_472∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_472 := by simp [room96,lane104_472];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_472.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_472];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_472,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms high106_50

end OMA.S_oeis_a225551.SolUpper106
