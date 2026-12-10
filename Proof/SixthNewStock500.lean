import SixthNewStock600
import SixthNewStock601
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthNewStockStep_29 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-2) (s,s-5) (s-3,s-4) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-4) (1,2)) (add45 (s-3,s-4) (3,-1)) (s-3,s-4) := by
    refine stepBridge102 (z:=(s-3,s-4)) (w:=(1,2)) (q:=(3,-1))
      (u:=(1,2)) (v:=(-3,-1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-3,-1)=[(1,0),(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_7 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_6 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_30 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_4 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_2 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_5 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_3 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_1 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_0 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_31 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_10 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_8 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_9 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_11 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_32 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_14 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_13 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_12 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_33 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_16 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_15 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_34 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s-1) (s,s-4) (s-3,s-3) := by
  have id : lane104_529∈topBook104.toList := by decide
  have room : room96 n (s-3,s-3) lane104_529 := by simp [room96,lane104_529];omega
  have pay : 2*((s-3,s-3):P45).2+lane104_529.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_529];omega
  have got := topWin104 (z:=(s-3,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane104_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_35 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-5) := by
  have id : lane104_234∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_234 := by simp [room96,lane104_234];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_234.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_234];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_234,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_36 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-4) := by
  have id : lane104_834∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_834 := by simp [room96,lane104_834];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_834.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_834];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_834,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_37 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s,s-5) := by
  have id : lane104_836∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_836 := by simp [room96,lane104_836];omega
  have pay : 2*((s,s-5):P45).2+lane104_836.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_836];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_836,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_38 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-5) (s-1,s-4) := by
  have id : lane104_582∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_582 := by simp [room96,lane104_582];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_582.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_582];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_582,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_39 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_24 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_25 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_23 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_40 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_22 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_21 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_20 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_41 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_27 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_28 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_26 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_42 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert sixthNewStockStep_19 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_18 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthNewStockStep_17 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthNewStockStep_43 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s+2,s-2) (s+5,s) (s+4,s-3) := by
  have id : lane96_236∈topBook96.toList := by decide
  have room : room96 n (s+4,s-3) lane96_236 := by simp [room96,lane96_236];omega
  have pay : 2*((s+4,s-3):P45).2+lane96_236.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_236];omega
  have got := topWin96 (z:=(s+4,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_236,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthNewStockStep_43

end OMA.S_oeis_a225551.NearWestRecovery
