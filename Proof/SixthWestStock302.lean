import SixthWestStock404
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem sixthWestStockStep_445 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+4,s-5) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-5) (-3,5)) (add45 (s+4,s-5) (1,-3)) (s+4,s-5) := by
    refine stepBridge102 (z:=(s+4,s-5)) (w:=(-3,5)) (q:=(1,-3))
      (u:=(-2,4)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,4) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_393 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_396 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_395 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_394 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_446 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-8) (s+4,s-4) := by
  have sw : Win n ((2*s-3-1).toNat+1) (add45 (s+4,s-4) (-3,4)) (add45 (s+4,s-4) (1,-4)) (s+4,s-4) := by
    refine stepBridge102 (z:=(s+4,s-4)) (w:=(-3,4)) (q:=(1,-4))
      (u:=(-3,4)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-3,4) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_392 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_391 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert sixthWestStockStep_390 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_447 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-2) (s+3,s-5) := by
  have id : lane104_2∈topBook104.toList := by decide
  have room : room96 n (s+3,s-5) lane104_2 := by simp [room96,lane104_2];omega
  have pay : 2*((s+3,s-5):P45).2+lane104_2.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_2];omega
  have got := topWin104 (z:=(s+3,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_2,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_448 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-2) (s+3,s-3) := by
  have id : lane104_102∈topBook104.toList := by decide
  have room : room96 n (s+3,s-3) lane104_102 := by simp [room96,lane104_102];omega
  have pay : 2*((s+3,s-3):P45).2+lane104_102.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_102];omega
  have got := topWin104 (z:=(s+3,s-3)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_102,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem sixthWestStockStep_449 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-3).toNat (s+1,s) (s+5,s-2) (s+4,s-5) := by
  have id : lane104_166∈topBook104.toList := by decide
  have room : room96 n (s+4,s-5) lane104_166 := by simp [room96,lane104_166];omega
  have pay : 2*((s+4,s-5):P45).2+lane104_166.g.p≤((2*s-3).toNat:ℤ) := by simp [lane104_166];omega
  have got := topWin104 (z:=(s+4,s-5)) (k:=(2*s-3).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_166,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

#print axioms sixthWestStockStep_449

end OMA.S_oeis_a225551.NearWestRecovery
