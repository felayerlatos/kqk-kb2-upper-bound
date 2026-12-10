import RightExtraStock601
import RightExtraStock602
import RightExtraStock603
import RightExtraStock604
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightExtraStockStep_157 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-7) (s-5,s) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s) (2,2)) (add45 (s-5,s) (2,-7)) (s-5,s) := by
    refine stepBridge102 (z:=(s-5,s)) (w:=(2,2)) (q:=(2,-7))
      (u:=(2,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,2) (2,-1)=[(-1,0),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_74 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_75 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_158 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-7) (s-4,s-2) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-2) (1,4)) (add45 (s-4,s-2) (1,-5)) (s-4,s-2) := by
    refine stepBridge102 (z:=(s-4,s-2)) (w:=(1,4)) (q:=(1,-5))
      (u:=(1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_65 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_64 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_63 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_159 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-7) (s-4,s) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s) (1,2)) (add45 (s-4,s) (1,-7)) (s-4,s) := by
    refine stepBridge102 (z:=(s-4,s)) (w:=(1,2)) (q:=(1,-7))
      (u:=(1,2)) (v:=(1,-2)) (f₀:=(-1,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-2)=[(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_72 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_71 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_160 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-5) (s-5,s-2) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-2) (2,4)) (add45 (s-5,s-2) (2,-3)) (s-5,s-2) := by
    refine stepBridge102 (z:=(s-5,s-2)) (w:=(2,4)) (q:=(2,-3))
      (u:=(2,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_61 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_57 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_161 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-5) (s-5,s-1) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-5,s-1) (2,3)) (add45 (s-5,s-1) (2,-4)) (s-5,s-1) := by
    refine stepBridge102 (z:=(s-5,s-1)) (w:=(2,3)) (q:=(2,-4))
      (u:=(2,3)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,3) (1,-3)=[(-1,0),(0,1),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_58 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_62 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_60 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_59 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_162 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-5) (s-4,s-3) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-3) (1,5)) (add45 (s-4,s-3) (1,-2)) (s-4,s-3) := by
    refine stepBridge102 (z:=(s-4,s-3)) (w:=(1,5)) (q:=(1,-2))
      (u:=(1,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_50 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_47 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_46 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_163 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-3,s-5) (s-4,s-1) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-4,s-1) (1,3)) (add45 (s-4,s-1) (1,-4)) (s-4,s-1) := by
    refine stepBridge102 (z:=(s-4,s-1)) (w:=(1,3)) (q:=(1,-4))
      (u:=(1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-4)=[(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_48 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_50 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_49 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_47 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_164 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-4) (s-4,s-3) := by
  have id : lane96_829∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_829 := by simp [room96,lane96_829];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_829.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_829];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_829,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_165 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-4) (s-4,s-1) := by
  have id : lane96_841∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_841 := by simp [room96,lane96_841];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_841.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_841];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_841,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_166 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-4) (s-3,s-1) := by
  have sw : Win n ((2*s-5-1).toNat+1) (add45 (s-3,s-1) (0,3)) (add45 (s-3,s-1) (1,-3)) (s-3,s-1) := by
    refine stepBridge102 (z:=(s-3,s-1)) (w:=(0,3)) (q:=(1,-3))
      (u:=(1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-3)=[(-1,0),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_94 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_96 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_95 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_167 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-2) (s-4,s-1) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_243.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_168 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-1) (s-5,s) := by
  have id : lane96_229∈topBook96.toList := by decide
  have room : room96 n (s,s-5) lane96_229 := by simp [room96,lane96_229];omega
  have pay : 2*((s,s-5):P45).2+lane96_229.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_229];omega
  have got := topWin96 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_229,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_169 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-2,s-1) (s-5,s+1) := by
  have id : lane96_227∈topBook96.toList := by decide
  have room : room96 n (s+1,s-5) lane96_227 := by simp [room96,lane96_227];omega
  have pay : 2*((s+1,s-5):P45).2+lane96_227.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_227];omega
  have got := topWin96 (z:=(s+1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_227,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_170 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-3,s+2) (s-1,s-2) (s-3,s-1) := by
  have id : lane96_541∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_541 := by simp [room96,lane96_541];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_541.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_541];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_541,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_171 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert rightExtraStockStep_80 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_78 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_81 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_79 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_77 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_76 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_172 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert rightExtraStockStep_84 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_82 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_83 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_85 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_173 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert rightExtraStockStep_88 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_87 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_86 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_174 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert rightExtraStockStep_90 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_89 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_175 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-2,s) (s-1,s-4) (s-3,s-3) := by
  have id : lane96_243∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_243 := by simp [room96,lane96_243];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_243.g.p≤((2*s-5).toNat:ℤ) := by simp [lane96_243];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_243,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_176 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-5) := by
  have id : lane104_234∈topBook104.toList := by decide
  have room : room96 n (s-1,s-5) lane104_234 := by simp [room96,lane104_234];omega
  have pay : 2*((s-1,s-5):P45).2+lane104_234.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_234];omega
  have got := topWin104 (z:=(s-1,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_234,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_177 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s-1,s-4) := by
  have id : lane104_834∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_834 := by simp [room96,lane104_834];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_834.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_834];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_834,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_178 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-2) (s+1,s) (s,s-5) := by
  have id : lane104_836∈topBook104.toList := by decide
  have room : room96 n (s,s-5) lane104_836 := by simp [room96,lane104_836];omega
  have pay : 2*((s,s-5):P45).2+lane104_836.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_836];omega
  have got := topWin104 (z:=(s,s-5)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_836,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_179 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-5).toNat (s-1,s-1) (s+1,s-5) (s-1,s-4) := by
  have id : lane104_582∈topBook104.toList := by decide
  have room : room96 n (s-1,s-4) lane104_582 := by simp [room96,lane104_582];omega
  have pay : 2*((s-1,s-4):P45).2+lane104_582.g.p≤((2*s-5).toNat:ℤ) := by simp [lane104_582];omega
  have got := topWin104 (z:=(s-1,s-4)) (k:=(2*s-5).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane104_582,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightExtraStockStep_180 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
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
      convert rightExtraStockStep_104 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_105 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightExtraStockStep_103 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms rightExtraStockStep_180

end OMA.S_oeis_a225551.NearWestRecovery
