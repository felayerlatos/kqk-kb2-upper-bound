import RightStock305
import RightStock306
import RightStock307
import U102Bridge
import U104ZoneTop

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem rightStockStep_852 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-2,s-6) (s-3,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-3,s-2) (1,3)) (add45 (s-3,s-2) (1,-4)) (s-3,s-2) := by
    refine stepBridge102 (z:=(s-3,s-2)) (w:=(1,3)) (q:=(1,-4))
      (u:=(1,2)) (v:=(1,-4)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-4)=[(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_725 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_727 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_726 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_724 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_853 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-2,s) (s-4,s-3) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-3,s-4) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-3,s-4):P45).2+lane96_609.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-3,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_854 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-2,s) (s-4,s-1) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-1,s-4) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-1,s-4):P45).2+lane96_255.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-1,s-4)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_855 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s-2,s) (s-3,s-3) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_611.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_856 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s,s-4) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (0,4)) (add45 (s-2,s-3) (2,-1)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(0,4)) (q:=(2,-1))
      (u:=(0,4)) (v:=(1,-2)) (f₀:=(0,1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,4) (1,-2)=[(0,1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_748 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_747 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_746 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_857 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s,s-4) (s-2,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-1) (0,2)) (add45 (s-2,s-1) (2,-3)) (s-2,s-1) := by
    refine stepBridge102 (z:=(s-2,s-1)) (w:=(0,2)) (q:=(2,-3))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_749 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_858 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s,s-4) (s-1,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-2) (-1,3)) (add45 (s-1,s-2) (1,-2)) (s-1,s-2) := by
    refine stepBridge102 (z:=(s-1,s-2)) (w:=(-1,3)) (q:=(1,-2))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_732 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_859 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-2,s+1) (s,s-4) (s-1,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-1) (-1,2)) (add45 (s-1,s-1) (1,-3)) (s-1,s-1) := by
    refine stepBridge102 (z:=(s-1,s-1)) (w:=(-1,2)) (q:=(1,-3))
      (u:=(-1,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_752 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_860 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s-2,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-3) (1,3)) (add45 (s-2,s-3) (6,3)) (s-2,s-3) := by
    refine stepBridge102 (z:=(s-2,s-3)) (w:=(1,3)) (q:=(6,3))
      (u:=(1,3)) (v:=(4,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,3) (4,1)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_764 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_761 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_762 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_763 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_760 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_861 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s-2,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-2,s-2) (1,2)) (add45 (s-2,s-2) (6,2)) (s-2,s-2) := by
    refine stepBridge102 (z:=(s-2,s-2)) (w:=(1,2)) (q:=(6,2))
      (u:=(1,2)) (v:=(1,-3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (1,-3)=[(-1,0),(0,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_755 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_757 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_756 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_862 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s-1,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-3) (0,3)) (add45 (s-1,s-3) (5,3)) (s-1,s-3) := by
    refine stepBridge102 (z:=(s-1,s-3)) (w:=(0,3)) (q:=(5,3))
      (u:=(1,2)) (v:=(5,3)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (5,3)=[(1,0),(-1,0),(0,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_773 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_769 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_771 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_770 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_768 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_863 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s-1,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-2) (0,2)) (add45 (s-1,s-2) (5,2)) (s-1,s-2) := by
    refine stepBridge102 (z:=(s-1,s-2)) (w:=(0,2)) (q:=(5,2))
      (u:=(0,2)) (v:=(1,-2)) (f₀:=(-1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (1,-2)=[(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_758 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_864 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s,s-3) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-3) (-1,3)) (add45 (s,s-3) (4,3)) (s,s-3) := by
    refine stepBridge102 (z:=(s,s-3)) (w:=(-1,3)) (q:=(4,3))
      (u:=(0,2)) (v:=(4,3)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (4,3)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_772 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_774 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_771 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_865 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s,s-2) (-1,2)) (add45 (s,s-2) (4,2)) (s,s-2) := by
    refine stepBridge102 (z:=(s,s-2)) (w:=(-1,2)) (q:=(4,2))
      (u:=(-1,2)) (v:=(2,0)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-1,2) (2,0)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_765 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_764 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_866 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s+1,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+1,s-2) (-2,2)) (add45 (s+1,s-2) (3,2)) (s+1,s-2) := by
    refine stepBridge102 (z:=(s+1,s-2)) (w:=(-2,2)) (q:=(3,2))
      (u:=(-2,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,2) (1,2)=[(0,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_767 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_766 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_867 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s) (s+4,s) (s+1,s-1) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s+1,s-1) (-2,1)) (add45 (s+1,s-1) (3,1)) (s+1,s-1) := by
    refine stepBridge102 (z:=(s+1,s-1)) (w:=(-2,1)) (q:=(3,1))
      (u:=(-2,0)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (-2,0) (3,1)=[(1,0),(0,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_754 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert rightStockStep_753 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem rightStockStep_868 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s-5) (s-3,s-2) := by
  have id : lane96_529∈topBook96.toList := by decide
  have room : room96 n (s-2,s-3) lane96_529 := by simp [room96,lane96_529];omega
  have pay : 2*((s-2,s-3):P45).2+lane96_529.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_529];omega
  have got := topWin96 (z:=(s-2,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_529,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_869 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s-5) (s-3,s-1) := by
  have id : lane96_571∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_571 := by simp [room96,lane96_571];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_571.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_571];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_571,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_870 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s-5) (s-3,s) := by
  have id : lane96_523∈topBook96.toList := by decide
  have room : room96 n (s,s-3) lane96_523 := by simp [room96,lane96_523];omega
  have pay : 2*((s,s-3):P45).2+lane96_523.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_523];omega
  have got := topWin96 (z:=(s,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_523,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_871 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s-5) (s-2,s-2) := by
  have id : lane96_535∈topBook96.toList := by decide
  have room : room96 n (s-2,s-2) lane96_535 := by simp [room96,lane96_535];omega
  have pay : 2*((s-2,s-2):P45).2+lane96_535.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_535];omega
  have got := topWin96 (z:=(s-2,s-2)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_535,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_872 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s) (s-3,s-3) := by
  have id : lane96_609∈topBook96.toList := by decide
  have room : room96 n (s-3,s-3) lane96_609 := by simp [room96,lane96_609];omega
  have pay : 2*((s-3,s-3):P45).2+lane96_609.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_609];omega
  have got := topWin96 (z:=(s-3,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_609,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_873 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s) (s-3,s-1) := by
  have id : lane96_255∈topBook96.toList := by decide
  have room : room96 n (s-1,s-3) lane96_255 := by simp [room96,lane96_255];omega
  have pay : 2*((s-1,s-3):P45).2+lane96_255.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_255];omega
  have got := topWin96 (z:=(s-1,s-3)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_255,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_874 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s-1,s) (s-2,s-3) := by
  have id : lane96_611∈topBook96.toList := by decide
  have room : room96 n (s-3,s-2) lane96_611 := by simp [room96,lane96_611];omega
  have pay : 2*((s-3,s-2):P45).2+lane96_611.g.p≤((2*s-2).toNat:ℤ) := by simp [lane96_611];omega
  have got := topWin96 (z:=(s-3,s-2)) (k:=(2*s-2).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert swapWin got using 1 <;>
    (try simp [add45,lane96_611,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem rightStockStep_875 {n : ℕ} {s : ℤ} (size : 36≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-2).toNat (s-1,s+1) (s+1,s-3) (s-1,s-2) := by
  have sw : Win n ((2*s-2-1).toNat+1) (add45 (s-1,s-2) (0,3)) (add45 (s-1,s-2) (2,-1)) (s-1,s-2) := by
    refine stepBridge102 (z:=(s-1,s-2)) (w:=(0,3)) (q:=(2,-1))
      (u:=(0,2)) (v:=(2,-1)) (f₀:=(-1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (2,-1)=[(-1,0)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert rightStockStep_759 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms rightStockStep_875

end OMA.S_oeis_a225551.NearWestRecovery
