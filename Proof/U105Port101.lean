import U102Bridge
import U104ZoneTop
import U105Port202

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem port105_390 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s) (s+3,s) (s+1,s-3) := by
  have id : lane96_55∈topBook96.toList := by decide
  have room : room96 n (s+1,s-3) lane96_55 := by simp [room96,lane96_55];omega
  have pay : 2*((s+1,s-3):P45).2+lane96_55.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_55];omega
  have got := topWin96 (z:=(s+1,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_55,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_391 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s) (s+3,s) (s+2,s-3) := by
  have id : lane96_34∈topBook96.toList := by decide
  have room : room96 n (s+2,s-3) lane96_34 := by simp [room96,lane96_34];omega
  have pay : 2*((s+2,s-3):P45).2+lane96_34.g.p≤((2*s-1).toNat:ℤ) := by simp [lane96_34];omega
  have got := topWin96 (z:=(s+2,s-3)) (k:=(2*s-1).toNat) (by omega) id
    (by dsimp;omega) room pay (by omega)
  convert got using 1 <;>
    (try simp [add45,lane96_34,DeepArrival.FileMirror.rot,Prod.swap,Prod.ext_iff]) <;> omega

theorem port105_392 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s+1) (s-2,s) (s,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s,s-1) (2,2)) (add45 (s,s-1) (-2,1)) (s,s-1) := by
    refine stepBridge102 (z:=(s,s-1)) (w:=(2,2)) (q:=(-2,1))
      (u:=(2,1)) (v:=(-2,1)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (2,1) (-2,1)=[(1,-1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_355 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_352 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_393 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s+1) (s-2,s) (s+1,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s+1,s-2) (1,3)) (add45 (s+1,s-2) (-3,2)) (s+1,s-2) := by
    refine stepBridge102 (z:=(s+1,s-2)) (w:=(1,3)) (q:=(-3,2))
      (u:=(1,2)) (v:=(-3,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-3,2)=[(1,0),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_357 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_356 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_354 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_353 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_394 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s+1) (s-2,s) (s+2,s-2) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s+2,s-2) (0,3)) (add45 (s+2,s-2) (-4,2)) (s+2,s-2) := by
    refine stepBridge102 (z:=(s+2,s-2)) (w:=(0,3)) (q:=(-4,2))
      (u:=(1,2)) (v:=(-4,2)) (f₀:=(1,0)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (1,2) (-4,2)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert port105_365 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_361 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_363 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_364 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert port105_362 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

theorem port105_395 {n : ℕ} {s : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3) :
    Win n (2*s-1).toNat (s+2,s+1) (s-2,s) (s+2,s-1) := by
  have sw : Win n ((2*s-1-1).toNat+1) (add45 (s+2,s-1) (0,2)) (add45 (s+2,s-1) (-4,1)) (s+2,s-1) := by
    refine stepBridge102 (z:=(s+2,s-1)) (w:=(0,2)) (q:=(-4,1))
      (u:=(0,2)) (v:=(-1,-2)) (f₀:=(1,-1)) (by decide)
      (by simp [OnBoard,add45];omega) (by simp [OnBoard,add45];omega)
      (by decide) (by simp [OnBoard,add45];omega) ?_
    intro f rep
    have R : replies94 (0,2) (-1,-2)=[(1,-1)] := by decide
    rw [R] at rep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
    rcases rep with rfl
    · refine ⟨by decide,?_⟩
      convert port105_360 size board using 1 <;>
        (try simp [add45,Prod.ext_iff]) <;> omega
  convert sw using 1 <;> (try simp [add45,Prod.ext_iff]) <;> omega

#print axioms port105_395

end OMA.S_oeis_a225551.SolUpper105
