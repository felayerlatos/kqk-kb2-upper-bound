module
public import SolLegacy00
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr)
theorem baseNode350 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (-1,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (-1,1) (5,0) (6,2) (5,1) [] (by rfl) (by rfl) True.intro
theorem baseNode351 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (0,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,2) (0,2) (4,0) (6,2) (-1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode349 fit),⟨(liftBudget (baseNode350 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem baseNode352 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,2)) (tr a (-1,3)) (tr a (3,1)) :=
  fairMove (k:=5) fit (6,2) (-1,3) (3,1) (6,2) (0,2) [(2,1),(4,1),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode347 fit),⟨(liftBudget (baseNode348 fit) (by decide : 4≤5)),⟨(liftBudget (baseNode341 fit) (by decide : 3≤5)),⟨(liftBudget (baseNode351 fit) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem baseNode353 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (6,2)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=6) fit (6,2) (1,5) (2,2) (6,2) (-1,3) [(1,2),(3,2),(2,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode327 fit),⟨(baseNode331 fit),⟨(baseNode342 fit),⟨(baseNode352 fit),True.intro⟩⟩⟩⟩
theorem baseNode354 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,2) (1,5) (3,2) (6,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode328 fit) (by decide : 4≤5)),⟨(baseNode329 fit),⟨(liftBudget (baseNode330 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode355 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=7) fit (7,2) (1,5) (2,3) (6,2) (1,5) [(3,4),(2,2),(3,2)] (by rfl) (by rfl) ⟨(baseNode310 fit),⟨(baseNode353 fit),⟨(liftBudget (baseNode354 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem baseNode356 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (3,4)) (tr a (4,2)) :=
  fairMove (k:=3) fit (7,2) (3,4) (4,2) (6,2) (3,4) [(4,1)] (by rfl) (by rfl) ⟨(baseNode131 fit),True.intro⟩
theorem baseNode357 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=4) fit (7,2) (2,4) (5,3) (7,2) (3,4) [(4,2)] (by rfl) (by rfl) ⟨(baseNode356 fit),True.intro⟩
theorem baseNode358 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (7,2) (1,3) (4,2) (6,1) (1,3) [(3,2),(4,1)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(liftBudget (baseNode29 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode359 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (7,2) (1,3) (2,1) (6,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(baseNode33 fit),⟨(baseNode38 fit),True.intro⟩⟩⟩
theorem baseNode360 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (2,2)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,2) (2,2) (5,1) (7,2) (3,2) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode205 fit),⟨(baseNode208 fit),True.intro⟩⟩
theorem baseNode361 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (1,1) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode204 fit),True.intro⟩
theorem baseNode362 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,2) (2,2) (3,0) (7,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode361 fit),True.intro⟩
theorem baseNode363 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (2,2) (5,0) (7,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode203 fit),True.intro⟩
theorem baseNode364 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,2) (1,3) (4,1) (7,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode360 fit),⟨(baseNode362 fit),⟨(liftBudget (baseNode363 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode365 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,2) (2,4) (3,2) (7,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode358 fit),⟨(baseNode359 fit),⟨(baseNode364 fit),True.intro⟩⟩⟩
theorem baseNode366 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,2)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (7,2) (1,5) (4,3) (7,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(liftBudget (baseNode357 fit) (by decide : 5≤6)),⟨(baseNode365 fit),⟨(liftBudget (baseNode172 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode367 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (3,4) (7,2) (1,5) [(4,4),(2,3),(4,3)] (by rfl) (by rfl) ⟨(baseNode309 fit),⟨(baseNode355 fit),⟨(liftBudget (baseNode366 fit) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem baseNode368 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (4,0)) :=
  fairMove (k:=4) fit (8,2) (1,5) (4,0) (8,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode146 fit),⟨(liftBudget (baseNode147 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode369 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (8,2) (3,3) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode84 fit),True.intro⟩
theorem baseNode370 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (3,3) (5,0) (7,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode203 fit),True.intro⟩
theorem baseNode371 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (3,3) (4,0) (7,2) (3,3) [(4,1),(5,0)] (by rfl) (by rfl) ⟨(baseNode40 fit),⟨(liftBudget (baseNode370 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem baseNode372 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (3,3) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode54 fit),True.intro⟩
theorem baseNode373 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (4,1)) :=
  fairMove (k:=4) fit (8,2) (1,5) (4,1) (8,2) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode369 fit),⟨(baseNode371 fit),⟨(liftBudget (baseNode372 fit) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem baseNode374 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (1,5) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(baseNode173 fit),⟨(baseNode177 fit),⟨(baseNode185 fit),True.intro⟩⟩⟩
theorem baseNode375 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,3)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,3) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode63 fit),True.intro⟩
theorem baseNode376 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (2,4)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (2,4) (4,0) (4,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode377 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (4,2) (2,3) (3,0) (4,2) (2,4) [(4,0)] (by rfl) (by rfl) ⟨(baseNode376 fit),True.intro⟩
theorem baseNode378 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,3)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=2) fit (5,3) (2,3) (4,0) (4,2) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode377 fit),True.intro⟩
theorem baseNode379 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,3)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=3) fit (5,3) (2,4) (3,1) (5,3) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode375 fit) (by decide : 2≤3)),⟨(baseNode378 fit),True.intro⟩⟩
theorem baseNode380 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (4,2) (2,1) (5,0) (4,2) (5,1) [] (by rfl) (by rfl) True.intro
theorem baseNode381 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,3)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (5,3) (2,1) (4,0) (4,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode380 fit),True.intro⟩
theorem baseNode382 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (3,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (3,1) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem baseNode383 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (3,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (6,2) (3,1) (7,0) (6,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem baseNode384 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,3)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (5,3) (3,1) (6,0) (6,2) (3,1) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode382 fit),⟨(baseNode383 fit),True.intro⟩⟩
theorem baseNode385 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,3)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (5,3) (2,1) (5,0) (5,3) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode384 fit),True.intro⟩
theorem baseNode386 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,3)) (tr a (2,4)) (tr a (4,1)) :=
  fairMove (k:=3) fit (5,3) (2,4) (4,1) (5,3) (2,1) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode381 fit) (by decide : 2≤3)),⟨(baseNode385 fit),True.intro⟩⟩
theorem baseNode387 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,3)) (tr a (2,5)) (tr a (3,2)) :=
  fairMove (k:=4) fit (5,3) (2,5) (3,2) (5,3) (2,4) [(3,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode379 fit),⟨(baseNode386 fit),True.intro⟩⟩
theorem baseNode388 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,3)) (tr a (2,5)) (tr a (3,3)) :=
  fairMove (k:=5) fit (6,3) (2,5) (3,3) (5,3) (2,5) [(3,2)] (by rfl) (by rfl) ⟨(baseNode387 fit),True.intro⟩
theorem baseNode389 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,3)) (tr a (2,5)) (tr a (4,4)) :=
  fairMove (k:=6) fit (7,3) (2,5) (4,4) (6,3) (2,5) [(3,3)] (by rfl) (by rfl) ⟨(baseNode388 fit),True.intro⟩
theorem baseNode390 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,3)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,3) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(baseNode87 fit),True.intro⟩
theorem baseNode391 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (6,2) (4,3) (5,0) (6,2) (4,4) [(6,0)] (by rfl) (by rfl) ⟨(baseNode191 fit),True.intro⟩
theorem baseNode392 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,3)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,3) (4,3) (6,0) (6,2) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode391 fit),True.intro⟩
theorem baseNode393 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,3)) (tr a (4,4)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,3) (4,4) (5,1) (7,3) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode390 fit) (by decide : 2≤3)),⟨(baseNode392 fit),True.intro⟩⟩
theorem baseNode394 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (6,2) (4,1) (7,0) (6,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem baseNode395 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,3)) (tr a (4,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (7,3) (4,1) (6,0) (6,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(baseNode394 fit),True.intro⟩
theorem baseNode396 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (5,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (5,1) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem baseNode397 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (5,1)) (tr a (9,0)) :=
  fairMove (k:=0) fit (8,2) (5,1) (9,0) (8,2) (9,1) [] (by rfl) (by rfl) True.intro
theorem baseNode398 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,3)) (tr a (5,1)) (tr a (8,0)) :=
  fairMove (k:=1) fit (7,3) (5,1) (8,0) (8,2) (5,1) [(7,0),(9,0)] (by rfl) (by rfl) ⟨(baseNode396 fit),⟨(baseNode397 fit),True.intro⟩⟩
theorem baseNode399 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,3)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=2) fit (7,3) (4,1) (7,0) (7,3) (5,1) [(8,0)] (by rfl) (by rfl) ⟨(baseNode398 fit),True.intro⟩
theorem baseNode400 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,3)) (tr a (4,4)) (tr a (6,1)) :=
  fairMove (k:=3) fit (7,3) (4,4) (6,1) (7,3) (4,1) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode395 fit) (by decide : 2≤3)),⟨(baseNode399 fit),True.intro⟩⟩
theorem baseNode401 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,3)) (tr a (4,5)) (tr a (5,2)) :=
  fairMove (k:=4) fit (7,3) (4,5) (5,2) (7,3) (4,4) [(5,1),(6,1)] (by rfl) (by rfl) ⟨(baseNode393 fit),⟨(baseNode400 fit),True.intro⟩⟩
theorem baseNode402 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,3)) (tr a (2,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (7,3) (2,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(baseNode401 fit),True.intro⟩
theorem baseNode403 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (2,5)) (tr a (5,4)) :=
  fairMove (k:=7) fit (8,2) (2,5) (5,4) (7,3) (2,5) [(4,4),(5,3)] (by rfl) (by rfl) ⟨(baseNode389 fit),⟨(liftBudget (baseNode402 fit) (by decide : 6≤7)),True.intro⟩⟩
theorem baseNode404 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,2)) (tr a (2,5)) (tr a (4,4)) :=
  fairMove (k:=6) fit (7,2) (2,5) (4,4) (6,3) (2,5) [(3,3)] (by rfl) (by rfl) ⟨(baseNode388 fit),True.intro⟩
theorem baseNode405 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (3,2)) :=
  fairMove (k:=4) fit (6,1) (0,3) (3,2) (5,1) (0,3) [(2,2),(3,1)] (by rfl) (by rfl) ⟨(baseNode62 fit),⟨(liftBudget (baseNode65 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode406 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=4) fit (6,1) (0,3) (1,1) (5,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode62 fit),⟨(baseNode69 fit),⟨(baseNode74 fit),True.intro⟩⟩⟩
theorem baseNode407 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,1) (0,3) (3,1) (6,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode137 fit),⟨(baseNode140 fit),⟨(baseNode141 fit),True.intro⟩⟩⟩
theorem baseNode408 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (2,2)) :=
  fairMove (k:=5) fit (7,2) (0,3) (2,2) (6,1) (0,3) [(3,2),(1,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode405 fit),⟨(baseNode406 fit),⟨(baseNode407 fit),True.intro⟩⟩⟩
theorem baseNode409 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,2) (2,3) (5,2) (7,2) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode40 fit),True.intro⟩
theorem baseNode410 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,2) (2,3) (3,1) (6,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode137 fit),⟨(baseNode140 fit),⟨(baseNode141 fit),True.intro⟩⟩⟩
theorem baseNode411 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,2) (2,3) (5,1) (7,2) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode169 fit),⟨(liftBudget (baseNode170 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode412 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,2) (0,3) (4,2) (7,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode409 fit) (by decide : 4≤5)),⟨(baseNode410 fit),⟨(liftBudget (baseNode411 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode413 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,2) (1,2) (4,1) (6,1) (1,2) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(baseNode6 fit),⟨(baseNode10 fit),True.intro⟩⟩
theorem baseNode414 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,2) (0,1) (3,0) (7,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode361 fit),True.intro⟩
theorem baseNode415 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,2) (1,2) (2,0) (7,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode414 fit),True.intro⟩
theorem baseNode416 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (1,2) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode204 fit),True.intro⟩
theorem baseNode417 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=5) fit (7,2) (0,3) (3,1) (7,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode413 fit),⟨(baseNode415 fit),⟨(liftBudget (baseNode416 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode418 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,2) (1,2) (3,1) (6,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode96 fit),⟨(baseNode98 fit),⟨(liftBudget (baseNode99 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode419 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (1,2)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,2) (1,2) (5,1) (7,2) (3,2) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode205 fit),⟨(baseNode208 fit),True.intro⟩⟩
theorem baseNode420 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (0,1) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode204 fit),True.intro⟩
theorem baseNode421 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (0,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (0,1) (6,0) (7,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem baseNode422 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,2) (1,2) (5,0) (7,2) (0,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode420 fit),⟨(liftBudget (baseNode421 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem baseNode423 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (4,1)) :=
  fairMove (k:=5) fit (7,2) (0,3) (4,1) (7,2) (1,2) [(3,1),(5,1),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode418 fit),⟨(liftBudget (baseNode419 fit) (by decide : 4≤5)),⟨(liftBudget (baseNode416 fit) (by decide : 3≤5)),⟨(liftBudget (baseNode422 fit) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem baseNode424 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,2)) (tr a (2,5)) (tr a (3,2)) :=
  fairMove (k:=6) fit (7,2) (2,5) (3,2) (7,2) (0,3) [(2,2),(4,2),(3,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode408 fit),⟨(baseNode412 fit),⟨(baseNode417 fit),⟨(baseNode423 fit),True.intro⟩⟩⟩⟩
theorem baseNode425 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,2)) (tr a (2,5)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,2) (2,5) (4,2) (7,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode409 fit) (by decide : 4≤5)),⟨(baseNode410 fit),⟨(liftBudget (baseNode411 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode426 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (2,5)) (tr a (3,3)) :=
  fairMove (k:=7) fit (8,2) (2,5) (3,3) (7,2) (2,5) [(4,4),(3,2),(4,2)] (by rfl) (by rfl) ⟨(baseNode404 fit),⟨(baseNode424 fit),⟨(liftBudget (baseNode425 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem baseNode427 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (2,5)) (tr a (5,3)) :=
  fairMove (k:=6) fit (8,2) (2,5) (5,3) (8,2) (3,4) [(6,3),(4,2),(6,2)] (by rfl) (by rfl) ⟨(liftBudget (baseNode197 fit) (by decide : 5≤6)),⟨(baseNode198 fit),⟨(liftBudget (baseNode200 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode428 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (4,4) (8,2) (2,5) [(5,4),(3,3),(5,3)] (by rfl) (by rfl) ⟨(baseNode403 fit),⟨(baseNode426 fit),⟨(liftBudget (baseNode427 fit) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem baseNode429 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (4,2)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (4,2) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode182 fit),⟨(liftBudget (baseNode183 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode430 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,5)) (tr a (5,0)) :=
  fairMove (k:=3) fit (8,2) (1,5) (5,0) (8,2) (4,2) [(6,1)] (by rfl) (by rfl) ⟨(baseNode429 fit),True.intro⟩
theorem baseNode431 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,5)) (tr a (5,2)) :=
  fairMove (k:=5) fit (8,2) (1,5) (5,2) (8,2) (3,3) [(6,2),(4,1),(6,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode179 fit) (by decide : 4≤5)),⟨(baseNode180 fit),⟨(liftBudget (baseNode184 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode432 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (2,4) (4,3) (7,1) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(baseNode246 fit),⟨(baseNode247 fit),⟨(liftBudget (baseNode248 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode433 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (2,4) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(baseNode196 fit),True.intro⟩
theorem baseNode434 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (2,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (2,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(baseNode199 fit),True.intro⟩
theorem baseNode435 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (1,5)) (tr a (5,3)) :=
  fairMove (k:=7) fit (8,2) (1,5) (5,3) (8,2) (2,4) [(4,3),(6,3),(5,2),(6,2)] (by rfl) (by rfl) ⟨(baseNode432 fit),⟨(liftBudget (baseNode433 fit) (by decide : 5≤7)),⟨(liftBudget (baseNode185 fit) (by decide : 6≤7)),⟨(liftBudget (baseNode434 fit) (by decide : 4≤7)),True.intro⟩⟩⟩⟩
theorem baseNode436 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,3)) (tr a (3,5)) (tr a (4,3)) :=
  fairMove (k:=5) fit (7,3) (3,5) (4,3) (6,3) (3,5) [(4,2)] (by rfl) (by rfl) ⟨(baseNode307 fit),True.intro⟩
theorem baseNode437 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,3)) (tr a (3,5)) (tr a (5,4)) :=
  fairMove (k:=6) fit (8,3) (3,5) (5,4) (7,3) (3,5) [(4,3)] (by rfl) (by rfl) ⟨(baseNode436 fit),True.intro⟩
theorem baseNode438 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,3)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,3) (5,3) (6,0) (7,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(baseNode181 fit),True.intro⟩
theorem baseNode439 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (8,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (8,3) (6,0) (6,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem baseNode440 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=1) fit (6,2) (5,3) (7,0) (6,2) (8,3) [(6,0)] (by rfl) (by rfl) ⟨(baseNode439 fit),True.intro⟩
theorem baseNode441 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,2) (5,3) (6,0) (6,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(baseNode440 fit),True.intro⟩
theorem baseNode442 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,3)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=3) fit (8,3) (5,3) (7,0) (7,2) (5,3) [(6,0)] (by rfl) (by rfl) ⟨(baseNode441 fit),True.intro⟩
theorem baseNode443 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,3)) (tr a (5,4)) (tr a (6,1)) :=
  fairMove (k:=4) fit (8,3) (5,4) (6,1) (8,3) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode438 fit) (by decide : 2≤4)),⟨(baseNode442 fit),True.intro⟩⟩
theorem baseNode444 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (5,1)) (tr a (8,0)) :=
  fairMove (k:=0) fit (7,2) (5,1) (8,0) (7,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem baseNode445 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,3)) (tr a (5,1)) (tr a (7,0)) :=
  fairMove (k:=1) fit (8,3) (5,1) (7,0) (7,2) (5,1) [(8,0)] (by rfl) (by rfl) ⟨(baseNode444 fit),True.intro⟩
theorem baseNode446 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,3)) (tr a (5,1)) (tr a (8,0)) :=
  fairMove (k:=1) fit (8,3) (5,1) (8,0) (8,2) (5,1) [(7,0),(9,0)] (by rfl) (by rfl) ⟨(baseNode396 fit),⟨(baseNode397 fit),True.intro⟩⟩
theorem baseNode447 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,3)) (tr a (5,4)) (tr a (7,1)) :=
  fairMove (k:=2) fit (8,3) (5,4) (7,1) (8,3) (5,1) [(7,0),(8,0)] (by rfl) (by rfl) ⟨(baseNode445 fit),⟨(baseNode446 fit),True.intro⟩⟩
theorem baseNode448 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,3)) (tr a (5,5)) (tr a (6,2)) :=
  fairMove (k:=5) fit (8,3) (5,5) (6,2) (8,3) (5,4) [(6,1),(7,1)] (by rfl) (by rfl) ⟨(baseNode443 fit),⟨(liftBudget (baseNode447 fit) (by decide : 3≤5)),True.intro⟩⟩
theorem baseNode449 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,3)) (tr a (3,5)) (tr a (6,3)) :=
  fairMove (k:=6) fit (8,3) (3,5) (6,3) (8,3) (5,5) [(6,2)] (by rfl) (by rfl) ⟨(baseNode448 fit),True.intro⟩
theorem baseNode450 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (3,5)) (tr a (6,4)) :=
  fairMove (k:=7) fit (8,2) (3,5) (6,4) (8,3) (3,5) [(5,4),(6,3)] (by rfl) (by rfl) ⟨(baseNode437 fit),⟨(baseNode449 fit),True.intro⟩⟩
theorem baseNode451 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (3,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (3,5) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(baseNode173 fit),⟨(baseNode177 fit),⟨(baseNode185 fit),True.intro⟩⟩⟩
theorem baseNode452 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (3,5)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (3,5) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(baseNode196 fit),True.intro⟩
theorem baseNode453 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (5,4) (8,2) (3,5) [(6,4),(4,3),(6,3)] (by rfl) (by rfl) ⟨(baseNode450 fit),⟨(liftBudget (baseNode451 fit) (by decide : 7≤8)),⟨(liftBudget (baseNode452 fit) (by decide : 5≤8)),True.intro⟩⟩⟩
theorem baseNode454 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,5)) (tr a (6,1)) :=
  fairMove (k:=3) fit (8,2) (1,5) (6,1) (8,2) (4,2) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode155 fit),⟨(baseNode158 fit),True.intro⟩⟩
theorem baseNode455 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (6,2)) :=
  fairMove (k:=4) fit (8,2) (1,5) (6,2) (8,2) (3,3) [(5,2),(6,1)] (by rfl) (by rfl) ⟨(baseNode369 fit),⟨(liftBudget (baseNode184 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode456 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (6,3)) :=
  fairMove (k:=6) fit (8,2) (1,5) (6,3) (8,2) (2,4) [(5,3),(5,2),(6,2)] (by rfl) (by rfl) ⟨(baseNode173 fit),⟨(baseNode185 fit),⟨(liftBudget (baseNode434 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode457 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,3)) (tr a (4,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,3) (4,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(baseNode401 fit),True.intro⟩
theorem baseNode458 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (9,3)) (tr a (4,5)) (tr a (6,4)) :=
  fairMove (k:=6) fit (9,3) (4,5) (6,4) (8,3) (4,5) [(5,3)] (by rfl) (by rfl) ⟨(baseNode457 fit),True.intro⟩
theorem baseNode459 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=0) fit (8,2) (6,3) (8,0) (8,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem baseNode460 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (9,3)) (tr a (6,3)) (tr a (7,0)) :=
  fairMove (k:=1) fit (9,3) (6,3) (7,0) (8,2) (6,3) [(8,0)] (by rfl) (by rfl) ⟨(baseNode459 fit),True.intro⟩
theorem baseNode461 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (9,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (9,3) (7,0) (7,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem baseNode462 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=1) fit (7,2) (6,3) (8,0) (7,2) (9,3) [(7,0)] (by rfl) (by rfl) ⟨(baseNode461 fit),True.intro⟩
theorem baseNode463 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (6,3)) (tr a (7,0)) :=
  fairMove (k:=2) fit (8,2) (6,3) (7,0) (7,2) (6,3) [(8,0)] (by rfl) (by rfl) ⟨(baseNode462 fit),True.intro⟩
theorem baseNode464 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (9,3)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=3) fit (9,3) (6,3) (8,0) (8,2) (6,3) [(7,0)] (by rfl) (by rfl) ⟨(baseNode463 fit),True.intro⟩
theorem baseNode465 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (9,3)) (tr a (6,4)) (tr a (7,1)) :=
  fairMove (k:=4) fit (9,3) (6,4) (7,1) (9,3) (6,3) [(7,0),(8,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode460 fit) (by decide : 2≤4)),⟨(baseNode464 fit),True.intro⟩⟩
theorem baseNode466 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (9,2)) (tr a (7,3)) (tr a (9,0)) :=
  fairMove (k:=0) fit (9,2) (7,3) (9,0) (9,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem baseNode467 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (9,3)) (tr a (7,3)) (tr a (8,0)) :=
  fairMove (k:=1) fit (9,3) (7,3) (8,0) (9,2) (7,3) [(9,0)] (by rfl) (by rfl) ⟨(baseNode466 fit),True.intro⟩
theorem baseNode468 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (10,3)) (tr a (8,0)) :=
  fairMove (k:=0) fit (8,2) (10,3) (8,0) (8,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem baseNode469 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,2)) (tr a (7,3)) (tr a (9,0)) :=
  fairMove (k:=1) fit (8,2) (7,3) (9,0) (8,2) (10,3) [(8,0)] (by rfl) (by rfl) ⟨(baseNode468 fit),True.intro⟩
theorem baseNode470 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (9,2)) (tr a (7,3)) (tr a (8,0)) :=
  fairMove (k:=2) fit (9,2) (7,3) (8,0) (8,2) (7,3) [(9,0)] (by rfl) (by rfl) ⟨(baseNode469 fit),True.intro⟩
theorem baseNode471 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (9,3)) (tr a (7,3)) (tr a (9,0)) :=
  fairMove (k:=3) fit (9,3) (7,3) (9,0) (9,2) (7,3) [(8,0)] (by rfl) (by rfl) ⟨(baseNode470 fit),True.intro⟩
theorem baseNode472 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (9,3)) (tr a (6,4)) (tr a (8,1)) :=
  fairMove (k:=4) fit (9,3) (6,4) (8,1) (9,3) (7,3) [(8,0),(9,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode467 fit) (by decide : 2≤4)),⟨(baseNode471 fit),True.intro⟩⟩
theorem baseNode473 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (9,3)) (tr a (6,5)) (tr a (7,2)) :=
  fairMove (k:=5) fit (9,3) (6,5) (7,2) (9,3) (6,4) [(7,1),(8,1)] (by rfl) (by rfl) ⟨(baseNode465 fit),⟨(baseNode472 fit),True.intro⟩⟩
theorem baseNode474 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (9,3)) (tr a (4,5)) (tr a (7,3)) :=
  fairMove (k:=6) fit (9,3) (4,5) (7,3) (9,3) (6,5) [(7,2)] (by rfl) (by rfl) ⟨(baseNode473 fit),True.intro⟩
theorem baseNode475 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (4,5)) (tr a (7,4)) :=
  fairMove (k:=7) fit (8,2) (4,5) (7,4) (9,3) (4,5) [(6,4),(7,3)] (by rfl) (by rfl) ⟨(baseNode458 fit),⟨(baseNode474 fit),True.intro⟩⟩
theorem baseNode476 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (4,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,2) (4,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(baseNode401 fit),True.intro⟩
theorem baseNode477 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (6,4) (8,2) (4,5) [(7,4),(5,3)] (by rfl) (by rfl) ⟨(baseNode475 fit),⟨(liftBudget (baseNode476 fit) (by decide : 6≤8)),True.intro⟩⟩
end OMA.S_oeis_a225551.SolCert
