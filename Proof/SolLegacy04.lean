module
public import SolLegacy03
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr)
theorem edgeNode350 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (4,2)) (tr a (7,0)) :=
  fairMove (k:=2) fit (8,2) (4,2) (7,0) (7,2) (4,2) [(8,0)] (by rfl) (by rfl) ⟨(edgeNode349 fit),True.intro⟩
theorem edgeNode351 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (3,2)) (tr a (6,1)) :=
  fairMove (k:=3) fit (8,2) (3,2) (6,1) (8,2) (4,2) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode347 fit),⟨(edgeNode350 fit),True.intro⟩⟩
theorem edgeNode352 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (3,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (3,2) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode18 fit),True.intro⟩
theorem edgeNode353 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,2)) (tr a (3,2)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (3,2) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode16 fit),True.intro⟩
theorem edgeNode354 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (2,3) (5,1) (8,2) (3,2) [(6,1),(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode351 fit),⟨(edgeNode352 fit),⟨(liftBudget (edgeNode353 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode355 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (8,2) (1,3) (4,2) (8,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(edgeNode342 fit),⟨(edgeNode346 fit),⟨(edgeNode354 fit),True.intro⟩⟩⟩
theorem edgeNode356 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=4) fit (6,0) (2,3) (5,2) (7,1) (2,3) [(4,2),(5,1)] (by rfl) (by rfl) ⟨(edgeNode339 fit),⟨(liftBudget (edgeNode341 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode357 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,0)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,0) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode128 fit),True.intro⟩
theorem edgeNode358 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (6,0) (1,3) (4,2) (6,0) (2,3) [(5,2),(3,1)] (by rfl) (by rfl) ⟨(edgeNode356 fit),⟨(liftBudget (edgeNode357 fit) (by decide : 3≤5)),True.intro⟩⟩
theorem edgeNode359 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,0) (1,3) (2,1) (5,0) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode275 fit),⟨(edgeNode276 fit),⟨(edgeNode278 fit),True.intro⟩⟩⟩
theorem edgeNode360 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,0)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,0) (2,2) (3,0) (6,0) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode55 fit),True.intro⟩
theorem edgeNode361 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (6,0) (1,3) (4,1) (6,0) (2,2) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode360 fit),True.intro⟩
theorem edgeNode362 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=6) fit (7,1) (1,3) (3,2) (6,0) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode358 fit),⟨(liftBudget (edgeNode359 fit) (by decide : 5≤6)),⟨(liftBudget (edgeNode361 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem edgeNode363 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=4) fit (6,0) (1,2) (4,1) (6,0) (2,2) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode360 fit),True.intro⟩
theorem edgeNode364 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=4) fit (6,0) (1,2) (2,0) (6,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode198 fit),True.intro⟩
theorem edgeNode365 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=5) fit (7,1) (1,2) (3,1) (6,0) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode363 fit),⟨(edgeNode364 fit),⟨(edgeNode199 fit),True.intro⟩⟩⟩
theorem edgeNode366 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=6) fit (7,1) (1,3) (2,0) (7,1) (1,2) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode365 fit),True.intro⟩
theorem edgeNode367 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (1,3) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode368 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=7) fit (8,2) (1,3) (2,1) (7,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode362 fit),⟨(edgeNode366 fit),⟨(liftBudget (edgeNode367 fit) (by decide : 4≤7)),True.intro⟩⟩⟩
theorem edgeNode369 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=5) fit (8,2) (1,3) (4,1) (8,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode331 fit),⟨(edgeNode332 fit),⟨(liftBudget (edgeNode333 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode370 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=8) fit (8,2) (1,5) (3,2) (8,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode355 fit) (by decide : 6≤8)),⟨(edgeNode368 fit),⟨(liftBudget (edgeNode369 fit) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem edgeNode371 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,3)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=6) fit (6,3) (1,5) (3,4) (5,3) (1,5) [(2,3)] (by rfl) (by rfl) ⟨(edgeNode86 fit),True.intro⟩
theorem edgeNode372 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (4,4)) :=
  fairMove (k:=7) fit (7,2) (1,5) (4,4) (6,3) (1,5) [(3,4),(4,3)] (by rfl) (by rfl) ⟨(edgeNode371 fit),⟨(liftBudget (edgeNode234 fit) (by decide : 6≤7)),True.intro⟩⟩
theorem edgeNode373 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (3,4)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,2) (3,4) (4,1) (6,2) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode139 fit),⟨(liftBudget (edgeNode140 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode374 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (3,4)) (tr a (4,2)) :=
  fairMove (k:=3) fit (7,2) (3,4) (4,2) (6,2) (3,4) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode373 fit),True.intro⟩
theorem edgeNode375 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=4) fit (7,2) (2,4) (5,3) (7,2) (3,4) [(4,2)] (by rfl) (by rfl) ⟨(edgeNode374 fit),True.intro⟩
theorem edgeNode376 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,2) (2,4) (3,2) (7,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode309 fit),⟨(edgeNode310 fit),⟨(edgeNode321 fit),True.intro⟩⟩⟩
theorem edgeNode377 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,2)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode244 fit),True.intro⟩
theorem edgeNode378 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (4,3) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode379 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (4,4)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,2) (4,4) (5,1) (7,2) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode377 fit),⟨(liftBudget (edgeNode378 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode380 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,2) (2,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(edgeNode379 fit),True.intro⟩
theorem edgeNode381 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,2)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (7,2) (1,5) (4,3) (7,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode375 fit) (by decide : 5≤6)),⟨(edgeNode376 fit),⟨(liftBudget (edgeNode380 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem edgeNode382 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=7) fit (7,2) (1,5) (2,3) (6,2) (1,5) [(3,4),(2,2),(3,2)] (by rfl) (by rfl) ⟨(edgeNode87 fit),⟨(edgeNode127 fit),⟨(liftBudget (edgeNode142 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem edgeNode383 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (3,4) (7,2) (1,5) [(4,4),(4,3),(2,3)] (by rfl) (by rfl) ⟨(edgeNode372 fit),⟨(liftBudget (edgeNode381 fit) (by decide : 7≤8)),⟨(edgeNode382 fit),True.intro⟩⟩⟩
theorem edgeNode384 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (8,2) (1,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode385 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (1,1) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode386 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (4,0)) :=
  fairMove (k:=4) fit (8,2) (1,5) (4,0) (8,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode384 fit),⟨(liftBudget (edgeNode385 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode387 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=6) fit (8,2) (1,2) (3,1) (7,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode200 fit),⟨(liftBudget (edgeNode201 fit) (by decide : 5≤6)),⟨(liftBudget (edgeNode206 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem edgeNode388 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,2)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (1,2) (5,1) (8,2) (3,2) [(6,1),(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode351 fit),⟨(edgeNode352 fit),⟨(liftBudget (edgeNode353 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode389 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (0,1) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode18 fit),True.intro⟩
theorem edgeNode390 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,2)) (tr a (0,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (0,1) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode16 fit),True.intro⟩
theorem edgeNode391 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=4) fit (8,2) (1,2) (5,0) (8,2) (0,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode389 fit),⟨(liftBudget (edgeNode390 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem edgeNode392 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (1,5)) (tr a (4,1)) :=
  fairMove (k:=7) fit (8,2) (1,5) (4,1) (8,2) (1,2) [(3,1),(5,1),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode387 fit),⟨(liftBudget (edgeNode388 fit) (by decide : 5≤7)),⟨(liftBudget (edgeNode337 fit) (by decide : 4≤7)),⟨(liftBudget (edgeNode391 fit) (by decide : 5≤7)),True.intro⟩⟩⟩⟩
theorem edgeNode393 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=3) fit (6,2) (2,4) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode92 fit),True.intro⟩
theorem edgeNode394 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=4) fit (7,2) (2,4) (4,3) (6,2) (2,4) [(3,2)] (by rfl) (by rfl) ⟨(edgeNode393 fit),True.intro⟩
theorem edgeNode395 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,2) (2,4) (5,3) (7,2) (2,4) [(4,3),(5,2)] (by rfl) (by rfl) ⟨(edgeNode394 fit),⟨(liftBudget (edgeNode380 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode396 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=4) fit (7,1) (2,4) (4,3) (6,2) (2,4) [(3,2)] (by rfl) (by rfl) ⟨(edgeNode393 fit),True.intro⟩
theorem edgeNode397 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,1) (2,4) (3,1) (7,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode339 fit),⟨(edgeNode344 fit),⟨(edgeNode345 fit),True.intro⟩⟩⟩
theorem edgeNode398 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,1) (2,4) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode158 fit),⟨(edgeNode164 fit),⟨(edgeNode165 fit),True.intro⟩⟩⟩
theorem edgeNode399 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (8,2) (2,4) (3,2) (7,1) (2,4) [(4,3),(3,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode396 fit),⟨(edgeNode397 fit),⟨(edgeNode398 fit),True.intro⟩⟩⟩
theorem edgeNode400 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (4,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (8,2) (4,3) (5,1) (7,1) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode340 fit),True.intro⟩
theorem edgeNode401 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (3,3)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (3,3) (6,2) (8,2) (4,3) [(5,1)] (by rfl) (by rfl) ⟨(edgeNode400 fit),True.intro⟩
theorem edgeNode402 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (8,2) (3,3) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode158 fit),⟨(edgeNode164 fit),⟨(edgeNode165 fit),True.intro⟩⟩⟩
theorem edgeNode403 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (5,3) (7,0) (7,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode404 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,2)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (5,3) (6,0) (7,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode403 fit),True.intro⟩
theorem edgeNode405 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (5,3) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode406 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (3,3)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (3,3) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode404 fit),⟨(liftBudget (edgeNode405 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode407 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=5) fit (8,2) (2,4) (5,2) (8,2) (3,3) [(6,2),(4,1),(6,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode401 fit) (by decide : 4≤5)),⟨(edgeNode402 fit),⟨(liftBudget (edgeNode406 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode408 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (1,5) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(edgeNode395 fit),⟨(edgeNode399 fit),⟨(edgeNode407 fit),True.intro⟩⟩⟩
theorem edgeNode409 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,3)) (tr a (2,5)) (tr a (4,4)) :=
  fairMove (k:=6) fit (7,3) (2,5) (4,4) (6,3) (2,5) [(3,3)] (by rfl) (by rfl) ⟨(edgeNode222 fit),True.intro⟩
theorem edgeNode410 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,3)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,3) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode244 fit),True.intro⟩
theorem edgeNode411 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,3)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,3) (4,3) (6,0) (6,2) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode247 fit),True.intro⟩
theorem edgeNode412 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,3)) (tr a (4,4)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,3) (4,4) (5,1) (7,3) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode410 fit) (by decide : 2≤3)),⟨(edgeNode411 fit),True.intro⟩⟩
theorem edgeNode413 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (6,2) (4,1) (7,0) (6,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode414 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,3)) (tr a (4,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (7,3) (4,1) (6,0) (6,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode413 fit),True.intro⟩
theorem edgeNode415 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (4,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (4,1) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode416 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (4,1)) (tr a (8,0)) :=
  fairMove (k:=0) fit (7,2) (4,1) (8,0) (7,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode417 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,3)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=1) fit (7,3) (4,1) (7,0) (7,2) (4,1) [(6,0),(8,0)] (by rfl) (by rfl) ⟨(edgeNode415 fit),⟨(edgeNode416 fit),True.intro⟩⟩
theorem edgeNode418 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,3)) (tr a (4,4)) (tr a (6,1)) :=
  fairMove (k:=2) fit (7,3) (4,4) (6,1) (7,3) (4,1) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode414 fit),⟨(edgeNode417 fit),True.intro⟩⟩
theorem edgeNode419 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,3)) (tr a (4,5)) (tr a (5,2)) :=
  fairMove (k:=4) fit (7,3) (4,5) (5,2) (7,3) (4,4) [(5,1),(6,1)] (by rfl) (by rfl) ⟨(edgeNode412 fit),⟨(liftBudget (edgeNode418 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode420 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,3)) (tr a (2,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (7,3) (2,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode419 fit),True.intro⟩
theorem edgeNode421 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (2,5)) (tr a (5,4)) :=
  fairMove (k:=7) fit (8,2) (2,5) (5,4) (7,3) (2,5) [(4,4),(5,3)] (by rfl) (by rfl) ⟨(edgeNode409 fit),⟨(liftBudget (edgeNode420 fit) (by decide : 6≤7)),True.intro⟩⟩
theorem edgeNode422 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,2)) (tr a (2,5)) (tr a (4,4)) :=
  fairMove (k:=6) fit (7,2) (2,5) (4,4) (6,3) (2,5) [(3,3)] (by rfl) (by rfl) ⟨(edgeNode222 fit),True.intro⟩
theorem edgeNode423 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,1) (0,3) (1,0) (2,2) (0,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode235 fit),True.intro⟩
theorem edgeNode424 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=2) fit (4,1) (0,3) (1,1) (3,1) (0,3) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode423 fit),True.intro⟩
theorem edgeNode425 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (2,2)) :=
  fairMove (k:=3) fit (5,1) (0,3) (2,2) (4,1) (0,3) [(1,1)] (by rfl) (by rfl) ⟨(edgeNode424 fit),True.intro⟩
theorem edgeNode426 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,1)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,1) (0,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode128 fit),True.intro⟩
theorem edgeNode427 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (3,2)) :=
  fairMove (k:=4) fit (6,1) (0,3) (3,2) (5,1) (0,3) [(2,2),(3,1)] (by rfl) (by rfl) ⟨(edgeNode425 fit),⟨(liftBudget (edgeNode426 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode428 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,2)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=2) fit (4,2) (0,3) (1,1) (3,1) (0,3) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode423 fit),True.intro⟩
theorem edgeNode429 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (0,3) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode4 fit),True.intro⟩
theorem edgeNode430 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,1) (0,3) (1,0) (4,2) (0,3) [(1,1),(2,0)] (by rfl) (by rfl) ⟨(edgeNode428 fit),⟨(liftBudget (edgeNode429 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode431 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (3,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (0,1) (3,0) (3,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode432 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (0,1) (2,0) (3,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode431 fit),True.intro⟩
theorem edgeNode433 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (0,1) (4,0) (4,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode434 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (5,1) (0,1) (3,0) (4,2) (0,1) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode432 fit),⟨(liftBudget (edgeNode433 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode435 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,1) (0,3) (2,0) (5,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode434 fit),True.intro⟩
theorem edgeNode436 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=4) fit (6,1) (0,3) (1,1) (5,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode425 fit),⟨(edgeNode430 fit),⟨(edgeNode435 fit),True.intro⟩⟩⟩
theorem edgeNode437 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,1) (2,3) (4,2) (6,2) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode129 fit),True.intro⟩
theorem edgeNode438 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (2,0) (5,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode121 fit),True.intro⟩
theorem edgeNode439 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode11 fit),True.intro⟩
theorem edgeNode440 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (2,3) (3,0) (6,1) (0,1) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode438 fit),⟨(edgeNode439 fit),True.intro⟩⟩
theorem edgeNode441 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,1) (2,3) (4,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode190 fit),True.intro⟩
theorem edgeNode442 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,1) (0,3) (3,1) (6,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode437 fit),⟨(edgeNode440 fit),⟨(edgeNode441 fit),True.intro⟩⟩⟩
theorem edgeNode443 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (2,2)) :=
  fairMove (k:=5) fit (7,2) (0,3) (2,2) (6,1) (0,3) [(3,2),(1,1),(3,1)] (by rfl) (by rfl) ⟨(edgeNode427 fit),⟨(edgeNode436 fit),⟨(edgeNode442 fit),True.intro⟩⟩⟩
theorem edgeNode444 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,2) (2,3) (5,2) (7,2) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode157 fit),True.intro⟩
theorem edgeNode445 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,2) (2,3) (3,1) (6,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode437 fit),⟨(edgeNode440 fit),⟨(edgeNode441 fit),True.intro⟩⟩⟩
theorem edgeNode446 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,2) (2,3) (5,1) (7,2) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode377 fit),⟨(liftBudget (edgeNode378 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode447 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,2) (0,3) (4,2) (7,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode444 fit) (by decide : 4≤5)),⟨(edgeNode445 fit),⟨(liftBudget (edgeNode446 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode448 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=3) fit (6,1) (1,2) (3,1) (5,2) (1,2) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode122 fit),⟨(edgeNode125 fit),True.intro⟩⟩
theorem edgeNode449 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,2) (1,2) (4,1) (6,1) (1,2) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(edgeNode448 fit),⟨(edgeNode306 fit),True.intro⟩⟩
theorem edgeNode450 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,2) (0,1) (3,0) (7,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode318 fit),True.intro⟩
theorem edgeNode451 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,2) (1,2) (2,0) (7,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode450 fit),True.intro⟩
theorem edgeNode452 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (1,2) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode312 fit),True.intro⟩
theorem edgeNode453 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=5) fit (7,2) (0,3) (3,1) (7,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode449 fit),⟨(edgeNode451 fit),⟨(liftBudget (edgeNode452 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode454 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,2) (1,2) (4,1) (6,2) (2,2) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode325 fit),⟨(edgeNode328 fit),True.intro⟩⟩
theorem edgeNode455 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (0,1) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode160 fit),True.intro⟩
theorem edgeNode456 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,2) (1,2) (2,0) (6,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode455 fit),True.intro⟩
theorem edgeNode457 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (1,2) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode159 fit),True.intro⟩
theorem edgeNode458 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,2) (1,2) (3,1) (6,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode454 fit),⟨(edgeNode456 fit),⟨(liftBudget (edgeNode457 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode459 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (1,2)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,2) (1,2) (5,1) (7,2) (3,2) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode313 fit),⟨(edgeNode316 fit),True.intro⟩⟩
theorem edgeNode460 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (0,1) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode312 fit),True.intro⟩
theorem edgeNode461 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (0,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (0,1) (6,0) (7,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode462 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,2) (1,2) (5,0) (7,2) (0,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode460 fit),⟨(liftBudget (edgeNode461 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem edgeNode463 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (0,3)) (tr a (4,1)) :=
  fairMove (k:=5) fit (7,2) (0,3) (4,1) (7,2) (1,2) [(3,1),(5,1),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode458 fit),⟨(liftBudget (edgeNode459 fit) (by decide : 4≤5)),⟨(liftBudget (edgeNode452 fit) (by decide : 3≤5)),⟨(liftBudget (edgeNode462 fit) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem edgeNode464 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,2)) (tr a (2,5)) (tr a (3,2)) :=
  fairMove (k:=6) fit (7,2) (2,5) (3,2) (7,2) (0,3) [(2,2),(4,2),(3,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode443 fit),⟨(edgeNode447 fit),⟨(edgeNode453 fit),⟨(edgeNode463 fit),True.intro⟩⟩⟩⟩
theorem edgeNode465 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (2,5)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,2) (2,5) (4,2) (7,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode444 fit) (by decide : 4≤5)),⟨(edgeNode445 fit),⟨(liftBudget (edgeNode446 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode466 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (2,5)) (tr a (3,3)) :=
  fairMove (k:=7) fit (8,2) (2,5) (3,3) (7,2) (2,5) [(4,4),(3,2),(4,2)] (by rfl) (by rfl) ⟨(edgeNode422 fit),⟨(edgeNode464 fit),⟨(liftBudget (edgeNode465 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem edgeNode467 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (4,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (8,2) (4,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(edgeNode379 fit),True.intro⟩
theorem edgeNode468 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (3,4) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode467 fit),True.intro⟩
theorem edgeNode469 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (3,4)) (tr a (4,2)) :=
  fairMove (k:=5) fit (8,2) (3,4) (4,2) (8,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(edgeNode342 fit),⟨(edgeNode346 fit),⟨(edgeNode354 fit),True.intro⟩⟩⟩
theorem edgeNode470 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (5,4)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (5,4) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode404 fit),⟨(liftBudget (edgeNode405 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode471 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (3,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (3,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(edgeNode470 fit),True.intro⟩
theorem edgeNode472 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (2,5)) (tr a (5,3)) :=
  fairMove (k:=6) fit (8,2) (2,5) (5,3) (8,2) (3,4) [(6,3),(4,2),(6,2)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode468 fit) (by decide : 5≤6)),⟨(edgeNode469 fit),⟨(liftBudget (edgeNode471 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem edgeNode473 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (4,4) (8,2) (2,5) [(5,4),(3,3),(5,3)] (by rfl) (by rfl) ⟨(edgeNode421 fit),⟨(edgeNode466 fit),⟨(liftBudget (edgeNode472 fit) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem edgeNode474 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,2)) (tr a (1,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (1,1) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode16 fit),True.intro⟩
theorem edgeNode475 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (5,0)) :=
  fairMove (k:=4) fit (8,2) (1,5) (5,0) (8,2) (1,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),⟨(liftBudget (edgeNode474 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem edgeNode476 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (1,5)) (tr a (5,2)) :=
  fairMove (k:=5) fit (8,2) (1,5) (5,2) (8,2) (3,3) [(6,2),(4,1),(6,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode401 fit) (by decide : 4≤5)),⟨(edgeNode402 fit),⟨(liftBudget (edgeNode406 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode477 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,4)) (tr a (5,3)) :=
  fairMove (k:=4) fit (8,2) (3,4) (5,3) (7,2) (3,4) [(4,2)] (by rfl) (by rfl) ⟨(edgeNode374 fit),True.intro⟩
theorem edgeNode478 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (3,4)) (tr a (6,3)) :=
  fairMove (k:=5) fit (7,1) (3,4) (6,3) (8,2) (3,4) [(5,3),(6,2)] (by rfl) (by rfl) ⟨(edgeNode477 fit),⟨(liftBudget (edgeNode471 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode479 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (3,4)) (tr a (4,2)) :=
  fairMove (k:=3) fit (7,1) (3,4) (4,2) (6,2) (3,4) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode373 fit),True.intro⟩
theorem edgeNode480 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=6) fit (7,1) (2,4) (5,3) (7,1) (3,4) [(6,3),(4,2)] (by rfl) (by rfl) ⟨(edgeNode478 fit),⟨(liftBudget (edgeNode479 fit) (by decide : 4≤6)),True.intro⟩⟩
theorem edgeNode481 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,1) (2,4) (3,2) (7,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode148 fit),⟨(edgeNode156 fit),⟨(edgeNode166 fit),True.intro⟩⟩⟩
theorem edgeNode482 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (7,1) (3,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode146 fit),True.intro⟩
theorem edgeNode483 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (2,4) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode482 fit),True.intro⟩
theorem edgeNode484 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=7) fit (8,2) (2,4) (4,3) (7,1) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(edgeNode480 fit),⟨(liftBudget (edgeNode481 fit) (by decide : 6≤7)),⟨(liftBudget (edgeNode483 fit) (by decide : 4≤7)),True.intro⟩⟩⟩
theorem edgeNode485 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (2,4) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode467 fit),True.intro⟩
theorem edgeNode486 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (2,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (2,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(edgeNode470 fit),True.intro⟩
theorem edgeNode487 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,3)) :=
  fairMove (k:=8) fit (8,2) (1,5) (5,3) (8,2) (2,4) [(4,3),(6,3),(5,2),(6,2)] (by rfl) (by rfl) ⟨(edgeNode484 fit),⟨(liftBudget (edgeNode485 fit) (by decide : 5≤8)),⟨(liftBudget (edgeNode407 fit) (by decide : 6≤8)),⟨(liftBudget (edgeNode486 fit) (by decide : 4≤8)),True.intro⟩⟩⟩⟩
theorem edgeNode488 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,3)) (tr a (3,5)) (tr a (4,3)) :=
  fairMove (k:=5) fit (7,3) (3,5) (4,3) (6,3) (3,5) [(4,2)] (by rfl) (by rfl) ⟨(edgeNode233 fit),True.intro⟩
theorem edgeNode489 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,3)) (tr a (3,5)) (tr a (5,4)) :=
  fairMove (k:=6) fit (8,3) (3,5) (5,4) (7,3) (3,5) [(4,3)] (by rfl) (by rfl) ⟨(edgeNode488 fit),True.intro⟩
theorem edgeNode490 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,3)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,3) (5,3) (6,0) (7,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode403 fit),True.intro⟩
theorem edgeNode491 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (8,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (8,3) (6,0) (6,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode492 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=1) fit (6,2) (5,3) (7,0) (6,2) (8,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode491 fit),True.intro⟩
theorem edgeNode493 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,2) (5,3) (6,0) (6,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode492 fit),True.intro⟩
theorem edgeNode494 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,3)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=3) fit (8,3) (5,3) (7,0) (7,2) (5,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode493 fit),True.intro⟩
theorem edgeNode495 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,3)) (tr a (5,4)) (tr a (6,1)) :=
  fairMove (k:=4) fit (8,3) (5,4) (6,1) (8,3) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode490 fit) (by decide : 2≤4)),⟨(edgeNode494 fit),True.intro⟩⟩
theorem edgeNode496 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (5,1)) (tr a (8,0)) :=
  fairMove (k:=0) fit (7,2) (5,1) (8,0) (7,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode497 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,3)) (tr a (5,1)) (tr a (7,0)) :=
  fairMove (k:=1) fit (8,3) (5,1) (7,0) (7,2) (5,1) [(8,0)] (by rfl) (by rfl) ⟨(edgeNode496 fit),True.intro⟩
theorem edgeNode498 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (5,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (5,1) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode499 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (5,1)) (tr a (9,0)) :=
  fairMove (k:=0) fit (8,2) (5,1) (9,0) (8,2) (9,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode500 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,3)) (tr a (5,1)) (tr a (8,0)) :=
  fairMove (k:=1) fit (8,3) (5,1) (8,0) (8,2) (5,1) [(7,0),(9,0)] (by rfl) (by rfl) ⟨(edgeNode498 fit),⟨(edgeNode499 fit),True.intro⟩⟩
theorem edgeNode501 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,3)) (tr a (5,4)) (tr a (7,1)) :=
  fairMove (k:=2) fit (8,3) (5,4) (7,1) (8,3) (5,1) [(7,0),(8,0)] (by rfl) (by rfl) ⟨(edgeNode497 fit),⟨(edgeNode500 fit),True.intro⟩⟩
theorem edgeNode502 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,3)) (tr a (5,5)) (tr a (6,2)) :=
  fairMove (k:=5) fit (8,3) (5,5) (6,2) (8,3) (5,4) [(6,1),(7,1)] (by rfl) (by rfl) ⟨(edgeNode495 fit),⟨(liftBudget (edgeNode501 fit) (by decide : 3≤5)),True.intro⟩⟩
theorem edgeNode503 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,3)) (tr a (3,5)) (tr a (6,3)) :=
  fairMove (k:=6) fit (8,3) (3,5) (6,3) (8,3) (5,5) [(6,2)] (by rfl) (by rfl) ⟨(edgeNode502 fit),True.intro⟩
theorem edgeNode504 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (3,5)) (tr a (6,4)) :=
  fairMove (k:=7) fit (8,2) (3,5) (6,4) (8,3) (3,5) [(5,4),(6,3)] (by rfl) (by rfl) ⟨(edgeNode489 fit),⟨(edgeNode503 fit),True.intro⟩⟩
theorem edgeNode505 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (3,5)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (3,5) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(edgeNode395 fit),⟨(edgeNode399 fit),⟨(edgeNode407 fit),True.intro⟩⟩⟩
theorem edgeNode506 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,5)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (3,5) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode467 fit),True.intro⟩
theorem edgeNode507 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (5,4) (8,2) (3,5) [(6,4),(4,3),(6,3)] (by rfl) (by rfl) ⟨(edgeNode504 fit),⟨(liftBudget (edgeNode505 fit) (by decide : 7≤8)),⟨(liftBudget (edgeNode506 fit) (by decide : 5≤8)),True.intro⟩⟩⟩
theorem edgeNode508 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (1,5)) (tr a (6,1)) :=
  fairMove (k:=3) fit (8,2) (1,5) (6,1) (8,2) (4,2) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode347 fit),⟨(edgeNode350 fit),True.intro⟩⟩
theorem edgeNode509 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (3,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (8,2) (3,3) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode482 fit),True.intro⟩
theorem edgeNode510 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (6,2)) :=
  fairMove (k:=4) fit (8,2) (1,5) (6,2) (8,2) (3,3) [(5,2),(6,1)] (by rfl) (by rfl) ⟨(edgeNode509 fit),⟨(liftBudget (edgeNode406 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode511 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (7,4)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (7,4) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(edgeNode395 fit),⟨(edgeNode399 fit),⟨(edgeNode407 fit),True.intro⟩⟩⟩
theorem edgeNode512 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=4) fit (8,2) (3,3) (4,0) (8,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode384 fit),⟨(liftBudget (edgeNode385 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode513 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (3,3) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode514 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (3,4)) (tr a (4,1)) :=
  fairMove (k:=5) fit (8,2) (3,4) (4,1) (8,2) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode509 fit) (by decide : 4≤5)),⟨(edgeNode512 fit),⟨(liftBudget (edgeNode513 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode515 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (3,4)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (3,4) (5,1) (8,2) (3,2) [(6,1),(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode351 fit),⟨(edgeNode352 fit),⟨(liftBudget (edgeNode353 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode516 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (7,4)) (tr a (4,2)) :=
  fairMove (k:=6) fit (8,2) (7,4) (4,2) (8,2) (3,4) [(5,3),(4,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode477 fit) (by decide : 5≤6)),⟨(edgeNode514 fit),⟨(liftBudget (edgeNode515 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem edgeNode517 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (7,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (7,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(edgeNode470 fit),True.intro⟩
theorem edgeNode518 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (6,5)) (tr a (5,3)) :=
  fairMove (k:=7) fit (8,2) (6,5) (5,3) (8,2) (7,4) [(4,3),(4,2),(6,2)] (by rfl) (by rfl) ⟨(edgeNode511 fit),⟨(edgeNode516 fit),⟨(liftBudget (edgeNode517 fit) (by decide : 4≤7)),True.intro⟩⟩⟩
theorem edgeNode519 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (5,4)) (tr a (4,2)) :=
  fairMove (k:=6) fit (8,2) (5,4) (4,2) (8,2) (3,4) [(5,3),(4,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode477 fit) (by decide : 5≤6)),⟨(edgeNode514 fit),⟨(liftBudget (edgeNode515 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem edgeNode520 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (5,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (5,4) (6,2) (8,2) (4,3) [(5,1)] (by rfl) (by rfl) ⟨(edgeNode400 fit),True.intro⟩
theorem edgeNode521 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (6,1)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (6,1) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),True.intro⟩
theorem edgeNode522 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (3,4)) (tr a (4,0)) :=
  fairMove (k:=5) fit (8,2) (3,4) (4,0) (8,2) (6,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode521 fit),True.intro⟩
theorem edgeNode523 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (3,4)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (3,4) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode524 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (5,4)) (tr a (4,1)) :=
  fairMove (k:=6) fit (8,2) (5,4) (4,1) (8,2) (3,4) [(4,2),(5,1),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode469 fit),⟨(liftBudget (edgeNode515 fit) (by decide : 5≤6)),⟨(edgeNode522 fit),⟨(liftBudget (edgeNode523 fit) (by decide : 3≤6)),True.intro⟩⟩⟩⟩
theorem edgeNode525 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (6,5)) (tr a (5,2)) :=
  fairMove (k:=7) fit (8,2) (6,5) (5,2) (8,2) (5,4) [(4,2),(6,2),(4,1),(6,1)] (by rfl) (by rfl) ⟨(edgeNode519 fit),⟨(liftBudget (edgeNode520 fit) (by decide : 4≤7)),⟨(edgeNode524 fit),⟨(liftBudget (edgeNode470 fit) (by decide : 3≤7)),True.intro⟩⟩⟩⟩
theorem edgeNode526 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,3)) :=
  fairMove (k:=8) fit (8,2) (1,5) (6,3) (8,2) (6,5) [(5,3),(5,2)] (by rfl) (by rfl) ⟨(edgeNode518 fit),⟨(edgeNode525 fit),True.intro⟩⟩
theorem edgeNode527 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,3)) (tr a (4,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,3) (4,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode419 fit),True.intro⟩
theorem edgeNode528 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (9,3)) (tr a (4,5)) (tr a (6,4)) :=
  fairMove (k:=6) fit (9,3) (4,5) (6,4) (8,3) (4,5) [(5,3)] (by rfl) (by rfl) ⟨(edgeNode527 fit),True.intro⟩
theorem edgeNode529 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=0) fit (8,2) (6,3) (8,0) (8,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode530 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (9,3)) (tr a (6,3)) (tr a (7,0)) :=
  fairMove (k:=1) fit (9,3) (6,3) (7,0) (8,2) (6,3) [(8,0)] (by rfl) (by rfl) ⟨(edgeNode529 fit),True.intro⟩
theorem edgeNode531 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (9,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (9,3) (7,0) (7,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode532 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,2)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=1) fit (7,2) (6,3) (8,0) (7,2) (9,3) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode531 fit),True.intro⟩
theorem edgeNode533 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (6,3)) (tr a (7,0)) :=
  fairMove (k:=2) fit (8,2) (6,3) (7,0) (7,2) (6,3) [(8,0)] (by rfl) (by rfl) ⟨(edgeNode532 fit),True.intro⟩
theorem edgeNode534 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (9,3)) (tr a (6,3)) (tr a (8,0)) :=
  fairMove (k:=3) fit (9,3) (6,3) (8,0) (8,2) (6,3) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode533 fit),True.intro⟩
theorem edgeNode535 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (9,3)) (tr a (6,4)) (tr a (7,1)) :=
  fairMove (k:=4) fit (9,3) (6,4) (7,1) (9,3) (6,3) [(7,0),(8,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode530 fit) (by decide : 2≤4)),⟨(edgeNode534 fit),True.intro⟩⟩
theorem edgeNode536 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (6,1)) (tr a (9,0)) :=
  fairMove (k:=0) fit (8,2) (6,1) (9,0) (8,2) (9,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode537 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (9,3)) (tr a (6,1)) (tr a (8,0)) :=
  fairMove (k:=1) fit (9,3) (6,1) (8,0) (8,2) (6,1) [(9,0)] (by rfl) (by rfl) ⟨(edgeNode536 fit),True.intro⟩
theorem edgeNode538 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (9,2)) (tr a (12,1)) (tr a (8,0)) :=
  fairMove (k:=0) fit (9,2) (12,1) (8,0) (9,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode539 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (9,2)) (tr a (12,1)) (tr a (10,0)) :=
  fairMove (k:=0) fit (9,2) (12,1) (10,0) (9,2) (10,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode540 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (9,3)) (tr a (12,1)) (tr a (9,0)) :=
  fairMove (k:=1) fit (9,3) (12,1) (9,0) (9,2) (12,1) [(8,0),(10,0)] (by rfl) (by rfl) ⟨(edgeNode538 fit),⟨(edgeNode539 fit),True.intro⟩⟩
theorem edgeNode541 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (9,3)) (tr a (7,1)) (tr a (10,0)) :=
  fairMove (k:=2) fit (9,3) (7,1) (10,0) (9,3) (12,1) [(9,0)] (by rfl) (by rfl) ⟨(edgeNode540 fit),True.intro⟩
theorem edgeNode542 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (9,3)) (tr a (6,1)) (tr a (9,0)) :=
  fairMove (k:=3) fit (9,3) (6,1) (9,0) (9,3) (7,1) [(10,0)] (by rfl) (by rfl) ⟨(edgeNode541 fit),True.intro⟩
theorem edgeNode543 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (9,3)) (tr a (6,4)) (tr a (8,1)) :=
  fairMove (k:=4) fit (9,3) (6,4) (8,1) (9,3) (6,1) [(8,0),(9,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode537 fit) (by decide : 2≤4)),⟨(edgeNode542 fit),True.intro⟩⟩
theorem edgeNode544 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (9,3)) (tr a (6,5)) (tr a (7,2)) :=
  fairMove (k:=5) fit (9,3) (6,5) (7,2) (9,3) (6,4) [(7,1),(8,1)] (by rfl) (by rfl) ⟨(edgeNode535 fit),⟨(edgeNode543 fit),True.intro⟩⟩
theorem edgeNode545 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (9,3)) (tr a (4,5)) (tr a (7,3)) :=
  fairMove (k:=6) fit (9,3) (4,5) (7,3) (9,3) (6,5) [(7,2)] (by rfl) (by rfl) ⟨(edgeNode544 fit),True.intro⟩
theorem edgeNode546 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (4,5)) (tr a (7,4)) :=
  fairMove (k:=7) fit (8,2) (4,5) (7,4) (9,3) (4,5) [(6,4),(7,3)] (by rfl) (by rfl) ⟨(edgeNode528 fit),⟨(edgeNode545 fit),True.intro⟩⟩
theorem edgeNode547 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (4,5)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,2) (4,5) (5,3) (7,3) (4,5) [(5,2)] (by rfl) (by rfl) ⟨(edgeNode419 fit),True.intro⟩
theorem edgeNode548 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,4)) :=
  fairMove (k:=8) fit (8,2) (1,5) (6,4) (8,2) (4,5) [(7,4),(5,3)] (by rfl) (by rfl) ⟨(edgeNode546 fit),⟨(liftBudget (edgeNode547 fit) (by decide : 6≤8)),True.intro⟩⟩
end OMA.S_oeis_a225551.SolCert
