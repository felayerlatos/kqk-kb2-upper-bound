module
public import SolLegacy02
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr)
theorem edgeNode0 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (5,1)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,1) (5,1) (0,1) (2,1) (0,6) [] (by rfl) (by rfl) True.intro
theorem edgeNode1 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=1) fit (3,0) (5,1) (0,0) (2,1) (5,1) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode0 fit),True.intro⟩
theorem edgeNode2 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=2) fit (4,0) (5,1) (1,0) (3,0) (5,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode1 fit),True.intro⟩
theorem edgeNode3 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=3) fit (5,0) (5,1) (0,0) (4,0) (5,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode2 fit),True.intro⟩
theorem edgeNode4 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (4,2) (0,1) (3,0) (4,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode5 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,1)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (5,1) (0,1) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode4 fit),True.intro⟩
theorem edgeNode6 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,0)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (5,0) (0,1) (3,0) (5,1) (0,1) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode5 fit),True.intro⟩
theorem edgeNode7 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (5,1)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,0) (5,1) (2,0) (5,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode6 fit),True.intro⟩
theorem edgeNode8 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=4) fit (6,0) (5,1) (1,0) (5,0) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode3 fit),⟨(edgeNode7 fit),True.intro⟩⟩
theorem edgeNode9 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=5) fit (7,1) (5,1) (0,0) (6,0) (5,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode8 fit),True.intro⟩
theorem edgeNode10 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (5,2) (1,1) (4,0) (5,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode11 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,1)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (6,1) (1,1) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode10 fit),True.intro⟩
theorem edgeNode12 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode11 fit),True.intro⟩
theorem edgeNode13 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (0,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode14 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (5,1)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,1) (5,1) (2,0) (7,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode13 fit),True.intro⟩
theorem edgeNode15 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=6) fit (8,2) (5,1) (1,0) (7,1) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode9 fit),⟨(liftBudget (edgeNode14 fit) (by decide : 5≤6)),True.intro⟩⟩
theorem edgeNode16 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (8,2)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (4,1) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode17 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (8,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (3,1) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode16 fit),True.intro⟩
theorem edgeNode18 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (2,1) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode19 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (1,1) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode18 fit),True.intro⟩
theorem edgeNode20 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (5,1)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (5,1) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),True.intro⟩
theorem edgeNode21 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (1,5)) (tr a (2,0)) :=
  fairMove (k:=7) fit (8,2) (1,5) (2,0) (8,2) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode15 fit),⟨(liftBudget (edgeNode20 fit) (by decide : 5≤7)),True.intro⟩⟩
theorem edgeNode22 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (4,3)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,1) (4,3) (0,1) (2,1) (0,3) [] (by rfl) (by rfl) True.intro
theorem edgeNode23 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (2,1)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=1) fit (2,1) (3,3) (0,2) (2,1) (4,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode22 fit),True.intro⟩
theorem edgeNode24 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (3,0)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=2) fit (3,0) (3,3) (0,1) (2,1) (3,3) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode23 fit),True.intro⟩
theorem edgeNode25 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,1) (3,3) (0,1) (2,1) (1,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode26 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=1) fit (3,0) (3,3) (0,2) (2,1) (3,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode25 fit),True.intro⟩
theorem edgeNode27 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,0)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=3) fit (4,0) (3,3) (1,2) (3,0) (3,3) [(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode24 fit),⟨(liftBudget (edgeNode26 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode28 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,0)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=3) fit (4,0) (3,3) (1,0) (3,0) (3,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode24 fit),True.intro⟩
theorem edgeNode29 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (3,1)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,1) (3,1) (0,1) (2,1) (0,4) [] (by rfl) (by rfl) True.intro
theorem edgeNode30 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=1) fit (3,0) (3,1) (0,0) (2,1) (3,1) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode29 fit),True.intro⟩
theorem edgeNode31 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=2) fit (4,0) (3,1) (1,0) (3,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode30 fit),True.intro⟩
theorem edgeNode32 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,0)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (4,0) (3,3) (2,0) (4,0) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode31 fit),True.intro⟩
theorem edgeNode33 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (5,0) (3,3) (2,1) (4,0) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode27 fit),⟨(edgeNode28 fit),⟨(edgeNode32 fit),True.intro⟩⟩⟩
theorem edgeNode34 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,0)) (tr a (1,3)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,0) (1,3) (0,1) (2,0) (0,3) [] (by rfl) (by rfl) True.intro
theorem edgeNode35 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=1) fit (3,0) (1,3) (0,0) (2,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode34 fit),True.intro⟩
theorem edgeNode36 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,3)) (tr a (0,1)) :=
  fairMove (k:=2) fit (4,0) (1,3) (0,1) (3,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode35 fit),True.intro⟩
theorem edgeNode37 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=3) fit (5,0) (1,3) (0,0) (4,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode36 fit),True.intro⟩
theorem edgeNode38 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=4) fit (5,0) (3,3) (0,1) (5,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode37 fit),True.intro⟩
theorem edgeNode39 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (1,5)) (tr a (0,0)) :=
  fairMove (k:=0) fit (2,1) (1,5) (0,0) (2,1) (0,4) [] (by rfl) (by rfl) True.intro
theorem edgeNode40 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (1,5)) (tr a (0,2)) :=
  fairMove (k:=0) fit (2,1) (1,5) (0,2) (2,1) (0,4) [] (by rfl) (by rfl) True.intro
theorem edgeNode41 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=1) fit (3,0) (1,5) (0,1) (2,1) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode39 fit),⟨(edgeNode40 fit),True.intro⟩⟩
theorem edgeNode42 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,5)) (tr a (0,0)) :=
  fairMove (k:=2) fit (4,0) (1,5) (0,0) (3,0) (1,5) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode41 fit),True.intro⟩
theorem edgeNode43 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=1) fit (3,0) (1,5) (0,3) (2,1) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode40 fit),True.intro⟩
theorem edgeNode44 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,5)) (tr a (0,2)) :=
  fairMove (k:=2) fit (4,0) (1,5) (0,2) (3,0) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode41 fit),⟨(edgeNode43 fit),True.intro⟩⟩
theorem edgeNode45 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=3) fit (5,0) (1,5) (0,1) (4,0) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode42 fit),⟨(edgeNode44 fit),True.intro⟩⟩
theorem edgeNode46 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=3) fit (5,0) (1,5) (0,3) (4,0) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode44 fit),True.intro⟩
theorem edgeNode47 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=4) fit (5,0) (3,3) (0,2) (5,0) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode45 fit),⟨(edgeNode46 fit),True.intro⟩⟩
theorem edgeNode48 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,0) (3,3) (1,2) (5,0) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode33 fit),⟨(edgeNode38 fit),⟨(edgeNode47 fit),True.intro⟩⟩⟩
theorem edgeNode49 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=0) fit (2,2) (3,1) (0,0) (2,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode50 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,2)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (3,1) (1,0) (2,2) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode49 fit),True.intro⟩
theorem edgeNode51 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=2) fit (4,1) (3,1) (0,0) (3,2) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode50 fit),True.intro⟩
theorem edgeNode52 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,0) (3,1) (1,0) (4,1) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode51 fit),True.intro⟩
theorem edgeNode53 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=4) fit (6,0) (3,1) (0,0) (5,0) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode52 fit),True.intro⟩
theorem edgeNode54 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=5) fit (6,0) (3,3) (1,0) (6,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode53 fit),True.intro⟩
theorem edgeNode55 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,0)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,0) (1,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode11 fit),True.intro⟩
theorem edgeNode56 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,0)) (tr a (5,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,0) (5,1) (3,0) (6,0) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode55 fit),True.intro⟩
theorem edgeNode57 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=5) fit (6,0) (3,3) (2,0) (6,0) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode8 fit),⟨(liftBudget (edgeNode56 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode58 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (2,1)) :=
  fairMove (k:=6) fit (7,1) (3,3) (2,1) (6,0) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode48 fit),⟨(edgeNode54 fit),⟨(edgeNode57 fit),True.intro⟩⟩⟩
theorem edgeNode59 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (0,1)) :=
  fairMove (k:=4) fit (6,0) (1,3) (0,1) (5,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode37 fit),True.intro⟩
theorem edgeNode60 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=5) fit (7,1) (1,3) (0,0) (6,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode59 fit),True.intro⟩
theorem edgeNode61 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=6) fit (7,1) (3,3) (0,1) (7,1) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode60 fit),True.intro⟩
theorem edgeNode62 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,5)) (tr a (0,0)) :=
  fairMove (k:=4) fit (6,0) (1,5) (0,0) (5,0) (1,5) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode45 fit),True.intro⟩
theorem edgeNode63 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,5)) (tr a (0,2)) :=
  fairMove (k:=4) fit (6,0) (1,5) (0,2) (5,0) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode45 fit),⟨(edgeNode46 fit),True.intro⟩⟩
theorem edgeNode64 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=5) fit (7,1) (1,5) (0,1) (6,0) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode62 fit),⟨(edgeNode63 fit),True.intro⟩⟩
theorem edgeNode65 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=5) fit (7,1) (1,5) (0,3) (6,0) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode63 fit),True.intro⟩
theorem edgeNode66 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=6) fit (7,1) (3,3) (0,2) (7,1) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode64 fit),⟨(edgeNode65 fit),True.intro⟩⟩
theorem edgeNode67 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=7) fit (8,2) (3,3) (1,2) (7,1) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode58 fit),⟨(edgeNode61 fit),⟨(edgeNode66 fit),True.intro⟩⟩⟩
theorem edgeNode68 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=5) fit (7,1) (3,1) (1,0) (6,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode53 fit),True.intro⟩
theorem edgeNode69 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=6) fit (8,2) (3,1) (0,0) (7,1) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode68 fit),True.intro⟩
theorem edgeNode70 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=7) fit (8,2) (3,3) (1,0) (8,2) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode69 fit),True.intro⟩
theorem edgeNode71 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (8,2)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=7) fit (8,2) (3,3) (2,0) (8,2) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode15 fit),⟨(liftBudget (edgeNode20 fit) (by decide : 5≤7)),True.intro⟩⟩
theorem edgeNode72 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,1)) :=
  fairMove (k:=8) fit (8,2) (1,5) (2,1) (8,2) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode67 fit),⟨(edgeNode70 fit),⟨(edgeNode71 fit),True.intro⟩⟩⟩
theorem edgeNode73 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (3,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (1,3) (3,0) (3,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode74 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,3)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,3) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode73 fit),True.intro⟩
theorem edgeNode75 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (3,2)) (tr a (1,4)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (1,4) (3,0) (3,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode76 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (3,2) (1,3) (2,0) (3,2) (1,4) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode75 fit),True.intro⟩
theorem edgeNode77 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,3)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=2) fit (4,3) (1,3) (3,0) (3,2) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode76 fit),True.intro⟩
theorem edgeNode78 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,3)) (tr a (1,4)) (tr a (2,1)) :=
  fairMove (k:=3) fit (4,3) (1,4) (2,1) (4,3) (1,3) [(2,0),(3,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode74 fit) (by decide : 2≤3)),⟨(edgeNode77 fit),True.intro⟩⟩
theorem edgeNode79 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (3,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (3,2) (1,1) (4,0) (3,2) (4,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode80 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,3)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (4,3) (1,1) (3,0) (3,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode79 fit),True.intro⟩
theorem edgeNode81 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (4,2) (1,1) (3,0) (4,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode82 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (4,2) (1,1) (5,0) (4,2) (5,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode83 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,3)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (4,3) (1,1) (4,0) (4,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode81 fit),⟨(edgeNode82 fit),True.intro⟩⟩
theorem edgeNode84 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,3)) (tr a (1,4)) (tr a (3,1)) :=
  fairMove (k:=2) fit (4,3) (1,4) (3,1) (4,3) (1,1) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode80 fit),⟨(edgeNode83 fit),True.intro⟩⟩
theorem edgeNode85 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (4,3)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=4) fit (4,3) (1,5) (2,2) (4,3) (1,4) [(2,1),(3,1)] (by rfl) (by rfl) ⟨(edgeNode78 fit),⟨(liftBudget (edgeNode84 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode86 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (5,3)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=5) fit (5,3) (1,5) (2,3) (4,3) (1,5) [(2,2)] (by rfl) (by rfl) ⟨(edgeNode85 fit),True.intro⟩
theorem edgeNode87 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,2)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=6) fit (6,2) (1,5) (3,4) (5,3) (1,5) [(2,3)] (by rfl) (by rfl) ⟨(edgeNode86 fit),True.intro⟩
theorem edgeNode88 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (5,2)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=5) fit (5,2) (1,5) (2,3) (4,3) (1,5) [(2,2)] (by rfl) (by rfl) ⟨(edgeNode85 fit),True.intro⟩
theorem edgeNode89 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (2,3) (4,0) (4,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode90 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode89 fit),True.intro⟩
theorem edgeNode91 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=0) fit (5,2) (2,3) (4,0) (5,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode92 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,2)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,2) (2,4) (3,1) (5,2) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode90 fit),⟨(liftBudget (edgeNode91 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode93 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,2) (1,5) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode92 fit),True.intro⟩
theorem edgeNode94 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,1) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode73 fit),True.intro⟩
theorem edgeNode95 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (3,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,1) (3,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode96 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,0)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=0) fit (2,0) (1,3) (0,0) (2,0) (0,2) [] (by rfl) (by rfl) True.intro
theorem edgeNode97 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,0)) (tr a (1,3)) (tr a (0,1)) :=
  fairMove (k:=1) fit (3,0) (1,3) (0,1) (2,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode96 fit),True.intro⟩
theorem edgeNode98 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=2) fit (4,1) (1,3) (0,0) (3,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode97 fit),True.intro⟩
theorem edgeNode99 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=3) fit (4,1) (3,3) (0,1) (4,1) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode98 fit),True.intro⟩
theorem edgeNode100 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,0)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,0) (1,5) (0,1) (2,0) (1,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode101 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (1,5)) (tr a (0,0)) :=
  fairMove (k:=1) fit (3,1) (1,5) (0,0) (2,0) (1,5) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode100 fit),True.intro⟩
theorem edgeNode102 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,2) (1,5) (0,1) (2,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode103 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=0) fit (2,2) (1,5) (0,3) (2,2) (0,5) [] (by rfl) (by rfl) True.intro
theorem edgeNode104 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (1,5)) (tr a (0,2)) :=
  fairMove (k:=1) fit (3,1) (1,5) (0,2) (2,2) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode102 fit),⟨(edgeNode103 fit),True.intro⟩⟩
theorem edgeNode105 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=2) fit (4,1) (1,5) (0,1) (3,1) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode101 fit),⟨(edgeNode104 fit),True.intro⟩⟩
theorem edgeNode106 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=2) fit (4,1) (1,5) (0,3) (3,1) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode104 fit),True.intro⟩
theorem edgeNode107 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=3) fit (4,1) (3,3) (0,2) (4,1) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode105 fit),⟨(edgeNode106 fit),True.intro⟩⟩
theorem edgeNode108 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=4) fit (5,2) (3,3) (1,2) (4,1) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode95 fit) (by decide : 3≤4)),⟨(edgeNode99 fit),⟨(edgeNode107 fit),True.intro⟩⟩⟩
theorem edgeNode109 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=2) fit (4,1) (3,1) (1,0) (3,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode30 fit),True.intro⟩
theorem edgeNode110 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=3) fit (5,2) (3,1) (0,0) (4,1) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode109 fit),True.intro⟩
theorem edgeNode111 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=4) fit (5,2) (3,3) (1,0) (5,2) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode110 fit),True.intro⟩
theorem edgeNode112 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=0) fit (2,2) (5,1) (0,0) (2,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode113 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (5,1)) (tr a (2,0)) :=
  fairMove (k:=0) fit (2,2) (5,1) (2,0) (2,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode114 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,2)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (5,1) (1,0) (2,2) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode112 fit),⟨(edgeNode113 fit),True.intro⟩⟩
theorem edgeNode115 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,2)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=2) fit (4,2) (5,1) (0,0) (3,2) (5,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode114 fit),True.intro⟩
theorem edgeNode116 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (5,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (5,1) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode4 fit),True.intro⟩
theorem edgeNode117 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,2) (5,1) (1,0) (4,2) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode115 fit),⟨(liftBudget (edgeNode116 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode118 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,2)) (tr a (5,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (5,2) (5,1) (3,0) (4,2) (5,1) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode116 fit),True.intro⟩
theorem edgeNode119 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=4) fit (5,2) (3,3) (2,0) (5,2) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode117 fit),⟨(liftBudget (edgeNode118 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode120 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (5,2)) (tr a (1,5)) (tr a (2,1)) :=
  fairMove (k:=5) fit (5,2) (1,5) (2,1) (5,2) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode108 fit),⟨(edgeNode111 fit),⟨(edgeNode119 fit),True.intro⟩⟩⟩
theorem edgeNode121 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (0,1) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode10 fit),True.intro⟩
theorem edgeNode122 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=2) fit (5,2) (1,2) (2,0) (5,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode121 fit),True.intro⟩
theorem edgeNode123 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (6,7)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (6,7) (4,0) (4,2) (6,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode124 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=1) fit (4,2) (1,2) (5,0) (4,2) (6,7) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode123 fit),True.intro⟩
theorem edgeNode125 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (5,2) (1,2) (4,0) (4,2) (1,2) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode124 fit),True.intro⟩
theorem edgeNode126 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (1,5)) (tr a (3,1)) :=
  fairMove (k:=3) fit (5,2) (1,5) (3,1) (5,2) (1,2) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode122 fit),⟨(edgeNode125 fit),True.intro⟩⟩
theorem edgeNode127 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,2)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=6) fit (6,2) (1,5) (2,2) (5,2) (1,5) [(2,3),(3,2),(2,1),(3,1)] (by rfl) (by rfl) ⟨(edgeNode88 fit),⟨(liftBudget (edgeNode93 fit) (by decide : 4≤6)),⟨(edgeNode120 fit),⟨(liftBudget (edgeNode126 fit) (by decide : 4≤6)),True.intro⟩⟩⟩⟩
theorem edgeNode128 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,1) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode89 fit),True.intro⟩
theorem edgeNode129 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,2) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode128 fit),True.intro⟩
theorem edgeNode130 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,2) (1,3) (4,2) (6,2) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode129 fit),True.intro⟩
theorem edgeNode131 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (5,2) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode132 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,1) (1,3) (3,2) (5,2) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode131 fit),True.intro⟩
theorem edgeNode133 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,0) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode134 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,1) (1,3) (2,0) (4,0) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode133 fit),True.intro⟩
theorem edgeNode135 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,1)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,1) (2,3) (3,1) (5,2) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode90 fit),⟨(liftBudget (edgeNode91 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode136 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (5,1) (1,3) (3,0) (5,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode135 fit),True.intro⟩
theorem edgeNode137 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,2) (1,3) (2,1) (5,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode132 fit),⟨(edgeNode134 fit),⟨(edgeNode136 fit),True.intro⟩⟩⟩
theorem edgeNode138 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (3,3) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode139 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode138 fit),True.intro⟩
theorem edgeNode140 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (3,3) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode141 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,2) (1,3) (4,1) (6,2) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode139 fit),⟨(liftBudget (edgeNode140 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode142 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,2) (1,5) (3,2) (6,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode130 fit) (by decide : 4≤5)),⟨(edgeNode137 fit),⟨(liftBudget (edgeNode141 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode143 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,1)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=7) fit (7,1) (1,5) (2,3) (6,2) (1,5) [(3,4),(2,2),(3,2)] (by rfl) (by rfl) ⟨(edgeNode87 fit),⟨(edgeNode127 fit),⟨(liftBudget (edgeNode142 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem edgeNode144 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (5,1) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode145 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (6,1) (1,3) (3,2) (5,1) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode144 fit),True.intro⟩
theorem edgeNode146 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,1)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,1) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode138 fit),True.intro⟩
theorem edgeNode147 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,1) (1,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode146 fit),True.intro⟩
theorem edgeNode148 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (7,1) (1,3) (4,2) (6,1) (1,3) [(3,2),(4,1)] (by rfl) (by rfl) ⟨(edgeNode145 fit),⟨(liftBudget (edgeNode147 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode149 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (1,3) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode10 fit),True.intro⟩
theorem edgeNode150 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,1) (1,3) (2,0) (5,2) (1,3) [(2,1),(3,0)] (by rfl) (by rfl) ⟨(edgeNode131 fit),⟨(liftBudget (edgeNode149 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode151 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (1,1) (4,0) (4,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode152 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (1,1) (3,0) (4,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode151 fit),True.intro⟩
theorem edgeNode153 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (1,1) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode154 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,1) (1,1) (4,0) (5,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode152 fit),⟨(liftBudget (edgeNode153 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode155 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (1,3) (3,0) (6,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode154 fit),True.intro⟩
theorem edgeNode156 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (7,1) (1,3) (2,1) (6,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode145 fit),⟨(edgeNode150 fit),⟨(edgeNode155 fit),True.intro⟩⟩⟩
theorem edgeNode157 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (7,2) (3,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode146 fit),True.intro⟩
theorem edgeNode158 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (3,3) (5,2) (7,2) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(edgeNode157 fit),True.intro⟩
theorem edgeNode159 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (2,1) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode160 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (1,1) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode159 fit),True.intro⟩
theorem edgeNode161 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode160 fit),True.intro⟩
theorem edgeNode162 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,1)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (7,1) (2,1) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode159 fit),True.intro⟩
theorem edgeNode163 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (5,0) (7,1) (2,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode162 fit),True.intro⟩
theorem edgeNode164 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (3,3) (4,0) (7,1) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode161 fit),⟨(edgeNode163 fit),True.intro⟩⟩
theorem edgeNode165 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,1) (3,3) (5,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode166 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,1) (1,3) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode158 fit),⟨(edgeNode164 fit),⟨(edgeNode165 fit),True.intro⟩⟩⟩
theorem edgeNode167 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,1) (1,5) (3,2) (7,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode148 fit),⟨(edgeNode156 fit),⟨(edgeNode166 fit),True.intro⟩⟩⟩
theorem edgeNode168 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=4) fit (5,0) (3,3) (1,2) (4,1) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode95 fit) (by decide : 3≤4)),⟨(edgeNode99 fit),⟨(edgeNode107 fit),True.intro⟩⟩⟩
theorem edgeNode169 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=3) fit (5,0) (3,1) (0,0) (4,0) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode31 fit),True.intro⟩
theorem edgeNode170 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=4) fit (5,0) (3,3) (1,0) (5,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode169 fit),True.intro⟩
theorem edgeNode171 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=3) fit (4,1) (3,3) (1,0) (3,0) (3,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode24 fit),True.intro⟩
theorem edgeNode172 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,0)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=4) fit (5,0) (3,3) (2,0) (4,1) (3,3) [(2,1),(1,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode95 fit) (by decide : 3≤4)),⟨(edgeNode171 fit),True.intro⟩⟩
theorem edgeNode173 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (2,1)) :=
  fairMove (k:=5) fit (6,0) (3,3) (2,1) (5,0) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode168 fit),⟨(edgeNode170 fit),⟨(edgeNode172 fit),True.intro⟩⟩⟩
theorem edgeNode174 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=2) fit (4,0) (1,3) (0,0) (3,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode97 fit),True.intro⟩
theorem edgeNode175 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (0,1)) :=
  fairMove (k:=3) fit (5,0) (1,3) (0,1) (4,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode174 fit),True.intro⟩
theorem edgeNode176 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (0,0)) :=
  fairMove (k:=4) fit (6,0) (1,3) (0,0) (5,0) (1,3) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode175 fit),True.intro⟩
theorem edgeNode177 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (0,1)) :=
  fairMove (k:=5) fit (6,0) (3,3) (0,1) (6,0) (1,3) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode176 fit),True.intro⟩
theorem edgeNode178 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=2) fit (4,0) (1,5) (0,1) (3,1) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode101 fit),⟨(edgeNode104 fit),True.intro⟩⟩
theorem edgeNode179 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,5)) (tr a (0,0)) :=
  fairMove (k:=3) fit (5,0) (1,5) (0,0) (4,0) (1,5) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode178 fit),True.intro⟩
theorem edgeNode180 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,0)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=2) fit (4,0) (1,5) (0,3) (3,1) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode104 fit),True.intro⟩
theorem edgeNode181 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,5)) (tr a (0,2)) :=
  fairMove (k:=3) fit (5,0) (1,5) (0,2) (4,0) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode178 fit),⟨(edgeNode180 fit),True.intro⟩⟩
theorem edgeNode182 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,5)) (tr a (0,1)) :=
  fairMove (k:=4) fit (6,0) (1,5) (0,1) (5,0) (1,5) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode179 fit),⟨(edgeNode181 fit),True.intro⟩⟩
theorem edgeNode183 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,5)) (tr a (0,3)) :=
  fairMove (k:=4) fit (6,0) (1,5) (0,3) (5,0) (1,5) [(0,2)] (by rfl) (by rfl) ⟨(edgeNode181 fit),True.intro⟩
theorem edgeNode184 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,0)) (tr a (3,3)) (tr a (0,2)) :=
  fairMove (k:=5) fit (6,0) (3,3) (0,2) (6,0) (1,5) [(0,1),(0,3)] (by rfl) (by rfl) ⟨(edgeNode182 fit),⟨(edgeNode183 fit),True.intro⟩⟩
theorem edgeNode185 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=6) fit (7,1) (3,3) (1,2) (6,0) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode173 fit),⟨(edgeNode177 fit),⟨(edgeNode184 fit),True.intro⟩⟩⟩
theorem edgeNode186 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=4) fit (6,0) (3,1) (1,0) (5,0) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode169 fit),True.intro⟩
theorem edgeNode187 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=5) fit (7,1) (3,1) (0,0) (6,0) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode186 fit),True.intro⟩
theorem edgeNode188 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=6) fit (7,1) (3,3) (1,0) (7,1) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode187 fit),True.intro⟩
theorem edgeNode189 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (5,1)) (tr a (0,0)) :=
  fairMove (k:=4) fit (6,1) (5,1) (0,0) (5,2) (5,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode117 fit),True.intro⟩
theorem edgeNode190 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (3,0) (5,1) (0,1) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode5 fit),True.intro⟩
theorem edgeNode191 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (5,1)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,1) (5,1) (2,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode190 fit),True.intro⟩
theorem edgeNode192 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=5) fit (7,1) (5,1) (1,0) (6,1) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode189 fit),⟨(liftBudget (edgeNode191 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode193 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (5,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (5,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode194 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=6) fit (7,1) (3,3) (2,0) (7,1) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode192 fit),⟨(liftBudget (edgeNode193 fit) (by decide : 4≤6)),True.intro⟩⟩
theorem edgeNode195 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,1)) (tr a (1,5)) (tr a (2,1)) :=
  fairMove (k:=7) fit (7,1) (1,5) (2,1) (7,1) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode185 fit),⟨(edgeNode188 fit),⟨(edgeNode194 fit),True.intro⟩⟩⟩
theorem edgeNode196 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,0) (1,2) (2,0) (5,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode6 fit),True.intro⟩
theorem edgeNode197 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,0) (1,2) (3,1) (5,0) (1,2) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode196 fit),True.intro⟩
theorem edgeNode198 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,0)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,0) (0,1) (3,0) (6,0) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode55 fit),True.intro⟩
theorem edgeNode199 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,0)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=4) fit (6,0) (1,2) (4,0) (6,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode198 fit),True.intro⟩
theorem edgeNode200 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,1)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=5) fit (7,1) (1,2) (4,1) (6,0) (1,2) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(edgeNode197 fit),⟨(edgeNode199 fit),True.intro⟩⟩
theorem edgeNode201 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,1) (1,2) (2,0) (7,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode13 fit),True.intro⟩
theorem edgeNode202 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (2,1) (5,0) (5,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode203 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (2,1) (4,0) (5,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode202 fit),True.intro⟩
theorem edgeNode204 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (2,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (2,1) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode205 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (7,1) (2,1) (5,0) (6,2) (2,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode203 fit),⟨(liftBudget (edgeNode204 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode206 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (1,2) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode205 fit),True.intro⟩
theorem edgeNode207 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (7,1)) (tr a (1,5)) (tr a (3,1)) :=
  fairMove (k:=6) fit (7,1) (1,5) (3,1) (7,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode200 fit),⟨(liftBudget (edgeNode201 fit) (by decide : 5≤6)),⟨(liftBudget (edgeNode206 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem edgeNode208 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=8) fit (8,2) (1,5) (2,2) (7,1) (1,5) [(2,3),(3,2),(2,1),(3,1)] (by rfl) (by rfl) ⟨(edgeNode143 fit),⟨(liftBudget (edgeNode167 fit) (by decide : 6≤8)),⟨(edgeNode195 fit),⟨(liftBudget (edgeNode207 fit) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem edgeNode209 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,3)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,3) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode89 fit),True.intro⟩
theorem edgeNode210 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (2,4)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (2,4) (4,0) (4,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode211 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (4,2) (2,3) (3,0) (4,2) (2,4) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode210 fit),True.intro⟩
theorem edgeNode212 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,3)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=2) fit (5,3) (2,3) (4,0) (4,2) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode211 fit),True.intro⟩
theorem edgeNode213 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,3)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=3) fit (5,3) (2,4) (3,1) (5,3) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode209 fit) (by decide : 2≤3)),⟨(edgeNode212 fit),True.intro⟩⟩
theorem edgeNode214 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (4,2) (2,1) (5,0) (4,2) (5,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode215 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,3)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (5,3) (2,1) (4,0) (4,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode214 fit),True.intro⟩
theorem edgeNode216 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (3,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (3,1) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode217 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (3,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (6,2) (3,1) (7,0) (6,2) (7,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode218 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,3)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (5,3) (3,1) (6,0) (6,2) (3,1) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode216 fit),⟨(edgeNode217 fit),True.intro⟩⟩
theorem edgeNode219 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,3)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (5,3) (2,1) (5,0) (5,3) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode218 fit),True.intro⟩
theorem edgeNode220 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,3)) (tr a (2,4)) (tr a (4,1)) :=
  fairMove (k:=3) fit (5,3) (2,4) (4,1) (5,3) (2,1) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode215 fit) (by decide : 2≤3)),⟨(edgeNode219 fit),True.intro⟩⟩
theorem edgeNode221 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,3)) (tr a (2,5)) (tr a (3,2)) :=
  fairMove (k:=4) fit (5,3) (2,5) (3,2) (5,3) (2,4) [(3,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode213 fit),⟨(edgeNode220 fit),True.intro⟩⟩
theorem edgeNode222 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,3)) (tr a (2,5)) (tr a (3,3)) :=
  fairMove (k:=5) fit (6,3) (2,5) (3,3) (5,3) (2,5) [(3,2)] (by rfl) (by rfl) ⟨(edgeNode221 fit),True.intro⟩
theorem edgeNode223 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,3)) (tr a (1,5)) (tr a (4,4)) :=
  fairMove (k:=6) fit (6,3) (1,5) (4,4) (6,3) (2,5) [(3,3)] (by rfl) (by rfl) ⟨(edgeNode222 fit),True.intro⟩
theorem edgeNode224 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,3)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,3) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode138 fit),True.intro⟩
theorem edgeNode225 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (3,4)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (3,4) (5,0) (5,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode226 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (5,2) (3,3) (4,0) (5,2) (3,4) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode225 fit),True.intro⟩
theorem edgeNode227 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,3)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=2) fit (6,3) (3,3) (5,0) (5,2) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode226 fit),True.intro⟩
theorem edgeNode228 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,3)) (tr a (3,4)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,3) (3,4) (4,1) (6,3) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode224 fit) (by decide : 2≤3)),⟨(edgeNode227 fit),True.intro⟩⟩
theorem edgeNode229 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (5,2) (3,1) (6,0) (5,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem edgeNode230 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,3)) (tr a (3,1)) (tr a (5,0)) :=
  fairMove (k:=1) fit (6,3) (3,1) (5,0) (5,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode229 fit),True.intro⟩
theorem edgeNode231 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,3)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (6,3) (3,1) (6,0) (6,2) (3,1) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(edgeNode216 fit),⟨(edgeNode217 fit),True.intro⟩⟩
theorem edgeNode232 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,3)) (tr a (3,4)) (tr a (5,1)) :=
  fairMove (k:=2) fit (6,3) (3,4) (5,1) (6,3) (3,1) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode230 fit),⟨(edgeNode231 fit),True.intro⟩⟩
theorem edgeNode233 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,3)) (tr a (3,5)) (tr a (4,2)) :=
  fairMove (k:=4) fit (6,3) (3,5) (4,2) (6,3) (3,4) [(4,1),(5,1)] (by rfl) (by rfl) ⟨(edgeNode228 fit),⟨(liftBudget (edgeNode232 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode234 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,3)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=5) fit (6,3) (1,5) (4,3) (6,3) (3,5) [(4,2)] (by rfl) (by rfl) ⟨(edgeNode233 fit),True.intro⟩
theorem edgeNode235 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=0) fit (2,2) (0,3) (2,0) (2,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode236 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,2)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (0,3) (1,0) (2,2) (0,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode235 fit),True.intro⟩
theorem edgeNode237 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (3,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=0) fit (3,2) (0,3) (2,0) (3,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode238 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (3,2)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=2) fit (3,2) (0,4) (1,1) (3,2) (0,3) [(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode236 fit),⟨(liftBudget (edgeNode237 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode239 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,2)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=3) fit (4,2) (0,4) (1,2) (3,2) (0,4) [(1,1)] (by rfl) (by rfl) ⟨(edgeNode238 fit),True.intro⟩
theorem edgeNode240 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (0,4)) (tr a (2,3)) :=
  fairMove (k:=4) fit (5,2) (0,4) (2,3) (4,2) (0,4) [(1,2)] (by rfl) (by rfl) ⟨(edgeNode239 fit),True.intro⟩
theorem edgeNode241 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,2) (0,4) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode92 fit),True.intro⟩
theorem edgeNode242 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,3)) (tr a (0,4)) (tr a (3,3)) :=
  fairMove (k:=5) fit (6,3) (0,4) (3,3) (5,2) (0,4) [(2,3),(3,2)] (by rfl) (by rfl) ⟨(edgeNode240 fit),⟨(liftBudget (edgeNode241 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode243 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,3)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,3) (2,3) (3,1) (5,2) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode90 fit),⟨(liftBudget (edgeNode91 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode244 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (4,3) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode245 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,3)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (6,3) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode244 fit),True.intro⟩
theorem edgeNode246 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (4,4)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (4,4) (6,0) (6,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode247 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (6,2) (4,3) (5,0) (6,2) (4,4) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode246 fit),True.intro⟩
theorem edgeNode248 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,3)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=2) fit (6,3) (4,3) (6,0) (6,2) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode247 fit),True.intro⟩
theorem edgeNode249 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,3)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=3) fit (6,3) (2,3) (5,1) (6,3) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode245 fit) (by decide : 2≤3)),⟨(edgeNode248 fit),True.intro⟩⟩
theorem edgeNode250 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,3)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (6,3) (1,3) (4,2) (6,3) (2,3) [(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode243 fit) (by decide : 3≤4)),⟨(edgeNode249 fit),True.intro⟩⟩
theorem edgeNode251 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,2) (1,3) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode92 fit),True.intro⟩
theorem edgeNode252 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (4,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode73 fit),True.intro⟩
theorem edgeNode253 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (4,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=0) fit (4,2) (1,3) (3,0) (4,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode254 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,1) (1,3) (2,1) (4,2) (1,3) [(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode252 fit),⟨(liftBudget (edgeNode253 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem edgeNode255 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,2) (1,3) (2,0) (4,1) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode254 fit),True.intro⟩
theorem edgeNode256 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,3)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,3) (1,3) (2,1) (5,2) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode251 fit),⟨(edgeNode255 fit),⟨(liftBudget (edgeNode149 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode257 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,3)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,3) (1,3) (4,1) (6,3) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode224 fit) (by decide : 2≤3)),⟨(edgeNode227 fit),True.intro⟩⟩
theorem edgeNode258 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,3)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,3) (0,4) (3,2) (6,3) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode250 fit),⟨(edgeNode256 fit),⟨(liftBudget (edgeNode257 fit) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem edgeNode259 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=3) fit (4,1) (0,4) (1,2) (3,2) (0,4) [(1,1)] (by rfl) (by rfl) ⟨(edgeNode238 fit),True.intro⟩
theorem edgeNode260 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (0,4)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,1) (0,4) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode261 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (0,4)) (tr a (1,0)) :=
  fairMove (k:=3) fit (4,1) (0,4) (1,0) (4,1) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode51 fit),True.intro⟩
theorem edgeNode262 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (0,4)) (tr a (2,0)) :=
  fairMove (k:=3) fit (4,1) (0,4) (2,0) (4,1) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode109 fit),True.intro⟩
theorem edgeNode263 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=4) fit (5,2) (0,4) (1,1) (4,1) (0,4) [(1,2),(2,1),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode259 fit),⟨(liftBudget (edgeNode260 fit) (by decide : 3≤4)),⟨(edgeNode261 fit),⟨(edgeNode262 fit),True.intro⟩⟩⟩⟩
theorem edgeNode264 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (0,2)) (tr a (3,1)) :=
  fairMove (k:=3) fit (5,2) (0,2) (3,1) (5,2) (1,2) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode122 fit),⟨(edgeNode125 fit),True.intro⟩⟩
theorem edgeNode265 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (4,1)) (tr a (0,2)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,1) (0,2) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode94 fit),True.intro⟩
theorem edgeNode266 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,2)) (tr a (0,2)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,2) (0,2) (1,0) (4,1) (0,2) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode265 fit),True.intro⟩
theorem edgeNode267 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (0,2) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode10 fit),True.intro⟩
theorem edgeNode268 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,2)) (tr a (0,4)) (tr a (2,1)) :=
  fairMove (k:=4) fit (5,2) (0,4) (2,1) (5,2) (0,2) [(3,1),(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode264 fit),⟨(edgeNode266 fit),⟨(liftBudget (edgeNode267 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode269 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,3)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,3) (0,4) (1,2) (5,2) (0,4) [(2,3),(1,1),(2,1)] (by rfl) (by rfl) ⟨(edgeNode240 fit),⟨(edgeNode263 fit),⟨(edgeNode268 fit),True.intro⟩⟩⟩
theorem edgeNode270 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,3)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=6) fit (6,3) (1,5) (2,3) (6,3) (0,4) [(3,3),(3,2),(1,2)] (by rfl) (by rfl) ⟨(edgeNode242 fit),⟨(edgeNode258 fit),⟨(edgeNode269 fit),True.intro⟩⟩⟩
theorem edgeNode271 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=7) fit (7,2) (1,5) (3,4) (6,3) (1,5) [(4,4),(4,3),(2,3)] (by rfl) (by rfl) ⟨(edgeNode223 fit),⟨(liftBudget (edgeNode234 fit) (by decide : 6≤7)),⟨(edgeNode270 fit),True.intro⟩⟩⟩
theorem edgeNode272 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (3,3)) :=
  fairMove (k:=5) fit (6,1) (0,4) (3,3) (5,2) (0,4) [(2,3),(3,2)] (by rfl) (by rfl) ⟨(edgeNode240 fit),⟨(liftBudget (edgeNode241 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode273 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,1)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,1) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode128 fit),True.intro⟩
theorem edgeNode274 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,1) (1,3) (4,2) (6,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode273 fit),True.intro⟩
theorem edgeNode275 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,0) (1,3) (3,2) (5,1) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode144 fit),True.intro⟩
theorem edgeNode276 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,0) (1,3) (2,0) (4,0) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(edgeNode133 fit),True.intro⟩
theorem edgeNode277 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (5,0)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,0) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode128 fit),True.intro⟩
theorem edgeNode278 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (5,0) (1,3) (3,0) (5,0) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode277 fit),True.intro⟩
theorem edgeNode279 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,1) (1,3) (2,1) (5,0) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode275 fit),⟨(edgeNode276 fit),⟨(edgeNode278 fit),True.intro⟩⟩⟩
theorem edgeNode280 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,1) (0,4) (3,2) (6,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode274 fit) (by decide : 4≤5)),⟨(edgeNode279 fit),⟨(liftBudget (edgeNode147 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode281 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (2,3)) :=
  fairMove (k:=4) fit (5,1) (0,4) (2,3) (4,2) (0,4) [(1,2)] (by rfl) (by rfl) ⟨(edgeNode239 fit),True.intro⟩
theorem edgeNode282 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=4) fit (5,1) (0,4) (1,1) (4,1) (0,4) [(1,2),(2,1),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode259 fit),⟨(liftBudget (edgeNode260 fit) (by decide : 3≤4)),⟨(edgeNode261 fit),⟨(edgeNode262 fit),True.intro⟩⟩⟩⟩
theorem edgeNode283 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (1,4)) (tr a (0,0)) :=
  fairMove (k:=0) fit (2,1) (1,4) (0,0) (2,1) (0,3) [] (by rfl) (by rfl) True.intro
theorem edgeNode284 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,1)) (tr a (1,4)) (tr a (0,2)) :=
  fairMove (k:=0) fit (2,1) (1,4) (0,2) (2,1) (0,4) [] (by rfl) (by rfl) True.intro
theorem edgeNode285 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (1,4)) (tr a (0,1)) :=
  fairMove (k:=1) fit (3,1) (1,4) (0,1) (2,1) (1,4) [(0,0),(0,2)] (by rfl) (by rfl) ⟨(edgeNode283 fit),⟨(edgeNode284 fit),True.intro⟩⟩
theorem edgeNode286 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,0)) (tr a (1,4)) (tr a (0,1)) :=
  fairMove (k:=0) fit (2,0) (1,4) (0,1) (2,0) (0,3) [] (by rfl) (by rfl) True.intro
theorem edgeNode287 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (1,4)) (tr a (0,2)) :=
  fairMove (k:=1) fit (3,1) (1,4) (0,2) (2,0) (1,4) [(0,1)] (by rfl) (by rfl) ⟨(edgeNode286 fit),True.intro⟩
theorem edgeNode288 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (3,1)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=2) fit (3,1) (0,4) (1,2) (3,1) (1,4) [(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode285 fit),⟨(edgeNode287 fit),True.intro⟩⟩
theorem edgeNode289 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (2,2)) (tr a (0,4)) (tr a (2,0)) :=
  fairMove (k:=0) fit (2,2) (0,4) (2,0) (2,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode290 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (3,1)) (tr a (0,4)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,1) (0,4) (1,0) (2,2) (0,4) [(2,0)] (by rfl) (by rfl) ⟨(edgeNode289 fit),True.intro⟩
theorem edgeNode291 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (4,1)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=3) fit (4,1) (0,4) (1,1) (3,1) (0,4) [(1,2),(1,0)] (by rfl) (by rfl) ⟨(edgeNode288 fit),⟨(liftBudget (edgeNode290 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode292 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (2,1)) :=
  fairMove (k:=4) fit (5,1) (0,4) (2,1) (4,1) (0,4) [(1,1),(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode291 fit),⟨(edgeNode259 fit),⟨(edgeNode261 fit),⟨(edgeNode262 fit),True.intro⟩⟩⟩⟩
theorem edgeNode293 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,1) (0,4) (1,2) (5,1) (0,4) [(2,3),(1,1),(2,1)] (by rfl) (by rfl) ⟨(edgeNode281 fit),⟨(edgeNode282 fit),⟨(edgeNode292 fit),True.intro⟩⟩⟩
theorem edgeNode294 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,1)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=6) fit (6,1) (1,5) (2,3) (6,1) (0,4) [(3,3),(3,2),(1,2)] (by rfl) (by rfl) ⟨(edgeNode272 fit),⟨(edgeNode280 fit),⟨(edgeNode293 fit),True.intro⟩⟩⟩
theorem edgeNode295 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,1) (1,5) (3,2) (6,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (edgeNode274 fit) (by decide : 4≤5)),⟨(edgeNode279 fit),⟨(liftBudget (edgeNode147 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode296 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (3,3)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,1) (3,3) (1,2) (5,0) (3,3) [(2,1),(0,1),(0,2)] (by rfl) (by rfl) ⟨(edgeNode33 fit),⟨(edgeNode38 fit),⟨(edgeNode47 fit),True.intro⟩⟩⟩
theorem edgeNode297 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=4) fit (6,1) (3,1) (0,0) (5,0) (3,1) [(1,0)] (by rfl) (by rfl) ⟨(edgeNode52 fit),True.intro⟩
theorem edgeNode298 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (3,3)) (tr a (1,0)) :=
  fairMove (k:=5) fit (6,1) (3,3) (1,0) (6,1) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(edgeNode297 fit),True.intro⟩
theorem edgeNode299 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (5,1)) (tr a (1,0)) :=
  fairMove (k:=4) fit (6,1) (5,1) (1,0) (5,0) (5,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode3 fit),⟨(edgeNode7 fit),True.intro⟩⟩
theorem edgeNode300 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (5,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (5,1) (3,0) (6,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode154 fit),True.intro⟩
theorem edgeNode301 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (3,3)) (tr a (2,0)) :=
  fairMove (k:=5) fit (6,1) (3,3) (2,0) (6,1) (5,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode299 fit),⟨(liftBudget (edgeNode300 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem edgeNode302 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (6,1)) (tr a (1,5)) (tr a (2,1)) :=
  fairMove (k:=6) fit (6,1) (1,5) (2,1) (6,1) (3,3) [(1,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(edgeNode296 fit),⟨(edgeNode298 fit),⟨(edgeNode301 fit),True.intro⟩⟩⟩
theorem edgeNode303 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (2,2) (3,0) (6,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode154 fit),True.intro⟩
theorem edgeNode304 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (6,1)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=4) fit (6,1) (1,2) (4,1) (6,1) (2,2) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode303 fit),True.intro⟩
theorem edgeNode305 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,1) (1,2) (2,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode190 fit),True.intro⟩
theorem edgeNode306 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (6,1)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,1) (1,2) (4,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode190 fit),True.intro⟩
theorem edgeNode307 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (6,1)) (tr a (1,5)) (tr a (3,1)) :=
  fairMove (k:=5) fit (6,1) (1,5) (3,1) (6,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode304 fit),⟨(liftBudget (edgeNode305 fit) (by decide : 4≤5)),⟨(liftBudget (edgeNode306 fit) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem edgeNode308 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=7) fit (7,2) (1,5) (2,2) (6,1) (1,5) [(2,3),(3,2),(2,1),(3,1)] (by rfl) (by rfl) ⟨(edgeNode294 fit),⟨(liftBudget (edgeNode295 fit) (by decide : 6≤7)),⟨(edgeNode302 fit),⟨(liftBudget (edgeNode307 fit) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem edgeNode309 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (7,2) (1,3) (4,2) (6,1) (1,3) [(3,2),(4,1)] (by rfl) (by rfl) ⟨(edgeNode145 fit),⟨(liftBudget (edgeNode147 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode310 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (7,2) (1,3) (2,1) (6,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(edgeNode145 fit),⟨(edgeNode150 fit),⟨(edgeNode155 fit),True.intro⟩⟩⟩
theorem edgeNode311 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (3,1) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode312 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (2,1) (5,0) (7,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode311 fit),True.intro⟩
theorem edgeNode313 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (3,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (3,2) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode312 fit),True.intro⟩
theorem edgeNode314 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (6,2)) (tr a (8,7)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (8,7) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode315 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (3,2)) (tr a (7,0)) :=
  fairMove (k:=1) fit (6,2) (3,2) (7,0) (6,2) (8,7) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode314 fit),True.intro⟩
theorem edgeNode316 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (3,2)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,2) (3,2) (6,0) (6,2) (3,2) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode315 fit),True.intro⟩
theorem edgeNode317 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (2,2)) (tr a (5,1)) :=
  fairMove (k:=3) fit (7,2) (2,2) (5,1) (7,2) (3,2) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(edgeNode313 fit),⟨(edgeNode316 fit),True.intro⟩⟩
theorem edgeNode318 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (1,1) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode312 fit),True.intro⟩
theorem edgeNode319 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,2) (2,2) (3,0) (7,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode318 fit),True.intro⟩
theorem edgeNode320 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (2,2) (5,0) (7,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode311 fit),True.intro⟩
theorem edgeNode321 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (7,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,2) (1,3) (4,1) (7,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode317 fit),⟨(edgeNode319 fit),⟨(liftBudget (edgeNode320 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem edgeNode322 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (7,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,2) (1,5) (3,2) (7,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(edgeNode309 fit),⟨(edgeNode310 fit),⟨(edgeNode321 fit),True.intro⟩⟩⟩
theorem edgeNode323 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=8) fit (8,2) (1,5) (2,3) (7,2) (1,5) [(3,4),(2,2),(3,2)] (by rfl) (by rfl) ⟨(edgeNode271 fit),⟨(edgeNode308 fit),⟨(liftBudget (edgeNode322 fit) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem edgeNode324 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (1,5) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),True.intro⟩
theorem edgeNode325 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (2,2) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode160 fit),True.intro⟩
theorem edgeNode326 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (5,2)) (tr a (7,7)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (7,7) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode327 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (5,2)) (tr a (2,2)) (tr a (6,0)) :=
  fairMove (k:=1) fit (5,2) (2,2) (6,0) (5,2) (7,7) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode326 fit),True.intro⟩
theorem edgeNode328 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (6,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (6,2) (2,2) (5,0) (5,2) (2,2) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode327 fit),True.intro⟩
theorem edgeNode329 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,2)) (tr a (4,1)) :=
  fairMove (k:=3) fit (7,1) (2,2) (4,1) (6,2) (2,2) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode325 fit),⟨(edgeNode328 fit),True.intro⟩⟩
theorem edgeNode330 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,1) (2,2) (5,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode12 fit),True.intro⟩
theorem edgeNode331 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,2)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (2,2) (5,1) (7,1) (2,2) [(4,1),(5,0)] (by rfl) (by rfl) ⟨(edgeNode329 fit),⟨(edgeNode330 fit),True.intro⟩⟩
theorem edgeNode332 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (2,2) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),True.intro⟩
theorem edgeNode333 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (2,2) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode334 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=5) fit (8,2) (1,2) (4,1) (8,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(edgeNode331 fit),⟨(edgeNode332 fit),⟨(liftBudget (edgeNode333 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem edgeNode335 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (0,1) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(edgeNode19 fit),True.intro⟩
theorem edgeNode336 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 6 (tr a (8,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=5) fit (8,2) (1,2) (2,0) (8,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(edgeNode335 fit),True.intro⟩
theorem edgeNode337 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (8,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (1,2) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode18 fit),True.intro⟩
theorem edgeNode338 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (3,1)) :=
  fairMove (k:=6) fit (8,2) (1,5) (3,1) (8,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode334 fit),⟨(edgeNode336 fit),⟨(liftBudget (edgeNode337 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem edgeNode339 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (7,1) (2,3) (4,2) (6,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(edgeNode273 fit),True.intro⟩
theorem edgeNode340 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,1)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,1) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode244 fit),True.intro⟩
theorem edgeNode341 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (7,1)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,1) (2,3) (5,1) (7,1) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode340 fit),True.intro⟩
theorem edgeNode342 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=4) fit (8,2) (2,3) (5,2) (7,1) (2,3) [(4,2),(5,1)] (by rfl) (by rfl) ⟨(edgeNode339 fit),⟨(liftBudget (edgeNode341 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem edgeNode343 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (6,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (2,3) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode159 fit),True.intro⟩
theorem edgeNode344 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (2,3) (3,0) (6,2) (2,3) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(edgeNode129 fit),⟨(liftBudget (edgeNode343 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem edgeNode345 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (2,3) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(edgeNode205 fit),True.intro⟩
theorem edgeNode346 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (8,2) (2,3) (3,1) (7,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(edgeNode339 fit),⟨(edgeNode344 fit),⟨(edgeNode345 fit),True.intro⟩⟩⟩
theorem edgeNode347 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 3 (tr a (8,2)) (tr a (4,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (4,2) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(edgeNode17 fit),True.intro⟩
theorem edgeNode348 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 1 (tr a (7,2)) (tr a (9,7)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (9,7) (7,0) (7,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem edgeNode349 {n : ℕ} {a : ℤ} (fit : Fits n a edgeBox) :
    Win n 2 (tr a (7,2)) (tr a (4,2)) (tr a (8,0)) :=
  fairMove (k:=1) fit (7,2) (4,2) (8,0) (7,2) (9,7) [(7,0)] (by rfl) (by rfl) ⟨(edgeNode348 fit),True.intro⟩
end OMA.S_oeis_a225551.SolCert
