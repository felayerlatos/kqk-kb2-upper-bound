module
public import SolLegacyFrames
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr)
theorem baseNode0 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (5,2) (1,1) (4,0) (5,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode1 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (0,1) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode0 fit),True.intro⟩
theorem baseNode2 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=2) fit (5,2) (1,2) (2,0) (5,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode1 fit),True.intro⟩
theorem baseNode3 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (6,7)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (6,7) (4,0) (4,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode4 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=1) fit (4,2) (1,2) (5,0) (4,2) (6,7) [(4,0)] (by rfl) (by rfl) ⟨(baseNode3 fit),True.intro⟩
theorem baseNode5 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (5,2) (1,2) (4,0) (4,2) (1,2) [(5,0)] (by rfl) (by rfl) ⟨(baseNode4 fit),True.intro⟩
theorem baseNode6 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=3) fit (6,1) (1,2) (3,1) (5,2) (1,2) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode2 fit),⟨(baseNode5 fit),True.intro⟩⟩
theorem baseNode7 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (4,2) (0,1) (3,0) (4,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode8 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,1)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (5,1) (0,1) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode7 fit),True.intro⟩
theorem baseNode9 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (3,0) (5,1) (0,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode8 fit),True.intro⟩
theorem baseNode10 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,1) (1,2) (4,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode9 fit),True.intro⟩
theorem baseNode11 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,1) (1,2) (4,1) (6,1) (1,2) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(baseNode6 fit),⟨(baseNode10 fit),True.intro⟩⟩
theorem baseNode12 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,1)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (6,1) (1,1) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode0 fit),True.intro⟩
theorem baseNode13 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode12 fit),True.intro⟩
theorem baseNode14 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (0,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode15 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,1) (1,2) (2,0) (7,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode14 fit),True.intro⟩
theorem baseNode16 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (2,1) (5,0) (5,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode17 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (2,1) (4,0) (5,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode16 fit),True.intro⟩
theorem baseNode18 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (2,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (2,1) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode19 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (7,1) (2,1) (5,0) (6,2) (2,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode17 fit),⟨(liftBudget (baseNode18 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode20 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (1,2) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode19 fit),True.intro⟩
theorem baseNode21 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=5) fit (8,2) (1,2) (3,1) (7,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode11 fit),⟨(baseNode15 fit),⟨(liftBudget (baseNode20 fit) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem baseNode22 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (2,0)) :=
  fairMove (k:=6) fit (8,2) (1,4) (2,0) (8,2) (1,2) [(3,1)] (by rfl) (by rfl) ⟨(baseNode21 fit),True.intro⟩
theorem baseNode23 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (1,3) (3,0) (3,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode24 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,1) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode23 fit),True.intro⟩
theorem baseNode25 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (5,1) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode24 fit),True.intro⟩
theorem baseNode26 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (6,1) (1,3) (3,2) (5,1) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(baseNode25 fit),True.intro⟩
theorem baseNode27 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (3,3) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode28 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,1)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,1) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode27 fit),True.intro⟩
theorem baseNode29 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,1) (1,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode28 fit),True.intro⟩
theorem baseNode30 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (7,1) (1,3) (4,2) (6,1) (1,3) [(3,2),(4,1)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(liftBudget (baseNode29 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode31 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (5,2) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode24 fit),True.intro⟩
theorem baseNode32 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (1,3) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode0 fit),True.intro⟩
theorem baseNode33 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,1) (1,3) (2,0) (5,2) (1,3) [(2,1),(3,0)] (by rfl) (by rfl) ⟨(baseNode31 fit),⟨(liftBudget (baseNode32 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem baseNode34 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (1,1) (4,0) (4,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode35 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (1,1) (3,0) (4,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode34 fit),True.intro⟩
theorem baseNode36 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (1,1) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode37 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,1) (1,1) (4,0) (5,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode35 fit),⟨(liftBudget (baseNode36 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode38 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (1,3) (3,0) (6,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode37 fit),True.intro⟩
theorem baseNode39 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (7,1) (1,3) (2,1) (6,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(baseNode33 fit),⟨(baseNode38 fit),True.intro⟩⟩⟩
theorem baseNode40 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (7,2) (3,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode28 fit),True.intro⟩
theorem baseNode41 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (3,3) (5,2) (7,2) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode40 fit),True.intro⟩
theorem baseNode42 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (2,1) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem baseNode43 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (1,1) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode42 fit),True.intro⟩
theorem baseNode44 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode43 fit),True.intro⟩
theorem baseNode45 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,1)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=1) fit (7,1) (2,1) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode42 fit),True.intro⟩
theorem baseNode46 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (7,1) (1,1) (5,0) (7,1) (2,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode45 fit),True.intro⟩
theorem baseNode47 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (3,3) (4,0) (7,1) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode44 fit),⟨(baseNode46 fit),True.intro⟩⟩
theorem baseNode48 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,1) (3,3) (5,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode49 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,1) (1,3) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode41 fit),⟨(baseNode47 fit),⟨(baseNode48 fit),True.intro⟩⟩⟩
theorem baseNode50 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=5) fit (8,2) (1,3) (3,2) (7,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode30 fit),⟨(baseNode39 fit),⟨(baseNode49 fit),True.intro⟩⟩⟩
theorem baseNode51 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (1,3) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode52 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=5) fit (8,2) (1,3) (2,0) (7,1) (1,3) [(2,1),(3,0)] (by rfl) (by rfl) ⟨(baseNode39 fit),⟨(liftBudget (baseNode51 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode53 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (4,1) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem baseNode54 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (3,1) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(baseNode53 fit),True.intro⟩
theorem baseNode55 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (2,1) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode54 fit),True.intro⟩
theorem baseNode56 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (1,1) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode55 fit),True.intro⟩
theorem baseNode57 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (1,3) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode56 fit),True.intro⟩
theorem baseNode58 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (2,1)) :=
  fairMove (k:=6) fit (8,2) (1,4) (2,1) (8,2) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode50 fit),⟨(baseNode52 fit),⟨(liftBudget (baseNode57 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem baseNode59 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (2,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=0) fit (2,2) (0,3) (2,0) (2,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode60 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,1)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,1) (0,3) (1,0) (2,2) (0,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode59 fit),True.intro⟩
theorem baseNode61 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,1)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=2) fit (4,1) (0,3) (1,1) (3,1) (0,3) [(1,0)] (by rfl) (by rfl) ⟨(baseNode60 fit),True.intro⟩
theorem baseNode62 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (2,2)) :=
  fairMove (k:=3) fit (5,1) (0,3) (2,2) (4,1) (0,3) [(1,1)] (by rfl) (by rfl) ⟨(baseNode61 fit),True.intro⟩
theorem baseNode63 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (2,3) (4,0) (4,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode64 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,1) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode63 fit),True.intro⟩
theorem baseNode65 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,1) (0,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode64 fit),True.intro⟩
theorem baseNode66 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (0,3)) (tr a (3,2)) :=
  fairMove (k:=4) fit (6,0) (0,3) (3,2) (5,1) (0,3) [(2,2),(3,1)] (by rfl) (by rfl) ⟨(baseNode62 fit),⟨(liftBudget (baseNode65 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode67 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,2)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=2) fit (4,2) (0,3) (1,1) (3,1) (0,3) [(1,0)] (by rfl) (by rfl) ⟨(baseNode60 fit),True.intro⟩
theorem baseNode68 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (0,3) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode7 fit),True.intro⟩
theorem baseNode69 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,1) (0,3) (1,0) (4,2) (0,3) [(1,1),(2,0)] (by rfl) (by rfl) ⟨(baseNode67 fit),⟨(liftBudget (baseNode68 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem baseNode70 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (0,1) (3,0) (3,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode71 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (0,1) (2,0) (3,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode70 fit),True.intro⟩
theorem baseNode72 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (4,2) (0,1) (4,0) (4,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode73 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (5,1) (0,1) (3,0) (4,2) (0,1) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode71 fit),⟨(liftBudget (baseNode72 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode74 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,1) (0,3) (2,0) (5,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode73 fit),True.intro⟩
theorem baseNode75 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=4) fit (6,0) (0,3) (1,1) (5,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode62 fit),⟨(baseNode69 fit),⟨(baseNode74 fit),True.intro⟩⟩⟩
theorem baseNode76 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,1) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode64 fit),True.intro⟩
theorem baseNode77 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (2,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,0) (2,3) (4,2) (6,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode76 fit),True.intro⟩
theorem baseNode78 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,0)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,0) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode64 fit),True.intro⟩
theorem baseNode79 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,0) (2,3) (3,0) (5,0) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode78 fit),True.intro⟩
theorem baseNode80 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,0)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,0) (0,1) (3,0) (5,1) (0,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode8 fit),True.intro⟩
theorem baseNode81 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,0) (2,3) (4,0) (6,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode80 fit),True.intro⟩
theorem baseNode82 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,0) (0,3) (3,1) (6,0) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode77 fit),⟨(baseNode79 fit),⟨(baseNode81 fit),True.intro⟩⟩⟩
theorem baseNode83 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,3)) (tr a (2,2)) :=
  fairMove (k:=5) fit (7,1) (0,3) (2,2) (6,0) (0,3) [(3,2),(1,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode66 fit),⟨(baseNode75 fit),⟨(baseNode82 fit),True.intro⟩⟩⟩
theorem baseNode84 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (7,1) (3,3) (4,1) (6,1) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode28 fit),True.intro⟩
theorem baseNode85 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (2,3) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode84 fit),True.intro⟩
theorem baseNode86 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,1) (2,3) (3,1) (6,0) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode77 fit),⟨(baseNode79 fit),⟨(baseNode81 fit),True.intro⟩⟩⟩
theorem baseNode87 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (4,3) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode88 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,1)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,1) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(baseNode87 fit),True.intro⟩
theorem baseNode89 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,1) (2,3) (5,1) (7,1) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode88 fit),True.intro⟩
theorem baseNode90 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,1) (0,3) (4,2) (7,1) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode85 fit) (by decide : 4≤5)),⟨(baseNode86 fit),⟨(liftBudget (baseNode89 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode91 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=5) fit (7,1) (0,3) (3,1) (7,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode11 fit),⟨(baseNode15 fit),⟨(liftBudget (baseNode20 fit) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem baseNode92 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (2,2) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode43 fit),True.intro⟩
theorem baseNode93 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (7,7)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (7,7) (5,0) (5,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode94 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (2,2)) (tr a (6,0)) :=
  fairMove (k:=1) fit (5,2) (2,2) (6,0) (5,2) (7,7) [(5,0)] (by rfl) (by rfl) ⟨(baseNode93 fit),True.intro⟩
theorem baseNode95 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (6,2) (2,2) (5,0) (5,2) (2,2) [(6,0)] (by rfl) (by rfl) ⟨(baseNode94 fit),True.intro⟩
theorem baseNode96 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,2) (1,2) (4,1) (6,2) (2,2) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode92 fit),⟨(baseNode95 fit),True.intro⟩⟩
theorem baseNode97 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (0,1) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode43 fit),True.intro⟩
theorem baseNode98 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,2) (1,2) (2,0) (6,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode97 fit),True.intro⟩
theorem baseNode99 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (1,2) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode42 fit),True.intro⟩
theorem baseNode100 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,1) (1,2) (3,1) (6,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode96 fit),⟨(baseNode98 fit),⟨(liftBudget (baseNode99 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode101 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (3,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (3,2) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode19 fit),True.intro⟩
theorem baseNode102 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (5,1)) :=
  fairMove (k:=4) fit (7,1) (1,2) (5,1) (7,1) (3,2) [(4,0)] (by rfl) (by rfl) ⟨(baseNode101 fit),True.intro⟩
theorem baseNode103 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (0,1) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode19 fit),True.intro⟩
theorem baseNode104 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (1,2)) (tr a (5,0)) :=
  fairMove (k:=4) fit (7,1) (1,2) (5,0) (7,1) (0,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode103 fit),True.intro⟩
theorem baseNode105 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,3)) (tr a (4,1)) :=
  fairMove (k:=5) fit (7,1) (0,3) (4,1) (7,1) (1,2) [(3,1),(5,1),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode100 fit),⟨(baseNode102 fit),⟨(liftBudget (baseNode20 fit) (by decide : 4≤5)),⟨(baseNode104 fit),True.intro⟩⟩⟩⟩
theorem baseNode106 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (0,3)) (tr a (3,2)) :=
  fairMove (k:=6) fit (8,2) (0,3) (3,2) (7,1) (0,3) [(2,2),(4,2),(3,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode83 fit),⟨(baseNode90 fit),⟨(baseNode91 fit),⟨(baseNode105 fit),True.intro⟩⟩⟩⟩
theorem baseNode107 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,0) (0,3) (2,0) (6,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode80 fit),True.intro⟩
theorem baseNode108 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=5) fit (7,1) (0,3) (1,0) (6,0) (0,3) [(1,1),(2,0)] (by rfl) (by rfl) ⟨(baseNode75 fit),⟨(liftBudget (baseNode107 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode109 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,1) (0,3) (2,0) (7,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode14 fit),True.intro⟩
theorem baseNode110 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (0,3)) (tr a (1,1)) :=
  fairMove (k:=6) fit (8,2) (0,3) (1,1) (7,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode83 fit),⟨(baseNode108 fit),⟨(liftBudget (baseNode109 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem baseNode111 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,2)) (tr a (4,1)) :=
  fairMove (k:=3) fit (7,1) (2,2) (4,1) (6,2) (2,2) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode92 fit),⟨(baseNode95 fit),True.intro⟩⟩
theorem baseNode112 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=3) fit (7,1) (2,2) (5,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode113 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,2)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (2,2) (5,1) (7,1) (2,2) [(4,1),(5,0)] (by rfl) (by rfl) ⟨(baseNode111 fit),⟨(baseNode112 fit),True.intro⟩⟩
theorem baseNode114 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (2,2) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode56 fit),True.intro⟩
theorem baseNode115 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (2,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (2,2) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode54 fit),True.intro⟩
theorem baseNode116 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,2)) (tr a (4,1)) :=
  fairMove (k:=5) fit (8,2) (1,2) (4,1) (8,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode113 fit),⟨(baseNode114 fit),⟨(liftBudget (baseNode115 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode117 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (0,1)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (0,1) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode56 fit),True.intro⟩
theorem baseNode118 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,2)) (tr a (2,0)) :=
  fairMove (k:=5) fit (8,2) (1,2) (2,0) (8,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode117 fit),True.intro⟩
theorem baseNode119 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (1,2) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode55 fit),True.intro⟩
theorem baseNode120 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (0,3)) (tr a (3,1)) :=
  fairMove (k:=6) fit (8,2) (0,3) (3,1) (8,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode116 fit),⟨(baseNode118 fit),⟨(liftBudget (baseNode119 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode121 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (1,4)) (tr a (2,2)) :=
  fairMove (k:=7) fit (8,2) (1,4) (2,2) (8,2) (0,3) [(3,2),(1,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode106 fit),⟨(baseNode110 fit),⟨(baseNode120 fit),True.intro⟩⟩⟩
theorem baseNode122 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,4)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (1,4) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode56 fit),True.intro⟩
theorem baseNode123 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (3,1)) :=
  fairMove (k:=6) fit (8,2) (1,4) (3,1) (8,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode116 fit),⟨(baseNode118 fit),⟨(liftBudget (baseNode119 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode124 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode23 fit),True.intro⟩
theorem baseNode125 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (4,2)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=0) fit (4,2) (1,3) (3,0) (4,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode126 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,2)) (tr a (1,4)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,2) (1,4) (2,1) (4,2) (1,3) [(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode124 fit),⟨(liftBudget (baseNode125 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode127 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,2)) (tr a (1,4)) (tr a (2,2)) :=
  fairMove (k:=3) fit (5,2) (1,4) (2,2) (4,2) (1,4) [(2,1)] (by rfl) (by rfl) ⟨(baseNode126 fit),True.intro⟩
theorem baseNode128 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,2)) (tr a (1,4)) (tr a (3,3)) :=
  fairMove (k:=4) fit (6,2) (1,4) (3,3) (5,2) (1,4) [(2,2)] (by rfl) (by rfl) ⟨(baseNode127 fit),True.intro⟩
theorem baseNode129 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode27 fit),True.intro⟩
theorem baseNode130 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=0) fit (6,2) (3,3) (5,0) (6,2) (3,0) [] (by rfl) (by rfl) True.intro
theorem baseNode131 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (3,4)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,2) (3,4) (4,1) (6,2) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode129 fit),⟨(liftBudget (baseNode130 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode132 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (1,4)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,2) (1,4) (4,2) (6,2) (3,4) [(4,1)] (by rfl) (by rfl) ⟨(baseNode131 fit),True.intro⟩
theorem baseNode133 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (1,4)) (tr a (4,3)) :=
  fairMove (k:=5) fit (7,1) (1,4) (4,3) (6,2) (1,4) [(3,3),(4,2)] (by rfl) (by rfl) ⟨(baseNode128 fit),⟨(liftBudget (baseNode132 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode134 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (1,4)) (tr a (3,3)) :=
  fairMove (k:=4) fit (6,1) (1,4) (3,3) (5,2) (1,4) [(2,2)] (by rfl) (by rfl) ⟨(baseNode127 fit),True.intro⟩
theorem baseNode135 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (1,4)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,1) (1,4) (2,1) (6,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(baseNode33 fit),⟨(baseNode38 fit),True.intro⟩⟩⟩
theorem baseNode136 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=2) fit (6,2) (2,3) (3,1) (5,1) (2,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode64 fit),True.intro⟩
theorem baseNode137 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,1) (2,3) (4,2) (6,2) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode136 fit),True.intro⟩
theorem baseNode138 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (2,0) (5,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode1 fit),True.intro⟩
theorem baseNode139 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,1)) (tr a (0,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,1) (0,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode12 fit),True.intro⟩
theorem baseNode140 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,1) (2,3) (3,0) (6,1) (0,1) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode138 fit),⟨(baseNode139 fit),True.intro⟩⟩
theorem baseNode141 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (6,1) (2,3) (4,0) (6,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode9 fit),True.intro⟩
theorem baseNode142 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (1,4)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,1) (1,4) (3,1) (6,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode137 fit),⟨(baseNode140 fit),⟨(baseNode141 fit),True.intro⟩⟩⟩
theorem baseNode143 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (1,4)) (tr a (2,2)) :=
  fairMove (k:=5) fit (7,1) (1,4) (2,2) (6,1) (1,4) [(3,3),(2,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode134 fit),⟨(baseNode135 fit),⟨(baseNode142 fit),True.intro⟩⟩⟩
theorem baseNode144 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (1,4)) (tr a (4,2)) :=
  fairMove (k:=5) fit (7,1) (1,4) (4,2) (7,1) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode85 fit) (by decide : 4≤5)),⟨(baseNode86 fit),⟨(liftBudget (baseNode89 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode145 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (3,3)) :=
  fairMove (k:=6) fit (8,2) (1,4) (3,3) (7,1) (1,4) [(4,3),(2,2),(4,2)] (by rfl) (by rfl) ⟨(baseNode133 fit),⟨(baseNode143 fit),⟨(baseNode144 fit),True.intro⟩⟩⟩
theorem baseNode146 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (8,2) (1,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode147 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (1,1)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (1,1) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode54 fit),True.intro⟩
theorem baseNode148 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,4)) (tr a (4,0)) :=
  fairMove (k:=4) fit (8,2) (1,4) (4,0) (8,2) (1,1) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode146 fit),⟨(liftBudget (baseNode147 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode149 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (7,1) (2,3) (4,2) (6,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode76 fit),True.intro⟩
theorem baseNode150 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (5,2)) :=
  fairMove (k:=4) fit (8,2) (2,3) (5,2) (7,1) (2,3) [(4,2),(5,1)] (by rfl) (by rfl) ⟨(baseNode149 fit),⟨(liftBudget (baseNode89 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode151 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,2) (2,3) (4,0) (6,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode42 fit),True.intro⟩
theorem baseNode152 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (2,3) (3,0) (6,2) (2,3) [(3,1),(4,0)] (by rfl) (by rfl) ⟨(baseNode136 fit),⟨(liftBudget (baseNode151 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem baseNode153 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=3) fit (7,1) (2,3) (4,0) (7,1) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode19 fit),True.intro⟩
theorem baseNode154 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (3,1)) :=
  fairMove (k:=4) fit (8,2) (2,3) (3,1) (7,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode149 fit),⟨(baseNode152 fit),⟨(baseNode153 fit),True.intro⟩⟩⟩
theorem baseNode155 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (4,2)) (tr a (5,0)) :=
  fairMove (k:=2) fit (8,2) (4,2) (5,0) (8,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode54 fit),True.intro⟩
theorem baseNode156 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (9,7)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (9,7) (7,0) (7,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode157 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (4,2)) (tr a (8,0)) :=
  fairMove (k:=1) fit (7,2) (4,2) (8,0) (7,2) (9,7) [(7,0)] (by rfl) (by rfl) ⟨(baseNode156 fit),True.intro⟩
theorem baseNode158 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (4,2)) (tr a (7,0)) :=
  fairMove (k:=2) fit (8,2) (4,2) (7,0) (7,2) (4,2) [(8,0)] (by rfl) (by rfl) ⟨(baseNode157 fit),True.intro⟩
theorem baseNode159 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,2)) (tr a (6,1)) :=
  fairMove (k:=3) fit (8,2) (3,2) (6,1) (8,2) (4,2) [(5,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode155 fit),⟨(baseNode158 fit),True.intro⟩⟩
theorem baseNode160 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,2)) (tr a (4,0)) :=
  fairMove (k:=3) fit (8,2) (3,2) (4,0) (8,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode55 fit),True.intro⟩
theorem baseNode161 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,2)) (tr a (3,2)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (3,2) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(baseNode53 fit),True.intro⟩
theorem baseNode162 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (2,3)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (2,3) (5,1) (8,2) (3,2) [(6,1),(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode159 fit),⟨(baseNode160 fit),⟨(liftBudget (baseNode161 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode163 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,4)) (tr a (4,2)) :=
  fairMove (k:=5) fit (8,2) (1,4) (4,2) (8,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(baseNode150 fit),⟨(baseNode154 fit),⟨(baseNode162 fit),True.intro⟩⟩⟩
theorem baseNode164 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (2,3)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (2,3) (3,0) (4,2) (2,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode63 fit),True.intro⟩
theorem baseNode165 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (2,3)) (tr a (4,0)) :=
  fairMove (k:=0) fit (5,2) (2,3) (4,0) (5,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode166 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,2)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=2) fit (5,2) (2,4) (3,1) (5,2) (2,3) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode164 fit),⟨(liftBudget (baseNode165 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode167 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=3) fit (6,2) (2,4) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(baseNode166 fit),True.intro⟩
theorem baseNode168 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,2)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=4) fit (7,2) (2,4) (4,3) (6,2) (2,4) [(3,2)] (by rfl) (by rfl) ⟨(baseNode167 fit),True.intro⟩
theorem baseNode169 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (4,3)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (4,3) (5,0) (6,2) (4,3) [(6,0)] (by rfl) (by rfl) ⟨(baseNode87 fit),True.intro⟩
theorem baseNode170 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (4,3)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (4,3) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem baseNode171 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (4,4)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,2) (4,4) (5,1) (7,2) (4,3) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode169 fit),⟨(liftBudget (baseNode170 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode172 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,2)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,2) (2,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(baseNode171 fit),True.intro⟩
theorem baseNode173 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=5) fit (8,2) (2,4) (5,3) (7,2) (2,4) [(4,3),(5,2)] (by rfl) (by rfl) ⟨(baseNode168 fit),⟨(liftBudget (baseNode172 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode174 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (4,3)) :=
  fairMove (k:=4) fit (7,1) (2,4) (4,3) (6,2) (2,4) [(3,2)] (by rfl) (by rfl) ⟨(baseNode167 fit),True.intro⟩
theorem baseNode175 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (3,1)) :=
  fairMove (k:=4) fit (7,1) (2,4) (3,1) (7,1) (2,3) [(4,2),(3,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode149 fit),⟨(baseNode152 fit),⟨(baseNode153 fit),True.intro⟩⟩⟩
theorem baseNode176 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (2,4)) (tr a (4,1)) :=
  fairMove (k:=4) fit (7,1) (2,4) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode41 fit),⟨(baseNode47 fit),⟨(baseNode48 fit),True.intro⟩⟩⟩
theorem baseNode177 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (8,2) (2,4) (3,2) (7,1) (2,4) [(4,3),(3,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode174 fit),⟨(baseNode175 fit),⟨(baseNode176 fit),True.intro⟩⟩⟩
theorem baseNode178 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (4,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (8,2) (4,3) (5,1) (7,1) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode88 fit),True.intro⟩
theorem baseNode179 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,3)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (3,3) (6,2) (8,2) (4,3) [(5,1)] (by rfl) (by rfl) ⟨(baseNode178 fit),True.intro⟩
theorem baseNode180 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (3,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (8,2) (3,3) (4,1) (7,1) (3,3) [(5,2),(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode41 fit),⟨(baseNode47 fit),⟨(baseNode48 fit),True.intro⟩⟩⟩
theorem baseNode181 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (7,2) (5,3) (7,0) (7,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode182 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,2)) (tr a (5,3)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (5,3) (6,0) (7,2) (5,3) [(7,0)] (by rfl) (by rfl) ⟨(baseNode181 fit),True.intro⟩
theorem baseNode183 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (5,3)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (5,3) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem baseNode184 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (3,3)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (3,3) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode182 fit),⟨(liftBudget (baseNode183 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode185 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=5) fit (8,2) (2,4) (5,2) (8,2) (3,3) [(6,2),(4,1),(6,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode179 fit) (by decide : 4≤5)),⟨(baseNode180 fit),⟨(liftBudget (baseNode184 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode186 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (4,3)) :=
  fairMove (k:=6) fit (8,2) (1,4) (4,3) (8,2) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(baseNode173 fit),⟨(baseNode177 fit),⟨(baseNode185 fit),True.intro⟩⟩⟩
theorem baseNode187 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,4)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (1,4) (5,1) (8,2) (3,2) [(6,1),(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode159 fit),⟨(baseNode160 fit),⟨(liftBudget (baseNode161 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode188 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,3)) (tr a (4,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (8,3) (4,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(baseNode171 fit),True.intro⟩
theorem baseNode189 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (4,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (4,4) (6,3) (8,3) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(baseNode188 fit),True.intro⟩
theorem baseNode190 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (4,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (4,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(baseNode171 fit),True.intro⟩
theorem baseNode191 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (4,4)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (4,4) (6,0) (6,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode192 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,1)) (tr a (4,4)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,1) (4,4) (5,0) (6,2) (4,4) [(6,0)] (by rfl) (by rfl) ⟨(baseNode191 fit),True.intro⟩
theorem baseNode193 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (4,4)) (tr a (5,1)) :=
  fairMove (k:=4) fit (8,2) (4,4) (5,1) (7,1) (4,4) [(5,2),(5,0)] (by rfl) (by rfl) ⟨(baseNode190 fit),⟨(liftBudget (baseNode192 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem baseNode194 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (4,4)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (4,4) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode182 fit),⟨(liftBudget (baseNode183 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode195 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,4)) (tr a (5,2)) :=
  fairMove (k:=5) fit (8,2) (1,4) (5,2) (8,2) (4,4) [(6,3),(5,1),(6,1)] (by rfl) (by rfl) ⟨(baseNode189 fit),⟨(baseNode193 fit),⟨(liftBudget (baseNode194 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode196 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (4,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (8,2) (4,4) (5,2) (7,2) (4,4) [(5,1)] (by rfl) (by rfl) ⟨(baseNode171 fit),True.intro⟩
theorem baseNode197 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (3,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (3,4) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(baseNode196 fit),True.intro⟩
theorem baseNode198 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (3,4)) (tr a (4,2)) :=
  fairMove (k:=5) fit (8,2) (3,4) (4,2) (8,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(baseNode150 fit),⟨(baseNode154 fit),⟨(baseNode162 fit),True.intro⟩⟩⟩
theorem baseNode199 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (8,2)) (tr a (5,4)) (tr a (6,1)) :=
  fairMove (k:=2) fit (8,2) (5,4) (6,1) (8,2) (5,3) [(6,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode182 fit),⟨(liftBudget (baseNode183 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode200 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (3,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(baseNode199 fit),True.intro⟩
theorem baseNode201 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,4)) (tr a (5,3)) :=
  fairMove (k:=6) fit (8,2) (1,4) (5,3) (8,2) (3,4) [(6,3),(4,2),(6,2)] (by rfl) (by rfl) ⟨(liftBudget (baseNode197 fit) (by decide : 5≤6)),⟨(baseNode198 fit),⟨(liftBudget (baseNode200 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode202 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (8,2)) (tr a (1,4)) (tr a (6,0)) :=
  fairMove (k:=1) fit (8,2) (1,4) (6,0) (8,2) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(baseNode53 fit),True.intro⟩
theorem baseNode203 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (3,1) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem baseNode204 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (7,2)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=1) fit (7,2) (2,1) (5,0) (7,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode203 fit),True.intro⟩
theorem baseNode205 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (3,2)) (tr a (4,0)) :=
  fairMove (k:=2) fit (7,2) (3,2) (4,0) (7,2) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode204 fit),True.intro⟩
theorem baseNode206 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (6,2)) (tr a (8,7)) (tr a (6,0)) :=
  fairMove (k:=0) fit (6,2) (8,7) (6,0) (6,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode207 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,2)) (tr a (3,2)) (tr a (7,0)) :=
  fairMove (k:=1) fit (6,2) (3,2) (7,0) (6,2) (8,7) [(6,0)] (by rfl) (by rfl) ⟨(baseNode206 fit),True.intro⟩
theorem baseNode208 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,2)) (tr a (3,2)) (tr a (6,0)) :=
  fairMove (k:=2) fit (7,2) (3,2) (6,0) (6,2) (3,2) [(7,0)] (by rfl) (by rfl) ⟨(baseNode207 fit),True.intro⟩
theorem baseNode209 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (3,2)) (tr a (5,1)) :=
  fairMove (k:=3) fit (8,2) (3,2) (5,1) (7,2) (3,2) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode205 fit),⟨(baseNode208 fit),True.intro⟩⟩
theorem baseNode210 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (8,2)) (tr a (3,2)) (tr a (7,0)) :=
  fairMove (k:=0) fit (8,2) (3,2) (7,0) (8,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem baseNode211 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,4)) (tr a (6,1)) :=
  fairMove (k:=4) fit (8,2) (1,4) (6,1) (8,2) (3,2) [(5,1),(6,0),(7,0)] (by rfl) (by rfl) ⟨(baseNode209 fit),⟨(liftBudget (baseNode161 fit) (by decide : 2≤4)),⟨(liftBudget (baseNode210 fit) (by decide : 1≤4)),True.intro⟩⟩⟩
theorem baseNode212 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (8,2)) (tr a (1,4)) (tr a (6,2)) :=
  fairMove (k:=3) fit (8,2) (1,4) (6,2) (8,2) (5,4) [(6,1)] (by rfl) (by rfl) ⟨(baseNode199 fit),True.intro⟩
theorem baseNode213 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,4)) (tr a (6,3)) :=
  fairMove (k:=4) fit (8,2) (1,4) (6,3) (8,2) (4,4) [(5,2)] (by rfl) (by rfl) ⟨(baseNode196 fit),True.intro⟩
theorem baseNode214 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (2,0)) :=
  fairMove (k:=6) fit (8,2) (1,5) (2,0) (8,2) (1,2) [(3,1)] (by rfl) (by rfl) ⟨(baseNode21 fit),True.intro⟩
theorem baseNode215 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (2,1)) :=
  fairMove (k:=6) fit (8,2) (1,5) (2,1) (8,2) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode50 fit),⟨(baseNode52 fit),⟨(liftBudget (baseNode57 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem baseNode216 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=7) fit (8,2) (1,5) (2,2) (8,2) (1,4) [(3,3),(2,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode145 fit),⟨(baseNode58 fit),⟨(baseNode123 fit),True.intro⟩⟩⟩
theorem baseNode217 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,2)) (tr a (0,3)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (0,3) (1,0) (2,2) (0,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode59 fit),True.intro⟩
theorem baseNode218 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (0,3)) (tr a (2,0)) :=
  fairMove (k:=0) fit (3,2) (0,3) (2,0) (3,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode219 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (3,2)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=2) fit (3,2) (0,4) (1,1) (3,2) (0,3) [(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode217 fit),⟨(liftBudget (baseNode218 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode220 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,2)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=3) fit (4,2) (0,4) (1,2) (3,2) (0,4) [(1,1)] (by rfl) (by rfl) ⟨(baseNode219 fit),True.intro⟩
theorem baseNode221 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,2)) (tr a (0,4)) (tr a (2,3)) :=
  fairMove (k:=4) fit (5,2) (0,4) (2,3) (4,2) (0,4) [(1,2)] (by rfl) (by rfl) ⟨(baseNode220 fit),True.intro⟩
theorem baseNode222 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,2)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,2) (0,4) (3,2) (5,2) (2,4) [(3,1)] (by rfl) (by rfl) ⟨(baseNode166 fit),True.intro⟩
theorem baseNode223 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (3,3)) :=
  fairMove (k:=5) fit (6,1) (0,4) (3,3) (5,2) (0,4) [(2,3),(3,2)] (by rfl) (by rfl) ⟨(baseNode221 fit),⟨(liftBudget (baseNode222 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode224 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (2,3)) :=
  fairMove (k:=4) fit (5,1) (0,4) (2,3) (4,2) (0,4) [(1,2)] (by rfl) (by rfl) ⟨(baseNode220 fit),True.intro⟩
theorem baseNode225 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=4) fit (5,1) (0,4) (1,1) (5,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode62 fit),⟨(baseNode69 fit),⟨(baseNode74 fit),True.intro⟩⟩⟩
theorem baseNode226 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,1) (1,3) (3,2) (5,2) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(baseNode31 fit),True.intro⟩
theorem baseNode227 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,2)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,2) (-1,1) (2,0) (4,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode7 fit),True.intro⟩
theorem baseNode228 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (-1,1)) (tr a (1,0)) :=
  fairMove (k:=2) fit (5,1) (-1,1) (1,0) (4,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode227 fit),True.intro⟩
theorem baseNode229 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (-1,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (5,1) (-1,1) (3,0) (5,1) (0,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode8 fit),True.intro⟩
theorem baseNode230 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,1) (1,3) (2,0) (5,1) (-1,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode228 fit),⟨(baseNode229 fit),True.intro⟩⟩
theorem baseNode231 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=0) fit (3,2) (-1,1) (2,0) (3,2) (0,0) [] (by rfl) (by rfl) True.intro
theorem baseNode232 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,1)) (tr a (-1,1)) (tr a (1,0)) :=
  fairMove (k:=1) fit (4,1) (-1,1) (1,0) (3,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode231 fit),True.intro⟩
theorem baseNode233 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,1)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (5,1) (-1,1) (2,0) (4,1) (-1,1) [(1,0)] (by rfl) (by rfl) ⟨(baseNode232 fit),True.intro⟩
theorem baseNode234 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (5,1) (1,3) (3,0) (5,1) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode233 fit),True.intro⟩
theorem baseNode235 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (0,4)) (tr a (2,1)) :=
  fairMove (k:=4) fit (5,1) (0,4) (2,1) (5,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode226 fit),⟨(baseNode230 fit),⟨(baseNode234 fit),True.intro⟩⟩⟩
theorem baseNode236 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,1) (0,4) (1,2) (5,1) (0,4) [(2,3),(1,1),(2,1)] (by rfl) (by rfl) ⟨(baseNode224 fit),⟨(baseNode225 fit),⟨(baseNode235 fit),True.intro⟩⟩⟩
theorem baseNode237 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,1)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,1) (1,3) (4,2) (6,1) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode76 fit),True.intro⟩
theorem baseNode238 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=3) fit (5,0) (1,3) (3,2) (5,1) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(baseNode25 fit),True.intro⟩
theorem baseNode239 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,0)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,0) (1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode24 fit),True.intro⟩
theorem baseNode240 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=3) fit (5,0) (1,3) (2,0) (4,0) (1,3) [(2,1)] (by rfl) (by rfl) ⟨(baseNode239 fit),True.intro⟩
theorem baseNode241 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,0)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (5,0) (-1,1) (2,0) (4,1) (-1,1) [(1,0)] (by rfl) (by rfl) ⟨(baseNode232 fit),True.intro⟩
theorem baseNode242 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,0)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=3) fit (5,0) (1,3) (3,0) (5,0) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode241 fit),True.intro⟩
theorem baseNode243 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,1)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,1) (1,3) (2,1) (5,0) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode238 fit),⟨(baseNode240 fit),⟨(baseNode242 fit),True.intro⟩⟩⟩
theorem baseNode244 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,1)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,1) (0,4) (3,2) (6,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode237 fit) (by decide : 4≤5)),⟨(baseNode243 fit),⟨(liftBudget (baseNode29 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode245 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,1)) (tr a (0,4)) (tr a (2,3)) :=
  fairMove (k:=6) fit (7,1) (0,4) (2,3) (6,1) (0,4) [(3,3),(1,2),(3,2)] (by rfl) (by rfl) ⟨(baseNode223 fit),⟨(baseNode236 fit),⟨(baseNode244 fit),True.intro⟩⟩⟩
theorem baseNode246 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (2,4)) (tr a (5,3)) :=
  fairMove (k:=5) fit (7,1) (2,4) (5,3) (7,2) (2,4) [(4,3),(5,2)] (by rfl) (by rfl) ⟨(baseNode168 fit),⟨(liftBudget (baseNode172 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode247 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (2,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,1) (2,4) (3,2) (7,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode30 fit),⟨(baseNode39 fit),⟨(baseNode49 fit),True.intro⟩⟩⟩
theorem baseNode248 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (2,4)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (2,4) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode84 fit),True.intro⟩
theorem baseNode249 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,1)) (tr a (0,4)) (tr a (4,3)) :=
  fairMove (k:=6) fit (7,1) (0,4) (4,3) (7,1) (2,4) [(5,3),(3,2),(5,2)] (by rfl) (by rfl) ⟨(baseNode246 fit),⟨(baseNode247 fit),⟨(liftBudget (baseNode248 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode250 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,1) (0,4) (3,2) (7,1) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode30 fit),⟨(baseNode39 fit),⟨(baseNode49 fit),True.intro⟩⟩⟩
theorem baseNode251 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=4) fit (6,0) (1,3) (4,2) (6,1) (1,3) [(3,2),(4,1)] (by rfl) (by rfl) ⟨(baseNode26 fit),⟨(liftBudget (baseNode29 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode252 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,0) (1,3) (2,1) (5,0) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode238 fit),⟨(baseNode240 fit),⟨(baseNode242 fit),True.intro⟩⟩⟩
theorem baseNode253 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,0)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (6,0) (1,1) (4,0) (6,1) (1,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode12 fit),True.intro⟩
theorem baseNode254 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (2,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (6,0) (2,2) (3,0) (6,0) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode253 fit),True.intro⟩
theorem baseNode255 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,0)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=4) fit (6,0) (1,3) (4,1) (6,0) (2,2) [(3,0)] (by rfl) (by rfl) ⟨(baseNode254 fit),True.intro⟩
theorem baseNode256 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (1,3)) (tr a (3,2)) :=
  fairMove (k:=5) fit (7,1) (1,3) (3,2) (6,0) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(baseNode251 fit),⟨(baseNode252 fit),⟨(baseNode255 fit),True.intro⟩⟩⟩
theorem baseNode257 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (1,3)) (tr a (5,2)) :=
  fairMove (k:=3) fit (7,1) (1,3) (5,2) (7,1) (3,3) [(4,1)] (by rfl) (by rfl) ⟨(baseNode84 fit),True.intro⟩
theorem baseNode258 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (7,1)) (tr a (1,3)) (tr a (5,1)) :=
  fairMove (k:=2) fit (7,1) (1,3) (5,1) (7,1) (4,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode88 fit),True.intro⟩
theorem baseNode259 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,1)) (tr a (0,4)) (tr a (4,2)) :=
  fairMove (k:=6) fit (7,1) (0,4) (4,2) (7,1) (1,3) [(3,2),(5,2),(4,1),(5,1)] (by rfl) (by rfl) ⟨(baseNode256 fit),⟨(liftBudget (baseNode257 fit) (by decide : 4≤6)),⟨(liftBudget (baseNode49 fit) (by decide : 5≤6)),⟨(liftBudget (baseNode258 fit) (by decide : 3≤6)),True.intro⟩⟩⟩⟩
theorem baseNode260 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (0,4)) (tr a (3,3)) :=
  fairMove (k:=7) fit (8,2) (0,4) (3,3) (7,1) (0,4) [(2,3),(4,3),(3,2),(4,2)] (by rfl) (by rfl) ⟨(baseNode245 fit),⟨(baseNode249 fit),⟨(liftBudget (baseNode250 fit) (by decide : 6≤7)),⟨(baseNode259 fit),True.intro⟩⟩⟩⟩
theorem baseNode261 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,1)) (tr a (0,4)) (tr a (1,1)) :=
  fairMove (k:=6) fit (7,1) (0,4) (1,1) (7,1) (0,3) [(2,2),(1,0),(2,0)] (by rfl) (by rfl) ⟨(baseNode83 fit),⟨(baseNode108 fit),⟨(liftBudget (baseNode109 fit) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem baseNode262 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,2)) (tr a (3,1)) :=
  fairMove (k:=5) fit (7,1) (0,2) (3,1) (7,1) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode11 fit),⟨(baseNode15 fit),⟨(liftBudget (baseNode20 fit) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem baseNode263 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=4) fit (7,1) (-1,1) (2,0) (7,1) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode14 fit),True.intro⟩
theorem baseNode264 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (0,2)) (tr a (1,0)) :=
  fairMove (k:=5) fit (7,1) (0,2) (1,0) (7,1) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode263 fit),True.intro⟩
theorem baseNode265 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (0,2) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode266 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (7,1)) (tr a (0,4)) (tr a (2,1)) :=
  fairMove (k:=6) fit (7,1) (0,4) (2,1) (7,1) (0,2) [(3,1),(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode262 fit),⟨(baseNode264 fit),⟨(liftBudget (baseNode265 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode267 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (0,4)) (tr a (1,2)) :=
  fairMove (k:=7) fit (8,2) (0,4) (1,2) (7,1) (0,4) [(2,3),(1,1),(2,1)] (by rfl) (by rfl) ⟨(baseNode245 fit),⟨(baseNode261 fit),⟨(baseNode266 fit),True.intro⟩⟩⟩
theorem baseNode268 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=5) fit (8,2) (1,3) (4,2) (8,2) (2,3) [(5,2),(3,1),(5,1)] (by rfl) (by rfl) ⟨(baseNode150 fit),⟨(baseNode154 fit),⟨(baseNode162 fit),True.intro⟩⟩⟩
theorem baseNode269 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,0)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,0) (-1,1) (2,0) (6,0) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode80 fit),True.intro⟩
theorem baseNode270 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (7,1)) (tr a (-1,1)) (tr a (1,0)) :=
  fairMove (k:=4) fit (7,1) (-1,1) (1,0) (6,0) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode269 fit),True.intro⟩
theorem baseNode271 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (7,1)) (tr a (-1,1)) (tr a (3,0)) :=
  fairMove (k:=3) fit (7,1) (-1,1) (3,0) (7,1) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode13 fit),True.intro⟩
theorem baseNode272 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (7,1)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=5) fit (7,1) (1,3) (2,0) (7,1) (-1,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode270 fit),⟨(liftBudget (baseNode271 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem baseNode273 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=6) fit (8,2) (1,3) (2,1) (7,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode256 fit),⟨(baseNode272 fit),⟨(liftBudget (baseNode51 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode274 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (8,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=5) fit (8,2) (1,3) (4,1) (8,2) (2,2) [(5,1),(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode113 fit),⟨(baseNode114 fit),⟨(liftBudget (baseNode115 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode275 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (0,4)) (tr a (3,2)) :=
  fairMove (k:=7) fit (8,2) (0,4) (3,2) (8,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode268 fit) (by decide : 6≤7)),⟨(baseNode273 fit),⟨(liftBudget (baseNode274 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem baseNode276 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=8) fit (8,2) (1,5) (2,3) (8,2) (0,4) [(3,3),(1,2),(3,2)] (by rfl) (by rfl) ⟨(baseNode260 fit),⟨(baseNode267 fit),⟨(baseNode275 fit),True.intro⟩⟩⟩
theorem baseNode277 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (8,2)) (tr a (1,5)) (tr a (3,0)) :=
  fairMove (k:=4) fit (8,2) (1,5) (3,0) (8,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode56 fit),True.intro⟩
theorem baseNode278 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (8,2)) (tr a (1,5)) (tr a (3,1)) :=
  fairMove (k:=6) fit (8,2) (1,5) (3,1) (8,2) (1,2) [(4,1),(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode116 fit),⟨(baseNode118 fit),⟨(liftBudget (baseNode119 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem baseNode279 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (8,2)) (tr a (1,5)) (tr a (3,2)) :=
  fairMove (k:=7) fit (8,2) (1,5) (3,2) (8,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode268 fit) (by decide : 6≤7)),⟨(baseNode273 fit),⟨(liftBudget (baseNode274 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem baseNode280 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,3)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (4,3) (1,3) (2,0) (3,2) (1,3) [(3,0)] (by rfl) (by rfl) ⟨(baseNode23 fit),True.intro⟩
theorem baseNode281 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (1,4)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (1,4) (3,0) (3,2) (1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode282 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,2)) (tr a (1,3)) (tr a (2,0)) :=
  fairMove (k:=1) fit (3,2) (1,3) (2,0) (3,2) (1,4) [(3,0)] (by rfl) (by rfl) ⟨(baseNode281 fit),True.intro⟩
theorem baseNode283 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,3)) (tr a (1,3)) (tr a (3,0)) :=
  fairMove (k:=2) fit (4,3) (1,3) (3,0) (3,2) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode282 fit),True.intro⟩
theorem baseNode284 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,3)) (tr a (1,4)) (tr a (2,1)) :=
  fairMove (k:=3) fit (4,3) (1,4) (2,1) (4,3) (1,3) [(2,0),(3,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode280 fit) (by decide : 2≤3)),⟨(baseNode283 fit),True.intro⟩⟩
theorem baseNode285 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (3,2) (1,1) (4,0) (3,2) (4,1) [] (by rfl) (by rfl) True.intro
theorem baseNode286 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,3)) (tr a (1,1)) (tr a (3,0)) :=
  fairMove (k:=1) fit (4,3) (1,1) (3,0) (3,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode285 fit),True.intro⟩
theorem baseNode287 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (2,1)) (tr a (4,0)) :=
  fairMove (k:=0) fit (5,2) (2,1) (4,0) (5,2) (2,0) [] (by rfl) (by rfl) True.intro
theorem baseNode288 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (2,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (5,2) (2,1) (6,0) (5,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem baseNode289 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (4,3)) (tr a (2,1)) (tr a (5,0)) :=
  fairMove (k:=1) fit (4,3) (2,1) (5,0) (5,2) (2,1) [(4,0),(6,0)] (by rfl) (by rfl) ⟨(baseNode287 fit),⟨(baseNode288 fit),True.intro⟩⟩
theorem baseNode290 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,3)) (tr a (1,1)) (tr a (4,0)) :=
  fairMove (k:=2) fit (4,3) (1,1) (4,0) (4,3) (2,1) [(5,0)] (by rfl) (by rfl) ⟨(baseNode289 fit),True.intro⟩
theorem baseNode291 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,3)) (tr a (1,4)) (tr a (3,1)) :=
  fairMove (k:=3) fit (4,3) (1,4) (3,1) (4,3) (1,1) [(3,0),(4,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode286 fit) (by decide : 2≤3)),⟨(baseNode290 fit),True.intro⟩⟩
theorem baseNode292 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (4,3)) (tr a (1,5)) (tr a (2,2)) :=
  fairMove (k:=4) fit (4,3) (1,5) (2,2) (4,3) (1,4) [(2,1),(3,1)] (by rfl) (by rfl) ⟨(baseNode284 fit),⟨(baseNode291 fit),True.intro⟩⟩
theorem baseNode293 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (5,3)) (tr a (1,5)) (tr a (2,3)) :=
  fairMove (k:=5) fit (5,3) (1,5) (2,3) (4,3) (1,5) [(2,2)] (by rfl) (by rfl) ⟨(baseNode292 fit),True.intro⟩
theorem baseNode294 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (6,3)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=6) fit (6,3) (1,5) (3,4) (5,3) (1,5) [(2,3)] (by rfl) (by rfl) ⟨(baseNode293 fit),True.intro⟩
theorem baseNode295 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,3)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (6,3) (3,3) (4,0) (5,2) (3,3) [(5,0)] (by rfl) (by rfl) ⟨(baseNode27 fit),True.intro⟩
theorem baseNode296 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (3,4)) (tr a (5,0)) :=
  fairMove (k:=0) fit (5,2) (3,4) (5,0) (5,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode297 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (3,3)) (tr a (4,0)) :=
  fairMove (k:=1) fit (5,2) (3,3) (4,0) (5,2) (3,4) [(5,0)] (by rfl) (by rfl) ⟨(baseNode296 fit),True.intro⟩
theorem baseNode298 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,3)) (tr a (3,3)) (tr a (5,0)) :=
  fairMove (k:=2) fit (6,3) (3,3) (5,0) (5,2) (3,3) [(4,0)] (by rfl) (by rfl) ⟨(baseNode297 fit),True.intro⟩
theorem baseNode299 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,3)) (tr a (3,4)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,3) (3,4) (4,1) (6,3) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode295 fit) (by decide : 2≤3)),⟨(baseNode298 fit),True.intro⟩⟩
theorem baseNode300 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (5,2)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (5,2) (3,1) (6,0) (5,2) (6,1) [] (by rfl) (by rfl) True.intro
theorem baseNode301 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,3)) (tr a (3,1)) (tr a (5,0)) :=
  fairMove (k:=1) fit (6,3) (3,1) (5,0) (5,2) (3,1) [(6,0)] (by rfl) (by rfl) ⟨(baseNode300 fit),True.intro⟩
theorem baseNode302 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (4,1)) (tr a (6,0)) :=
  fairMove (k:=0) fit (7,2) (4,1) (6,0) (7,2) (4,0) [] (by rfl) (by rfl) True.intro
theorem baseNode303 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (7,2)) (tr a (4,1)) (tr a (8,0)) :=
  fairMove (k:=0) fit (7,2) (4,1) (8,0) (7,2) (8,1) [] (by rfl) (by rfl) True.intro
theorem baseNode304 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (6,3)) (tr a (4,1)) (tr a (7,0)) :=
  fairMove (k:=1) fit (6,3) (4,1) (7,0) (7,2) (4,1) [(6,0),(8,0)] (by rfl) (by rfl) ⟨(baseNode302 fit),⟨(baseNode303 fit),True.intro⟩⟩
theorem baseNode305 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,3)) (tr a (3,1)) (tr a (6,0)) :=
  fairMove (k:=2) fit (6,3) (3,1) (6,0) (6,3) (4,1) [(7,0)] (by rfl) (by rfl) ⟨(baseNode304 fit),True.intro⟩
theorem baseNode306 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,3)) (tr a (3,4)) (tr a (5,1)) :=
  fairMove (k:=3) fit (6,3) (3,4) (5,1) (6,3) (3,1) [(5,0),(6,0)] (by rfl) (by rfl) ⟨(liftBudget (baseNode301 fit) (by decide : 2≤3)),⟨(baseNode305 fit),True.intro⟩⟩
theorem baseNode307 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,3)) (tr a (3,5)) (tr a (4,2)) :=
  fairMove (k:=4) fit (6,3) (3,5) (4,2) (6,3) (3,4) [(4,1),(5,1)] (by rfl) (by rfl) ⟨(baseNode299 fit),⟨(baseNode306 fit),True.intro⟩⟩
theorem baseNode308 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,3)) (tr a (1,5)) (tr a (4,3)) :=
  fairMove (k:=5) fit (6,3) (1,5) (4,3) (6,3) (3,5) [(4,2)] (by rfl) (by rfl) ⟨(baseNode307 fit),True.intro⟩
theorem baseNode309 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 8 (tr a (7,2)) (tr a (1,5)) (tr a (4,4)) :=
  fairMove (k:=7) fit (7,2) (1,5) (4,4) (6,3) (1,5) [(3,4),(4,3)] (by rfl) (by rfl) ⟨(baseNode294 fit),⟨(liftBudget (baseNode308 fit) (by decide : 6≤7)),True.intro⟩⟩
theorem baseNode310 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 7 (tr a (6,2)) (tr a (1,5)) (tr a (3,4)) :=
  fairMove (k:=6) fit (6,2) (1,5) (3,4) (5,3) (1,5) [(2,3)] (by rfl) (by rfl) ⟨(baseNode293 fit),True.intro⟩
theorem baseNode311 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (1,2)) (tr a (-1,3)) (tr a (1,0)) :=
  fairMove (k:=0) fit (1,2) (-1,3) (1,0) (1,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode312 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (2,1)) (tr a (-1,3)) (tr a (0,0)) :=
  fairMove (k:=1) fit (2,1) (-1,3) (0,0) (1,2) (-1,3) [(1,0)] (by rfl) (by rfl) ⟨(baseNode311 fit),True.intro⟩
theorem baseNode313 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (3,1)) (tr a (-1,3)) (tr a (0,1)) :=
  fairMove (k:=2) fit (3,1) (-1,3) (0,1) (2,1) (-1,3) [(0,0)] (by rfl) (by rfl) ⟨(baseNode312 fit),True.intro⟩
theorem baseNode314 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,1)) (tr a (-1,3)) (tr a (1,2)) :=
  fairMove (k:=3) fit (4,1) (-1,3) (1,2) (3,1) (-1,3) [(0,1)] (by rfl) (by rfl) ⟨(baseNode313 fit),True.intro⟩
theorem baseNode315 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,1)) (tr a (-1,3)) (tr a (2,1)) :=
  fairMove (k:=2) fit (4,1) (-1,3) (2,1) (4,1) (1,3) [(2,0)] (by rfl) (by rfl) ⟨(baseNode24 fit),True.intro⟩
theorem baseNode316 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (-1,3)) (tr a (2,2)) :=
  fairMove (k:=4) fit (5,1) (-1,3) (2,2) (4,1) (-1,3) [(1,2),(2,1)] (by rfl) (by rfl) ⟨(baseNode314 fit),⟨(liftBudget (baseNode315 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem baseNode317 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (3,2)) (tr a (-1,3)) (tr a (0,1)) :=
  fairMove (k:=2) fit (3,2) (-1,3) (0,1) (2,1) (-1,3) [(0,0)] (by rfl) (by rfl) ⟨(baseNode312 fit),True.intro⟩
theorem baseNode318 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,2)) (tr a (-1,3)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (-1,3) (1,0) (3,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode231 fit),True.intro⟩
theorem baseNode319 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,1)) (tr a (-1,3)) (tr a (0,0)) :=
  fairMove (k:=3) fit (4,1) (-1,3) (0,0) (3,2) (-1,3) [(0,1),(1,0)] (by rfl) (by rfl) ⟨(baseNode317 fit),⟨(liftBudget (baseNode318 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem baseNode320 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (2,2)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=0) fit (2,2) (-1,1) (2,0) (2,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode321 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,2)) (tr a (-1,1)) (tr a (1,0)) :=
  fairMove (k:=1) fit (3,2) (-1,1) (1,0) (2,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode320 fit),True.intro⟩
theorem baseNode322 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (-1,1)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (-1,1) (3,0) (3,2) (-1,0) [] (by rfl) (by rfl) True.intro
theorem baseNode323 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,1)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (4,1) (-1,1) (2,0) (3,2) (-1,1) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode321 fit),⟨(liftBudget (baseNode322 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode324 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (4,1)) (tr a (-1,3)) (tr a (1,0)) :=
  fairMove (k:=3) fit (4,1) (-1,3) (1,0) (4,1) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode323 fit),True.intro⟩
theorem baseNode325 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (-1,3)) (tr a (0,1)) :=
  fairMove (k:=4) fit (5,1) (-1,3) (0,1) (4,1) (-1,3) [(1,2),(0,0),(1,0)] (by rfl) (by rfl) ⟨(baseNode314 fit),⟨(baseNode319 fit),⟨(baseNode324 fit),True.intro⟩⟩⟩
theorem baseNode326 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (5,1)) (tr a (-1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (5,1) (-1,3) (2,1) (5,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode226 fit),⟨(baseNode230 fit),⟨(baseNode234 fit),True.intro⟩⟩⟩
theorem baseNode327 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,2)) (tr a (-1,3)) (tr a (1,2)) :=
  fairMove (k:=5) fit (6,2) (-1,3) (1,2) (5,1) (-1,3) [(2,2),(0,1),(2,1)] (by rfl) (by rfl) ⟨(baseNode316 fit),⟨(baseNode325 fit),⟨(baseNode326 fit),True.intro⟩⟩⟩
theorem baseNode328 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (1,3)) (tr a (4,2)) :=
  fairMove (k:=3) fit (6,2) (1,3) (4,2) (6,2) (2,3) [(3,1)] (by rfl) (by rfl) ⟨(baseNode136 fit),True.intro⟩
theorem baseNode329 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,2)) (tr a (1,3)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,2) (1,3) (2,1) (5,1) (1,3) [(3,2),(2,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode226 fit),⟨(baseNode230 fit),⟨(baseNode234 fit),True.intro⟩⟩⟩
theorem baseNode330 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (1,3)) (tr a (4,1)) :=
  fairMove (k:=2) fit (6,2) (1,3) (4,1) (6,2) (3,3) [(4,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode129 fit),⟨(liftBudget (baseNode130 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem baseNode331 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,2)) (tr a (-1,3)) (tr a (3,2)) :=
  fairMove (k:=5) fit (6,2) (-1,3) (3,2) (6,2) (1,3) [(4,2),(2,1),(4,1)] (by rfl) (by rfl) ⟨(liftBudget (baseNode328 fit) (by decide : 4≤5)),⟨(baseNode329 fit),⟨(liftBudget (baseNode330 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode332 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,2)) (tr a (0,2)) (tr a (1,0)) :=
  fairMove (k:=2) fit (4,2) (0,2) (1,0) (4,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode227 fit),True.intro⟩
theorem baseNode333 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 1 (tr a (3,2)) (tr a (5,7)) (tr a (3,0)) :=
  fairMove (k:=0) fit (3,2) (5,7) (3,0) (3,2) (5,0) [] (by rfl) (by rfl) True.intro
theorem baseNode334 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (3,2)) (tr a (0,2)) (tr a (4,0)) :=
  fairMove (k:=1) fit (3,2) (0,2) (4,0) (3,2) (5,7) [(3,0)] (by rfl) (by rfl) ⟨(baseNode333 fit),True.intro⟩
theorem baseNode335 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (4,2)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=2) fit (4,2) (0,2) (3,0) (3,2) (0,2) [(4,0)] (by rfl) (by rfl) ⟨(baseNode334 fit),True.intro⟩
theorem baseNode336 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (0,2)) (tr a (2,1)) :=
  fairMove (k:=3) fit (5,1) (0,2) (2,1) (4,2) (0,2) [(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode332 fit),⟨(baseNode335 fit),True.intro⟩⟩
theorem baseNode337 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,1)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=3) fit (5,1) (0,2) (3,0) (5,1) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode233 fit),True.intro⟩
theorem baseNode338 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,2)) (tr a (0,2)) (tr a (3,1)) :=
  fairMove (k:=4) fit (6,2) (0,2) (3,1) (5,1) (0,2) [(2,1),(3,0)] (by rfl) (by rfl) ⟨(baseNode336 fit),⟨(baseNode337 fit),True.intro⟩⟩
theorem baseNode339 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=3) fit (6,2) (-1,1) (2,0) (6,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode97 fit),True.intro⟩
theorem baseNode340 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,2)) (tr a (0,2)) (tr a (1,0)) :=
  fairMove (k:=4) fit (6,2) (0,2) (1,0) (6,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode339 fit),True.intro⟩
theorem baseNode341 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (0,2) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode43 fit),True.intro⟩
theorem baseNode342 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 6 (tr a (6,2)) (tr a (-1,3)) (tr a (2,1)) :=
  fairMove (k:=5) fit (6,2) (-1,3) (2,1) (6,2) (0,2) [(3,1),(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode338 fit),⟨(baseNode340 fit),⟨(liftBudget (baseNode341 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem baseNode343 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,2)) (tr a (0,2)) (tr a (3,1)) :=
  fairMove (k:=3) fit (5,2) (0,2) (3,1) (5,2) (1,2) [(2,0),(4,0)] (by rfl) (by rfl) ⟨(baseNode2 fit),⟨(baseNode5 fit),True.intro⟩⟩
theorem baseNode344 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (5,2)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (5,2) (-1,1) (2,0) (5,2) (0,1) [(3,0)] (by rfl) (by rfl) ⟨(baseNode1 fit),True.intro⟩
theorem baseNode345 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (5,2)) (tr a (0,2)) (tr a (1,0)) :=
  fairMove (k:=3) fit (5,2) (0,2) (1,0) (5,2) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(baseNode344 fit),True.intro⟩
theorem baseNode346 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 2 (tr a (5,2)) (tr a (0,2)) (tr a (3,0)) :=
  fairMove (k:=1) fit (5,2) (0,2) (3,0) (5,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode0 fit),True.intro⟩
theorem baseNode347 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 5 (tr a (6,2)) (tr a (0,2)) (tr a (2,1)) :=
  fairMove (k:=4) fit (6,2) (0,2) (2,1) (5,2) (0,2) [(3,1),(1,0),(3,0)] (by rfl) (by rfl) ⟨(baseNode343 fit),⟨(baseNode345 fit),⟨(liftBudget (baseNode346 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem baseNode348 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 4 (tr a (6,2)) (tr a (0,2)) (tr a (4,1)) :=
  fairMove (k:=3) fit (6,2) (0,2) (4,1) (6,2) (2,2) [(3,0),(5,0)] (by rfl) (by rfl) ⟨(baseNode92 fit),⟨(baseNode95 fit),True.intro⟩⟩
theorem baseNode349 {n : ℕ} {a : ℤ} (fit : Fits n a baseBox) :
    Win n 3 (tr a (6,2)) (tr a (-1,1)) (tr a (3,0)) :=
  fairMove (k:=2) fit (6,2) (-1,1) (3,0) (6,2) (1,1) [(4,0)] (by rfl) (by rfl) ⟨(baseNode43 fit),True.intro⟩
end OMA.S_oeis_a225551.SolCert
