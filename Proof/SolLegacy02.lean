module
public import SolLegacy01
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr)
theorem meetNode0 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-4,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (-4,1) (-1,0) (0,2) (-3,0) [] (by rfl) (by rfl) True.intro
theorem meetNode1 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-5,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-5,1) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode2 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-6,1) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode3 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (3,1)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (0,2) (3,1) (-4,0) (0,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode2 fit),True.intro⟩
theorem meetNode4 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (3,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (3,1) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode5 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (0,4)) (tr a (-3,0)) :=
  fairMove (k:=4) fit (0,2) (0,4) (-3,0) (0,2) (3,1) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode3 fit),⟨(liftBudget (meetNode4 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem meetNode6 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-4,3)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-2,2) (-4,3) (-2,0) (-2,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode7 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,1)) (tr a (-4,3)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,1) (-4,3) (-3,0) (-2,2) (-4,3) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode6 fit),True.intro⟩
theorem meetNode8 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-4,3)) (tr a (-3,1)) :=
  fairMove (k:=2) fit (0,2) (-4,3) (-3,1) (-1,1) (-4,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode7 fit),True.intro⟩
theorem meetNode9 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-3,4)) (tr a (-2,2)) :=
  fairMove (k:=3) fit (0,2) (-3,4) (-2,2) (0,2) (-4,3) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode8 fit),True.intro⟩
theorem meetNode10 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-3,4)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-1,2) (-3,4) (-1,0) (-1,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode11 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-3,4)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-3,4) (-2,0) (-1,2) (-3,4) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode10 fit),True.intro⟩
theorem meetNode12 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-3,4)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (-3,4) (-1,0) (0,2) (-3,0) [] (by rfl) (by rfl) True.intro
theorem meetNode13 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (0,4)) (tr a (-2,1)) :=
  fairMove (k:=4) fit (0,2) (0,4) (-2,1) (0,2) (-3,4) [(-2,2),(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode9 fit),⟨(liftBudget (meetNode11 fit) (by decide : 2≤4)),⟨(liftBudget (meetNode12 fit) (by decide : 1≤4)),True.intro⟩⟩⟩
theorem meetNode14 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (0,4)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-1,2) (0,4) (-2,0) (-1,2) (-4,0) [] (by rfl) (by rfl) True.intro
theorem meetNode15 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (0,4)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (0,2) (0,4) (-1,0) (-1,2) (0,4) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode14 fit),True.intro⟩
theorem meetNode16 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-4,3)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,2) (-4,3) (-3,0) (-2,2) (-4,3) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode6 fit),True.intro⟩
theorem meetNode17 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-4,3)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-1,2) (-4,3) (-2,0) (-1,2) (-4,0) [] (by rfl) (by rfl) True.intro
theorem meetNode18 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-4,4)) (tr a (-3,1)) :=
  fairMove (k:=2) fit (-1,2) (-4,4) (-3,1) (-1,2) (-4,3) [(-3,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode16 fit),⟨(liftBudget (meetNode17 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode19 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,3)) (tr a (-4,4)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (0,3) (-4,4) (-3,2) (-1,2) (-4,4) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode18 fit),True.intro⟩
theorem meetNode20 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-4,4)) (tr a (-2,3)) :=
  fairMove (k:=4) fit (0,2) (-4,4) (-2,3) (0,3) (-4,4) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode19 fit),True.intro⟩
theorem meetNode21 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-4,4)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (-1,1) (-4,4) (-3,2) (-1,2) (-4,4) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode18 fit),True.intro⟩
theorem meetNode22 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-4,4)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-2,2) (-4,4) (-2,0) (-2,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode23 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,1)) (tr a (-4,4)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,1) (-4,4) (-3,0) (-2,2) (-4,4) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode22 fit),True.intro⟩
theorem meetNode24 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-4,4)) (tr a (-3,1)) :=
  fairMove (k:=4) fit (0,2) (-4,4) (-3,1) (-1,1) (-4,4) [(-3,2),(-3,0)] (by rfl) (by rfl) ⟨(meetNode21 fit),⟨(liftBudget (meetNode23 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem meetNode25 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-3,3)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-1,2) (-3,3) (-1,0) (-1,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode26 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-3,3)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-3,3) (-2,0) (-1,2) (-3,3) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode25 fit),True.intro⟩
theorem meetNode27 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-3,3)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (-3,3) (-1,0) (0,2) (-3,0) [] (by rfl) (by rfl) True.intro
theorem meetNode28 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-4,4)) (tr a (-2,1)) :=
  fairMove (k:=2) fit (0,2) (-4,4) (-2,1) (0,2) (-3,3) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode26 fit),⟨(liftBudget (meetNode27 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode29 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (0,4)) (tr a (-3,2)) :=
  fairMove (k:=5) fit (0,2) (0,4) (-3,2) (0,2) (-4,4) [(-2,3),(-3,1),(-2,1)] (by rfl) (by rfl) ⟨(meetNode20 fit),⟨(meetNode24 fit),⟨(liftBudget (meetNode28 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode30 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (3,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (3,1) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode31 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (3,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (3,1) (-1,0) (0,2) (-1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode32 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (0,4)) (tr a (-2,0)) :=
  fairMove (k:=3) fit (0,2) (0,4) (-2,0) (0,2) (3,1) [(-3,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode30 fit),⟨(liftBudget (meetNode31 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem meetNode33 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-4,4)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (0,2) (-4,4) (-3,2) (-1,2) (-4,4) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode18 fit),True.intro⟩
theorem meetNode34 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,4)) (tr a (-2,3)) :=
  fairMove (k:=4) fit (0,2) (-5,4) (-2,3) (0,2) (-4,4) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode33 fit),True.intro⟩
theorem meetNode35 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-4,2) (-6,3) (-4,0) (-4,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode36 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,1)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,1) (-6,3) (-5,0) (-4,2) (-6,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode35 fit),True.intro⟩
theorem meetNode37 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-6,3)) (tr a (-5,1)) :=
  fairMove (k:=2) fit (-2,1) (-6,3) (-5,1) (-3,1) (-6,3) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode36 fit),True.intro⟩
theorem meetNode38 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-6,3)) (tr a (-4,2)) :=
  fairMove (k:=3) fit (-1,1) (-6,3) (-4,2) (-2,1) (-6,3) [(-5,1)] (by rfl) (by rfl) ⟨(meetNode37 fit),True.intro⟩
theorem meetNode39 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-6,3)) (tr a (-3,1)) :=
  fairMove (k:=2) fit (-1,1) (-6,3) (-3,1) (-1,1) (-4,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode7 fit),True.intro⟩
theorem meetNode40 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,3)) (tr a (-3,2)) :=
  fairMove (k:=4) fit (0,2) (-6,3) (-3,2) (-1,1) (-6,3) [(-4,2),(-3,1)] (by rfl) (by rfl) ⟨(meetNode38 fit),⟨(liftBudget (meetNode39 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem meetNode41 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,2)) (tr a (-6,3)) (tr a (-5,1)) :=
  fairMove (k:=2) fit (-2,2) (-6,3) (-5,1) (-3,1) (-6,3) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode36 fit),True.intro⟩
theorem meetNode42 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-2,2) (-6,1) (-3,0) (-2,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode43 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,2) (-6,3) (-4,0) (-2,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode42 fit),True.intro⟩
theorem meetNode44 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=3) fit (-1,1) (-6,3) (-5,0) (-2,2) (-6,3) [(-5,1),(-4,0)] (by rfl) (by rfl) ⟨(meetNode41 fit),⟨(liftBudget (meetNode43 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem meetNode45 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-3,2) (-6,1) (-3,0) (-3,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode46 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-6,1)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,2) (-6,1) (-4,0) (-3,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode45 fit),True.intro⟩
theorem meetNode47 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-6,1)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-2,2) (-6,1) (-2,0) (-2,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode48 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (-1,1) (-6,1) (-3,0) (-2,2) (-6,1) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode46 fit),⟨(liftBudget (meetNode47 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode49 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (-1,1) (-6,3) (-4,0) (-1,1) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode48 fit),True.intro⟩
theorem meetNode50 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,3)) (tr a (-5,1)) :=
  fairMove (k:=4) fit (0,2) (-6,3) (-5,1) (-1,1) (-6,3) [(-4,2),(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode38 fit),⟨(meetNode44 fit),⟨(meetNode49 fit),True.intro⟩⟩⟩
theorem meetNode51 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-4,2)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-4,2) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode52 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (1,7)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-1,2) (1,7) (-1,0) (-1,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode53 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-4,2)) (tr a (0,0)) :=
  fairMove (k:=1) fit (-1,2) (-4,2) (0,0) (-1,2) (1,7) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode52 fit),True.intro⟩
theorem meetNode54 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-4,2)) (tr a (-1,0)) :=
  fairMove (k:=2) fit (0,2) (-4,2) (-1,0) (-1,2) (-4,2) [(0,0)] (by rfl) (by rfl) ⟨(meetNode53 fit),True.intro⟩
theorem meetNode55 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,2)) (tr a (-2,1)) :=
  fairMove (k:=3) fit (0,2) (-5,2) (-2,1) (0,2) (-4,2) [(-3,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode51 fit),⟨(meetNode54 fit),True.intro⟩⟩
theorem meetNode56 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,2)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (0,2) (-5,2) (-4,0) (0,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode2 fit),True.intro⟩
theorem meetNode57 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-5,2)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-5,2) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode58 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,3)) (tr a (-3,1)) :=
  fairMove (k:=4) fit (0,2) (-6,3) (-3,1) (0,2) (-5,2) [(-2,1),(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode55 fit),⟨(meetNode56 fit),⟨(liftBudget (meetNode57 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem meetNode59 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-5,4)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (0,2) (-5,4) (-4,2) (0,2) (-6,3) [(-3,2),(-5,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode40 fit),⟨(meetNode50 fit),⟨(meetNode58 fit),True.intro⟩⟩⟩
theorem meetNode60 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-3,4)) (tr a (-2,1)) :=
  fairMove (k:=2) fit (0,2) (-3,4) (-2,1) (0,2) (-3,3) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode26 fit),⟨(liftBudget (meetNode27 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode61 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,4)) (tr a (-2,2)) :=
  fairMove (k:=3) fit (0,2) (-5,4) (-2,2) (0,2) (-3,4) [(-2,1)] (by rfl) (by rfl) ⟨(meetNode60 fit),True.intro⟩
theorem meetNode62 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (0,4)) (tr a (-3,3)) :=
  fairMove (k:=6) fit (0,2) (0,4) (-3,3) (0,2) (-5,4) [(-2,3),(-4,2),(-2,2)] (by rfl) (by rfl) ⟨(liftBudget (meetNode34 fit) (by decide : 5≤6)),⟨(meetNode59 fit),⟨(liftBudget (meetNode61 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem meetNode63 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (0,4)) (tr a (-2,3)) :=
  fairMove (k:=4) fit (0,2) (0,4) (-2,3) (0,2) (-4,4) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode33 fit),True.intro⟩
theorem meetNode64 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,4)) (tr a (-3,1)) :=
  fairMove (k:=4) fit (0,2) (-5,4) (-3,1) (0,2) (-5,2) [(-2,1),(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode55 fit),⟨(meetNode56 fit),⟨(liftBudget (meetNode57 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem meetNode65 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (0,2) (-7,1) (-4,0) (0,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode2 fit),True.intro⟩
theorem meetNode66 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-2,1)) (tr a (-5,0)) :=
  fairMove (k:=4) fit (0,2) (-2,1) (-5,0) (0,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode65 fit),True.intro⟩
theorem meetNode67 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-5,4)) (tr a (-4,0)) :=
  fairMove (k:=5) fit (0,2) (-5,4) (-4,0) (0,2) (-2,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode66 fit),True.intro⟩
theorem meetNode68 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-5,4)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-5,4) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode69 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (0,4)) (tr a (-4,1)) :=
  fairMove (k:=6) fit (0,2) (0,4) (-4,1) (0,2) (-5,4) [(-4,2),(-3,1),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode59 fit),⟨(liftBudget (meetNode64 fit) (by decide : 5≤6)),⟨(meetNode67 fit),⟨(liftBudget (meetNode68 fit) (by decide : 3≤6)),True.intro⟩⟩⟩⟩
theorem meetNode70 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-3,2) (-5,3) (-3,0) (-3,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode71 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,2) (-5,3) (-4,0) (-3,2) (-5,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode70 fit),True.intro⟩
theorem meetNode72 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-2,2) (-5,3) (-3,0) (-2,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode73 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,2)) (tr a (-5,4)) (tr a (-4,1)) :=
  fairMove (k:=2) fit (-2,2) (-5,4) (-4,1) (-2,2) (-5,3) [(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode71 fit),⟨(liftBudget (meetNode72 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode74 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-5,4)) (tr a (-4,2)) :=
  fairMove (k:=3) fit (-1,2) (-5,4) (-4,2) (-2,2) (-5,4) [(-4,1)] (by rfl) (by rfl) ⟨(meetNode73 fit),True.intro⟩
theorem meetNode75 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,4)) (tr a (-3,3)) :=
  fairMove (k:=4) fit (0,2) (-5,4) (-3,3) (-1,2) (-5,4) [(-4,2)] (by rfl) (by rfl) ⟨(meetNode74 fit),True.intro⟩
theorem meetNode76 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,1)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,1) (-5,3) (-4,0) (-3,2) (-5,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode70 fit),True.intro⟩
theorem meetNode77 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-5,3)) (tr a (-4,1)) :=
  fairMove (k:=2) fit (-1,1) (-5,3) (-4,1) (-2,1) (-5,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode76 fit),True.intro⟩
theorem meetNode78 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,3)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (0,2) (-5,3) (-3,2) (-1,1) (-5,3) [(-4,1)] (by rfl) (by rfl) ⟨(meetNode77 fit),True.intro⟩
theorem meetNode79 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-5,3)) (tr a (-4,1)) :=
  fairMove (k:=2) fit (-1,2) (-5,3) (-4,1) (-2,1) (-5,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode76 fit),True.intro⟩
theorem meetNode80 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-5,1)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-1,2) (-5,1) (-2,0) (-1,2) (-4,0) [] (by rfl) (by rfl) True.intro
theorem meetNode81 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,2) (-5,3) (-3,0) (-1,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode80 fit),True.intro⟩
theorem meetNode82 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (0,2) (-5,3) (-4,0) (-1,2) (-5,3) [(-4,1),(-3,0)] (by rfl) (by rfl) ⟨(meetNode79 fit),⟨(liftBudget (meetNode81 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem meetNode83 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-5,3) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode84 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,4)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (0,2) (-5,4) (-4,1) (0,2) (-5,3) [(-3,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode78 fit),⟨(meetNode82 fit),⟨(liftBudget (meetNode83 fit) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem meetNode85 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (0,4)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (0,2) (0,4) (-4,2) (0,2) (-5,4) [(-3,3),(-4,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode75 fit),⟨(meetNode84 fit),⟨(meetNode64 fit),True.intro⟩⟩⟩
theorem meetNode86 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,2) (-6,3) (-5,0) (-4,2) (-6,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode35 fit),True.intro⟩
theorem meetNode87 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-3,2) (-6,3) (-4,0) (-3,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode88 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,2)) (tr a (-6,4)) (tr a (-5,1)) :=
  fairMove (k:=2) fit (-3,2) (-6,4) (-5,1) (-3,2) (-6,3) [(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode86 fit),⟨(liftBudget (meetNode87 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode89 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,2)) (tr a (-6,4)) (tr a (-5,2)) :=
  fairMove (k:=3) fit (-2,2) (-6,4) (-5,2) (-3,2) (-6,4) [(-5,1)] (by rfl) (by rfl) ⟨(meetNode88 fit),True.intro⟩
theorem meetNode90 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,2)) (tr a (-6,4)) (tr a (-4,3)) :=
  fairMove (k:=4) fit (-1,2) (-6,4) (-4,3) (-2,2) (-6,4) [(-5,2)] (by rfl) (by rfl) ⟨(meetNode89 fit),True.intro⟩
theorem meetNode91 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-6,4)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (-1,2) (-6,4) (-3,2) (-1,2) (-4,4) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode18 fit),True.intro⟩
theorem meetNode92 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-6,4)) (tr a (-3,3)) :=
  fairMove (k:=5) fit (0,2) (-6,4) (-3,3) (-1,2) (-6,4) [(-4,3),(-3,2)] (by rfl) (by rfl) ⟨(meetNode90 fit),⟨(liftBudget (meetNode91 fit) (by decide : 4≤5)),True.intro⟩⟩
theorem meetNode93 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-6,4)) (tr a (-4,3)) :=
  fairMove (k:=4) fit (-1,1) (-6,4) (-4,3) (-2,2) (-6,4) [(-5,2)] (by rfl) (by rfl) ⟨(meetNode89 fit),True.intro⟩
theorem meetNode94 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-6,4)) (tr a (-5,1)) :=
  fairMove (k:=4) fit (-1,1) (-6,4) (-5,1) (-1,1) (-6,3) [(-4,2),(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode38 fit),⟨(meetNode44 fit),⟨(meetNode49 fit),True.intro⟩⟩⟩
theorem meetNode95 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-5,3)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (-1,1) (-5,3) (-3,2) (-1,2) (-5,3) [(-4,1)] (by rfl) (by rfl) ⟨(meetNode79 fit),True.intro⟩
theorem meetNode96 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,2) (-7,1) (-4,0) (-2,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode42 fit),True.intro⟩
theorem meetNode97 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-7,1)) (tr a (-5,0)) :=
  fairMove (k:=2) fit (-1,1) (-7,1) (-5,0) (-2,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode96 fit),True.intro⟩
theorem meetNode98 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,1)) (tr a (-6,1)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-1,1) (-6,1) (-4,0) (-2,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode42 fit),True.intro⟩
theorem meetNode99 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-7,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (-1,1) (-7,1) (-3,0) (-1,1) (-6,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode98 fit),True.intro⟩
theorem meetNode100 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (-1,1) (-5,3) (-4,0) (-1,1) (-7,1) [(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode97 fit),⟨(meetNode99 fit),True.intro⟩⟩
theorem meetNode101 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-3,2) (-7,1) (-4,0) (-3,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode102 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,1)) (tr a (-7,1)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-2,1) (-7,1) (-5,0) (-3,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode101 fit),True.intro⟩
theorem meetNode103 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,1)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-1,1) (-7,1) (-4,0) (-2,1) (-7,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode102 fit),True.intro⟩
theorem meetNode104 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=3) fit (-1,1) (-5,3) (-3,0) (-1,1) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode103 fit),True.intro⟩
theorem meetNode105 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-6,4)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (-1,1) (-6,4) (-4,1) (-1,1) (-5,3) [(-3,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode95 fit),⟨(meetNode100 fit),⟨(meetNode104 fit),True.intro⟩⟩⟩
theorem meetNode106 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-6,4)) (tr a (-5,2)) :=
  fairMove (k:=5) fit (0,2) (-6,4) (-5,2) (-1,1) (-6,4) [(-4,3),(-5,1),(-4,1)] (by rfl) (by rfl) ⟨(meetNode93 fit),⟨(meetNode94 fit),⟨(meetNode105 fit),True.intro⟩⟩⟩
theorem meetNode107 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,3)) (tr a (-2,2)) :=
  fairMove (k:=3) fit (0,2) (-5,3) (-2,2) (0,2) (-4,3) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode8 fit),True.intro⟩
theorem meetNode108 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,3)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (0,2) (-5,3) (-4,1) (-1,1) (-5,3) [(-3,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode95 fit),⟨(meetNode100 fit),⟨(meetNode104 fit),True.intro⟩⟩⟩
theorem meetNode109 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-5,3)) (tr a (-2,1)) :=
  fairMove (k:=2) fit (0,2) (-5,3) (-2,1) (0,2) (-3,3) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode26 fit),⟨(liftBudget (meetNode27 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode110 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-6,4)) (tr a (-3,2)) :=
  fairMove (k:=5) fit (0,2) (-6,4) (-3,2) (0,2) (-5,3) [(-2,2),(-4,1),(-2,1)] (by rfl) (by rfl) ⟨(liftBudget (meetNode107 fit) (by decide : 4≤5)),⟨(meetNode108 fit),⟨(liftBudget (meetNode109 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode111 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (0,4)) (tr a (-4,3)) :=
  fairMove (k:=6) fit (0,2) (0,4) (-4,3) (0,2) (-6,4) [(-3,3),(-5,2),(-3,2)] (by rfl) (by rfl) ⟨(meetNode92 fit),⟨(meetNode106 fit),⟨(meetNode110 fit),True.intro⟩⟩⟩
theorem meetNode112 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (4,1)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (0,2) (4,1) (-4,0) (0,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode2 fit),True.intro⟩
theorem meetNode113 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (4,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (4,1) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode114 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (0,5)) (tr a (-3,0)) :=
  fairMove (k:=4) fit (0,2) (0,5) (-3,0) (0,2) (4,1) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode112 fit),⟨(liftBudget (meetNode113 fit) (by decide : 2≤4)),True.intro⟩⟩
theorem meetNode115 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-2,3)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (0,2) (-2,3) (-4,2) (0,2) (-6,3) [(-3,2),(-5,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode40 fit),⟨(meetNode50 fit),⟨(meetNode58 fit),True.intro⟩⟩⟩
theorem meetNode116 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-2,3)) (tr a (-4,0)) :=
  fairMove (k:=5) fit (0,2) (-2,3) (-4,0) (0,2) (-2,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode66 fit),True.intro⟩
theorem meetNode117 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,2) (-6,1) (-3,0) (-1,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode80 fit),True.intro⟩
theorem meetNode118 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-5,2)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-1,2) (-5,2) (-4,0) (-1,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode117 fit),True.intro⟩
theorem meetNode119 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (0,7)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-2,2) (0,7) (-2,0) (-2,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode120 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-5,2)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (-2,2) (-5,2) (-1,0) (-2,2) (0,7) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode119 fit),True.intro⟩
theorem meetNode121 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-5,2)) (tr a (-2,0)) :=
  fairMove (k:=2) fit (-1,2) (-5,2) (-2,0) (-2,2) (-5,2) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode120 fit),True.intro⟩
theorem meetNode122 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-5,2)) (tr a (-3,1)) :=
  fairMove (k:=3) fit (0,2) (-5,2) (-3,1) (-1,2) (-5,2) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode118 fit),⟨(meetNode121 fit),True.intro⟩⟩
theorem meetNode123 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-3,2)) (tr a (-4,0)) :=
  fairMove (k:=4) fit (0,2) (-3,2) (-4,0) (0,2) (-5,2) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode122 fit),True.intro⟩
theorem meetNode124 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-3,2)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-3,2) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode125 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-2,3)) (tr a (-3,0)) :=
  fairMove (k:=5) fit (0,2) (-2,3) (-3,0) (0,2) (-3,2) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode123 fit),⟨(liftBudget (meetNode124 fit) (by decide : 2≤5)),True.intro⟩⟩
theorem meetNode126 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (0,5)) (tr a (-3,1)) :=
  fairMove (k:=6) fit (0,2) (0,5) (-3,1) (0,2) (-2,3) [(-4,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode115 fit),⟨(meetNode116 fit),⟨(meetNode125 fit),True.intro⟩⟩⟩
theorem meetNode127 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-4,1)) (tr a (-2,2)) :=
  fairMove (k:=3) fit (0,2) (-4,1) (-2,2) (0,2) (-4,3) [(-3,1)] (by rfl) (by rfl) ⟨(meetNode8 fit),True.intro⟩
theorem meetNode128 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-4,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-1,2) (-4,1) (-1,0) (-1,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode129 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (-4,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (-4,1) (-2,0) (-1,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode128 fit),True.intro⟩
theorem meetNode130 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (0,5)) (tr a (-2,1)) :=
  fairMove (k:=4) fit (0,2) (0,5) (-2,1) (0,2) (-4,1) [(-2,2),(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode127 fit),⟨(liftBudget (meetNode129 fit) (by decide : 2≤4)),⟨(liftBudget (meetNode0 fit) (by decide : 1≤4)),True.intro⟩⟩⟩
theorem meetNode131 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-2,3)) (tr a (0,0)) :=
  fairMove (k:=0) fit (0,2) (-2,3) (0,0) (0,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode132 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (0,5)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (0,2) (0,5) (-1,0) (0,2) (-2,3) [(0,0)] (by rfl) (by rfl) ⟨(meetNode131 fit),True.intro⟩
theorem meetNode133 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,2)) (tr a (0,5)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,2) (0,5) (-2,0) (0,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode0 fit),True.intro⟩
theorem meetNode134 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-3,5)) (tr a (-2,3)) :=
  fairMove (k:=4) fit (0,2) (-3,5) (-2,3) (0,2) (-4,4) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode33 fit),True.intro⟩
theorem meetNode135 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-3,5)) (tr a (-2,1)) :=
  fairMove (k:=2) fit (0,2) (-3,5) (-2,1) (0,2) (-3,3) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode26 fit),⟨(liftBudget (meetNode27 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode136 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (0,5)) (tr a (-2,2)) :=
  fairMove (k:=5) fit (0,2) (0,5) (-2,2) (0,2) (-3,5) [(-2,3),(-2,1)] (by rfl) (by rfl) ⟨(meetNode134 fit),⟨(liftBudget (meetNode135 fit) (by decide : 3≤5)),True.intro⟩⟩
theorem meetNode137 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (-1,4)) (tr a (-4,3)) :=
  fairMove (k:=6) fit (0,2) (-1,4) (-4,3) (0,2) (-6,4) [(-3,3),(-5,2),(-3,2)] (by rfl) (by rfl) ⟨(meetNode92 fit),⟨(meetNode106 fit),⟨(meetNode110 fit),True.intro⟩⟩⟩
theorem meetNode138 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-1,4)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (0,2) (-1,4) (-4,2) (0,2) (-5,4) [(-3,3),(-4,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode75 fit),⟨(meetNode84 fit),⟨(meetNode64 fit),True.intro⟩⟩⟩
theorem meetNode139 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-1,4)) (tr a (-2,2)) :=
  fairMove (k:=3) fit (0,2) (-1,4) (-2,2) (0,2) (-3,4) [(-2,1)] (by rfl) (by rfl) ⟨(meetNode60 fit),True.intro⟩
theorem meetNode140 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (0,5)) (tr a (-3,3)) :=
  fairMove (k:=7) fit (0,2) (0,5) (-3,3) (0,2) (-1,4) [(-4,3),(-4,2),(-2,2)] (by rfl) (by rfl) ⟨(meetNode137 fit),⟨(liftBudget (meetNode138 fit) (by decide : 6≤7)),⟨(liftBudget (meetNode139 fit) (by decide : 4≤7)),True.intro⟩⟩⟩
theorem meetNode141 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,3)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,3) (-5,3) (-4,0) (-3,2) (-5,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode70 fit),True.intro⟩
theorem meetNode142 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-5,4)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-3,2) (-5,4) (-3,0) (-3,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode143 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-5,3)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-3,2) (-5,3) (-4,0) (-3,2) (-5,4) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode142 fit),True.intro⟩
theorem meetNode144 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,3)) (tr a (-5,3)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (-2,3) (-5,3) (-3,0) (-3,2) (-5,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode143 fit),True.intro⟩
theorem meetNode145 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,3)) (tr a (-5,4)) (tr a (-4,1)) :=
  fairMove (k:=3) fit (-2,3) (-5,4) (-4,1) (-2,3) (-5,3) [(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode141 fit) (by decide : 2≤3)),⟨(meetNode144 fit),True.intro⟩⟩
theorem meetNode146 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-5,1)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-3,2) (-5,1) (-2,0) (-3,2) (-2,1) [] (by rfl) (by rfl) True.intro
theorem meetNode147 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,3)) (tr a (-5,1)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-2,3) (-5,1) (-3,0) (-3,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode146 fit),True.intro⟩
theorem meetNode148 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-4,1)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-1,2) (-4,1) (-2,0) (-1,2) (-4,0) [] (by rfl) (by rfl) True.intro
theorem meetNode149 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-4,1)) (tr a (0,0)) :=
  fairMove (k:=0) fit (-1,2) (-4,1) (0,0) (-1,2) (0,1) [] (by rfl) (by rfl) True.intro
theorem meetNode150 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,3)) (tr a (-4,1)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (-2,3) (-4,1) (-1,0) (-1,2) (-4,1) [(-2,0),(0,0)] (by rfl) (by rfl) ⟨(meetNode148 fit),⟨(meetNode149 fit),True.intro⟩⟩
theorem meetNode151 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,3)) (tr a (-5,1)) (tr a (-2,0)) :=
  fairMove (k:=2) fit (-2,3) (-5,1) (-2,0) (-2,3) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode150 fit),True.intro⟩
theorem meetNode152 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,3)) (tr a (-5,4)) (tr a (-3,1)) :=
  fairMove (k:=3) fit (-2,3) (-5,4) (-3,1) (-2,3) (-5,1) [(-3,0),(-2,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode147 fit) (by decide : 2≤3)),⟨(meetNode151 fit),True.intro⟩⟩
theorem meetNode153 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-2,3)) (tr a (-5,5)) (tr a (-4,2)) :=
  fairMove (k:=4) fit (-2,3) (-5,5) (-4,2) (-2,3) (-5,4) [(-4,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode145 fit),⟨(meetNode152 fit),True.intro⟩⟩
theorem meetNode154 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,3)) (tr a (-5,5)) (tr a (-4,3)) :=
  fairMove (k:=5) fit (-1,3) (-5,5) (-4,3) (-2,3) (-5,5) [(-4,2)] (by rfl) (by rfl) ⟨(meetNode153 fit),True.intro⟩
theorem meetNode155 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,3)) (tr a (-5,5)) (tr a (-3,4)) :=
  fairMove (k:=6) fit (0,3) (-5,5) (-3,4) (-1,3) (-5,5) [(-4,3)] (by rfl) (by rfl) ⟨(meetNode154 fit),True.intro⟩
theorem meetNode156 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,3)) (tr a (-3,3)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (0,3) (-3,3) (-2,0) (-1,2) (-3,3) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode25 fit),True.intro⟩
theorem meetNode157 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (0,3)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-2,2) (0,3) (-2,0) (-2,2) (-2,1) [] (by rfl) (by rfl) True.intro
theorem meetNode158 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-3,3)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (-2,2) (-3,3) (-1,0) (-2,2) (0,3) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode157 fit),True.intro⟩
theorem meetNode159 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-3,3)) (tr a (-2,0)) :=
  fairMove (k:=2) fit (-1,2) (-3,3) (-2,0) (-2,2) (-3,3) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode158 fit),True.intro⟩
theorem meetNode160 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,3)) (tr a (-3,3)) (tr a (-1,0)) :=
  fairMove (k:=3) fit (0,3) (-3,3) (-1,0) (-1,2) (-3,3) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode159 fit),True.intro⟩
theorem meetNode161 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,3)) (tr a (-3,4)) (tr a (-2,1)) :=
  fairMove (k:=4) fit (0,3) (-3,4) (-2,1) (0,3) (-3,3) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode156 fit) (by decide : 2≤4)),⟨(meetNode160 fit),True.intro⟩⟩
theorem meetNode162 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-3,1)) (tr a (0,0)) :=
  fairMove (k:=0) fit (-1,2) (-3,1) (0,0) (-1,2) (0,1) [] (by rfl) (by rfl) True.intro
theorem meetNode163 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,3)) (tr a (-3,1)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (0,3) (-3,1) (-1,0) (-1,2) (-3,1) [(0,0)] (by rfl) (by rfl) ⟨(meetNode162 fit),True.intro⟩
theorem meetNode164 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (3,1)) (tr a (1,0)) :=
  fairMove (k:=0) fit (0,2) (3,1) (1,0) (0,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode165 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (0,3)) (tr a (3,1)) (tr a (0,0)) :=
  fairMove (k:=1) fit (0,3) (3,1) (0,0) (0,2) (3,1) [(-1,0),(1,0)] (by rfl) (by rfl) ⟨(meetNode31 fit),⟨(meetNode164 fit),True.intro⟩⟩
theorem meetNode166 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,3)) (tr a (-2,1)) (tr a (1,0)) :=
  fairMove (k:=2) fit (0,3) (-2,1) (1,0) (0,3) (3,1) [(0,0)] (by rfl) (by rfl) ⟨(meetNode165 fit),True.intro⟩
theorem meetNode167 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,3)) (tr a (-3,1)) (tr a (0,0)) :=
  fairMove (k:=3) fit (0,3) (-3,1) (0,0) (0,3) (-2,1) [(1,0)] (by rfl) (by rfl) ⟨(meetNode166 fit),True.intro⟩
theorem meetNode168 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,3)) (tr a (-3,4)) (tr a (-1,1)) :=
  fairMove (k:=4) fit (0,3) (-3,4) (-1,1) (0,3) (-3,1) [(-1,0),(0,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode163 fit) (by decide : 2≤4)),⟨(meetNode167 fit),True.intro⟩⟩
theorem meetNode169 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,3)) (tr a (-3,5)) (tr a (-2,2)) :=
  fairMove (k:=5) fit (0,3) (-3,5) (-2,2) (0,3) (-3,4) [(-2,1),(-1,1)] (by rfl) (by rfl) ⟨(meetNode161 fit),⟨(meetNode168 fit),True.intro⟩⟩
theorem meetNode170 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,3)) (tr a (-5,5)) (tr a (-2,3)) :=
  fairMove (k:=6) fit (0,3) (-5,5) (-2,3) (0,3) (-3,5) [(-2,2)] (by rfl) (by rfl) ⟨(meetNode169 fit),True.intro⟩
theorem meetNode171 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (-5,5)) (tr a (-2,4)) :=
  fairMove (k:=7) fit (0,2) (-5,5) (-2,4) (0,3) (-5,5) [(-3,4),(-2,3)] (by rfl) (by rfl) ⟨(meetNode155 fit),⟨(meetNode170 fit),True.intro⟩⟩
theorem meetNode172 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (-5,5)) (tr a (-4,3)) :=
  fairMove (k:=6) fit (0,2) (-5,5) (-4,3) (0,2) (-6,4) [(-3,3),(-5,2),(-3,2)] (by rfl) (by rfl) ⟨(meetNode92 fit),⟨(meetNode106 fit),⟨(meetNode110 fit),True.intro⟩⟩⟩
theorem meetNode173 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,5)) (tr a (-2,3)) :=
  fairMove (k:=4) fit (0,2) (-5,5) (-2,3) (0,2) (-4,4) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode33 fit),True.intro⟩
theorem meetNode174 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,4)) :=
  fairMove (k:=8) fit (0,2) (0,5) (-3,4) (0,2) (-5,5) [(-2,4),(-4,3),(-2,3)] (by rfl) (by rfl) ⟨(meetNode171 fit),⟨(liftBudget (meetNode172 fit) (by decide : 7≤8)),⟨(liftBudget (meetNode173 fit) (by decide : 5≤8)),True.intro⟩⟩⟩
theorem meetNode175 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,3)) (tr a (-4,3)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,3) (-4,3) (-3,0) (-2,2) (-4,3) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode6 fit),True.intro⟩
theorem meetNode176 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-4,3)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-2,2) (-4,3) (-3,0) (-2,2) (-4,4) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode22 fit),True.intro⟩
theorem meetNode177 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,3)) (tr a (-4,3)) (tr a (-2,0)) :=
  fairMove (k:=2) fit (-1,3) (-4,3) (-2,0) (-2,2) (-4,3) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode176 fit),True.intro⟩
theorem meetNode178 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,3)) (tr a (-4,4)) (tr a (-3,1)) :=
  fairMove (k:=3) fit (-1,3) (-4,4) (-3,1) (-1,3) (-4,3) [(-3,0),(-2,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode175 fit) (by decide : 2≤3)),⟨(meetNode177 fit),True.intro⟩⟩
theorem meetNode179 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-4,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-2,2) (-4,1) (-1,0) (-2,2) (-1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode180 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,3)) (tr a (-4,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (-1,3) (-4,1) (-2,0) (-2,2) (-4,1) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode179 fit),True.intro⟩
theorem meetNode181 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-3,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (-3,1) (-1,0) (0,2) (-3,0) [] (by rfl) (by rfl) True.intro
theorem meetNode182 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-3,1)) (tr a (1,0)) :=
  fairMove (k:=0) fit (0,2) (-3,1) (1,0) (0,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode183 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,3)) (tr a (-3,1)) (tr a (0,0)) :=
  fairMove (k:=1) fit (-1,3) (-3,1) (0,0) (0,2) (-3,1) [(-1,0),(1,0)] (by rfl) (by rfl) ⟨(meetNode181 fit),⟨(meetNode182 fit),True.intro⟩⟩
theorem meetNode184 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,3)) (tr a (-4,1)) (tr a (-1,0)) :=
  fairMove (k:=2) fit (-1,3) (-4,1) (-1,0) (-1,3) (-3,1) [(0,0)] (by rfl) (by rfl) ⟨(meetNode183 fit),True.intro⟩
theorem meetNode185 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,3)) (tr a (-4,4)) (tr a (-2,1)) :=
  fairMove (k:=3) fit (-1,3) (-4,4) (-2,1) (-1,3) (-4,1) [(-2,0),(-1,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode180 fit) (by decide : 2≤3)),⟨(meetNode184 fit),True.intro⟩⟩
theorem meetNode186 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,3)) (tr a (-4,5)) (tr a (-3,2)) :=
  fairMove (k:=4) fit (-1,3) (-4,5) (-3,2) (-1,3) (-4,4) [(-3,1),(-2,1)] (by rfl) (by rfl) ⟨(meetNode178 fit),⟨(meetNode185 fit),True.intro⟩⟩
theorem meetNode187 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,3)) (tr a (-4,5)) (tr a (-3,3)) :=
  fairMove (k:=5) fit (0,3) (-4,5) (-3,3) (-1,3) (-4,5) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode186 fit),True.intro⟩
theorem meetNode188 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (1,3)) (tr a (-4,5)) (tr a (-2,4)) :=
  fairMove (k:=6) fit (1,3) (-4,5) (-2,4) (0,3) (-4,5) [(-3,3)] (by rfl) (by rfl) ⟨(meetNode187 fit),True.intro⟩
theorem meetNode189 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (1,3)) (tr a (-2,3)) (tr a (-1,0)) :=
  fairMove (k:=1) fit (1,3) (-2,3) (-1,0) (0,2) (-2,3) [(0,0)] (by rfl) (by rfl) ⟨(meetNode131 fit),True.intro⟩
theorem meetNode190 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (1,3)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-1,2) (1,3) (-1,0) (-1,2) (-1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode191 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-2,3)) (tr a (0,0)) :=
  fairMove (k:=1) fit (-1,2) (-2,3) (0,0) (-1,2) (1,3) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode190 fit),True.intro⟩
theorem meetNode192 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-2,3)) (tr a (-1,0)) :=
  fairMove (k:=2) fit (0,2) (-2,3) (-1,0) (-1,2) (-2,3) [(0,0)] (by rfl) (by rfl) ⟨(meetNode191 fit),True.intro⟩
theorem meetNode193 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (1,3)) (tr a (-2,3)) (tr a (0,0)) :=
  fairMove (k:=3) fit (1,3) (-2,3) (0,0) (0,2) (-2,3) [(-1,0)] (by rfl) (by rfl) ⟨(meetNode192 fit),True.intro⟩
theorem meetNode194 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (1,3)) (tr a (-2,4)) (tr a (-1,1)) :=
  fairMove (k:=4) fit (1,3) (-2,4) (-1,1) (1,3) (-2,3) [(-1,0),(0,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode189 fit) (by decide : 2≤4)),⟨(meetNode193 fit),True.intro⟩⟩
theorem meetNode195 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-2,1)) (tr a (1,0)) :=
  fairMove (k:=0) fit (0,2) (-2,1) (1,0) (0,2) (1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode196 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (1,3)) (tr a (-2,1)) (tr a (0,0)) :=
  fairMove (k:=1) fit (1,3) (-2,1) (0,0) (0,2) (-2,1) [(1,0)] (by rfl) (by rfl) ⟨(meetNode195 fit),True.intro⟩
theorem meetNode197 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (1,2)) (tr a (4,1)) (tr a (0,0)) :=
  fairMove (k:=0) fit (1,2) (4,1) (0,0) (1,2) (0,1) [] (by rfl) (by rfl) True.intro
theorem meetNode198 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (1,2)) (tr a (4,1)) (tr a (2,0)) :=
  fairMove (k:=0) fit (1,2) (4,1) (2,0) (1,2) (2,1) [] (by rfl) (by rfl) True.intro
theorem meetNode199 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (1,3)) (tr a (4,1)) (tr a (1,0)) :=
  fairMove (k:=1) fit (1,3) (4,1) (1,0) (1,2) (4,1) [(0,0),(2,0)] (by rfl) (by rfl) ⟨(meetNode197 fit),⟨(meetNode198 fit),True.intro⟩⟩
theorem meetNode200 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (1,3)) (tr a (-1,1)) (tr a (2,0)) :=
  fairMove (k:=2) fit (1,3) (-1,1) (2,0) (1,3) (4,1) [(1,0)] (by rfl) (by rfl) ⟨(meetNode199 fit),True.intro⟩
theorem meetNode201 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (1,3)) (tr a (-2,1)) (tr a (1,0)) :=
  fairMove (k:=3) fit (1,3) (-2,1) (1,0) (1,3) (-1,1) [(2,0)] (by rfl) (by rfl) ⟨(meetNode200 fit),True.intro⟩
theorem meetNode202 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (1,3)) (tr a (-2,4)) (tr a (0,1)) :=
  fairMove (k:=4) fit (1,3) (-2,4) (0,1) (1,3) (-2,1) [(0,0),(1,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode196 fit) (by decide : 2≤4)),⟨(meetNode201 fit),True.intro⟩⟩
theorem meetNode203 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (1,3)) (tr a (-2,5)) (tr a (-1,2)) :=
  fairMove (k:=5) fit (1,3) (-2,5) (-1,2) (1,3) (-2,4) [(-1,1),(0,1)] (by rfl) (by rfl) ⟨(meetNode194 fit),⟨(meetNode202 fit),True.intro⟩⟩
theorem meetNode204 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (1,3)) (tr a (-4,5)) (tr a (-1,3)) :=
  fairMove (k:=6) fit (1,3) (-4,5) (-1,3) (1,3) (-2,5) [(-1,2)] (by rfl) (by rfl) ⟨(meetNode203 fit),True.intro⟩
theorem meetNode205 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (-4,5)) (tr a (-1,4)) :=
  fairMove (k:=7) fit (0,2) (-4,5) (-1,4) (1,3) (-4,5) [(-2,4),(-1,3)] (by rfl) (by rfl) ⟨(meetNode188 fit),⟨(meetNode204 fit),True.intro⟩⟩
theorem meetNode206 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-4,5)) (tr a (-3,3)) :=
  fairMove (k:=5) fit (0,2) (-4,5) (-3,3) (-1,3) (-4,5) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode186 fit),True.intro⟩
theorem meetNode207 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,4)) :=
  fairMove (k:=8) fit (0,2) (0,5) (-2,4) (0,2) (-4,5) [(-1,4),(-3,3)] (by rfl) (by rfl) ⟨(meetNode205 fit),⟨(liftBudget (meetNode206 fit) (by decide : 6≤8)),True.intro⟩⟩
theorem meetNode208 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (4,1)) (tr a (-5,0)) :=
  fairMove (k:=4) fit (0,2) (4,1) (-5,0) (0,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode65 fit),True.intro⟩
theorem meetNode209 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (4,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (4,1) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode210 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (0,5)) (tr a (-4,0)) :=
  fairMove (k:=5) fit (0,2) (0,5) (-4,0) (0,2) (4,1) [(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode208 fit),⟨(liftBudget (meetNode209 fit) (by decide : 3≤5)),True.intro⟩⟩
theorem meetNode211 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-5,5)) (tr a (-3,2)) :=
  fairMove (k:=5) fit (0,2) (-5,5) (-3,2) (0,2) (-5,3) [(-2,2),(-4,1),(-2,1)] (by rfl) (by rfl) ⟨(liftBudget (meetNode107 fit) (by decide : 4≤5)),⟨(meetNode108 fit),⟨(liftBudget (meetNode109 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode212 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,5)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (0,2) (-5,5) (-4,1) (0,2) (-5,3) [(-3,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode78 fit),⟨(meetNode82 fit),⟨(liftBudget (meetNode83 fit) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem meetNode213 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-5,5)) (tr a (-3,1)) :=
  fairMove (k:=4) fit (0,2) (-5,5) (-3,1) (0,2) (-5,2) [(-2,1),(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode55 fit),⟨(meetNode56 fit),⟨(liftBudget (meetNode57 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem meetNode214 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (0,5)) (tr a (-4,2)) :=
  fairMove (k:=7) fit (0,2) (0,5) (-4,2) (0,2) (-5,5) [(-4,3),(-3,2),(-4,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode172 fit),⟨(liftBudget (meetNode211 fit) (by decide : 6≤7)),⟨(liftBudget (meetNode212 fit) (by decide : 5≤7)),⟨(liftBudget (meetNode213 fit) (by decide : 5≤7)),True.intro⟩⟩⟩⟩
theorem meetNode215 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (-5,5)) (tr a (-3,4)) :=
  fairMove (k:=6) fit (0,2) (-5,5) (-3,4) (-1,3) (-5,5) [(-4,3)] (by rfl) (by rfl) ⟨(meetNode154 fit),True.intro⟩
theorem meetNode216 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-5,2)) (tr a (-7,3)) (tr a (-5,0)) :=
  fairMove (k:=0) fit (-5,2) (-7,3) (-5,0) (-5,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode217 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-4,1)) (tr a (-7,3)) (tr a (-6,0)) :=
  fairMove (k:=1) fit (-4,1) (-7,3) (-6,0) (-5,2) (-7,3) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode216 fit),True.intro⟩
theorem meetNode218 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,1)) (tr a (-7,3)) (tr a (-6,1)) :=
  fairMove (k:=2) fit (-3,1) (-7,3) (-6,1) (-4,1) (-7,3) [(-6,0)] (by rfl) (by rfl) ⟨(meetNode217 fit),True.intro⟩
theorem meetNode219 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-7,3)) (tr a (-5,2)) :=
  fairMove (k:=3) fit (-2,1) (-7,3) (-5,2) (-3,1) (-7,3) [(-6,1)] (by rfl) (by rfl) ⟨(meetNode218 fit),True.intro⟩
theorem meetNode220 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-7,3)) (tr a (-4,1)) :=
  fairMove (k:=2) fit (-2,1) (-7,3) (-4,1) (-2,1) (-5,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode76 fit),True.intro⟩
theorem meetNode221 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-7,3)) (tr a (-4,2)) :=
  fairMove (k:=4) fit (-1,1) (-7,3) (-4,2) (-2,1) (-7,3) [(-5,2),(-4,1)] (by rfl) (by rfl) ⟨(meetNode219 fit),⟨(liftBudget (meetNode220 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem meetNode222 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,2)) (tr a (-7,3)) (tr a (-6,1)) :=
  fairMove (k:=2) fit (-3,2) (-7,3) (-6,1) (-4,1) (-7,3) [(-6,0)] (by rfl) (by rfl) ⟨(meetNode217 fit),True.intro⟩
theorem meetNode223 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-7,3)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,2) (-7,3) (-5,0) (-3,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode101 fit),True.intro⟩
theorem meetNode224 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-7,3)) (tr a (-6,0)) :=
  fairMove (k:=3) fit (-2,1) (-7,3) (-6,0) (-3,2) (-7,3) [(-6,1),(-5,0)] (by rfl) (by rfl) ⟨(meetNode222 fit),⟨(liftBudget (meetNode223 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem meetNode225 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-4,2) (-7,1) (-4,0) (-4,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode226 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-7,1)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,2) (-7,1) (-5,0) (-4,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode225 fit),True.intro⟩
theorem meetNode227 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-7,1)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-3,2) (-7,1) (-3,0) (-3,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode228 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-2,1) (-7,1) (-4,0) (-3,2) (-7,1) [(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode226 fit),⟨(liftBudget (meetNode227 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode229 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-7,3)) (tr a (-5,0)) :=
  fairMove (k:=3) fit (-2,1) (-7,3) (-5,0) (-2,1) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode228 fit),True.intro⟩
theorem meetNode230 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-7,3)) (tr a (-6,1)) :=
  fairMove (k:=4) fit (-1,1) (-7,3) (-6,1) (-2,1) (-7,3) [(-5,2),(-6,0),(-5,0)] (by rfl) (by rfl) ⟨(meetNode219 fit),⟨(meetNode224 fit),⟨(meetNode229 fit),True.intro⟩⟩⟩
theorem meetNode231 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,1)) (tr a (-7,3)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (-1,1) (-7,3) (-4,1) (-1,1) (-5,3) [(-3,2),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode95 fit),⟨(meetNode100 fit),⟨(meetNode104 fit),True.intro⟩⟩⟩
theorem meetNode232 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-7,3)) (tr a (-5,2)) :=
  fairMove (k:=5) fit (0,2) (-7,3) (-5,2) (-1,1) (-7,3) [(-4,2),(-6,1),(-4,1)] (by rfl) (by rfl) ⟨(meetNode221 fit),⟨(meetNode230 fit),⟨(meetNode231 fit),True.intro⟩⟩⟩
theorem meetNode233 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-7,3)) (tr a (-3,2)) :=
  fairMove (k:=5) fit (0,2) (-7,3) (-3,2) (0,2) (-5,3) [(-2,2),(-4,1),(-2,1)] (by rfl) (by rfl) ⟨(liftBudget (meetNode107 fit) (by decide : 4≤5)),⟨(meetNode108 fit),⟨(liftBudget (meetNode109 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode234 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,2)) (tr a (-6,2)) (tr a (-5,0)) :=
  fairMove (k:=2) fit (-2,2) (-6,2) (-5,0) (-2,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode96 fit),True.intro⟩
theorem meetNode235 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-3,2)) (tr a (-1,7)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-3,2) (-1,7) (-3,0) (-3,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode236 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-6,2)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (-3,2) (-6,2) (-2,0) (-3,2) (-1,7) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode235 fit),True.intro⟩
theorem meetNode237 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,2)) (tr a (-6,2)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (-2,2) (-6,2) (-3,0) (-3,2) (-6,2) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode236 fit),True.intro⟩
theorem meetNode238 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-6,2)) (tr a (-4,1)) :=
  fairMove (k:=3) fit (-1,1) (-6,2) (-4,1) (-2,2) (-6,2) [(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode234 fit),⟨(meetNode237 fit),True.intro⟩⟩
theorem meetNode239 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,1)) (tr a (-6,2)) (tr a (-3,0)) :=
  fairMove (k:=3) fit (-1,1) (-6,2) (-3,0) (-1,1) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode103 fit),True.intro⟩
theorem meetNode240 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,2)) (tr a (-3,1)) :=
  fairMove (k:=4) fit (0,2) (-6,2) (-3,1) (-1,1) (-6,2) [(-4,1),(-3,0)] (by rfl) (by rfl) ⟨(meetNode238 fit),⟨(meetNode239 fit),True.intro⟩⟩
theorem meetNode241 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,2)) (tr a (-5,0)) :=
  fairMove (k:=4) fit (0,2) (-6,2) (-5,0) (0,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode65 fit),True.intro⟩
theorem meetNode242 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-6,2)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-6,2) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode243 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-7,3)) (tr a (-4,1)) :=
  fairMove (k:=5) fit (0,2) (-7,3) (-4,1) (0,2) (-6,2) [(-3,1),(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode240 fit),⟨(meetNode241 fit),⟨(liftBudget (meetNode242 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode244 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-6,2)) (tr a (-3,1)) :=
  fairMove (k:=3) fit (-1,2) (-6,2) (-3,1) (-1,2) (-5,2) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode118 fit),⟨(meetNode121 fit),True.intro⟩⟩
theorem meetNode245 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-7,1)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-1,2) (-7,1) (-4,0) (-1,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode117 fit),True.intro⟩
theorem meetNode246 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-6,2)) (tr a (-5,0)) :=
  fairMove (k:=3) fit (-1,2) (-6,2) (-5,0) (-1,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode245 fit),True.intro⟩
theorem meetNode247 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-1,2)) (tr a (-6,2)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-1,2) (-6,2) (-3,0) (-1,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode80 fit),True.intro⟩
theorem meetNode248 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (0,2)) (tr a (-6,2)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (0,2) (-6,2) (-4,1) (-1,2) (-6,2) [(-3,1),(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode244 fit),⟨(meetNode246 fit),⟨(liftBudget (meetNode247 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem meetNode249 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-6,2)) (tr a (-2,1)) :=
  fairMove (k:=3) fit (0,2) (-6,2) (-2,1) (0,2) (-4,2) [(-3,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode51 fit),⟨(meetNode54 fit),True.intro⟩⟩
theorem meetNode250 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (0,2)) (tr a (-7,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (0,2) (-7,1) (-3,0) (0,2) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode1 fit),True.intro⟩
theorem meetNode251 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (0,2)) (tr a (-7,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (0,2) (-7,1) (-1,0) (0,2) (-1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode252 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (0,2)) (tr a (-6,2)) (tr a (-2,0)) :=
  fairMove (k:=3) fit (0,2) (-6,2) (-2,0) (0,2) (-7,1) [(-3,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode250 fit),⟨(liftBudget (meetNode251 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem meetNode253 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (0,2)) (tr a (-7,3)) (tr a (-3,1)) :=
  fairMove (k:=5) fit (0,2) (-7,3) (-3,1) (0,2) (-6,2) [(-4,1),(-2,1),(-3,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode248 fit),⟨(liftBudget (meetNode249 fit) (by decide : 4≤5)),⟨(liftBudget (meetNode242 fit) (by decide : 3≤5)),⟨(liftBudget (meetNode252 fit) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem meetNode254 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (-5,5)) (tr a (-4,2)) :=
  fairMove (k:=6) fit (0,2) (-5,5) (-4,2) (0,2) (-7,3) [(-5,2),(-3,2),(-4,1),(-3,1)] (by rfl) (by rfl) ⟨(meetNode232 fit),⟨(meetNode233 fit),⟨(meetNode243 fit),⟨(meetNode253 fit),True.intro⟩⟩⟩⟩
theorem meetNode255 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (0,5)) (tr a (-4,3)) :=
  fairMove (k:=7) fit (0,2) (0,5) (-4,3) (0,2) (-5,5) [(-3,4),(-4,2),(-3,2)] (by rfl) (by rfl) ⟨(meetNode215 fit),⟨(meetNode254 fit),⟨(liftBudget (meetNode211 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem meetNode256 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,3)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,3) (-6,3) (-5,0) (-4,2) (-6,3) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode35 fit),True.intro⟩
theorem meetNode257 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-6,4)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-4,2) (-6,4) (-4,0) (-4,2) (-6,0) [] (by rfl) (by rfl) True.intro
theorem meetNode258 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-4,2)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-4,2) (-6,3) (-5,0) (-4,2) (-6,4) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode257 fit),True.intro⟩
theorem meetNode259 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,3)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-3,3) (-6,3) (-4,0) (-4,2) (-6,3) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode258 fit),True.intro⟩
theorem meetNode260 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-3,3)) (tr a (-6,4)) (tr a (-5,1)) :=
  fairMove (k:=3) fit (-3,3) (-6,4) (-5,1) (-3,3) (-6,3) [(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode256 fit) (by decide : 2≤3)),⟨(meetNode259 fit),True.intro⟩⟩
theorem meetNode261 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-4,2) (-6,1) (-3,0) (-4,2) (-3,1) [] (by rfl) (by rfl) True.intro
theorem meetNode262 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,3)) (tr a (-6,1)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-3,3) (-6,1) (-4,0) (-4,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode261 fit),True.intro⟩
theorem meetNode263 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-5,1)) (tr a (-3,0)) :=
  fairMove (k:=0) fit (-2,2) (-5,1) (-3,0) (-2,2) (-5,0) [] (by rfl) (by rfl) True.intro
theorem meetNode264 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-2,2)) (tr a (-5,1)) (tr a (-1,0)) :=
  fairMove (k:=0) fit (-2,2) (-5,1) (-1,0) (-2,2) (-1,1) [] (by rfl) (by rfl) True.intro
theorem meetNode265 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,3)) (tr a (-5,1)) (tr a (-2,0)) :=
  fairMove (k:=1) fit (-3,3) (-5,1) (-2,0) (-2,2) (-5,1) [(-3,0),(-1,0)] (by rfl) (by rfl) ⟨(meetNode263 fit),⟨(meetNode264 fit),True.intro⟩⟩
theorem meetNode266 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,3)) (tr a (-6,1)) (tr a (-3,0)) :=
  fairMove (k:=2) fit (-3,3) (-6,1) (-3,0) (-3,3) (-5,1) [(-2,0)] (by rfl) (by rfl) ⟨(meetNode265 fit),True.intro⟩
theorem meetNode267 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-3,3)) (tr a (-6,4)) (tr a (-4,1)) :=
  fairMove (k:=3) fit (-3,3) (-6,4) (-4,1) (-3,3) (-6,1) [(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(liftBudget (meetNode262 fit) (by decide : 2≤3)),⟨(meetNode266 fit),True.intro⟩⟩
theorem meetNode268 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-3,3)) (tr a (-6,5)) (tr a (-5,2)) :=
  fairMove (k:=4) fit (-3,3) (-6,5) (-5,2) (-3,3) (-6,4) [(-5,1),(-4,1)] (by rfl) (by rfl) ⟨(meetNode260 fit),⟨(meetNode267 fit),True.intro⟩⟩
theorem meetNode269 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-2,3)) (tr a (-6,5)) (tr a (-5,3)) :=
  fairMove (k:=5) fit (-2,3) (-6,5) (-5,3) (-3,3) (-6,5) [(-5,2)] (by rfl) (by rfl) ⟨(meetNode268 fit),True.intro⟩
theorem meetNode270 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (-1,3)) (tr a (-6,5)) (tr a (-4,4)) :=
  fairMove (k:=6) fit (-1,3) (-6,5) (-4,4) (-2,3) (-6,5) [(-5,3)] (by rfl) (by rfl) ⟨(meetNode269 fit),True.intro⟩
theorem meetNode271 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,3)) (tr a (-6,5)) (tr a (-3,3)) :=
  fairMove (k:=5) fit (-1,3) (-6,5) (-3,3) (-1,3) (-4,5) [(-3,2)] (by rfl) (by rfl) ⟨(meetNode186 fit),True.intro⟩
theorem meetNode272 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (-6,5)) (tr a (-3,4)) :=
  fairMove (k:=7) fit (0,2) (-6,5) (-3,4) (-1,3) (-6,5) [(-4,4),(-3,3)] (by rfl) (by rfl) ⟨(meetNode270 fit),⟨(liftBudget (meetNode271 fit) (by decide : 6≤7)),True.intro⟩⟩
theorem meetNode273 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (-1,2)) (tr a (-6,5)) (tr a (-4,4)) :=
  fairMove (k:=6) fit (-1,2) (-6,5) (-4,4) (-2,3) (-6,5) [(-5,3)] (by rfl) (by rfl) ⟨(meetNode269 fit),True.intro⟩
theorem meetNode274 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-6,2)) (tr a (-8,3)) (tr a (-6,0)) :=
  fairMove (k:=0) fit (-6,2) (-8,3) (-6,0) (-6,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode275 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-5,1)) (tr a (-8,3)) (tr a (-7,0)) :=
  fairMove (k:=1) fit (-5,1) (-8,3) (-7,0) (-6,2) (-8,3) [(-6,0)] (by rfl) (by rfl) ⟨(meetNode274 fit),True.intro⟩
theorem meetNode276 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-4,1)) (tr a (-8,3)) (tr a (-7,1)) :=
  fairMove (k:=2) fit (-4,1) (-8,3) (-7,1) (-5,1) (-8,3) [(-7,0)] (by rfl) (by rfl) ⟨(meetNode275 fit),True.intro⟩
theorem meetNode277 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-3,1)) (tr a (-8,3)) (tr a (-6,2)) :=
  fairMove (k:=3) fit (-3,1) (-8,3) (-6,2) (-4,1) (-8,3) [(-7,1)] (by rfl) (by rfl) ⟨(meetNode276 fit),True.intro⟩
theorem meetNode278 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,1)) (tr a (-8,3)) (tr a (-5,1)) :=
  fairMove (k:=2) fit (-3,1) (-8,3) (-5,1) (-3,1) (-6,3) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode36 fit),True.intro⟩
theorem meetNode279 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-2,1)) (tr a (-8,3)) (tr a (-5,2)) :=
  fairMove (k:=4) fit (-2,1) (-8,3) (-5,2) (-3,1) (-8,3) [(-6,2),(-5,1)] (by rfl) (by rfl) ⟨(meetNode277 fit),⟨(liftBudget (meetNode278 fit) (by decide : 3≤4)),True.intro⟩⟩
theorem meetNode280 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-4,2)) (tr a (-8,3)) (tr a (-7,1)) :=
  fairMove (k:=2) fit (-4,2) (-8,3) (-7,1) (-5,1) (-8,3) [(-7,0)] (by rfl) (by rfl) ⟨(meetNode275 fit),True.intro⟩
theorem meetNode281 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=0) fit (-4,2) (-8,1) (-5,0) (-4,2) (-7,0) [] (by rfl) (by rfl) True.intro
theorem meetNode282 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-4,2)) (tr a (-8,3)) (tr a (-6,0)) :=
  fairMove (k:=1) fit (-4,2) (-8,3) (-6,0) (-4,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode281 fit),True.intro⟩
theorem meetNode283 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-3,1)) (tr a (-8,3)) (tr a (-7,0)) :=
  fairMove (k:=3) fit (-3,1) (-8,3) (-7,0) (-4,2) (-8,3) [(-7,1),(-6,0)] (by rfl) (by rfl) ⟨(meetNode280 fit),⟨(liftBudget (meetNode282 fit) (by decide : 2≤3)),True.intro⟩⟩
theorem meetNode284 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-5,2)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=0) fit (-5,2) (-8,1) (-5,0) (-5,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode285 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-4,2)) (tr a (-8,1)) (tr a (-6,0)) :=
  fairMove (k:=1) fit (-4,2) (-8,1) (-6,0) (-5,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode284 fit),True.intro⟩
theorem meetNode286 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-8,1)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-4,2) (-8,1) (-4,0) (-4,2) (-8,0) [] (by rfl) (by rfl) True.intro
theorem meetNode287 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,1)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=2) fit (-3,1) (-8,1) (-5,0) (-4,2) (-8,1) [(-6,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode285 fit),⟨(liftBudget (meetNode286 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode288 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-3,1)) (tr a (-8,3)) (tr a (-6,0)) :=
  fairMove (k:=3) fit (-3,1) (-8,3) (-6,0) (-3,1) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode287 fit),True.intro⟩
theorem meetNode289 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-2,1)) (tr a (-8,3)) (tr a (-7,1)) :=
  fairMove (k:=4) fit (-2,1) (-8,3) (-7,1) (-3,1) (-8,3) [(-6,2),(-7,0),(-6,0)] (by rfl) (by rfl) ⟨(meetNode277 fit),⟨(meetNode283 fit),⟨(meetNode288 fit),True.intro⟩⟩⟩
theorem meetNode290 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-6,3)) (tr a (-4,2)) :=
  fairMove (k:=3) fit (-2,1) (-6,3) (-4,2) (-2,2) (-6,3) [(-5,1)] (by rfl) (by rfl) ⟨(meetNode41 fit),True.intro⟩
theorem meetNode291 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,2)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=1) fit (-3,2) (-8,1) (-5,0) (-3,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode101 fit),True.intro⟩
theorem meetNode292 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-8,1)) (tr a (-6,0)) :=
  fairMove (k:=2) fit (-2,1) (-8,1) (-6,0) (-3,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode291 fit),True.intro⟩
theorem meetNode293 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-8,1)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-2,1) (-8,1) (-4,0) (-2,1) (-7,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode102 fit),True.intro⟩
theorem meetNode294 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-6,3)) (tr a (-5,0)) :=
  fairMove (k:=3) fit (-2,1) (-6,3) (-5,0) (-2,1) (-8,1) [(-6,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode292 fit),⟨(meetNode293 fit),True.intro⟩⟩
theorem meetNode295 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-3,1)) (tr a (-8,1)) (tr a (-6,0)) :=
  fairMove (k:=1) fit (-3,1) (-8,1) (-6,0) (-4,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode281 fit),True.intro⟩
theorem meetNode296 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,1)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=2) fit (-2,1) (-8,1) (-5,0) (-3,1) (-8,1) [(-6,0)] (by rfl) (by rfl) ⟨(meetNode295 fit),True.intro⟩
theorem meetNode297 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-6,3)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (-2,1) (-6,3) (-4,0) (-2,1) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode296 fit),True.intro⟩
theorem meetNode298 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-2,1)) (tr a (-8,3)) (tr a (-5,1)) :=
  fairMove (k:=4) fit (-2,1) (-8,3) (-5,1) (-2,1) (-6,3) [(-4,2),(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode290 fit),⟨(meetNode294 fit),⟨(meetNode297 fit),True.intro⟩⟩⟩
theorem meetNode299 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,2)) (tr a (-8,3)) (tr a (-6,2)) :=
  fairMove (k:=5) fit (-1,2) (-8,3) (-6,2) (-2,1) (-8,3) [(-5,2),(-7,1),(-5,1)] (by rfl) (by rfl) ⟨(meetNode279 fit),⟨(meetNode289 fit),⟨(meetNode298 fit),True.intro⟩⟩⟩
theorem meetNode300 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-6,3)) (tr a (-3,2)) :=
  fairMove (k:=3) fit (-1,2) (-6,3) (-3,2) (-1,2) (-5,3) [(-4,1)] (by rfl) (by rfl) ⟨(meetNode79 fit),True.intro⟩
theorem meetNode301 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,2)) (tr a (-6,3)) (tr a (-5,1)) :=
  fairMove (k:=4) fit (-1,2) (-6,3) (-5,1) (-2,1) (-6,3) [(-4,2),(-5,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode290 fit),⟨(meetNode294 fit),⟨(meetNode297 fit),True.intro⟩⟩⟩
theorem meetNode302 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-6,3)) (tr a (-3,1)) :=
  fairMove (k:=2) fit (-1,2) (-6,3) (-3,1) (-1,2) (-4,3) [(-3,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode16 fit),⟨(liftBudget (meetNode17 fit) (by decide : 1≤2)),True.intro⟩⟩
theorem meetNode303 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,2)) (tr a (-8,3)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (-1,2) (-8,3) (-4,2) (-1,2) (-6,3) [(-3,2),(-5,1),(-3,1)] (by rfl) (by rfl) ⟨(liftBudget (meetNode300 fit) (by decide : 4≤5)),⟨(meetNode301 fit),⟨(liftBudget (meetNode302 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode304 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,2)) (tr a (-7,2)) (tr a (-6,0)) :=
  fairMove (k:=2) fit (-3,2) (-7,2) (-6,0) (-3,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode291 fit),True.intro⟩
theorem meetNode305 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-4,2)) (tr a (-2,7)) (tr a (-4,0)) :=
  fairMove (k:=0) fit (-4,2) (-2,7) (-4,0) (-4,2) (-2,0) [] (by rfl) (by rfl) True.intro
theorem meetNode306 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-4,2)) (tr a (-7,2)) (tr a (-3,0)) :=
  fairMove (k:=1) fit (-4,2) (-7,2) (-3,0) (-4,2) (-2,7) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode305 fit),True.intro⟩
theorem meetNode307 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-3,2)) (tr a (-7,2)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-3,2) (-7,2) (-4,0) (-4,2) (-7,2) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode306 fit),True.intro⟩
theorem meetNode308 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-7,2)) (tr a (-5,1)) :=
  fairMove (k:=3) fit (-2,1) (-7,2) (-5,1) (-3,2) (-7,2) [(-6,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode304 fit),⟨(meetNode307 fit),True.intro⟩⟩
theorem meetNode309 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,1)) (tr a (-7,2)) (tr a (-4,0)) :=
  fairMove (k:=3) fit (-2,1) (-7,2) (-4,0) (-2,1) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode296 fit),True.intro⟩
theorem meetNode310 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,2)) (tr a (-7,2)) (tr a (-4,1)) :=
  fairMove (k:=4) fit (-1,2) (-7,2) (-4,1) (-2,1) (-7,2) [(-5,1),(-4,0)] (by rfl) (by rfl) ⟨(meetNode308 fit),⟨(meetNode309 fit),True.intro⟩⟩
theorem meetNode311 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=3) fit (-1,2) (-8,1) (-5,0) (-1,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode245 fit),True.intro⟩
theorem meetNode312 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,2)) (tr a (-7,2)) (tr a (-6,0)) :=
  fairMove (k:=4) fit (-1,2) (-7,2) (-6,0) (-1,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode311 fit),True.intro⟩
theorem meetNode313 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-7,2)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-1,2) (-7,2) (-4,0) (-1,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode117 fit),True.intro⟩
theorem meetNode314 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,2)) (tr a (-8,3)) (tr a (-5,1)) :=
  fairMove (k:=5) fit (-1,2) (-8,3) (-5,1) (-1,2) (-7,2) [(-4,1),(-6,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode310 fit),⟨(meetNode312 fit),⟨(liftBudget (meetNode313 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode315 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,2)) (tr a (-7,2)) (tr a (-4,1)) :=
  fairMove (k:=3) fit (-2,2) (-7,2) (-4,1) (-2,2) (-6,2) [(-5,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode234 fit),⟨(meetNode237 fit),True.intro⟩⟩
theorem meetNode316 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-2,2)) (tr a (-8,1)) (tr a (-5,0)) :=
  fairMove (k:=2) fit (-2,2) (-8,1) (-5,0) (-2,2) (-7,1) [(-4,0)] (by rfl) (by rfl) ⟨(meetNode96 fit),True.intro⟩
theorem meetNode317 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-2,2)) (tr a (-7,2)) (tr a (-6,0)) :=
  fairMove (k:=3) fit (-2,2) (-7,2) (-6,0) (-2,2) (-8,1) [(-5,0)] (by rfl) (by rfl) ⟨(meetNode316 fit),True.intro⟩
theorem meetNode318 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 2 (tr a (-2,2)) (tr a (-7,2)) (tr a (-4,0)) :=
  fairMove (k:=1) fit (-2,2) (-7,2) (-4,0) (-2,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode42 fit),True.intro⟩
theorem meetNode319 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 5 (tr a (-1,2)) (tr a (-7,2)) (tr a (-5,1)) :=
  fairMove (k:=4) fit (-1,2) (-7,2) (-5,1) (-2,2) (-7,2) [(-4,1),(-6,0),(-4,0)] (by rfl) (by rfl) ⟨(meetNode315 fit),⟨(meetNode317 fit),⟨(liftBudget (meetNode318 fit) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem meetNode320 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-7,2)) (tr a (-3,1)) :=
  fairMove (k:=3) fit (-1,2) (-7,2) (-3,1) (-1,2) (-5,2) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode118 fit),⟨(meetNode121 fit),True.intro⟩⟩
theorem meetNode321 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 3 (tr a (-1,2)) (tr a (-8,1)) (tr a (-4,0)) :=
  fairMove (k:=2) fit (-1,2) (-8,1) (-4,0) (-1,2) (-6,1) [(-3,0)] (by rfl) (by rfl) ⟨(meetNode117 fit),True.intro⟩
theorem meetNode322 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 1 (tr a (-1,2)) (tr a (-8,1)) (tr a (-2,0)) :=
  fairMove (k:=0) fit (-1,2) (-8,1) (-2,0) (-1,2) (-2,1) [] (by rfl) (by rfl) True.intro
theorem meetNode323 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 4 (tr a (-1,2)) (tr a (-7,2)) (tr a (-3,0)) :=
  fairMove (k:=3) fit (-1,2) (-7,2) (-3,0) (-1,2) (-8,1) [(-4,0),(-2,0)] (by rfl) (by rfl) ⟨(meetNode321 fit),⟨(liftBudget (meetNode322 fit) (by decide : 1≤3)),True.intro⟩⟩
theorem meetNode324 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,2)) (tr a (-8,3)) (tr a (-4,1)) :=
  fairMove (k:=5) fit (-1,2) (-8,3) (-4,1) (-1,2) (-7,2) [(-5,1),(-3,1),(-4,0),(-3,0)] (by rfl) (by rfl) ⟨(meetNode319 fit),⟨(liftBudget (meetNode320 fit) (by decide : 4≤5)),⟨(liftBudget (meetNode313 fit) (by decide : 3≤5)),⟨(liftBudget (meetNode323 fit) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem meetNode325 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (-1,2)) (tr a (-6,5)) (tr a (-5,2)) :=
  fairMove (k:=6) fit (-1,2) (-6,5) (-5,2) (-1,2) (-8,3) [(-6,2),(-4,2),(-5,1),(-4,1)] (by rfl) (by rfl) ⟨(meetNode299 fit),⟨(meetNode303 fit),⟨(meetNode314 fit),⟨(meetNode324 fit),True.intro⟩⟩⟩⟩
theorem meetNode326 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 6 (tr a (-1,2)) (tr a (-6,5)) (tr a (-4,2)) :=
  fairMove (k:=5) fit (-1,2) (-6,5) (-4,2) (-1,2) (-6,3) [(-3,2),(-5,1),(-3,1)] (by rfl) (by rfl) ⟨(liftBudget (meetNode300 fit) (by decide : 4≤5)),⟨(meetNode301 fit),⟨(liftBudget (meetNode302 fit) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem meetNode327 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 8 (tr a (0,2)) (tr a (-6,5)) (tr a (-5,3)) :=
  fairMove (k:=7) fit (0,2) (-6,5) (-5,3) (-1,2) (-6,5) [(-4,4),(-5,2),(-4,2)] (by rfl) (by rfl) ⟨(meetNode273 fit),⟨(meetNode325 fit),⟨(liftBudget (meetNode326 fit) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem meetNode328 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 7 (tr a (0,2)) (tr a (-6,5)) (tr a (-3,3)) :=
  fairMove (k:=6) fit (0,2) (-6,5) (-3,3) (0,2) (-5,4) [(-2,3),(-4,2),(-2,2)] (by rfl) (by rfl) ⟨(liftBudget (meetNode34 fit) (by decide : 5≤6)),⟨(meetNode59 fit),⟨(liftBudget (meetNode61 fit) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem meetNode329 {n : ℕ} {a : ℤ} (fit : Fits n a meetBox) :
    Win n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-4,4)) :=
  fairMove (k:=8) fit (0,2) (0,5) (-4,4) (0,2) (-6,5) [(-3,4),(-5,3),(-3,3)] (by rfl) (by rfl) ⟨(meetNode272 fit),⟨(meetNode327 fit),⟨(liftBudget (meetNode328 fit) (by decide : 7≤8)),True.intro⟩⟩⟩
end OMA.S_oeis_a225551.SolCert
