import U91Graph14

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,5⟩) :
    Win n 5 (tr a (-2,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1020 fit),
    True.intro⟩

theorem seat91_1501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 6 (tr a (-3,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,2)) (t:=(1,5)) (children:=[(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1500 fit),
    True.intro⟩

theorem seat91_1502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 8 (tr a (-3,3)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1501 fit),
    True.intro⟩

theorem seat91_1503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-3,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1074 fit),
    True.intro⟩

theorem seat91_1504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 8 (tr a (-4,3)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1229 fit),
    True.intro⟩

theorem seat91_1505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-5,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1502 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1504 fit),
    True.intro⟩

theorem seat91_1506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 11 (tr a (-5,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1505 fit),
    True.intro⟩

theorem seat91_1507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 6 (tr a (-4,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1267 fit),
    True.intro⟩

theorem seat91_1508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (-2,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

theorem seat91_1510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1468 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1469 fit),
    True.intro⟩

theorem seat91_1512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 6 (tr a (-4,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1509 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1511 fit),
    True.intro⟩

theorem seat91_1513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-4,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-3,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1512 fit),
    True.intro⟩

theorem seat91_1514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1329 fit),
    True.intro⟩

theorem seat91_1515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1261 fit),
    True.intro⟩

theorem seat91_1516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 7 (tr a (-5,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1027 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1515 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1512 fit),
    True.intro⟩

theorem seat91_1517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 8 (tr a (-5,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1513 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1516 fit),
    True.intro⟩

theorem seat91_1518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 9 (tr a (-5,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat91_1519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-2,4)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1320 fit),
    True.intro⟩

theorem seat91_1520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-3,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat91_1521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1330 fit),
    True.intro⟩

theorem seat91_1522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-4,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1521 fit),
    True.intro⟩

theorem seat91_1523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1519 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1454 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1520 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1522 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    True.intro⟩

theorem seat91_1524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-3,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1320 fit),
    True.intro⟩

theorem seat91_1525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat91_1526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1045 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1054 fit),
    True.intro⟩

theorem seat91_1527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,3)) (children:=[(-1,1),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1369 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1370 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1371 fit),
    True.intro⟩

theorem seat91_1528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1329 fit),
    True.intro⟩

theorem seat91_1529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1053 fit),
    True.intro⟩

theorem seat91_1530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1371 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1529 fit),
    True.intro⟩

theorem seat91_1531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 6 (tr a (-4,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1527 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1530 fit),
    True.intro⟩

theorem seat91_1532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat91_1533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (-3,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat91_1534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 4 (tr a (-5,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat91_1535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1534 fit),
    True.intro⟩

theorem seat91_1536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat91_1537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 5 (tr a (-6,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat91_1538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 6 (tr a (-5,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-5,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1535 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1537 fit),
    True.intro⟩

theorem seat91_1539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1531 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1538 fit),
    True.intro⟩

theorem seat91_1540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (-6,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1523 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1455 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat91_1541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-6,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1540 fit),
    True.intro⟩

theorem seat91_1542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 12 (tr a (-6,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-6,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1506 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1541 fit),
    True.intro⟩

theorem seat91_1543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-6,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-6,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1489 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1490 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1542 fit),
    True.intro⟩

theorem seat91_1544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 16 (tr a (-6,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1543 fit),
    True.intro⟩

theorem seat91_1545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 11 (tr a (-4,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1505 fit),
    True.intro⟩

theorem seat91_1546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 12 (tr a (-3,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1281 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1285 fit),
    True.intro⟩

theorem seat91_1547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 13 (tr a (-3,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1279 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1286 fit),
    True.intro⟩

theorem seat91_1548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 12 (tr a (-4,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1090 fit),
    True.intro⟩

theorem seat91_1549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 14 (tr a (-4,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1547 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1548 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1490 fit),
    True.intro⟩

theorem seat91_1550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-4,3)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1502 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1504 fit),
    True.intro⟩

theorem seat91_1551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 13 (tr a (-4,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1279 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1286 fit),
    True.intro⟩

theorem seat91_1552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 11 (tr a (-5,3)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1474 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1479 fit),
    True.intro⟩

theorem seat91_1553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 14 (tr a (-6,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,3)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1550 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1552 fit),
    True.intro⟩

theorem seat91_1554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 15 (tr a (-5,3)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1545 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1549 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1553 fit),
    True.intro⟩

theorem seat91_1555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,8⟩) :
    Win n 10 (tr a (-2,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1075 fit),
    True.intro⟩

theorem seat91_1556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-2,5)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat91_1557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 11 (tr a (-3,5)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1216 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1217 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1232 fit),
    True.intro⟩

theorem seat91_1558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-3,5)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1241 fit),
    True.intro⟩

theorem seat91_1559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 13 (tr a (-1,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(5,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1556 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1558 fit),
    True.intro⟩

theorem seat91_1560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 14 (tr a (-1,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,4)) (t:=(4,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1555 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1276 fit),
    True.intro⟩

theorem seat91_1561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 15 (tr a (-2,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(3,7)) (children:=[(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1560 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1067 fit),
    True.intro⟩

theorem seat91_1562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1555 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1561 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1242 fit),
    True.intro⟩

theorem seat91_1563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 12 (tr a (-2,6)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1206 fit),
    True.intro⟩

theorem seat91_1564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1205 fit),
    True.intro⟩

theorem seat91_1565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1206 fit),
    True.intro⟩

theorem seat91_1566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-2,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1565 fit),
    True.intro⟩

theorem seat91_1567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1434 fit),
    True.intro⟩

theorem seat91_1568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 14 (tr a (-3,6)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1564 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1566 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1567 fit),
    True.intro⟩

theorem seat91_1569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 14 (tr a (-3,6)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1438 fit),
    True.intro⟩

theorem seat91_1570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 15 (tr a (-1,5)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(5,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1568 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1569 fit),
    True.intro⟩

theorem seat91_1571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-2,5)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1209 fit),
    True.intro⟩

theorem seat91_1572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(4,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1571 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1483 fit),
    True.intro⟩

theorem seat91_1573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 17 (tr a (-5,3)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1562 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1572 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1485 fit),
    True.intro⟩

theorem seat91_1574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 16 (tr a (-7,3)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1543 fit),
    True.intro⟩

theorem seat91_1575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,6,13⟩) :
    Win n 18 (tr a (-7,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,3)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1573 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1574 fit),
    True.intro⟩

theorem seat91_1576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,7,13⟩) :
    Win n 19 (tr a (-6,4)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-6,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1273 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1462 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1544 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1575 fit),
    True.intro⟩

theorem seat91_1577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1577 fit),
    True.intro⟩

theorem seat91_1579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1577 fit),
    True.intro⟩

theorem seat91_1580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,3⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1580 fit),
    True.intro⟩

theorem seat91_1582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1581 fit),
    True.intro⟩

theorem seat91_1583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1583 fit),
    True.intro⟩

theorem seat91_1585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1583 fit),
    True.intro⟩

theorem seat91_1586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,3)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1585 fit),
    True.intro⟩

theorem seat91_1587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1580 fit),
    True.intro⟩

theorem seat91_1588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1587 fit),
    True.intro⟩

theorem seat91_1589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1588 fit),
    True.intro⟩

theorem seat91_1590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,4)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1579 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1581 fit),
    True.intro⟩

theorem seat91_1591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1591 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1592 fit),
    True.intro⟩

theorem seat91_1594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1594 fit),
    True.intro⟩

theorem seat91_1596 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1595 fit),
    True.intro⟩

theorem seat91_1597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,3⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 2 (tr a (-2,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1580 fit),
    True.intro⟩

theorem seat91_1599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-2,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1597 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1598 fit),
    True.intro⟩

#print axioms seat91_1599

end OMA.S_oeis_a225551.SolUpper91
