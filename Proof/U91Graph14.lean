import U91Graph13

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat91_1401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,3),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1204 fit),
    True.intro⟩

theorem seat91_1402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 12 (tr a (-3,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1400 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1401 fit),
    True.intro⟩

theorem seat91_1403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-3,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1218 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1220 fit),
    True.intro⟩

theorem seat91_1404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-4,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1383 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1384 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1391 fit),
    True.intro⟩

theorem seat91_1405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-4,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1403 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1404 fit),
    True.intro⟩

theorem seat91_1406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-5,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1402 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1397 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1405 fit),
    True.intro⟩

theorem seat91_1407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 17 (tr a (-4,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1287 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1406 fit),
    True.intro⟩

theorem seat91_1408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 11 (tr a (-4,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1240 fit),
    True.intro⟩

theorem seat91_1409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-2,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1207 fit),
    True.intro⟩

theorem seat91_1410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1365 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1061 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1360 fit),
    True.intro⟩

theorem seat91_1411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1323 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1181 fit),
    True.intro⟩

theorem seat91_1412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,6)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1362 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1363 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1364 fit),
    True.intro⟩

theorem seat91_1413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,2)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1255 fit),
    True.intro⟩

theorem seat91_1414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1251 fit),
    True.intro⟩

theorem seat91_1415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1150 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    True.intro⟩

theorem seat91_1416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1082 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1414 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1415 fit),
    True.intro⟩

theorem seat91_1417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 4 (tr a (0,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1292 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1298 fit),
    True.intro⟩

theorem seat91_1418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1023 fit),
    True.intro⟩

theorem seat91_1419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1413 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1418 fit),
    True.intro⟩

theorem seat91_1420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1416 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1419 fit),
    True.intro⟩

theorem seat91_1421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1166 fit),
    True.intro⟩

theorem seat91_1422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1421 fit),
    True.intro⟩

theorem seat91_1423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,2),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1063 fit),
    True.intro⟩

theorem seat91_1424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,6)) (children:=[(-1,2),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1410 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1422 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1423 fit),
    True.intro⟩

theorem seat91_1425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 6 (tr a (0,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1050 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1372 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1057 fit),
    True.intro⟩

theorem seat91_1426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1047 fit),
    True.intro⟩

theorem seat91_1427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 6 (tr a (-2,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1373 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1057 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1426 fit),
    True.intro⟩

theorem seat91_1428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1427 fit),
    True.intro⟩

theorem seat91_1429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 7 (tr a (-2,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1421 fit),
    True.intro⟩

theorem seat91_1430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-2,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1073 fit),
    True.intro⟩

theorem seat91_1431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 9 (tr a (-2,6)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1428 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1060 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1429 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1430 fit),
    True.intro⟩

theorem seat91_1432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1424 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1431 fit),
    True.intro⟩

theorem seat91_1433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat91_1434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,3),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1204 fit),
    True.intro⟩

theorem seat91_1435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1434 fit),
    True.intro⟩

theorem seat91_1436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1275 fit),
    True.intro⟩

theorem seat91_1437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-5,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1403 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1404 fit),
    True.intro⟩

theorem seat91_1438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 13 (tr a (-4,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1437 fit),
    True.intro⟩

theorem seat91_1439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 14 (tr a (-4,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1438 fit),
    True.intro⟩

theorem seat91_1440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_985 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat91_1441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(3,5)) (children:=[(-1,2),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1077 fit),
    True.intro⟩

theorem seat91_1442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1077 fit),
    True.intro⟩

theorem seat91_1443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 8 (tr a (-5,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1077 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    True.intro⟩

theorem seat91_1444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 9 (tr a (-4,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1443 fit),
    True.intro⟩

theorem seat91_1445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-4,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1241 fit),
    True.intro⟩

theorem seat91_1446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1388 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1389 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1390 fit),
    True.intro⟩

theorem seat91_1447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-2,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1023 fit),
    True.intro⟩

theorem seat91_1448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1447 fit),
    True.intro⟩

theorem seat91_1449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-2,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1249 fit),
    True.intro⟩

theorem seat91_1450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1249 fit),
    True.intro⟩

theorem seat91_1451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-3,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1248 fit),
    True.intro⟩

theorem seat91_1452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat91_1453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1452 fit),
    True.intro⟩

theorem seat91_1454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1448 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1199 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1449 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    True.intro⟩

theorem seat91_1455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1454 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1263 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-5,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1268 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 9 (tr a (-5,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1457 fit),
    True.intro⟩

theorem seat91_1459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 11 (tr a (-5,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1458 fit),
    True.intro⟩

theorem seat91_1460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (-5,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1445 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1459 fit),
    True.intro⟩

theorem seat91_1461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 15 (tr a (-6,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1408 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1439 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1460 fit),
    True.intro⟩

theorem seat91_1462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,6,13⟩) :
    Win n 18 (tr a (-5,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1278 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1407 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1461 fit),
    True.intro⟩

theorem seat91_1463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat91_1464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 11 (tr a (-4,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1216 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1217 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1232 fit),
    True.intro⟩

theorem seat91_1465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1226 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1184 fit),
    True.intro⟩

theorem seat91_1466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,3)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    True.intro⟩

theorem seat91_1467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-2,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    True.intro⟩

theorem seat91_1468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1003 fit),
    True.intro⟩

theorem seat91_1469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-3,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1056 fit),
    True.intro⟩

theorem seat91_1470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1468 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1469 fit),
    True.intro⟩

theorem seat91_1471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1020 fit),
    True.intro⟩

theorem seat91_1472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,3)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1470 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1472 fit),
    True.intro⟩

theorem seat91_1474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-4,3)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1465 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1466 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1473 fit),
    True.intro⟩

theorem seat91_1475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 10 (tr a (-4,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1231 fit),
    True.intro⟩

theorem seat91_1476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 6 (tr a (-4,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1028 fit),
    True.intro⟩

theorem seat91_1477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-4,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-5,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1268 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,3)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1477 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1478 fit),
    True.intro⟩

theorem seat91_1480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 11 (tr a (-6,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1474 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1479 fit),
    True.intro⟩

theorem seat91_1481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-5,4)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1463 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1480 fit),
    True.intro⟩

theorem seat91_1482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-3,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1241 fit),
    True.intro⟩

theorem seat91_1483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 14 (tr a (-3,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1212 fit),
    True.intro⟩

theorem seat91_1484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-5,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1402 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1397 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1405 fit),
    True.intro⟩

theorem seat91_1485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 15 (tr a (-5,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1482 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1483 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1484 fit),
    True.intro⟩

theorem seat91_1486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1018 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1029 fit),
    True.intro⟩

theorem seat91_1487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1284 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1247 fit),
    True.intro⟩

theorem seat91_1488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-6,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1477 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1478 fit),
    True.intro⟩

theorem seat91_1489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-5,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1486 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1488 fit),
    True.intro⟩

theorem seat91_1490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 13 (tr a (-5,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1276 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1277 fit),
    True.intro⟩

theorem seat91_1491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1269 fit),
    True.intro⟩

theorem seat91_1492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 7 (tr a (-2,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1069 fit),
    True.intro⟩

theorem seat91_1494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-4,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1465 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1466 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1473 fit),
    True.intro⟩

theorem seat91_1495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 8 (tr a (-3,3)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1494 fit),
    True.intro⟩

theorem seat91_1496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,8⟩) :
    Win n 10 (tr a (-3,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1075 fit),
    True.intro⟩

theorem seat91_1497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 5 (tr a (-2,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    True.intro⟩

theorem seat91_1498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-2,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 3 (tr a (-2,2)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1002 fit),
    True.intro⟩

#print axioms seat91_1499

end OMA.S_oeis_a225551.SolUpper91
