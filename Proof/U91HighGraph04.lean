import U91HighGraph03

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-5,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_100 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_271 fit),
    True.intro⟩

theorem highSeat91_401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_328 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_400 fit),
    True.intro⟩

theorem highSeat91_402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 13 (tr a (-4,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_400 fit),
    True.intro⟩

theorem highSeat91_403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 14 (tr a (-3,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_401 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_402 fit),
    True.intro⟩

theorem highSeat91_404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_314 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_403 fit),
    True.intro⟩

theorem highSeat91_405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,8⟩) :
    Win n 16 (tr a (-1,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_404 fit),
    True.intro⟩

theorem highSeat91_406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 14 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_307 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_308 fit),
    True.intro⟩

theorem highSeat91_407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_226 fit),
    True.intro⟩

theorem highSeat91_408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 16 (tr a (-1,5)) (tr a (-6,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_407 fit),
    True.intro⟩

theorem highSeat91_409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-2,6)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_221 fit),
    True.intro⟩

theorem highSeat91_410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_168 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_220 fit),
    True.intro⟩

theorem highSeat91_411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_98 fit),
    True.intro⟩

theorem highSeat91_412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_411 fit),
    True.intro⟩

theorem highSeat91_413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_28 fit),
    True.intro⟩

theorem highSeat91_414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_414 fit),
    True.intro⟩

theorem highSeat91_416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_65 fit),
    True.intro⟩

theorem highSeat91_418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_3 fit),
    True.intro⟩

theorem highSeat91_419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_3 fit),
    True.intro⟩

theorem highSeat91_420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_418 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_419 fit),
    True.intro⟩

theorem highSeat91_421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_415 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_416 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_421 fit),
    True.intro⟩

theorem highSeat91_423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_79 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    True.intro⟩

theorem highSeat91_424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    True.intro⟩

theorem highSeat91_425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_414 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_413 fit),
    True.intro⟩

theorem highSeat91_426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_208 fit),
    True.intro⟩

theorem highSeat91_427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_207 fit),
    True.intro⟩

theorem highSeat91_428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_6 fit),
    True.intro⟩

theorem highSeat91_429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_427 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_428 fit),
    True.intro⟩

theorem highSeat91_430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_3 fit),
    True.intro⟩

theorem highSeat91_431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_430 fit),
    True.intro⟩

theorem highSeat91_432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_425 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_426 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_431 fit),
    True.intro⟩

theorem highSeat91_433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-4,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_422 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_423 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_424 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_432 fit),
    True.intro⟩

theorem highSeat91_434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 7 (tr a (0,5)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_420 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_421 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_416 fit),
    True.intro⟩

theorem highSeat91_436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_204 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_209 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_199 fit),
    True.intro⟩

theorem highSeat91_437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_212 fit),
    True.intro⟩

theorem highSeat91_438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_436 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_437 fit),
    True.intro⟩

theorem highSeat91_439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 2 (tr a (-2,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_17 fit),
    True.intro⟩

theorem highSeat91_440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_439 fit),
    True.intro⟩

theorem highSeat91_441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_420 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_421 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_416 fit),
    True.intro⟩

theorem highSeat91_442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_39 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_56 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_40 fit),
    True.intro⟩

theorem highSeat91_443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_440 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_205 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_442 fit),
    True.intro⟩

theorem highSeat91_444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_208 fit),
    True.intro⟩

theorem highSeat91_445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 6 (tr a (-1,4)) (tr a (1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_12 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_25 fit),
    True.intro⟩

theorem highSeat91_446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_435 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_445 fit),
    True.intro⟩

theorem highSeat91_447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_91 fit),
    True.intro⟩

theorem highSeat91_448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 8 (tr a (0,5)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(3,7)) (children:=[(-1,2),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_447 fit),
    True.intro⟩

theorem highSeat91_449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,6)) (children:=[(-1,1),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_182 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_188 fit),
    True.intro⟩

theorem highSeat91_450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_192 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_89 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    True.intro⟩

theorem highSeat91_451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_79 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    True.intro⟩

theorem highSeat91_452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_195 fit),
    True.intro⟩

theorem highSeat91_453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_452 fit),
    True.intro⟩

theorem highSeat91_454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-2,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_166 fit),
    True.intro⟩

theorem highSeat91_455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 9 (tr a (-1,5)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(3,6)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_448 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_454 fit),
    True.intro⟩

theorem highSeat91_456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(3,6)) (children:=[(-1,3),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_455 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_265 fit),
    True.intro⟩

theorem highSeat91_457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_276 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_265 fit),
    True.intro⟩

theorem highSeat91_458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-5,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_264 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_270 fit),
    True.intro⟩

theorem highSeat91_459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 11 (tr a (-4,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_458 fit),
    True.intro⟩

theorem highSeat91_460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_410 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_459 fit),
    True.intro⟩

theorem highSeat91_461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_224 fit),
    True.intro⟩

theorem highSeat91_462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 15 (tr a (-1,5)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(4,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_461 fit),
    True.intro⟩

theorem highSeat91_463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,8⟩) :
    Win n 17 (tr a (-1,4)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,5)) (t:=(5,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_462 fit),
    True.intro⟩

theorem highSeat91_464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-2,5)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_98 fit),
    True.intro⟩

theorem highSeat91_465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_91 fit),
    True.intro⟩

theorem highSeat91_466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,3),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_268 fit),
    True.intro⟩

theorem highSeat91_467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_62 fit),
    True.intro⟩

theorem highSeat91_468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-4,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_288 fit),
    True.intro⟩

theorem highSeat91_469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 11 (tr a (-3,5)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_466 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_468 fit),
    True.intro⟩

theorem highSeat91_470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_63 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_251 fit),
    True.intro⟩

theorem highSeat91_471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,7⟩) :
    Win n 13 (tr a (-1,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(5,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_469 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_470 fit),
    True.intro⟩

theorem highSeat91_472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,7⟩) :
    Win n 10 (tr a (-2,4)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_241 fit),
    True.intro⟩

theorem highSeat91_473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,7⟩) :
    Win n 14 (tr a (-1,4)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,4)) (t:=(4,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_328 fit),
    True.intro⟩

theorem highSeat91_474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-3,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_99 fit),
    True.intro⟩

theorem highSeat91_475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(3,7)) (children:=[(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_61 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_474 fit),
    True.intro⟩

theorem highSeat91_476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 18 (tr a (-2,4)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,4)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_405 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_463 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_275 fit),
    True.intro⟩

theorem highSeat91_477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_407 fit),
    True.intro⟩

theorem highSeat91_478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 17 (tr a (0,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,5)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_477 fit),
    True.intro⟩

theorem highSeat91_479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_62 fit),
    True.intro⟩

theorem highSeat91_480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_156 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_20 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_24 fit),
    True.intro⟩

theorem highSeat91_481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_19 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_20 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_24 fit),
    True.intro⟩

theorem highSeat91_482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_480 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_481 fit),
    True.intro⟩

theorem highSeat91_483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_104 fit),
    True.intro⟩

theorem highSeat91_484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,2),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_188 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_483 fit),
    True.intro⟩

theorem highSeat91_485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_191 fit),
    True.intro⟩

theorem highSeat91_486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_21 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_22 fit),
    True.intro⟩

theorem highSeat91_487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_85 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_486 fit),
    True.intro⟩

theorem highSeat91_488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_85 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_86 fit),
    True.intro⟩

theorem highSeat91_489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_90 fit),
    True.intro⟩

theorem highSeat91_490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_195 fit),
    True.intro⟩

theorem highSeat91_491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_489 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_490 fit),
    True.intro⟩

theorem highSeat91_492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_79 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_89 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_90 fit),
    True.intro⟩

theorem highSeat91_493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,3)) (children:=[(-1,1),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_84 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_87 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_88 fit),
    True.intro⟩

theorem highSeat91_494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 6 (tr a (-4,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(2,3)) (children:=[(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_87 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_393 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_117 fit),
    True.intro⟩

theorem highSeat91_495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 6 (tr a (-4,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_87 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_117 fit),
    True.intro⟩

theorem highSeat91_496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_494 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_495 fit),
    True.intro⟩

theorem highSeat91_497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_82 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_195 fit),
    True.intro⟩

theorem highSeat91_498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_495 fit),
    True.intro⟩

theorem highSeat91_499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_392 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_117 fit),
    True.intro⟩

#print axioms highSeat91_499

end OMA.S_oeis_a225551.SolUpper91
