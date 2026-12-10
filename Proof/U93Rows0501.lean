import U92Receivers
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0401

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_1965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_1966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(6,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_824 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1747 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1746 fit),
    True.intro⟩

theorem seat93_2007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 5 (tr a (-2,6)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_822 fit),
    True.intro⟩

theorem seat93_2023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_822 fit),
    True.intro⟩

theorem seat93_2025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_2071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 5 (tr a (-3,6)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1533 fit),
    True.intro⟩

theorem seat93_2115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_2140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat93_2152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    True.intro⟩

theorem seat93_2332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_48 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1529 fit),
    True.intro⟩

theorem seat93_2341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2339 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2340 fit),
    True.intro⟩

theorem seat93_2345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,2⟩) :
    Win n 5 (tr a (-6,2)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_2359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 5 (tr a (-3,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2246 fit),
    True.intro⟩

theorem seat93_2360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    True.intro⟩

theorem seat93_2363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-5,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_943 fit),
    True.intro⟩

theorem seat93_2377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,2⟩) :
    Win n 5 (tr a (-3,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,2)) (children:=[(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2376 fit),
    True.intro⟩

theorem seat93_2379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,2⟩) :
    Win n 5 (tr a (-5,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat93_2397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 5 (tr a (-3,2)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_110 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_116 fit),
    True.intro⟩

theorem seat93_2419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_899 fit),
    True.intro⟩

theorem seat93_2420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_922 fit),
    True.intro⟩

theorem seat93_2421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    True.intro⟩

theorem seat93_2424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-5,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 5 (tr a (-2,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,0)) (t:=(2,2)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2440 fit),
    True.intro⟩

theorem seat93_2442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 5 (tr a (-2,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    True.intro⟩

theorem seat93_2443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2339 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2340 fit),
    True.intro⟩

theorem seat93_2448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,3⟩) :
    Win n 5 (tr a (-6,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 5 (tr a (-3,1)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_922 fit),
    True.intro⟩

theorem seat93_2491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_418 fit),
    True.intro⟩

theorem seat93_2492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2339 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2340 fit),
    True.intro⟩

theorem seat93_2493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    True.intro⟩

theorem seat93_2494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,3⟩) :
    Win n 5 (tr a (-5,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_418 fit),
    True.intro⟩

theorem seat93_2497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-5,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_2515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,2⟩) :
    Win n 5 (tr a (-6,0)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_2520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_2528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,1)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2376 fit),
    True.intro⟩

theorem seat93_2536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_388 fit),
    True.intro⟩

theorem seat93_2539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 5 (tr a (-3,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(1,4)) (children:=[(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2537 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2538 fit),
    True.intro⟩

theorem seat93_2545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,2⟩) :
    Win n 5 (tr a (-3,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,2)) (children:=[(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2376 fit),
    True.intro⟩

theorem seat93_2546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,2⟩) :
    Win n 5 (tr a (-5,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_2548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_2555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-3,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2339 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2340 fit),
    True.intro⟩

theorem seat93_2556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,0)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_933 fit),
    True.intro⟩

theorem seat93_2564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2378 fit),
    True.intro⟩

theorem seat93_2573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_2580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 5 (tr a (-5,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_943 fit),
    True.intro⟩

theorem seat93_2757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_674 fit),
    True.intro⟩

theorem seat93_2760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,3)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2759 fit),
    True.intro⟩

theorem seat93_2849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2846 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2848 fit),
    True.intro⟩

theorem seat93_2860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2853 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2854 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2859 fit),
    True.intro⟩

theorem seat93_2868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2861 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2862 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2867 fit),
    True.intro⟩

theorem seat93_2872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2858 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2859 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2854 fit),
    True.intro⟩

theorem seat93_2874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2846 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2848 fit),
    True.intro⟩

theorem seat93_2883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2853 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2854 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2859 fit),
    True.intro⟩

theorem seat93_2885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2867 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2862 fit),
    True.intro⟩

theorem seat93_2891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2886 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2887 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2890 fit),
    True.intro⟩

theorem seat93_2935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-6,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2930 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2931 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2932 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2934 fit),
    True.intro⟩

theorem seat93_2937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2889 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2890 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2887 fit),
    True.intro⟩

theorem seat93_2938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2867 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2862 fit),
    True.intro⟩

theorem seat93_2943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(6,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2933 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2934 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2932 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2930 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2931 fit),
    True.intro⟩

theorem seat93_2945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (7,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_2953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-8,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-8,10)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2948 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2949 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2952 fit),
    True.intro⟩

theorem seat93_3212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_335 fit),
    True.intro⟩

theorem seat93_3275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    True.intro⟩

theorem seat93_3276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_3278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_3279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,12⟩) :
    Win n 5 (tr a (-1,4)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1104 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1100 fit),
    True.intro⟩

theorem seat93_3281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_3288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,13⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-9,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-9,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3282 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3283 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,9,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3287 fit),
    True.intro⟩

theorem seat93_3809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,2)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_941 fit),
    True.intro⟩

theorem seat93_3817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_3835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,2⟩) :
    Win n 5 (tr a (-3,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,2)) (children:=[(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2376 fit),
    True.intro⟩

theorem seat93_3836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,2⟩) :
    Win n 5 (tr a (-5,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_3840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 5 (tr a (-3,0)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2339 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2340 fit),
    True.intro⟩

theorem seat93_3845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-5,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_3871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 5 (tr a (-2,2)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_388 fit),
    True.intro⟩

theorem seat93_3873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 5 (tr a (-2,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_388 fit),
    True.intro⟩

theorem seat93_3947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,2⟩) :
    Win n 5 (tr a (-5,0)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_3953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 5 (tr a (-2,1)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,1)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_401 fit),
    True.intro⟩

theorem seat93_3967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2514 fit),
    True.intro⟩

theorem seat93_3982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,2⟩) :
    Win n 5 (tr a (-5,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2344 fit),
    True.intro⟩

theorem seat93_4748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4747 fit),
    True.intro⟩

theorem seat93_4859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4852 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4853 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4858 fit),
    True.intro⟩

theorem seat93_4870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,11⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4863 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4864 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4869 fit),
    True.intro⟩

theorem seat93_4874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4871 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4873 fit),
    True.intro⟩

theorem seat93_4877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4863 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4864 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4869 fit),
    True.intro⟩

theorem seat93_4879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,11⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4857 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4853 fit),
    True.intro⟩

theorem seat93_4887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4880 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4881 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4886 fit),
    True.intro⟩

theorem seat93_4896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,11⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4871 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4873 fit),
    True.intro⟩

theorem seat93_4939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4857 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4853 fit),
    True.intro⟩

theorem seat93_4941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4885 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4881 fit),
    True.intro⟩

theorem seat93_4947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-6,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4942 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4943 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4946 fit),
    True.intro⟩

theorem seat93_4978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (7,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(7,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4973 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4974 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4975 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4977 fit),
    True.intro⟩

theorem seat93_4980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,11⟩) :
    Win n 5 (tr a (0,4)) (tr a (8,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_4988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-9,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-9,11)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4983 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4984 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4987 fit),
    True.intro⟩

theorem seat93_5229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_5232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4747 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    True.intro⟩

theorem seat93_5233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_5235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_5236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,13⟩) :
    Win n 5 (tr a (-1,4)) (tr a (8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(8,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1734 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1735 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1730 fit),
    True.intro⟩

theorem seat93_5238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_5251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,15⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-10,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-10,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5239 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5240 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,10,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_5241 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,14⟩) g (by decide) (by decide) (fun _ fit=>seat93_5250 fit),
    True.intro⟩

theorem seat93_5360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5359 fit),
    True.intro⟩

theorem seat93_5733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4747 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    True.intro⟩

theorem seat93_5900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4747 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1885 fit),
    True.intro⟩

#print axioms seat93_5900

end OMA.S_oeis_a225551.SolUpper93
