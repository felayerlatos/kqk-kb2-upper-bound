import U92Receivers
import U93Rows0401
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602
import U93Rows0700
import U93Rows0701
import U93Rows0702

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-5,3)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2347 fit),
    True.intro⟩

theorem seat93_2501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 8 (tr a (-7,3)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2500 fit),
    True.intro⟩

theorem seat93_2505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2504 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2500 fit),
    True.intro⟩

theorem seat93_2510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 8 (tr a (-6,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2416 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_2518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-6,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2517 fit),
    True.intro⟩

theorem seat93_2523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 8 (tr a (-7,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,2)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2522 fit),
    True.intro⟩

theorem seat93_2530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,2)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,2)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_950 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2527 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2529 fit),
    True.intro⟩

theorem seat93_2532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 8 (tr a (-6,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2500 fit),
    True.intro⟩

theorem seat93_2534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 8 (tr a (-6,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2500 fit),
    True.intro⟩

theorem seat93_2535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2517 fit),
    True.intro⟩

theorem seat93_2542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 8 (tr a (-5,1)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2540 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1702 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    True.intro⟩

theorem seat93_2560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2559 fit),
    True.intro⟩

theorem seat93_2567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 8 (tr a (-6,2)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2564 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2566 fit),
    True.intro⟩

theorem seat93_2569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 8 (tr a (-8,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_2574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2559 fit),
    True.intro⟩

theorem seat93_2583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 8 (tr a (-6,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2581 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2582 fit),
    True.intro⟩

theorem seat93_2585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_2646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 8 (tr a (-7,7)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_2651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 8 (tr a (-5,6)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_864 fit),
    True.intro⟩

theorem seat93_2652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 8 (tr a (-7,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_964 fit),
    True.intro⟩

theorem seat93_2658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 8 (tr a (-5,5)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_841 fit),
    True.intro⟩

theorem seat93_2659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-7,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2365 fit),
    True.intro⟩

theorem seat93_2662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2365 fit),
    True.intro⟩

theorem seat93_2679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_2681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_2688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-6,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_840 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_849 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_852 fit),
    True.intro⟩

theorem seat93_2690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,6⟩) :
    Win n 8 (tr a (-7,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2689 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_813 fit),
    True.intro⟩

theorem seat93_2701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,5)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_876 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_905 fit),
    True.intro⟩

theorem seat93_2730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1079 fit),
    True.intro⟩

theorem seat93_2734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2733 fit),
    True.intro⟩

theorem seat93_2736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_2739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1002 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2737 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2738 fit),
    True.intro⟩

theorem seat93_2756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2753 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2755 fit),
    True.intro⟩

theorem seat93_2762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,8⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2758 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2761 fit),
    True.intro⟩

theorem seat93_2763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_2767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2761 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2766 fit),
    True.intro⟩

theorem seat93_2812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2753 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2755 fit),
    True.intro⟩

theorem seat93_2871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_2880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_196 fit),
    True.intro⟩

theorem seat93_2894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-4,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_58 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_59 fit),
    True.intro⟩

theorem seat93_2907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-2,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_792 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_83 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_84 fit),
    True.intro⟩

theorem seat93_2926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1895 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_34 fit),
    True.intro⟩

theorem seat93_2941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,10⟩) :
    Win n 8 (tr a (-1,5)) (tr a (5,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_2983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    True.intro⟩

theorem seat93_2988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    True.intro⟩

theorem seat93_2991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_3004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1574 fit),
    True.intro⟩

theorem seat93_3007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1574 fit),
    True.intro⟩

theorem seat93_3008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_3050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_3054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1216 fit),
    True.intro⟩

theorem seat93_3059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    True.intro⟩

theorem seat93_3062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    True.intro⟩

theorem seat93_3069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3068 fit),
    True.intro⟩

theorem seat93_3093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_3094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_3186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-3,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1986 fit),
    True.intro⟩

theorem seat93_3208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2238 fit),
    True.intro⟩

theorem seat93_3217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3216 fit),
    True.intro⟩

theorem seat93_3220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1574 fit),
    True.intro⟩

theorem seat93_3222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-4,7)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3221 fit),
    True.intro⟩

theorem seat93_3234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3233 fit),
    True.intro⟩

theorem seat93_3267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_3269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_3272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3271 fit),
    True.intro⟩

theorem seat93_3291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(-6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1290 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1291 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3290 fit),
    True.intro⟩

theorem seat93_3298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1775 fit),
    True.intro⟩

theorem seat93_3302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_995 fit),
    True.intro⟩

theorem seat93_3305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,13⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1969 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2103 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1952 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3304 fit),
    True.intro⟩

theorem seat93_3316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1020 fit),
    True.intro⟩

theorem seat93_3319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,12⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1297 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1313 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1742 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3318 fit),
    True.intro⟩

theorem seat93_3345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (0,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_3354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_3363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-3,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_3370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3369 fit),
    True.intro⟩

theorem seat93_3382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_3389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-5,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_3397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3396 fit),
    True.intro⟩

theorem seat93_3400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_3403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1126 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3401 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3402 fit),
    True.intro⟩

theorem seat93_3450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_3453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 8 (tr a (0,7)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1174 fit),
    True.intro⟩

theorem seat93_3454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (0,7)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3274 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3290 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1291 fit),
    True.intro⟩

theorem seat93_3472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-2,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_3490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 8 (tr a (-5,9)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3233 fit),
    True.intro⟩

theorem seat93_3535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-7,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_3567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_3570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1396 fit),
    True.intro⟩

theorem seat93_3574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,13⟩) :
    Win n 8 (tr a (-2,7)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3572 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3573 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1403 fit),
    True.intro⟩

theorem seat93_3580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 8 (tr a (-9,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_3595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_3613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_995 fit),
    True.intro⟩

theorem seat93_3614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 8 (tr a (-1,6)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3303 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3304 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1952 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2103 fit),
    True.intro⟩

theorem seat93_3711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-5,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2347 fit),
    True.intro⟩

theorem seat93_3713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-6,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_936 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_953 fit),
    True.intro⟩

theorem seat93_3811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,3)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3810 fit),
    True.intro⟩

theorem seat93_3812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 8 (tr a (-6,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2416 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_3818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3817 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_432 fit),
    True.intro⟩

theorem seat93_3832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-5,2)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2438 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2445 fit),
    True.intro⟩

theorem seat93_3848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 8 (tr a (-7,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3847 fit),
    True.intro⟩

theorem seat93_3852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,3⟩) :
    Win n 8 (tr a (-8,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,1)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3847 fit),
    True.intro⟩

theorem seat93_3857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 8 (tr a (-6,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2500 fit),
    True.intro⟩

theorem seat93_3860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-6,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3859 fit),
    True.intro⟩

theorem seat93_3864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 8 (tr a (-7,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,1)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3863 fit),
    True.intro⟩

theorem seat93_3868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 8 (tr a (-6,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3847 fit),
    True.intro⟩

theorem seat93_3872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 8 (tr a (-3,2)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,2)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3870 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3871 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2527 fit),
    True.intro⟩

theorem seat93_3874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 8 (tr a (-2,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,3)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_206 fit),
    True.intro⟩

theorem seat93_3879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 8 (tr a (-5,1)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2517 fit),
    True.intro⟩

theorem seat93_3881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-6,1)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_432 fit),
    True.intro⟩

theorem seat93_3925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 8 (tr a (-5,1)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2491 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2517 fit),
    True.intro⟩

theorem seat93_3930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 8 (tr a (-7,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_3934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,3⟩) :
    Win n 8 (tr a (-8,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3933 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_3939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 8 (tr a (-6,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3847 fit),
    True.intro⟩

theorem seat93_3940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,3⟩) :
    Win n 8 (tr a (-6,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3859 fit),
    True.intro⟩

theorem seat93_3943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 8 (tr a (-7,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,0)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3942 fit),
    True.intro⟩

theorem seat93_3951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,0)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2553 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3946 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3950 fit),
    True.intro⟩

theorem seat93_3957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 8 (tr a (-4,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3953 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3955 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1708 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3956 fit),
    True.intro⟩

theorem seat93_3958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 8 (tr a (-6,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_3960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 8 (tr a (-6,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_3961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3859 fit),
    True.intro⟩

theorem seat93_3962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 8 (tr a (-5,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2540 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1702 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    True.intro⟩

theorem seat93_3963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2559 fit),
    True.intro⟩

theorem seat93_3970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 8 (tr a (-6,0)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3967 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3969 fit),
    True.intro⟩

theorem seat93_3972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 8 (tr a (-8,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

theorem seat93_3976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 8 (tr a (-7,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2573 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2559 fit),
    True.intro⟩

theorem seat93_3985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,2⟩) :
    Win n 8 (tr a (-6,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3984 fit),
    True.intro⟩

theorem seat93_3987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,2⟩) :
    Win n 8 (tr a (-8,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_4012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 8 (tr a (-7,2)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3984 fit),
    True.intro⟩

theorem seat93_4042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_55 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_56 fit),
    True.intro⟩

theorem seat93_4043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1388 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_91 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1390 fit),
    True.intro⟩

#print axioms seat93_4043

end OMA.S_oeis_a225551.SolUpper93
