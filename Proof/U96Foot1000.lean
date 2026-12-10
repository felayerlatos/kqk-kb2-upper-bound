import U91Graph19
import U91HighGraph10
import U92Plan01
import U92Plan02
import U92Plan03
import U92Plan04
import U92Plan07
import U92Plan08
import U93Rows0800
import U93Rows0802
import U93Rows0900
import U93Rows0902
import U94Feet0900
import U94Finish
import U95Root
import U96Foot0800
import U96Foot0801
import U96Foot0900
import U96Foot0901

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_671 fit),
    True.intro⟩

theorem seat96_944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_945 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_352 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_356 fit),
    True.intro⟩

theorem seat96_949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_929 fit),
    True.intro⟩

theorem seat96_1134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_881 fit),
    True.intro⟩

theorem seat96_512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_465 fit),
    True.intro⟩

theorem seat96_755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3227 fit),
    True.intro⟩

theorem seat96_764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat96_781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_963 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_998 fit),
    True.intro⟩

theorem seat96_999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_449 fit),
    True.intro⟩

theorem seat96_1000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_881 fit),
    True.intro⟩

theorem seat96_925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_926 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_927 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_928 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_541 fit),
    True.intro⟩

theorem seat96_663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_671 fit),
    True.intro⟩

theorem seat96_812 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_813 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_820 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat96_824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat96_826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_556 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    True.intro⟩

theorem seat96_597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_209 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_599 fit),
    True.intro⟩

theorem seat96_601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_278 fit),
    True.intro⟩

theorem seat96_606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_294 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_286 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_287 fit),
    True.intro⟩

theorem seat96_648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_615 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_565 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_287 fit),
    True.intro⟩

theorem seat96_1178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-4,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(-4,0)) (children:=[(-1,1),(-1,2),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1179 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1175 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1184 fit),
    True.intro⟩

theorem seat96_1188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-4,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_542 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1190 fit),
    True.intro⟩

theorem seat96_1191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-4,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat96_1197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (1,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_470 fit),
    True.intro⟩

theorem seat96_1206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-3,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-3,0)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1207 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_61 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1209 fit),
    True.intro⟩

theorem seat96_1214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(1,6)) (t:=(1,0)) (children:=[(-1,1),(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1163 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1169 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1215 fit),
    True.intro⟩

theorem seat96_1217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-2,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    True.intro⟩

theorem seat96_1219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-1,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_470 fit),
    True.intro⟩

theorem seat96_1220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1221 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1223 fit),
    True.intro⟩

theorem seat96_1227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_813 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_820 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat96_1228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat96_1127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_470 fit),
    True.intro⟩

theorem seat96_1128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_109 fit),
    True.intro⟩

theorem seat96_1129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat96_1230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_541 fit),
    True.intro⟩

theorem seat96_793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat96_1235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-3,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-3,0)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1207 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_61 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1209 fit),
    True.intro⟩

theorem seat96_1238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,0)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,0)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1221 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1223 fit),
    True.intro⟩

theorem seat96_349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_449 fit),
    True.intro⟩

theorem seat96_463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_281 fit),
    True.intro⟩

theorem seat96_832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_260 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2815 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_839 fit),
    True.intro⟩

theorem seat96_1080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_541 fit),
    True.intro⟩

theorem seat96_257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_281 fit),
    True.intro⟩

theorem seat96_515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_541 fit),
    True.intro⟩

theorem seat96_675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_109 fit),
    True.intro⟩

theorem seat96_1670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1020 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat96_906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_907 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_355 fit),
    True.intro⟩

theorem seat96_908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_470 fit),
    True.intro⟩

theorem seat96_842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3227 fit),
    True.intro⟩

theorem seat96_844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_859 fit),
    True.intro⟩

theorem seat96_860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat96_862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-5,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_864 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat96_865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat96_866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_661 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat96_871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_864 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat96_873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat96_878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_881 fit),
    True.intro⟩

theorem seat96_916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_917 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1391 fit),
    True.intro⟩

theorem seat96_920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_350 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_449 fit),
    True.intro⟩

theorem seat96_921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_449 fit),
    True.intro⟩

theorem seat96_953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_308 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_310 fit),
    True.intro⟩

theorem seat96_1008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4043 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4044 fit),
    True.intro⟩

theorem seat96_750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_752 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_753 fit),
    True.intro⟩

theorem seat96_1012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat96_1013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat96_1017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_671 fit),
    True.intro⟩

theorem seat96_1019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1020 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat96_680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_684 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_691 fit),
    True.intro⟩

#print axioms seat96_680

end OMA.S_oeis_a225551.SolUpper96
