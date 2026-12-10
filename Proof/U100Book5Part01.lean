import U100Book4Part00
import U100Book5Part00
import U91Graph00
import U91Graph01
import U91Graph02
import U91Graph05
import U91Graph09
import U91Graph12
import U91Graph13
import U91Graph16
import U91Graph18
import U91Graph19
import U91Graph21
import U91Graph22
import U91HighGraph03
import U91HighGraph04
import U91HighGraph05
import U91HighGraph13
import U91HighGraph19
import U91HighGraph22
import U92Plan00
import U92Plan02
import U92Plan03
import U92Plan06
import U92Plan07
import U93Rows0200
import U93Rows0400
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U94Feet0700
import U96Foot0500
import U96Foot0600
import U96Foot0601
import U96Foot0700
import U96Foot0800
import U96Foot0801
import U96Foot0900
import U96Foot1000
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

theorem bookNode100_2783 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(0,4)) (b:=(2,1)) (u:=(-1,7)) (t:=(0,2)) (children:=[(1,0),(3,0),(3,1)])
    room (by decide) (by decide) ⟨(bookNode100_2748 room),⟨(bookNode100_2751 room),⟨(bookNode100_2782 room),True.intro⟩⟩⟩
theorem bookNode100_2788 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (0,4)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>highSeat91_2214 fit))
theorem bookNode100_2789 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,4)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_1966 fit))
theorem bookNode100_2790 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (0,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(0,4)) (b:=(2,1)) (u:=(-2,5)) (t:=(3,4)) (children:=[(1,0),(1,1),(2,0),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_731 room) (by decide : 5≤7)),⟨(bookNode100_2789 room),⟨(bookNode100_732 room),⟨(bookNode100_741 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (0,4)) (tr a (2,3)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(0,4)) (b:=(2,3)) (u:=(-2,5)) (t:=(4,4)) (children:=[(1,2),(1,3),(3,2)])
    room (by decide) (by decide) ⟨(bookNode100_836 room),⟨(bookNode100_832 room),⟨(bookNode100_909 room),True.intro⟩⟩⟩
theorem bookNode100_2792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(0,4)) (b:=(1,2)) (u:=(-2,5)) (t:=(0,4)) (children:=[(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(bookNode100_2788 room),⟨(bookNode100_2790 room),⟨(bookNode100_2791 room),True.intro⟩⟩⟩
theorem bookNode100_2793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,5)) (tr a (3,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-3,5)) (q:=(3,1)) (b:=(-1,0)) (u:=(-2,4)) (t:=(3,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_750 room),⟨(liftBudget (bookNode100_510 room) (by decide : 3≤4)),True.intro⟩⟩
theorem bookNode100_2794 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-3,5)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_823 fit))
theorem bookNode100_2795 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (3,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(3,1)) (b:=(0,0)) (u:=(-3,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2793 room),⟨(liftBudget (bookNode100_2794 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2796 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,3)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(3,3)) (b:=(1,0)) (u:=(-2,6)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2795 room),True.intro⟩
theorem bookNode100_2797 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(3,3)) (b:=(1,2)) (u:=(-2,5)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_599 room),⟨(bookNode100_600 room),⟨(bookNode100_601 room),True.intro⟩⟩⟩
theorem bookNode100_2798 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,3)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1279 fit))
theorem bookNode100_2799 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (4,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(4,4)) (b:=(2,1)) (u:=(-2,6)) (t:=(3,3)) (children:=[(1,0),(1,2),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2796 room),⟨(bookNode100_2797 room),⟨(bookNode100_2798 room),True.intro⟩⟩⟩
theorem bookNode100_2800 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (4,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_348 fit))
theorem bookNode100_2805 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (4,4)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1416 fit))
theorem bookNode100_2806 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (3,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(0,4)) (b:=(3,2)) (u:=(-2,6)) (t:=(4,4)) (children:=[(2,1),(2,3),(3,1)])
    room (by decide) (by decide) ⟨(bookNode100_2799 room),⟨(bookNode100_2800 room),⟨(bookNode100_2805 room),True.intro⟩⟩⟩
theorem bookNode100_2807 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,5)) (q:=(3,2)) (b:=(0,0)) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_136 room),True.intro⟩
theorem bookNode100_2808 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,4,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_724 fit))
theorem bookNode100_2809 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_789 fit))
theorem bookNode100_2810 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(5,4)) (b:=(1,1)) (u:=(-1,5)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2807 room),⟨(bookNode100_2808 room),⟨(bookNode100_2809 room),True.intro⟩⟩⟩
theorem bookNode100_2831 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_53 fit))
theorem bookNode100_2836 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_58 fit))
theorem bookNode100_2838 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_200 fit))
theorem bookNode100_2839 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_795 fit))
theorem bookNode100_2844 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (5,4)) (tr a (3,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_353 fit))
theorem bookNode100_2845 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (5,4)) (tr a (2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(5,4)) (b:=(2,2)) (u:=(-1,5)) (t:=(5,4)) (children:=[(1,1),(1,2),(1,3),(2,3),(3,1),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_2810 room),⟨(bookNode100_2831 room),⟨(bookNode100_2836 room),⟨(bookNode100_2838 room),⟨(bookNode100_2839 room),⟨(bookNode100_2844 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_2847 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (5,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_797 fit))
theorem bookNode100_2856 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (5,4)) (tr a (4,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=4) (m:=false) (c:=⟨-7,3,9⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_802 fit))
theorem bookNode100_2857 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (3,3)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(0,4)) (b:=(3,3)) (u:=(-2,6)) (t:=(5,4)) (children:=[(2,2),(2,3),(4,2)])
    room (by decide) (by decide) ⟨(bookNode100_2845 room),⟨(bookNode100_2847 room),⟨(bookNode100_2856 room),True.intro⟩⟩⟩
theorem bookNode100_2858 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (2,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(0,4)) (b:=(2,3)) (u:=(-2,6)) (t:=(0,4)) (children:=[(1,2),(3,2),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_2792 room),⟨(bookNode100_2806 room),⟨(bookNode100_2857 room),True.intro⟩⟩⟩
theorem bookNode100_2859 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (1,2)) := by
  exact checkedMove91 (k:=17) (w:=(-1,7)) (q:=(-2,6)) (b:=(1,2)) (u:=(-1,7)) (t:=(0,4)) (children:=[(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2747 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2783 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2858 room) (by decide : 10≤17)),True.intro⟩⟩⟩
theorem bookNode100_2860 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,4)) (b:=(-1,1)) (u:=(0,6)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_1121 room),⟨(liftBudget (bookNode100_1131 room) (by decide : 6≤7)),⟨(bookNode100_1182 room),True.intro⟩⟩⟩
theorem bookNode100_2861 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-6,4,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_695 fit))
theorem bookNode100_2862 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_696 fit))
theorem bookNode100_2863 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (-2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(-2,6)) (b:=(-1,2)) (u:=(0,6)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2860 room),⟨(bookNode100_2861 room),⟨(bookNode100_2862 room),True.intro⟩⟩⟩
theorem bookNode100_2864 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,5)) (tr a (-2,6)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_1804 fit))
theorem bookNode100_2865 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,5)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_1671 fit))
theorem bookNode100_2866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (-2,6)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(-2,6)) (b:=(-1,4)) (u:=(1,5)) (t:=(-2,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2864 room),⟨(liftBudget (bookNode100_2865 room) (by decide : 7≤8)),True.intro⟩⟩
theorem bookNode100_2867 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(-2,6)) (b:=(0,2)) (u:=(0,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1285 room) (by decide : 7≤8)),⟨(bookNode100_1286 room),⟨(bookNode100_1287 room),True.intro⟩⟩⟩
theorem bookNode100_2868 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_208 fit))
theorem bookNode100_2869 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(-1,3)) (u:=(0,6)) (t:=(-2,6)) (children:=[(-1,2),(-1,4),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2863 room),⟨(bookNode100_2866 room),⟨(bookNode100_2867 room),⟨(bookNode100_2868 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2870 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,4)) (b:=(-1,2)) (u:=(0,6)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2860 room),⟨(bookNode100_2861 room),⟨(bookNode100_2862 room),True.intro⟩⟩⟩
theorem bookNode100_2888 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-4,6,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1622 fit))
theorem bookNode100_2890 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-1,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1621 fit))
theorem bookNode100_2901 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-1,3)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1628 fit))
theorem bookNode100_2907 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-1,3)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1631 fit))
theorem bookNode100_2908 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,5,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1632 fit))
theorem bookNode100_2915 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_269 fit))
theorem bookNode100_2916 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-1,3)) (tr a (2,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-1,3)) (b:=(2,2)) (u:=(0,6)) (t:=(-1,3)) (children:=[(1,2),(2,1),(3,1),(3,2)])
    room (by decide) (by decide) ⟨(bookNode100_2890 room),⟨(bookNode100_2915 room),⟨(bookNode100_2901 room),⟨(bookNode100_2907 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2917 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,4)) (b:=(1,2)) (u:=(-1,7)) (t:=(-1,3)) (children:=[(0,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_2888 room),⟨(bookNode100_2908 room),⟨(bookNode100_2916 room),True.intro⟩⟩⟩
theorem bookNode100_3003 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-3,5)) (q:=(2,3)) (b:=(0,0)) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2467 room),True.intro⟩
theorem bookNode100_3004 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1193 fit))
theorem bookNode100_3005 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (2,3)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_1201 fit))
theorem bookNode100_3008 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,2)) (b:=(-2,0)) (u:=(-2,3)) (t:=(1,2)) (children:=[(-3,0),(-3,1),(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_684 room),⟨(bookNode100_689 room),⟨(bookNode100_698 room),⟨(bookNode100_699 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3009 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>seat93_1120 fit))
theorem bookNode100_3011 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,4)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_5 fit))
theorem bookNode100_3019 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-3,5)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_62 fit))
theorem bookNode100_3036 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,4)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_998 fit))
theorem bookNode100_3081 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,7,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_463 fit))
theorem bookNode100_3082 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(-2,6)) (b:=(0,3)) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2870 room) (by decide : 9≤10)),⟨(bookNode100_2917 room),⟨(bookNode100_3081 room),True.intro⟩⟩⟩
theorem bookNode100_3083 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(-1,4)) (u:=(-1,6)) (t:=(-2,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2679 room) (by decide : 8≤9)),⟨(bookNode100_2711 room),True.intro⟩⟩
theorem bookNode100_3084 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-1,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-1,5)) (b:=(0,1)) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_775 room),⟨(bookNode100_792 room),⟨(liftBudget (bookNode100_793 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_3087 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_4042 fit))
theorem bookNode100_3088 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_712 fit))
theorem bookNode100_3089 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(2,5)) (b:=(0,1)) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_775 room),⟨(bookNode100_792 room),⟨(liftBudget (bookNode100_793 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_3090 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_640 fit))
theorem bookNode100_3091 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_157 fit))
theorem bookNode100_3092 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(-1,5)) (b:=(1,2)) (u:=(-2,5)) (t:=(2,5)) (children:=[(0,1),(0,2),(1,1),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3089 room),⟨(bookNode100_977 room),⟨(bookNode100_3090 room),⟨(bookNode100_3091 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3093 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (-1,5)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(-1,5)) (b:=(0,2)) (u:=(-2,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3084 room) (by decide : 7≤8)),⟨(bookNode100_3087 room),⟨(bookNode100_3088 room),⟨(bookNode100_3092 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3094 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-1,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-1,5)) (b:=(0,1)) (u:=(-2,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_875 room),⟨(bookNode100_880 room),⟨(liftBudget (bookNode100_883 room) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem bookNode100_3097 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (-1,5)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_7358 fit))
theorem bookNode100_3106 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (-1,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_1295 fit))
theorem bookNode100_3107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (-1,5)) (tr a (1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(-1,5)) (b:=(1,2)) (u:=(-2,4)) (t:=(2,5)) (children:=[(0,1),(0,2),(1,1),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_972 room),⟨(bookNode100_979 room),⟨(bookNode100_973 room),⟨(bookNode100_976 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(-1,5)) (b:=(0,2)) (u:=(-2,4)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3094 room) (by decide : 6≤7)),⟨(bookNode100_3097 room),⟨(bookNode100_3106 room),⟨(bookNode100_3107 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3112 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_820 fit))
theorem bookNode100_3115 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_2103 fit))
theorem bookNode100_3117 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-1,5)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_4043 fit))
theorem bookNode100_3118 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (-1,5)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(-1,5)) (b:=(1,2)) (u:=(-2,5)) (t:=(-1,5)) (children:=[(0,1),(0,2),(0,3),(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3084 room) (by decide : 7≤8)),⟨(bookNode100_3108 room),⟨(bookNode100_3087 room),⟨(bookNode100_3088 room),⟨(bookNode100_3115 room),⟨(bookNode100_3117 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3119 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,5)) (tr a (-1,5)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_4044 fit))
theorem bookNode100_3120 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-2,6)) (tr a (-1,5)) (tr a (1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-2,6)) (q:=(-1,5)) (b:=(1,4)) (u:=(-2,5)) (t:=(-1,5)) (children:=[(0,3),(2,3),(2,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3087 room) (by decide : 8≤9)),⟨(liftBudget (bookNode100_3117 room) (by decide : 8≤9)),⟨(bookNode100_3119 room),True.intro⟩⟩⟩
theorem bookNode100_3121 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (-1,5)) (tr a (0,3)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(-1,5)) (b:=(0,3)) (u:=(-2,6)) (t:=(-1,5)) (children:=[(0,2),(1,2),(1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3093 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_3118 room) (by decide : 9≤10)),⟨(bookNode100_3120 room),True.intro⟩⟩⟩
theorem bookNode100_3122 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,5)) (tr a (0,4)) (tr a (1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-3,5)) (q:=(0,4)) (b:=(1,0)) (u:=(-3,5)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2457 room),True.intro⟩
theorem bookNode100_3123 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-3,5)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,5,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_965 fit))
theorem bookNode100_3127 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_2116 fit))
theorem bookNode100_3128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-3,5)) (tr a (0,4)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-3,5)) (q:=(0,4)) (b:=(2,0)) (u:=(-3,5)) (t:=(0,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3127 room) (by decide : 6≤7)),True.intro⟩
theorem bookNode100_3129 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,5)) (tr a (3,4)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_2115 fit))
theorem bookNode100_3130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-3,5)) (tr a (3,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-3,5)) (q:=(3,4)) (b:=(1,1)) (u:=(-3,5)) (t:=(2,3)) (children:=[(0,0),(0,2),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3003 room),⟨(bookNode100_3004 room),⟨(bookNode100_3005 room),True.intro⟩⟩⟩
theorem bookNode100_3131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-3,5)) (tr a (3,4)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2117 fit))
theorem bookNode100_3132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-3,5)) (tr a (0,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=7) (w:=(-3,5)) (q:=(0,4)) (b:=(2,1)) (u:=(-3,5)) (t:=(3,4)) (children:=[(1,0),(1,1),(2,0),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3129 room) (by decide : 5≤7)),⟨(bookNode100_3130 room),⟨(bookNode100_3131 room),⟨(bookNode100_3019 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3133 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(0,4)) (b:=(1,1)) (u:=(-3,5)) (t:=(0,4)) (children:=[(1,0),(1,2),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3122 room) (by decide : 5≤8)),⟨(bookNode100_3123 room),⟨(bookNode100_3128 room),⟨(bookNode100_3132 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_984 fit))
theorem bookNode100_3165 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (0,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_998 fit))
theorem bookNode100_3166 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(0,4)) (b:=(1,2)) (u:=(-2,6)) (t:=(0,4)) (children:=[(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(bookNode100_3133 room),⟨(bookNode100_3164 room),⟨(bookNode100_3165 room),True.intro⟩⟩⟩
theorem bookNode100_3173 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=10) (d:=3) (m:=false) (c:=⟨-7,4,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_999 fit))
theorem bookNode100_3177 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_519 fit))
theorem bookNode100_3178 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_792 fit))
theorem bookNode100_3182 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,6,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_278 fit))
theorem bookNode100_3183 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_665 fit))
theorem bookNode100_3184 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_793 fit))
theorem bookNode100_3185 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_530 fit))
theorem bookNode100_3190 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,4,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_117 fit))
theorem bookNode100_3191 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_118 fit))
theorem bookNode100_3192 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(5,4)) (b:=(1,1)) (u:=(0,5)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3185 room),⟨(bookNode100_3190 room),⟨(bookNode100_3191 room),True.intro⟩⟩⟩
theorem bookNode100_3193 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_342 fit))
theorem bookNode100_3194 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_279 fit))
theorem bookNode100_3195 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(5,4)) (b:=(1,2)) (u:=(0,5)) (t:=(5,4)) (children:=[(0,1),(0,2),(0,3),(1,1),(1,3),(2,2),(2,3)])
    room (by decide) (by decide) ⟨(bookNode100_3177 room),⟨(bookNode100_3178 room),⟨(bookNode100_3184 room),⟨(bookNode100_3192 room),⟨(bookNode100_3193 room),⟨(bookNode100_3182 room),⟨(bookNode100_3194 room),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem bookNode100_3196 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_345 fit))
theorem bookNode100_3197 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_353 fit))
theorem bookNode100_3203 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1411 fit))
theorem bookNode100_3205 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (3,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>highSeat91_1962 fit))
theorem bookNode100_3206 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (5,4)) (tr a (2,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(5,4)) (b:=(2,2)) (u:=(-1,6)) (t:=(5,4)) (children:=[(1,1),(1,2),(1,3),(2,3),(3,1),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_3183 room),⟨(bookNode100_3195 room),⟨(bookNode100_3196 room),⟨(bookNode100_3197 room),⟨(bookNode100_3203 room),⟨(bookNode100_3205 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3207 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (5,4)) (tr a (2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(5,4)) (b:=(2,2)) (u:=(-1,5)) (t:=(5,4)) (children:=[(1,1),(1,2),(1,3),(2,3),(3,1),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_2810 room),⟨(bookNode100_2831 room),⟨(bookNode100_2836 room),⟨(bookNode100_2838 room),⟨(bookNode100_2839 room),⟨(bookNode100_2844 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3208 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (5,4)) (tr a (2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(5,4)) (b:=(2,3)) (u:=(-1,6)) (t:=(5,4)) (children:=[(1,2),(1,3),(2,2),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_3195 room),⟨(bookNode100_3196 room),⟨(bookNode100_3207 room),⟨(bookNode100_3205 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3220 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (5,4)) (tr a (4,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=4) (m:=false) (c:=⟨-8,4,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1807 fit))
theorem bookNode100_3221 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (3,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(0,4)) (b:=(3,3)) (u:=(-1,7)) (t:=(5,4)) (children:=[(2,2),(2,3),(4,2)])
    room (by decide) (by decide) ⟨(bookNode100_3206 room),⟨(bookNode100_3208 room),⟨(bookNode100_3220 room),True.intro⟩⟩⟩
theorem bookNode100_3222 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (-1,5)) (tr a (2,3)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(-1,5)) (b:=(2,3)) (u:=(-1,7)) (t:=(0,4)) (children:=[(1,2),(3,2),(3,3)])
    room (by decide) (by decide) ⟨(bookNode100_3166 room),⟨(bookNode100_3173 room),⟨(bookNode100_3221 room),True.intro⟩⟩⟩
theorem bookNode100_3223 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-1,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_1008 fit))
theorem bookNode100_3224 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(3,3)) (b:=(-1,0)) (u:=(-2,5)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_774 room),True.intro⟩
theorem bookNode100_3225 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(3,3)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-3,3)) (children:=[(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1584 room),⟨(bookNode100_862 room),True.intro⟩⟩
theorem bookNode100_3226 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (3,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_188 fit))
theorem bookNode100_3227 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (3,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(3,3)) (b:=(-2,2)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-3,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1729 room) (by decide : 4≤5)),⟨(bookNode100_1730 room),⟨(bookNode100_1731 room),True.intro⟩⟩⟩
theorem bookNode100_3228 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,3)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(3,3)) (b:=(-1,1)) (u:=(-1,4)) (t:=(3,3)) (children:=[(-2,0),(-2,1),(-2,2),(-1,0),(-1,2),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3225 room) (by decide : 5≤6)),⟨(bookNode100_3226 room),⟨(bookNode100_3227 room),⟨(liftBudget (bookNode100_464 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_490 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_508 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_491 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem bookNode100_3229 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(3,3)) (b:=(-1,2)) (u:=(-1,4)) (t:=(3,3)) (children:=[(-2,1),(-2,2),(-1,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3226 room),⟨(bookNode100_3227 room),⟨(liftBudget (bookNode100_478 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_508 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_491 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3230 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(3,3)) (b:=(0,1)) (u:=(-2,5)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3224 room) (by decide : 6≤7)),⟨(bookNode100_3228 room),⟨(bookNode100_3229 room),⟨(liftBudget (bookNode100_600 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_733 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_734 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3231 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(3,3)) (b:=(0,2)) (u:=(-2,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3228 room),⟨(bookNode100_3229 room),⟨(liftBudget (bookNode100_599 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_734 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_3232 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1136 fit))
theorem bookNode100_3233 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(3,5)) (b:=(1,2)) (u:=(-1,6)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3230 room),⟨(bookNode100_3231 room),⟨(bookNode100_3232 room),True.intro⟩⟩⟩
theorem bookNode100_3236 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_1692 fit))
theorem bookNode100_3238 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-5,6,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>highSeat91_573 fit))
theorem bookNode100_3239 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_234 fit))
theorem bookNode100_3240 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-1,5)) (tr a (2,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(-1,5)) (b:=(2,3)) (u:=(-1,6)) (t:=(3,5)) (children:=[(1,2),(1,4),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_3233 room),⟨(bookNode100_3238 room),⟨(bookNode100_3239 room),True.intro⟩⟩⟩
theorem bookNode100_3241 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (4,5)) (tr a (2,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(4,5)) (b:=(2,2)) (u:=(-1,6)) (t:=(3,4)) (children:=[(1,1),(1,3),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_742 room),⟨(bookNode100_748 room),⟨(bookNode100_766 room),True.intro⟩⟩⟩
theorem bookNode100_3254 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (4,5)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1271 fit))
theorem bookNode100_3258 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (4,5)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat96_780 fit))
theorem bookNode100_3259 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-1,5)) (tr a (3,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(-1,5)) (b:=(3,3)) (u:=(-1,6)) (t:=(4,5)) (children:=[(2,2),(2,4),(3,2)])
    room (by decide) (by decide) ⟨(bookNode100_3241 room),⟨(bookNode100_3254 room),⟨(bookNode100_3258 room),True.intro⟩⟩⟩
theorem bookNode100_3260 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (5,5)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_361 fit))
theorem bookNode100_3261 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,5,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_628 fit))
theorem bookNode100_3270 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (5,5)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,5,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_90 fit))
theorem bookNode100_3272 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (5,5)) (tr a (3,4)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_91 fit))
theorem bookNode100_3273 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (5,5)) (tr a (2,4)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(5,5)) (b:=(2,4)) (u:=(0,5)) (t:=(5,5)) (children:=[(1,3),(2,3),(3,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3261 room) (by decide : 7≤8)),⟨(bookNode100_3270 room),⟨(liftBudget (bookNode100_3272 room) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem bookNode100_3292 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (5,5)) (tr a (4,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=4) (m:=false) (c:=⟨-5,1,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat92_342 fit))
theorem bookNode100_3293 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-1,5)) (tr a (3,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(-1,5)) (b:=(3,4)) (u:=(-1,6)) (t:=(5,5)) (children:=[(2,3),(2,4),(4,3)])
    room (by decide) (by decide) ⟨(bookNode100_3260 room),⟨(bookNode100_3273 room),⟨(bookNode100_3292 room),True.intro⟩⟩⟩
theorem bookNode100_3294 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (-1,5)) (tr a (2,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(-1,5)) (b:=(2,4)) (u:=(-1,6)) (t:=(-1,5)) (children:=[(1,4),(2,3),(3,3),(3,4)])
    room (by decide) (by decide) ⟨(bookNode100_3223 room),⟨(bookNode100_3240 room),⟨(bookNode100_3259 room),⟨(bookNode100_3293 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3295 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (-2,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(-2,6)) (b:=(1,4)) (u:=(-1,7)) (t:=(-1,5)) (children:=[(0,3),(2,3),(2,4)])
    room (by decide) (by decide) ⟨(bookNode100_3121 room),⟨(bookNode100_3222 room),⟨(bookNode100_3294 room),True.intro⟩⟩⟩
theorem bookNode100_3302 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,7)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_2253 fit))
theorem bookNode100_3310 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,7)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_2252 fit))
theorem bookNode100_3311 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,7)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,7)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_898 room) (by decide : 6≤7)),⟨(bookNode100_885 room),True.intro⟩⟩
theorem bookNode100_3312 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (-3,7)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(-3,7)) (b:=(-2,3)) (u:=(-1,5)) (t:=(-3,7)) (children:=[(-2,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3302 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_3310 room) (by decide : 7≤8)),⟨(bookNode100_3311 room),True.intro⟩⟩⟩
theorem bookNode100_3314 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,1)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_196 fit))
theorem bookNode100_3315 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,7)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,7)) (b:=(-2,3)) (u:=(-1,5)) (t:=(-3,1)) (children:=[(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3314 room),True.intro⟩
theorem bookNode100_3316 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_237 fit))
theorem bookNode100_3317 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_275 fit))
theorem bookNode100_3318 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,7)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,7)) (b:=(0,2)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_898 room) (by decide : 6≤7)),⟨(bookNode100_873 room),⟨(bookNode100_3316 room),⟨(bookNode100_3317 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3329 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,7)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_2194 fit))
theorem bookNode100_3330 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,7)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_447 fit))
theorem bookNode100_3331 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,7)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_2196 fit))
theorem bookNode100_3354 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,7)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,6,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_433 fit))
theorem bookNode100_3355 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,7)) (tr a (0,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,7)) (b:=(0,3)) (u:=(0,5)) (t:=(-3,7)) (children:=[(-1,2),(-1,3),(0,2),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3329 room),⟨(bookNode100_3330 room),⟨(bookNode100_3331 room),⟨(bookNode100_3354 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3356 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (-3,7)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(-3,7)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-3,7)) (children:=[(-2,2),(-2,3),(-1,2),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3302 room) (by decide : 7≤8)),⟨(bookNode100_3315 room),⟨(liftBudget (bookNode100_3310 room) (by decide : 7≤8)),⟨(bookNode100_3318 room),⟨(bookNode100_3355 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3357 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-3,7)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(-3,7)) (b:=(-1,4)) (u:=(-1,6)) (t:=(-2,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2679 room) (by decide : 8≤9)),⟨(bookNode100_2711 room),True.intro⟩⟩
theorem bookNode100_3358 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,6)) (tr a (1,3)) (tr a (-2,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,6)) (q:=(1,3)) (b:=(-2,4)) (u:=(-1,6)) (t:=(-3,7)) (children:=[(-2,3),(-1,3),(-1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3312 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_3356 room) (by decide : 9≤10)),⟨(bookNode100_3357 room),True.intro⟩⟩⟩
theorem bookNode100_3359 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (1,3)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(1,3)) (b:=(-1,4)) (u:=(-1,6)) (t:=(1,3)) (children:=[(-2,4)])
    room (by decide) (by decide) ⟨(bookNode100_3358 room),True.intro⟩
theorem bookNode100_3360 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedMove91 (k:=16) (w:=(-1,7)) (q:=(-2,6)) (b:=(0,5)) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3359 room) (by decide : 12≤16)),True.intro⟩
theorem bookNode100_3361 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-3,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-3,2)) (b:=(-1,1)) (u:=(-1,5)) (t:=(-3,2)) (children:=[(-2,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2484 room) (by decide : 5≤6)),⟨(bookNode100_2485 room),⟨(bookNode100_2486 room),True.intro⟩⟩⟩
theorem bookNode100_3362 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-3,4)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-3,4)) (b:=(-2,0)) (u:=(-1,6)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3361 room),True.intro⟩
theorem bookNode100_3363 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-3,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-3,4)) (b:=(-2,2)) (u:=(0,5)) (t:=(-3,4)) (children:=[(-2,1),(-1,1),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_1589 room),⟨(bookNode100_1605 room),⟨(bookNode100_1624 room),True.intro⟩⟩⟩
theorem bookNode100_3364 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-3,4)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(-3,4)) (b:=(-1,0)) (u:=(-1,6)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_394 room),True.intro⟩
theorem bookNode100_3365 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,6)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_679 fit))
theorem bookNode100_3366 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_680 fit))
theorem bookNode100_3367 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-3,2)) (b:=(0,0)) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2718 room),True.intro⟩
theorem bookNode100_3368 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-4,3,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_339 fit))
theorem bookNode100_3384 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,5,10⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_678 fit))
theorem bookNode100_3385 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-3,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-3,4)) (b:=(-1,1)) (u:=(-1,6)) (t:=(-3,2)) (children:=[(-2,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3366 room) (by decide : 6≤7)),⟨(bookNode100_3367 room),⟨(bookNode100_3384 room),True.intro⟩⟩⟩
theorem bookNode100_3386 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(-2,1)) (u:=(-1,6)) (t:=(-3,4)) (children:=[(-2,0),(-2,2),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3362 room),⟨(bookNode100_3363 room),⟨(liftBudget (bookNode100_3364 room) (by decide : 6≤8)),⟨(bookNode100_3385 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3387 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-3,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_4968 fit))
theorem bookNode100_3388 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-2,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_699 fit))
theorem bookNode100_3389 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-3,3)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-3,3)) (b:=(-2,0)) (u:=(-2,5)) (t:=(-3,3)) (children:=[(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3387 room),⟨(bookNode100_3388 room),True.intro⟩⟩
theorem bookNode100_3390 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_991 fit))
theorem bookNode100_3391 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_992 fit))
theorem bookNode100_3392 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-3,4)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-3,4)) (b:=(-2,1)) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-2,0),(-1,0),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3389 room),⟨(liftBudget (bookNode100_3390 room) (by decide : 6≤7)),⟨(bookNode100_3391 room),True.intro⟩⟩⟩
theorem bookNode100_3398 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_691 fit))
theorem bookNode100_3399 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_689 fit))
theorem bookNode100_3400 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_690 fit))
theorem bookNode100_3401 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_696 fit))
theorem bookNode100_3402 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(-2,2)) (u:=(-1,6)) (t:=(-3,4)) (children:=[(-2,1),(-1,1),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3392 room),⟨(bookNode100_3385 room),⟨(bookNode100_3401 room),True.intro⟩⟩⟩
theorem bookNode100_3403 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,4)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-4,4)) (b:=(-3,0)) (u:=(-2,4)) (t:=(-4,3)) (children:=[(-3,1),(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_1485 room),⟨(bookNode100_1486 room),True.intro⟩⟩
theorem bookNode100_3407 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-3)) (m:=true) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_124 fit))
theorem bookNode100_3408 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,4)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_121 fit))
theorem bookNode100_3416 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-3)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat92_221 fit))
theorem bookNode100_3417 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=5) (w:=(0,5)) (q:=(-4,2)) (b:=(-3,0)) (u:=(-1,4)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_2609 room),True.intro⟩
theorem bookNode100_3418 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(0,5)) (q:=(-4,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2609 room),⟨(bookNode100_1748 room),⟨(bookNode100_2611 room),⟨(bookNode100_2620 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3427 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1031 fit))
theorem bookNode100_3429 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_1902 fit))
theorem bookNode100_3430 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(-2,3)) (u:=(-1,6)) (t:=(-4,4)) (children:=[(-3,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3416 room),⟨(bookNode100_3427 room),⟨(bookNode100_3429 room),True.intro⟩⟩⟩
theorem bookNode100_3431 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,4)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-7,2,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>highSeat91_2219 fit))
theorem bookNode100_3432 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-4,4)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_56 fit))
theorem bookNode100_3433 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,4)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_84 fit))
theorem bookNode100_3435 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,4)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_837 fit))
theorem bookNode100_3436 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(0,5)) (q:=(2,4)) (b:=(-1,2)) (u:=(-1,4)) (t:=(2,4)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1666 room) (by decide : 6≤7)),⟨(bookNode100_1681 room),⟨(liftBudget (bookNode100_818 room) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem bookNode100_3437 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2753 fit))
theorem bookNode100_3438 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(-1,3)) (u:=(0,5)) (t:=(2,4)) (children:=[(-2,2),(-2,3),(-1,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3431 room),⟨(bookNode100_3435 room),⟨(bookNode100_3436 room),⟨(liftBudget (bookNode100_3437 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_3439 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(1,1)) (b:=(-2,0)) (u:=(-1,6)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3365 room),True.intro⟩
theorem bookNode100_3440 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (1,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(1,3)) (b:=(-1,0)) (u:=(-1,6)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3439 room),True.intro⟩
theorem bookNode100_3441 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (-3,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat96_502 fit))
theorem bookNode100_3442 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_997 fit))
theorem bookNode100_3443 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (1,3)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(1,3)) (b:=(-2,1)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-2,0),(-1,0),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3441 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_3442 room) (by decide : 5≤6)),⟨(bookNode100_898 room),True.intro⟩⟩⟩
theorem bookNode100_3444 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (1,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,5)) (q:=(1,3)) (b:=(0,1)) (u:=(-2,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_875 room),⟨(bookNode100_880 room),⟨(liftBudget (bookNode100_883 room) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem bookNode100_3445 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (1,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(1,3)) (b:=(-1,2)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3443 room),⟨(bookNode100_1724 room),⟨(liftBudget (bookNode100_3444 room) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem bookNode100_3446 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (3,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(3,1)) (b:=(-1,0)) (u:=(-1,6)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_394 room),True.intro⟩
theorem bookNode100_3447 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,6)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_994 fit))
theorem bookNode100_3448 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (1,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(1,3)) (b:=(0,0)) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3446 room),⟨(liftBudget (bookNode100_3447 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_3449 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(0,1)) (u:=(-1,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3440 room) (by decide : 7≤8)),⟨(bookNode100_3445 room),⟨(liftBudget (bookNode100_3448 room) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem bookNode100_3450 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(0,3)) (u:=(-1,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1682 room),⟨(bookNode100_1735 room),⟨(liftBudget (bookNode100_1736 room) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem bookNode100_3451 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(2,4)) (b:=(-1,2)) (u:=(-1,6)) (t:=(2,4)) (children:=[(-2,1),(-2,2),(-2,3),(-1,3),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3386 room),⟨(bookNode100_3402 room),⟨(bookNode100_3430 room),⟨(bookNode100_3438 room),⟨(bookNode100_3449 room),⟨(bookNode100_3450 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3452 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-3,4)) (b:=(-2,0)) (u:=(0,5)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3368 room),True.intro⟩
theorem bookNode100_3453 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-3,4)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(0,5)) (q:=(-3,4)) (b:=(-1,0)) (u:=(0,5)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_1586 room),True.intro⟩
theorem bookNode100_3454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,4)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=7) (w:=(0,5)) (q:=(2,4)) (b:=(-2,1)) (u:=(0,5)) (t:=(-3,4)) (children:=[(-2,0),(-2,2),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3452 room),⟨(bookNode100_3398 room),⟨(liftBudget (bookNode100_3453 room) (by decide : 5≤7)),⟨(bookNode100_1605 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3455 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(0,5)) (q:=(2,4)) (b:=(-1,3)) (u:=(0,5)) (t:=(-3,4)) (children:=[(-2,2),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3398 room),⟨(bookNode100_3399 room),⟨(bookNode100_3400 room),True.intro⟩⟩⟩
theorem bookNode100_3456 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(2,4)) (b:=(0,1)) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2664 room),⟨(bookNode100_2665 room),⟨(liftBudget (bookNode100_2666 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_3457 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,4)) (b:=(-1,2)) (u:=(0,5)) (t:=(2,4)) (children:=[(-2,1),(-2,2),(-2,3),(-1,3),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3454 room),⟨(bookNode100_3431 room),⟨(bookNode100_3435 room),⟨(bookNode100_3455 room),⟨(liftBudget (bookNode100_3456 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_3437 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3458 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (2,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(2,4)) (b:=(-1,3)) (u:=(-1,6)) (t:=(2,4)) (children:=[(-2,2),(-2,3),(-1,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3402 room),⟨(bookNode100_3430 room),⟨(bookNode100_3457 room),⟨(bookNode100_3450 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3459 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(1,1)) (b:=(-2,0)) (u:=(-2,6)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2598 room),True.intro⟩
theorem bookNode100_3460 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (1,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(1,3)) (b:=(-1,0)) (u:=(-2,6)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3459 room),True.intro⟩
theorem bookNode100_3461 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (1,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(1,3)) (b:=(-1,2)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3443 room),⟨(bookNode100_1724 room),⟨(liftBudget (bookNode100_3444 room) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem bookNode100_3462 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (1,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(1,3)) (b:=(0,0)) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2527 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_2528 room) (by decide : 5≤7)),True.intro⟩⟩
theorem bookNode100_3463 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (2,4)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(2,4)) (b:=(0,1)) (u:=(-2,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3460 room) (by decide : 7≤8)),⟨(bookNode100_3461 room),⟨(bookNode100_3462 room),True.intro⟩⟩⟩
theorem bookNode100_3464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (2,4)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(2,4)) (b:=(0,3)) (u:=(-1,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1682 room),⟨(bookNode100_1735 room),⟨(liftBudget (bookNode100_1736 room) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem bookNode100_3465 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(2,3)) (b:=(0,0)) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2540 room),True.intro⟩
theorem bookNode100_3466 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(2,3)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-3,3)) (children:=[(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1584 room),⟨(bookNode100_862 room),True.intro⟩⟩
theorem bookNode100_3467 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_216 fit))
theorem bookNode100_3468 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(2,3)) (b:=(-2,2)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-3,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1729 room) (by decide : 4≤5)),⟨(bookNode100_1730 room),⟨(bookNode100_1731 room),True.intro⟩⟩⟩
theorem bookNode100_3469 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1939 fit))
theorem bookNode100_3470 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,3)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(2,3)) (b:=(-1,1)) (u:=(-1,4)) (t:=(2,3)) (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3466 room) (by decide : 5≤6)),⟨(bookNode100_3467 room),⟨(bookNode100_3468 room),⟨(liftBudget (bookNode100_1927 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_1930 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3469 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3471 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(2,3)) (b:=(-1,2)) (u:=(-1,4)) (t:=(2,3)) (children:=[(-2,1),(-2,2),(-1,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3467 room),⟨(bookNode100_3468 room),⟨(liftBudget (bookNode100_1926 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_3469 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩
theorem bookNode100_3472 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_585 fit))
theorem bookNode100_3473 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (2,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(2,3)) (b:=(0,2)) (u:=(-2,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3470 room),⟨(bookNode100_3471 room),⟨(liftBudget (bookNode100_3472 room) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem bookNode100_3474 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (2,3)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(2,3)) (b:=(1,0)) (u:=(-2,6)) (t:=(2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2523 room),True.intro⟩
theorem bookNode100_3475 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (2,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(2,4)) (b:=(1,1)) (u:=(-2,6)) (t:=(2,3)) (children:=[(0,0),(0,2),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3465 room) (by decide : 7≤8)),⟨(bookNode100_3473 room),⟨(bookNode100_3474 room),True.intro⟩⟩⟩
theorem bookNode100_3476 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (2,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(2,4)) (b:=(1,2)) (u:=(-2,6)) (t:=(2,4)) (children:=[(0,1),(0,3),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3463 room),⟨(bookNode100_3464 room),⟨(bookNode100_3475 room),True.intro⟩⟩⟩
theorem bookNode100_3477 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (2,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(2,6)) (b:=(0,3)) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3451 room),⟨(bookNode100_3458 room),⟨(bookNode100_3476 room),True.intro⟩⟩⟩
theorem bookNode100_3478 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-3)) (m:=true) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat96_502 fit))
theorem bookNode100_3479 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_997 fit))
theorem bookNode100_3480 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(-4,3)) (b:=(-2,2)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-3,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1729 room) (by decide : 4≤5)),⟨(bookNode100_1730 room),⟨(bookNode100_1731 room),True.intro⟩⟩⟩
theorem bookNode100_3481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,7)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,7)) (b:=(-3,1)) (u:=(-2,5)) (t:=(-4,3)) (children:=[(-3,0),(-2,0),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3478 room) (by decide : 5≤6)),⟨(bookNode100_3479 room),⟨(bookNode100_3480 room),True.intro⟩⟩⟩
theorem bookNode100_3482 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,5)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,5)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,1),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1546 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩
theorem bookNode100_3483 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,5)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_58 fit))
theorem bookNode100_3484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-4,7)) (tr a (-3,3)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(-4,7)) (b:=(-3,3)) (u:=(-2,5)) (t:=(-4,5)) (children:=[(-3,2),(-2,2)])
    room (by decide) (by decide) ⟨(bookNode100_3482 room),⟨(bookNode100_3483 room),True.intro⟩⟩
theorem bookNode100_3485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,7)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,7)) (b:=(-2,1)) (u:=(-2,5)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_2604 room),⟨(bookNode100_2608 room),⟨(bookNode100_2621 room),True.intro⟩⟩⟩
theorem bookNode100_3486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,7)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-6,1,7⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_2192 fit))
theorem bookNode100_3487 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,7)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-3)) (m:=true) (c:=⟨-4,1,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_2193 fit))
theorem bookNode100_3491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,7)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-5,2,7⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat92_636 fit))
theorem bookNode100_3492 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,7)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) room (by decide) (by decide : 4≤6) (fun _ fit=>seat91_1325 fit))
theorem bookNode100_3493 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,7)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,7)) (b:=(-1,2)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_743 room),⟨(bookNode100_744 room),True.intro⟩⟩
theorem bookNode100_3494 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,7)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,7)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,7)) (children:=[(-3,1),(-3,2),(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3486 room) (by decide : 4≤6)),⟨(bookNode100_3487 room),⟨(liftBudget (bookNode100_3491 room) (by decide : 5≤6)),⟨(bookNode100_3492 room),⟨(bookNode100_3493 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3495 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,3)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1516 room),⟨(bookNode100_1523 room),True.intro⟩⟩
theorem bookNode100_3496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_2760 fit))
theorem bookNode100_3497 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,5,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_2236 fit))
theorem bookNode100_3498 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_236 fit))
theorem bookNode100_3499 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,3)) (b:=(-1,2)) (u:=(-2,4)) (t:=(-4,3)) (children:=[(-2,2),(-1,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3495 room),⟨(liftBudget (bookNode100_3496 room) (by decide : 5≤6)),⟨(bookNode100_3497 room),⟨(bookNode100_3498 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3500 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (-4,7)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(-4,7)) (b:=(-2,3)) (u:=(-2,5)) (t:=(-4,3)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3480 room) (by decide : 6≤7)),⟨(bookNode100_3499 room),True.intro⟩⟩
theorem bookNode100_3501 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,5)) (q:=(1,7)) (b:=(-3,2)) (u:=(-2,5)) (t:=(-4,7)) (children:=[(-3,1),(-3,3),(-2,1),(-2,2),(-2,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3481 room) (by decide : 7≤8)),⟨(bookNode100_3484 room),⟨(liftBudget (bookNode100_3485 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_3494 room) (by decide : 7≤8)),⟨(bookNode100_3500 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3502 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,7)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-4,7)) (b:=(-3,0)) (u:=(-2,4)) (t:=(-4,3)) (children:=[(-3,1),(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_1485 room),⟨(bookNode100_1486 room),True.intro⟩⟩
theorem bookNode100_3503 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,7)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(-4,7)) (b:=(-2,0)) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_749 room),True.intro⟩
theorem bookNode100_3504 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,7)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,7)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1516 room),⟨(bookNode100_1523 room),True.intro⟩⟩
theorem bookNode100_3505 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (1,7)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(1,7)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,7)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3502 room) (by decide : 5≤6)),⟨(bookNode100_3487 room),⟨(liftBudget (bookNode100_3503 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3491 room) (by decide : 5≤6)),⟨(bookNode100_3504 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3506 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (1,7)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(1,7)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,7)) (children:=[(-3,1),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3486 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3491 room) (by decide : 5≤6)),⟨(bookNode100_3504 room),True.intro⟩⟩⟩
theorem bookNode100_3507 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,7)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(1,7)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_3508 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,7)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(1,7)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,7)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_686 room) (by decide : 2≤3)),⟨(bookNode100_687 room),⟨(bookNode100_688 room),True.intro⟩⟩⟩
theorem bookNode100_3509 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (1,7)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-4,1,7⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_234 fit))
theorem bookNode100_3510 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-2,2)) (tr a (1,7)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat92_730 fit))
theorem bookNode100_3511 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,7)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(1,7)) (b:=(-2,0)) (u:=(-2,2)) (t:=(1,7)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3509 room),⟨(liftBudget (bookNode100_3510 room) (by decide : 1≤2)),True.intro⟩⟩
theorem bookNode100_3512 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,7)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1297 fit))
theorem bookNode100_3513 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,7)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1298 fit))
theorem bookNode100_3514 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,7)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,7)) (b:=(-2,1)) (u:=(-2,3)) (t:=(1,7)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3507 room),⟨(bookNode100_3508 room),⟨(liftBudget (bookNode100_3511 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3512 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3513 room) (by decide : 3≤4)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3515 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,7)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,7)) (b:=(-1,1)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_3008 room),⟨(bookNode100_743 room),⟨(bookNode100_3009 room),True.intro⟩⟩⟩
theorem bookNode100_3516 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,7)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,7)) (b:=(-1,2)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_743 room),⟨(bookNode100_744 room),True.intro⟩⟩
theorem bookNode100_3517 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (1,7)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(1,7)) (b:=(-2,2)) (u:=(-2,4)) (t:=(1,7)) (children:=[(-3,1),(-3,2),(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3505 room),⟨(bookNode100_3506 room),⟨(liftBudget (bookNode100_3514 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_3515 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3516 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3518 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-3,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-3,3)) (b:=(0,1)) (u:=(-2,4)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_866 room) (by decide : 5≤6)),⟨(bookNode100_867 room),⟨(bookNode100_868 room),⟨(bookNode100_870 room),⟨(bookNode100_871 room),⟨(bookNode100_872 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3519 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-3,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-3,3)) (b:=(0,2)) (u:=(-2,4)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_867 room),⟨(bookNode100_884 room),⟨(bookNode100_871 room),⟨(bookNode100_872 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3520 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (1,7)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(1,7)) (b:=(-1,2)) (u:=(-2,5)) (t:=(-3,3)) (children:=[(-2,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3387 room) (by decide : 6≤7)),⟨(bookNode100_3518 room),⟨(bookNode100_3519 room),True.intro⟩⟩⟩
theorem bookNode100_3521 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,3)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(-4,3)) (b:=(-3,1)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-3,0),(-2,0),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1686 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_1687 room) (by decide : 4≤5)),⟨(bookNode100_1690 room),True.intro⟩⟩⟩
theorem bookNode100_3522 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat96_231 fit))
theorem bookNode100_3523 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-4,3)) (b:=(0,1)) (u:=(-1,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2654 room),⟨(bookNode100_2655 room),⟨(liftBudget (bookNode100_2657 room) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem bookNode100_3524 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-4,3)) (b:=(0,2)) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1926 room),⟨(bookNode100_1927 room),⟨(bookNode100_1928 room),True.intro⟩⟩⟩
theorem bookNode100_3525 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-4,3)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-4,3)) (b:=(-1,1)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-2,0),(-2,2),(-1,2),(0,0),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1687 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1690 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_1731 room) (by decide : 5≤6)),⟨(bookNode100_3522 room),⟨(bookNode100_3523 room),⟨(bookNode100_3524 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3526 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (1,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(1,3)) (b:=(-2,2)) (u:=(-2,5)) (t:=(-4,3)) (children:=[(-3,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3521 room) (by decide : 6≤7)),⟨(bookNode100_3525 room),⟨(bookNode100_3499 room),True.intro⟩⟩⟩
theorem bookNode100_3527 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (1,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(1,3)) (b:=(-1,2)) (u:=(-1,4)) (t:=(1,3)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_1728 room),⟨(bookNode100_1732 room),⟨(liftBudget (bookNode100_1733 room) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem bookNode100_3528 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-2,5)) (q:=(1,7)) (b:=(-1,3)) (u:=(-2,5)) (t:=(1,3)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3526 room),⟨(liftBudget (bookNode100_3527 room) (by decide : 7≤8)),True.intro⟩⟩
theorem bookNode100_3529 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (1,7)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(1,7)) (b:=(-2,3)) (u:=(-2,5)) (t:=(1,7)) (children:=[(-3,2),(-2,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3501 room),⟨(liftBudget (bookNode100_3517 room) (by decide : 8≤9)),⟨(liftBudget (bookNode100_3520 room) (by decide : 8≤9)),⟨(bookNode100_3528 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3530 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(1,4)) (b:=(-2,2)) (u:=(-1,6)) (t:=(-3,4)) (children:=[(-2,1),(-1,1),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3392 room),⟨(bookNode100_3385 room),⟨(bookNode100_3401 room),True.intro⟩⟩⟩
theorem bookNode100_3531 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-2)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_2815 fit))
theorem bookNode100_3532 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,4)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(1,4)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,4)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_805 room) (by decide : 2≤3)),⟨(bookNode100_806 room),⟨(bookNode100_807 room),True.intro⟩⟩⟩
theorem bookNode100_3533 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,4)) (b:=(-2,0)) (u:=(-2,3)) (t:=(1,4)) (children:=[(-3,1),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3532 room),⟨(liftBudget (bookNode100_3036 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3011 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3534 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-3,0)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_49 fit))
theorem bookNode100_3535 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,4)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-3,0)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3534 room),True.intro⟩
theorem bookNode100_3536 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_179 fit))
theorem bookNode100_3537 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,4,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>highSeat91_1393 fit))
theorem bookNode100_3538 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_181 fit))
theorem bookNode100_3539 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (1,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(1,4)) (b:=(-1,1)) (u:=(-2,4)) (t:=(1,4)) (children:=[(-2,0),(-2,2),(-1,0),(0,0),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3533 room) (by decide : 5≤6)),⟨(bookNode100_3535 room),⟨(liftBudget (bookNode100_3536 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_3537 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_644 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3538 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3540 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-2,1)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat94_9 fit))

#print axioms bookNode100_3540
end OMA.S_oeis_a225551.SolUpper100
