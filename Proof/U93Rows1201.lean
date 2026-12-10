import U92Receivers
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U93Rows1002
import U93Rows1100
import U93Rows1101
import U93Rows1102

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1889 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1887 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1899 fit),
    True.intro⟩

theorem seat93_2779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-5,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_2802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2748 fit),
    True.intro⟩

theorem seat93_2803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_2821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2820 fit),
    True.intro⟩

theorem seat93_2822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_2826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_2831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_2840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_2916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_247 fit),
    True.intro⟩

theorem seat93_2920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 12 (tr a (-1,7)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_231 fit),
    True.intro⟩

theorem seat93_2964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2963 fit),
    True.intro⟩

theorem seat93_2981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_2995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,10⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2994 fit),
    True.intro⟩

theorem seat93_2996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    True.intro⟩

theorem seat93_2998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    True.intro⟩

theorem seat93_3016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3002 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2253 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3011 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3015 fit),
    True.intro⟩

theorem seat93_3017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3015 fit),
    True.intro⟩

theorem seat93_3019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1578 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1579 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3015 fit),
    True.intro⟩

theorem seat93_3020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_3027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3026 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1155 fit),
    True.intro⟩

theorem seat93_3028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_3040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2963 fit),
    True.intro⟩

theorem seat93_3048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3045 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3047 fit),
    True.intro⟩

theorem seat93_3065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3057 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3064 fit),
    True.intro⟩

theorem seat93_3075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (0,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3074 fit),
    True.intro⟩

theorem seat93_3084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3079 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2256 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3083 fit),
    True.intro⟩

theorem seat93_3098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3097 fit),
    True.intro⟩

theorem seat93_3099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3074 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    True.intro⟩

theorem seat93_3103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3045 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3047 fit),
    True.intro⟩

theorem seat93_3106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1687 fit),
    True.intro⟩

theorem seat93_3107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_3108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2807 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2820 fit),
    True.intro⟩

theorem seat93_3124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3123 fit),
    True.intro⟩

theorem seat93_3125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (-1,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3074 fit),
    True.intro⟩

theorem seat93_3130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3073 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3074 fit),
    True.intro⟩

theorem seat93_3133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3131 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3132 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    True.intro⟩

theorem seat93_3138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3136 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3134 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3137 fit),
    True.intro⟩

theorem seat93_3142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1603 fit),
    True.intro⟩

theorem seat93_3143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2773 fit),
    True.intro⟩

theorem seat93_3189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3188 fit),
    True.intro⟩

theorem seat93_3192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    True.intro⟩

theorem seat93_3195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2809 fit),
    True.intro⟩

theorem seat93_3196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_3201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3197 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3200 fit),
    True.intro⟩

theorem seat93_3205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1707 fit),
    True.intro⟩

theorem seat93_3206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_3243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-4,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3242 fit),
    True.intro⟩

theorem seat93_3312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3311 fit),
    True.intro⟩

theorem seat93_3326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-2,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3325 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1706 fit),
    True.intro⟩

theorem seat93_3327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-4,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1707 fit),
    True.intro⟩

theorem seat93_3329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3325 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1706 fit),
    True.intro⟩

theorem seat93_3330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_3332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 12 (tr a (-5,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1205 fit),
    True.intro⟩

theorem seat93_3353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-1,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3344 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3350 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3352 fit),
    True.intro⟩

theorem seat93_3359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (-1,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3358 fit),
    True.intro⟩

theorem seat93_3366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-3,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3360 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3365 fit),
    True.intro⟩

theorem seat93_3368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 12 (tr a (0,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3356 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3357 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3358 fit),
    True.intro⟩

theorem seat93_3375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (0,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3373 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1600 fit),
    True.intro⟩

theorem seat93_3376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1687 fit),
    True.intro⟩

theorem seat93_3378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-3,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3360 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3365 fit),
    True.intro⟩

theorem seat93_3379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-3,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3311 fit),
    True.intro⟩

theorem seat93_3392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 12 (tr a (-5,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3380 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3387 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3391 fit),
    True.intro⟩

theorem seat93_3412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1685 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1686 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3411 fit),
    True.intro⟩

theorem seat93_3413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1224 fit),
    True.intro⟩

theorem seat93_3415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_3417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1862 fit),
    True.intro⟩

theorem seat93_3423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3418 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3422 fit),
    True.intro⟩

theorem seat93_3431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3418 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3422 fit),
    True.intro⟩

theorem seat93_3441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1812 fit),
    True.intro⟩

theorem seat93_3442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-6,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1812 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1813 fit),
    True.intro⟩

theorem seat93_3449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1914 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1917 fit),
    True.intro⟩

theorem seat93_3464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 12 (tr a (-5,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3463 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    True.intro⟩

theorem seat93_3482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3479 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3481 fit),
    True.intro⟩

theorem seat93_3486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-3,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3484 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3485 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1914 fit),
    True.intro⟩

theorem seat93_3493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3492 fit),
    True.intro⟩

theorem seat93_3494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 12 (tr a (-5,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1914 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1917 fit),
    True.intro⟩

theorem seat93_3496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3484 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3485 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1914 fit),
    True.intro⟩

theorem seat93_3497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1139 fit),
    True.intro⟩

theorem seat93_3503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3231 fit),
    True.intro⟩

theorem seat93_3505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 12 (tr a (-4,9)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3502 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3231 fit),
    True.intro⟩

theorem seat93_3508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 12 (tr a (-6,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1324 fit),
    True.intro⟩

theorem seat93_3511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_3519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 12 (tr a (-7,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3518 fit),
    True.intro⟩

theorem seat93_3527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 12 (tr a (-5,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3380 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3387 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3391 fit),
    True.intro⟩

theorem seat93_3528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-5,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3418 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3422 fit),
    True.intro⟩

theorem seat93_3538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-7,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3529 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3537 fit),
    True.intro⟩

theorem seat93_3542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-5,9)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2057 fit),
    True.intro⟩

theorem seat93_3546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_3551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_3552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 12 (tr a (-6,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3463 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    True.intro⟩

theorem seat93_3553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,12⟩) :
    Win n 12 (tr a (-8,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-7,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2192 fit),
    True.intro⟩

theorem seat93_3563 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-7,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3529 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3537 fit),
    True.intro⟩

theorem seat93_3564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-7,10)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3545 fit),
    True.intro⟩

theorem seat93_3583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 12 (tr a (-9,10)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-9,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3565 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3582 fit),
    True.intro⟩

theorem seat93_3587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,13⟩) :
    Win n 12 (tr a (-3,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1812 fit),
    True.intro⟩

theorem seat93_3588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 12 (tr a (-3,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1252 fit),
    True.intro⟩

theorem seat93_3619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 12 (tr a (-8,9)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,9)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3617 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3618 fit),
    True.intro⟩

theorem seat93_3621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,13⟩) :
    Win n 12 (tr a (-9,9)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,9)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2168 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2178 fit),
    True.intro⟩

theorem seat93_3623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,12⟩) :
    Win n 12 (tr a (-8,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2684 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2692 fit),
    True.intro⟩

theorem seat93_3631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,10⟩) :
    Win n 12 (tr a (-10,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3624 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3630 fit),
    True.intro⟩

theorem seat93_3701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-5,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_774 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_788 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_816 fit),
    True.intro⟩

theorem seat93_3706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-7,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_975 fit),
    True.intro⟩

theorem seat93_3717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 12 (tr a (-9,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3707 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3716 fit),
    True.intro⟩

theorem seat93_3736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 12 (tr a (-4,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat93_3750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-7,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2144 fit),
    True.intro⟩

theorem seat93_3753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,10⟩) :
    Win n 12 (tr a (-9,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2706 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3752 fit),
    True.intro⟩

theorem seat93_3760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 12 (tr a (-7,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2120 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2144 fit),
    True.intro⟩

theorem seat93_3765 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-8,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2401 fit),
    True.intro⟩

theorem seat93_3768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,8⟩) :
    Win n 12 (tr a (-9,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3707 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3767 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2401 fit),
    True.intro⟩

theorem seat93_3826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 12 (tr a (-5,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3825 fit),
    True.intro⟩

theorem seat93_3827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,6⟩) :
    Win n 12 (tr a (-7,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_3856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-7,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_3885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3866 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3883 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3884 fit),
    True.intro⟩

theorem seat93_3904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-7,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3903 fit),
    True.intro⟩

theorem seat93_3912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3910 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3911 fit),
    True.intro⟩

theorem seat93_3915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-5,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3825 fit),
    True.intro⟩

theorem seat93_3919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,6⟩) :
    Win n 12 (tr a (-7,3)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2577 fit),
    True.intro⟩

theorem seat93_3980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-8,2)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3937 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3979 fit),
    True.intro⟩

theorem seat93_3991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,2)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,1)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3988 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3990 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3979 fit),
    True.intro⟩

theorem seat93_4004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-8,4)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,4)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4003 fit),
    True.intro⟩

theorem seat93_4015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 12 (tr a (-10,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4007 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4014 fit),
    True.intro⟩

theorem seat93_4048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4046 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4047 fit),
    True.intro⟩

theorem seat93_4049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_4271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 12 (tr a (-7,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_975 fit),
    True.intro⟩

theorem seat93_4276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-8,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3903 fit),
    True.intro⟩

theorem seat93_4279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4277 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4278 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3903 fit),
    True.intro⟩

theorem seat93_4294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 12 (tr a (-5,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-5,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_454 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_69 fit),
    True.intro⟩

theorem seat93_4310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 12 (tr a (-3,5)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_4345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-7,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3903 fit),
    True.intro⟩

#print axioms seat93_4345

end OMA.S_oeis_a225551.SolUpper93
