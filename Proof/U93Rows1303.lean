import U92Receivers
import U93Rows1002
import U93Rows1003
import U93Rows1004
import U93Rows1005
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1104
import U93Rows1105
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1203
import U93Rows1204

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-9,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-8,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5871 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5884 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5887 fit),
    True.intro⟩

theorem seat93_5895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-10,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5824 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5889 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5894 fit),
    True.intro⟩

theorem seat93_5897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 13 (tr a (-11,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3621 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5887 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5896 fit),
    True.intro⟩

theorem seat93_5926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 13 (tr a (-11,10)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,10)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5899 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5925 fit),
    True.intro⟩

theorem seat93_5939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,12⟩) :
    Win n 13 (tr a (-12,10)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,9)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_5927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5936 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5938 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5896 fit),
    True.intro⟩

theorem seat93_5999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (-2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    True.intro⟩

theorem seat93_6016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5059 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6014 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6015 fit),
    True.intro⟩

theorem seat93_6017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6014 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6015 fit),
    True.intro⟩

theorem seat93_6019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6014 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6015 fit),
    True.intro⟩

theorem seat93_6022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6021 fit),
    True.intro⟩

theorem seat93_6102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,11⟩) :
    Win n 13 (tr a (-8,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3753 fit),
    True.intro⟩

theorem seat93_6121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,11⟩) :
    Win n 13 (tr a (-9,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6104 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6120 fit),
    True.intro⟩

theorem seat93_6131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-9,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_6176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,11⟩) :
    Win n 13 (tr a (-10,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6170 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6175 fit),
    True.intro⟩

theorem seat93_6198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-12,7)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6192 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6197 fit),
    True.intro⟩

theorem seat93_6217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 13 (tr a (-9,6)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6216 fit),
    True.intro⟩

theorem seat93_6233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-11,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6232 fit),
    True.intro⟩

theorem seat93_6243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,10⟩) :
    Win n 13 (tr a (-11,6)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6242 fit),
    True.intro⟩

theorem seat93_6248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,8⟩) :
    Win n 13 (tr a (-12,6)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,5)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6244 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6245 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6232 fit),
    True.intro⟩

theorem seat93_6315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-9,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6306 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6314 fit),
    True.intro⟩

theorem seat93_6327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 13 (tr a (-9,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_6333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-10,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6232 fit),
    True.intro⟩

theorem seat93_6367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,5⟩) :
    Win n 13 (tr a (-12,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6366 fit),
    True.intro⟩

theorem seat93_6370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 13 (tr a (-9,4)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4002 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4015 fit),
    True.intro⟩

theorem seat93_6404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6380 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6403 fit),
    True.intro⟩

theorem seat93_6414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 13 (tr a (-11,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6413 fit),
    True.intro⟩

theorem seat93_6419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 13 (tr a (-12,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6416 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6418 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6403 fit),
    True.intro⟩

theorem seat93_6425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-10,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6232 fit),
    True.intro⟩

theorem seat93_6433 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,7⟩) :
    Win n 13 (tr a (-11,5)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6426 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6432 fit),
    True.intro⟩

theorem seat93_6454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-11,5)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6434 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6453 fit),
    True.intro⟩

theorem seat93_6458 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,1,5⟩) :
    Win n 13 (tr a (-13,5)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6453 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6457 fit),
    True.intro⟩

theorem seat93_6475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,4⟩) :
    Win n 13 (tr a (-12,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6470 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6474 fit),
    True.intro⟩

theorem seat93_6479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 13 (tr a (-9,2)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4535 fit),
    True.intro⟩

theorem seat93_6501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 13 (tr a (-11,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6413 fit),
    True.intro⟩

theorem seat93_6519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,4)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,3)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6502 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6504 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6518 fit),
    True.intro⟩

theorem seat93_6523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,1,4⟩) :
    Win n 13 (tr a (-13,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6520 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6522 fit),
    True.intro⟩

theorem seat93_6525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6380 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6403 fit),
    True.intro⟩

theorem seat93_6540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,3⟩) :
    Win n 13 (tr a (-12,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6521 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6534 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6539 fit),
    True.intro⟩

theorem seat93_6545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 13 (tr a (-9,2)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6544 fit),
    True.intro⟩

theorem seat93_6572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,2)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6547 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6558 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6571 fit),
    True.intro⟩

theorem seat93_6581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6574 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6580 fit),
    True.intro⟩

theorem seat93_6586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 13 (tr a (-12,2)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6583 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6585 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6571 fit),
    True.intro⟩

theorem seat93_6597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 13 (tr a (-11,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6596 fit),
    True.intro⟩

theorem seat93_6599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,5⟩) :
    Win n 13 (tr a (-12,3)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6520 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6522 fit),
    True.intro⟩

theorem seat93_6613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_6614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_6615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 13 (tr a (-2,7)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_218 fit),
    True.intro⟩

theorem seat93_6658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 13 (tr a (-4,6)) (tr a (-5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_6783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,12⟩) :
    Win n 13 (tr a (-8,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2193 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2666 fit),
    True.intro⟩

theorem seat93_6785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,12⟩) :
    Win n 13 (tr a (-9,8)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3622 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3631 fit),
    True.intro⟩

theorem seat93_6788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 13 (tr a (-9,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3705 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3717 fit),
    True.intro⟩

theorem seat93_6822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-8,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_6831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-8,5)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_6845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 13 (tr a (-9,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6216 fit),
    True.intro⟩

theorem seat93_6848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-9,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_6861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 13 (tr a (-10,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6858 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6859 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6860 fit),
    True.intro⟩

theorem seat93_6870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-12,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6865 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6866 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6869 fit),
    True.intro⟩

theorem seat93_6877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-9,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6306 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6314 fit),
    True.intro⟩

theorem seat93_6885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-11,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6884 fit),
    True.intro⟩

theorem seat93_6887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,7⟩) :
    Win n 13 (tr a (-11,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6426 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6432 fit),
    True.intro⟩

theorem seat93_6892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 13 (tr a (-12,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6888 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6889 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6884 fit),
    True.intro⟩

theorem seat93_6897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 13 (tr a (-10,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6858 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6859 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6860 fit),
    True.intro⟩

theorem seat93_6898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,10⟩) :
    Win n 13 (tr a (-11,6)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6242 fit),
    True.intro⟩

theorem seat93_6902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-11,6)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6899 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6900 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6901 fit),
    True.intro⟩

theorem seat93_6905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,1,8⟩) :
    Win n 13 (tr a (-13,6)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6903 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6901 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6904 fit),
    True.intro⟩

theorem seat93_6955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 13 (tr a (-7,3)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-7,3)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6953 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6954 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4363 fit),
    True.intro⟩

theorem seat93_6966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 13 (tr a (-8,1)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4535 fit),
    True.intro⟩

theorem seat93_6975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 13 (tr a (-8,1)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4535 fit),
    True.intro⟩

theorem seat93_6982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 13 (tr a (-9,1)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6972 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6981 fit),
    True.intro⟩

theorem seat93_6987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 13 (tr a (-8,0)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6984 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6986 fit),
    True.intro⟩

theorem seat93_6991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,0)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,0)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6988 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6990 fit),
    True.intro⟩

theorem seat93_7005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-10,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6884 fit),
    True.intro⟩

theorem seat93_7009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 13 (tr a (-9,3)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4486 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4499 fit),
    True.intro⟩

theorem seat93_7022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7011 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7021 fit),
    True.intro⟩

theorem seat93_7024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6596 fit),
    True.intro⟩

theorem seat93_7029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 13 (tr a (-12,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,2)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7028 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7021 fit),
    True.intro⟩

theorem seat93_7038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-10,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6884 fit),
    True.intro⟩

theorem seat93_7042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 13 (tr a (-9,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6387 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6544 fit),
    True.intro⟩

theorem seat93_7045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 13 (tr a (-9,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6984 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6986 fit),
    True.intro⟩

theorem seat93_7058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 13 (tr a (-11,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6596 fit),
    True.intro⟩

theorem seat93_7072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 13 (tr a (-11,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,2)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7059 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7060 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7071 fit),
    True.intro⟩

theorem seat93_7076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,1,3⟩) :
    Win n 13 (tr a (-13,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7071 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7075 fit),
    True.intro⟩

theorem seat93_7078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7011 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7021 fit),
    True.intro⟩

theorem seat93_7088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,3⟩) :
    Win n 13 (tr a (-12,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7074 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7087 fit),
    True.intro⟩

theorem seat93_7093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 13 (tr a (-9,1)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,1)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6972 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6981 fit),
    True.intro⟩

theorem seat93_7098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7097 fit),
    True.intro⟩

theorem seat93_7107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,4⟩) :
    Win n 13 (tr a (-11,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7106 fit),
    True.intro⟩

theorem seat93_7111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,4⟩) :
    Win n 13 (tr a (-12,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7108 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7110 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7097 fit),
    True.intro⟩

theorem seat93_7115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 13 (tr a (-11,2)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6574 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6580 fit),
    True.intro⟩

theorem seat93_7117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,5⟩) :
    Win n 13 (tr a (-12,2)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7071 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7075 fit),
    True.intro⟩

theorem seat93_7137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 13 (tr a (-10,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-10,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7011 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7012 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7021 fit),
    True.intro⟩

theorem seat93_7138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 13 (tr a (-11,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6574 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6580 fit),
    True.intro⟩

theorem seat93_7146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 13 (tr a (-11,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-10,1)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7145 fit),
    True.intro⟩

theorem seat93_7150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,1,3⟩) :
    Win n 13 (tr a (-13,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-12,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7149 fit),
    True.intro⟩

theorem seat93_7159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,3⟩) :
    Win n 13 (tr a (-12,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7148 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7155 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7158 fit),
    True.intro⟩

theorem seat93_7163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 13 (tr a (-9,0)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6556 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7162 fit),
    True.intro⟩

theorem seat93_7166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 13 (tr a (-9,0)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6984 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6986 fit),
    True.intro⟩

theorem seat93_7188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 13 (tr a (-2,5)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7187 fit),
    True.intro⟩

theorem seat93_7202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 13 (tr a (-4,6)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_7207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_7213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (-2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_113 fit),
    True.intro⟩

theorem seat93_7375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 13 (tr a (-4,5)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_192 fit),
    True.intro⟩

theorem seat93_7414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 13 (tr a (-5,6)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_192 fit),
    True.intro⟩

#print axioms seat93_7414

end OMA.S_oeis_a225551.SolUpper93
