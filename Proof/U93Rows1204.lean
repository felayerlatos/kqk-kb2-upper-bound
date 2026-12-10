import U92Receivers
import U93Rows0900
import U93Rows0902
import U93Rows0903
import U93Rows0904
import U93Rows1000
import U93Rows1003
import U93Rows1004
import U93Rows1005
import U93Rows1100
import U93Rows1102
import U93Rows1104
import U93Rows1105

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,8⟩) :
    Win n 12 (tr a (-11,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6849 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6852 fit),
    True.intro⟩

theorem seat93_6864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 12 (tr a (-10,6)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6208 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6215 fit),
    True.intro⟩

theorem seat93_6866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-10,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6317 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6325 fit),
    True.intro⟩

theorem seat93_6869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 12 (tr a (-11,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6868 fit),
    True.intro⟩

theorem seat93_6876 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6142 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6875 fit),
    True.intro⟩

theorem seat93_6878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-9,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6317 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6325 fit),
    True.intro⟩

theorem seat93_6879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,3)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4484 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4485 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4486 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4487 fit),
    True.intro⟩

theorem seat93_6884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6880 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6883 fit),
    True.intro⟩

theorem seat93_6891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6883 fit),
    True.intro⟩

theorem seat93_6900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-9,5)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6191 fit),
    True.intro⟩

theorem seat93_6901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,8⟩) :
    Win n 12 (tr a (-11,5)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6371 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6378 fit),
    True.intro⟩

theorem seat93_6904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,5⟩) :
    Win n 12 (tr a (-12,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,4)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6351 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6378 fit),
    True.intro⟩

theorem seat93_6911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-9,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6352 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6360 fit),
    True.intro⟩

theorem seat93_6912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 12 (tr a (-10,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6880 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6883 fit),
    True.intro⟩

theorem seat93_6974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-8,1)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6970 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6973 fit),
    True.intro⟩

theorem seat93_6981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 12 (tr a (-10,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6568 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6977 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6980 fit),
    True.intro⟩

theorem seat93_6985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 12 (tr a (-7,0)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4470 fit),
    True.intro⟩

theorem seat93_6986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,0)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4473 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4533 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4534 fit),
    True.intro⟩

theorem seat93_6989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 12 (tr a (-8,0)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-7,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4456 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4470 fit),
    True.intro⟩

theorem seat93_6990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 12 (tr a (-9,0)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4472 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4474 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4470 fit),
    True.intro⟩

theorem seat93_7008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,3)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4007 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4014 fit),
    True.intro⟩

theorem seat93_7010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 12 (tr a (-10,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6448 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6452 fit),
    True.intro⟩

theorem seat93_7011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,2)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6469 fit),
    True.intro⟩

theorem seat93_7012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,2)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6970 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6973 fit),
    True.intro⟩

theorem seat93_7021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7020 fit),
    True.intro⟩

theorem seat93_7028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7019 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7020 fit),
    True.intro⟩

theorem seat93_7044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-9,1)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6533 fit),
    True.intro⟩

theorem seat93_7046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 12 (tr a (-10,1)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7020 fit),
    True.intro⟩

theorem seat93_7060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 12 (tr a (-9,2)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6469 fit),
    True.intro⟩

theorem seat93_7071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 12 (tr a (-11,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7070 fit),
    True.intro⟩

theorem seat93_7075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,3⟩) :
    Win n 12 (tr a (-12,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,1)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7074 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7070 fit),
    True.intro⟩

theorem seat93_7080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 12 (tr a (-10,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,2)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6505 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6517 fit),
    True.intro⟩

theorem seat93_7083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,3⟩) :
    Win n 12 (tr a (-10,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7082 fit),
    True.intro⟩

theorem seat93_7087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 12 (tr a (-11,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,1)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7086 fit),
    True.intro⟩

theorem seat93_7092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,1)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7090 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7091 fit),
    True.intro⟩

theorem seat93_7094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 12 (tr a (-10,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7070 fit),
    True.intro⟩

theorem seat93_7095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,0)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7082 fit),
    True.intro⟩

theorem seat93_7096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,4⟩) :
    Win n 12 (tr a (-9,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-8,0)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6552 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6556 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6557 fit),
    True.intro⟩

theorem seat93_7097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6570 fit),
    True.intro⟩

theorem seat93_7104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,2⟩) :
    Win n 12 (tr a (-10,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7103 fit),
    True.intro⟩

theorem seat93_7106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,2⟩) :
    Win n 12 (tr a (-12,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-12,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7105 fit),
    True.intro⟩

theorem seat93_7110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,4⟩) :
    Win n 12 (tr a (-11,0)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6584 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6566 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6570 fit),
    True.intro⟩

theorem seat93_7140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 12 (tr a (-9,1)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6533 fit),
    True.intro⟩

theorem seat93_7145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 12 (tr a (-11,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7142 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7144 fit),
    True.intro⟩

theorem seat93_7149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,3⟩) :
    Win n 12 (tr a (-12,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7144 fit),
    True.intro⟩

theorem seat93_7154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 12 (tr a (-10,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7070 fit),
    True.intro⟩

theorem seat93_7155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,3⟩) :
    Win n 12 (tr a (-10,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7082 fit),
    True.intro⟩

theorem seat93_7158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,3⟩) :
    Win n 12 (tr a (-11,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=11) (u:=(-11,0)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7157 fit),
    True.intro⟩

theorem seat93_7162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 12 (tr a (-10,0)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7142 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7144 fit),
    True.intro⟩

theorem seat93_7165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 12 (tr a (-9,0)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-9,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7082 fit),
    True.intro⟩

theorem seat93_7167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,5⟩) :
    Win n 12 (tr a (-10,0)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-10,0)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6570 fit),
    True.intro⟩

theorem seat93_7186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7185 fit),
    True.intro⟩

theorem seat93_7187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-3,5)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_17 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_91 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_25 fit),
    True.intro⟩

theorem seat93_7201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 12 (tr a (-4,6)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_75 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_357 fit),
    True.intro⟩

theorem seat93_7374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 12 (tr a (-4,5)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_44 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_119 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_64 fit),
    True.intro⟩

theorem seat93_7408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_95 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_136 fit),
    True.intro⟩

theorem seat93_7412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1040 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7409 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7411 fit),
    True.intro⟩

theorem seat93_7413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,6)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_74 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_95 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_136 fit),
    True.intro⟩

#print axioms seat93_7413

end OMA.S_oeis_a225551.SolUpper93
