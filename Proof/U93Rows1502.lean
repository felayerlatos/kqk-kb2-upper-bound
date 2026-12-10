import U92Receivers
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1203
import U93Rows1204
import U93Rows1300
import U93Rows1301
import U93Rows1303
import U93Rows1400
import U93Rows1401
import U93Rows1402
import U93Rows1403

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-8,11)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-8,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5785 fit),
    True.intro⟩

theorem seat93_5795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-8,11)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-7,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5722 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5742 fit),
    True.intro⟩

theorem seat93_5835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-10,11)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-10,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5796 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5834 fit),
    True.intro⟩

theorem seat93_5839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,15⟩) :
    Win n 15 (tr a (-4,9)) (tr a (5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1938 fit),
    True.intro⟩

theorem seat93_5840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 15 (tr a (-4,9)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2278 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2284 fit),
    True.intro⟩

theorem seat93_5845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-7,10)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-7,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5722 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5742 fit),
    True.intro⟩

theorem seat93_5849 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-7,10)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-6,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2089 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2147 fit),
    True.intro⟩

theorem seat93_5854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 15 (tr a (-8,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-8,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5741 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5853 fit),
    True.intro⟩

theorem seat93_5855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 15 (tr a (-9,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2089 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2210 fit),
    True.intro⟩

theorem seat93_5857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-10,11)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-10,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5796 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5834 fit),
    True.intro⟩

theorem seat93_5868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-10,11)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5858 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5865 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5867 fit),
    True.intro⟩

theorem seat93_5941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,3,15⟩) :
    Win n 15 (tr a (-12,11)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5940 fit),
    True.intro⟩

theorem seat93_6024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 15 (tr a (-2,10)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5062 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6023 fit),
    True.intro⟩

theorem seat93_6027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (-2,10)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6025 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6026 fit),
    True.intro⟩

theorem seat93_6030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 15 (tr a (-1,10)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2832 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2833 fit),
    True.intro⟩

theorem seat93_6098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 15 (tr a (-6,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3738 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3739 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3755 fit),
    True.intro⟩

theorem seat93_6103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,11⟩) :
    Win n 15 (tr a (-8,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3770 fit),
    True.intro⟩

theorem seat93_6148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,11⟩) :
    Win n 15 (tr a (-10,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6147 fit),
    True.intro⟩

theorem seat93_6158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,11⟩) :
    Win n 15 (tr a (-8,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3770 fit),
    True.intro⟩

theorem seat93_6177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,11⟩) :
    Win n 15 (tr a (-10,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6121 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6147 fit),
    True.intro⟩

theorem seat93_6250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,10⟩) :
    Win n 15 (tr a (-12,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6234 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6249 fit),
    True.intro⟩

theorem seat93_6330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,9⟩) :
    Win n 15 (tr a (-10,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6329 fit),
    True.intro⟩

theorem seat93_6334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,9⟩) :
    Win n 15 (tr a (-10,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6329 fit),
    True.intro⟩

theorem seat93_6421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 15 (tr a (-12,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6420 fit),
    True.intro⟩

theorem seat93_6460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 15 (tr a (-11,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-11,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6459 fit),
    True.intro⟩

theorem seat93_6482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,5⟩) :
    Win n 15 (tr a (-11,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4500 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6481 fit),
    True.intro⟩

theorem seat93_6499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 15 (tr a (-12,5)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6420 fit),
    True.intro⟩

theorem seat93_6526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,5⟩) :
    Win n 15 (tr a (-10,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4500 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6481 fit),
    True.intro⟩

theorem seat93_6588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,5⟩) :
    Win n 15 (tr a (-12,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6573 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6587 fit),
    True.intro⟩

theorem seat93_6660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-1,5)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(-4,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_383 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_386 fit),
    True.intro⟩

theorem seat93_6679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-5,7)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_978 fit),
    True.intro⟩

theorem seat93_6779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,12⟩) :
    Win n 15 (tr a (-6,8)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2639 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2668 fit),
    True.intro⟩

theorem seat93_6784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,12⟩) :
    Win n 15 (tr a (-8,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2694 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2710 fit),
    True.intro⟩

theorem seat93_6796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,12⟩) :
    Win n 15 (tr a (-10,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6785 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6786 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6795 fit),
    True.intro⟩

theorem seat93_6820 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,10⟩) :
    Win n 15 (tr a (-8,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4271 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4281 fit),
    True.intro⟩

theorem seat93_6833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 15 (tr a (-9,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,5)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6832 fit),
    True.intro⟩

theorem seat93_6855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,10⟩) :
    Win n 15 (tr a (-10,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6854 fit),
    True.intro⟩

theorem seat93_6862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,10⟩) :
    Win n 15 (tr a (-10,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6854 fit),
    True.intro⟩

theorem seat93_6894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,10⟩) :
    Win n 15 (tr a (-12,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6871 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6893 fit),
    True.intro⟩

theorem seat93_6907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,10⟩) :
    Win n 15 (tr a (-11,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-11,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6218 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6906 fit),
    True.intro⟩

theorem seat93_6914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 15 (tr a (-11,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6913 fit),
    True.intro⟩

theorem seat93_6957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 15 (tr a (-9,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4442 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4477 fit),
    True.intro⟩

theorem seat93_6961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 15 (tr a (-8,2)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4442 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4477 fit),
    True.intro⟩

theorem seat93_6993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 15 (tr a (-9,1)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,1)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6974 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6975 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6982 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6992 fit),
    True.intro⟩

theorem seat93_7006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 15 (tr a (-10,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6913 fit),
    True.intro⟩

theorem seat93_7031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,3,8⟩) :
    Win n 15 (tr a (-12,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7007 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7030 fit),
    True.intro⟩

theorem seat93_7036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 15 (tr a (-10,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6910 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6913 fit),
    True.intro⟩

theorem seat93_7040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 15 (tr a (-11,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-11,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7039 fit),
    True.intro⟩

theorem seat93_7048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 15 (tr a (-11,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7043 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7047 fit),
    True.intro⟩

theorem seat93_7056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,3,8⟩) :
    Win n 15 (tr a (-12,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7007 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7023 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7030 fit),
    True.intro⟩

theorem seat93_7079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 15 (tr a (-10,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7043 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7047 fit),
    True.intro⟩

theorem seat93_7113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,5⟩) :
    Win n 15 (tr a (-12,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7089 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7112 fit),
    True.intro⟩

theorem seat93_7131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,6⟩) :
    Win n 15 (tr a (-12,3)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-12,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6573 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6587 fit),
    True.intro⟩

theorem seat93_7132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,6⟩) :
    Win n 15 (tr a (-10,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7043 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7047 fit),
    True.intro⟩

theorem seat93_7152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 15 (tr a (-11,2)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-11,2)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_6546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7137 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7151 fit),
    True.intro⟩

theorem seat93_7169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 15 (tr a (-11,1)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7168 fit),
    True.intro⟩

theorem seat93_7196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 15 (tr a (-3,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_68 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_193 fit),
    True.intro⟩

theorem seat93_7205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-2,6)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7204 fit),
    True.intro⟩

theorem seat93_7209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 15 (tr a (-4,7)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_346 fit),
    True.intro⟩

theorem seat93_7215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-4,6)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_978 fit),
    True.intro⟩

theorem seat93_7261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_487 fit),
    True.intro⟩

theorem seat93_7267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,7)) (tr a (-2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat93_7372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-1,5)) (tr a (-2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7204 fit),
    True.intro⟩

theorem seat93_7377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 15 (tr a (-3,5)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_68 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_193 fit),
    True.intro⟩

#print axioms seat93_7377

end OMA.S_oeis_a225551.SolUpper93
