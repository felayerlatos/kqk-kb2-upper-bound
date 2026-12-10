import U92Receivers
import U93Rows0100

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_108 fit),
    True.intro⟩

theorem seat93_112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,8⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_111 fit),
    True.intro⟩

theorem seat93_131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 2 (tr a (0,3)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_111 fit),
    True.intro⟩

theorem seat93_204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,7⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,6⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_212 fit),
    True.intro⟩

theorem seat93_234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_212 fit),
    True.intro⟩

theorem seat93_327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,10)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_326 fit),
    True.intro⟩

theorem seat93_331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,9⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_108 fit),
    True.intro⟩

theorem seat93_712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_713 fit),
    True.intro⟩

theorem seat93_718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,10⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,10)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_326 fit),
    True.intro⟩

theorem seat93_910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-2,2)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 2 (tr a (-3,1)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat93_940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_3 fit),
    True.intro⟩

theorem seat93_1101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_111 fit),
    True.intro⟩

theorem seat93_1103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,12⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,12)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1102 fit),
    True.intro⟩

theorem seat93_1107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,11⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_713 fit),
    True.intro⟩

theorem seat93_1301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-9,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,12⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,12)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1102 fit),
    True.intro⟩

theorem seat93_1459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_1460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_1465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-5,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_1531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_1535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_108 fit),
    True.intro⟩

theorem seat93_1733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,13⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,13)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1732 fit),
    True.intro⟩

theorem seat93_1956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,3⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-10,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_1961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,13⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,13)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,13)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1732 fit),
    True.intro⟩

theorem seat93_2537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 2 (tr a (-2,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_2845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_2851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_111 fit),
    True.intro⟩

theorem seat93_2852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-5,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_2856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_212 fit),
    True.intro⟩

theorem seat93_2857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_2864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_2865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_2947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (6,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_2951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (8,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_4850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_212 fit),
    True.intro⟩

theorem seat93_4855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_111 fit),
    True.intro⟩

theorem seat93_4856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_6 fit),
    True.intro⟩

theorem seat93_4861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_108 fit),
    True.intro⟩

theorem seat93_4862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-5,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_4866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_4867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_4883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_105 fit),
    True.intro⟩

theorem seat93_4884 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_4982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat93_4986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,9,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (9,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_9 fit),
    True.intro⟩

theorem seat93_5242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,10,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_713 fit),
    True.intro⟩

theorem seat93_5244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,15⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-12,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,15)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5243 fit),
    True.intro⟩

theorem seat93_5249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,14⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,14)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,14)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,14⟩) g (by decide) (by decide) (fun _ fit=>seat93_5248 fit),
    True.intro⟩

theorem seat93_5354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,9,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,8,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1124 fit),
    True.intro⟩

theorem seat93_5357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-11,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-11,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,10,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_5355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_5356 fit),
    True.intro⟩

#print axioms seat93_5357

end OMA.S_oeis_a225551.SolUpper93
