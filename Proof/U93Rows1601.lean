import U92Receivers
import U93Rows1200
import U93Rows1300
import U93Rows1301
import U93Rows1303
import U93Rows1400
import U93Rows1401
import U93Rows1402
import U93Rows1500
import U93Rows1501
import U93Rows1502

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-10,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-10,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-2,6)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat93_4093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (0,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(2,8)) (children:=[(-1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_651 fit),
    True.intro⟩

theorem seat93_4134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(-5,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4130 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4132 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4133 fit),
    True.intro⟩

theorem seat93_4135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_4156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 16 (tr a (-3,6)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(-4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_300 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4153 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_365 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4155 fit),
    True.intro⟩

theorem seat93_4161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-4,7)) (tr a (-6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1448 fit),
    True.intro⟩

theorem seat93_4191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-4,8)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2967 fit),
    True.intro⟩

theorem seat93_4265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 16 (tr a (-5,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3720 fit),
    True.intro⟩

theorem seat93_4268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 16 (tr a (-5,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3720 fit),
    True.intro⟩

theorem seat93_4283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,10⟩) :
    Win n 16 (tr a (-7,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4282 fit),
    True.intro⟩

theorem seat93_4289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,10⟩) :
    Win n 16 (tr a (-7,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4282 fit),
    True.intro⟩

theorem seat93_4300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,10⟩) :
    Win n 16 (tr a (-9,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4299 fit),
    True.intro⟩

theorem seat93_4335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_442 fit),
    True.intro⟩

theorem seat93_4343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 16 (tr a (-5,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4341 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4342 fit),
    True.intro⟩

theorem seat93_4370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 16 (tr a (-7,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4369 fit),
    True.intro⟩

theorem seat93_4373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 16 (tr a (-7,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4369 fit),
    True.intro⟩

theorem seat93_4394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 16 (tr a (-9,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4374 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4393 fit),
    True.intro⟩

theorem seat93_4412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4410 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4411 fit),
    True.intro⟩

theorem seat93_4416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-4,7)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_4425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 16 (tr a (-4,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4341 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4342 fit),
    True.intro⟩

theorem seat93_4430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 16 (tr a (-7,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4369 fit),
    True.intro⟩

theorem seat93_4479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 16 (tr a (-8,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,2)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4478 fit),
    True.intro⟩

theorem seat93_4514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 16 (tr a (-4,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4512 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4513 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_160 fit),
    True.intro⟩

theorem seat93_4515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 16 (tr a (-6,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_365 fit),
    True.intro⟩

theorem seat93_4518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 16 (tr a (-7,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3914 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3994 fit),
    True.intro⟩

theorem seat93_4540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,7⟩) :
    Win n 16 (tr a (-9,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4519 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4539 fit),
    True.intro⟩

theorem seat93_4560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,6⟩) :
    Win n 16 (tr a (-10,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4555 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4559 fit),
    True.intro⟩

theorem seat93_4581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,9)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1762 fit),
    True.intro⟩

theorem seat93_4620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 16 (tr a (-7,9)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2211 fit),
    True.intro⟩

theorem seat93_4667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 16 (tr a (-9,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4621 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4666 fit),
    True.intro⟩

theorem seat93_4771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4770 fit),
    True.intro⟩

theorem seat93_4827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,11,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-1,9)) (children:=[(0,5),(0,7),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4795 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4796 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4826 fit),
    True.intro⟩

theorem seat93_4829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-1,9)) (children:=[(0,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4826 fit),
    True.intro⟩

theorem seat93_4834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4832 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2836 fit),
    True.intro⟩

theorem seat93_4835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3086 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3110 fit),
    True.intro⟩

theorem seat93_4839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 16 (tr a (-1,9)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4838 fit),
    True.intro⟩

theorem seat93_4845 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4838 fit),
    True.intro⟩

theorem seat93_4994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-3,11)) (children:=[(-1,6),(-1,7),(0,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4931 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4932 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4993 fit),
    True.intro⟩

theorem seat93_5002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,11)) (children:=[(-1,6),(-1,7),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4996 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5001 fit),
    True.intro⟩

theorem seat93_5003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,9)) (tr a (-3,6)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2967 fit),
    True.intro⟩

theorem seat93_5070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5064 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5069 fit),
    True.intro⟩

theorem seat93_5071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3030 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3034 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    True.intro⟩

theorem seat93_5072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    True.intro⟩

theorem seat93_5108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5107 fit),
    True.intro⟩

theorem seat93_5109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_5136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5135 fit),
    True.intro⟩

theorem seat93_5144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5135 fit),
    True.intro⟩

theorem seat93_5172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 16 (tr a (-3,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-3,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5162 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5171 fit),
    True.intro⟩

theorem seat93_5190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5064 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5069 fit),
    True.intro⟩

theorem seat93_5191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_5213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3145 fit),
    True.intro⟩

theorem seat93_5343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,15⟩) :
    Win n 16 (tr a (-4,10)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5342 fit),
    True.intro⟩

theorem seat93_5344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3145 fit),
    True.intro⟩

theorem seat93_5453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 16 (tr a (-3,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5411 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5424 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5452 fit),
    True.intro⟩

theorem seat93_5478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-3,11)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5454 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5476 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5477 fit),
    True.intro⟩

theorem seat93_5488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5454 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5476 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5477 fit),
    True.intro⟩

theorem seat93_5489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3086 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3110 fit),
    True.intro⟩

theorem seat93_5506 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 16 (tr a (-6,11)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5492 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5490 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5505 fit),
    True.intro⟩

theorem seat93_5508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5107 fit),
    True.intro⟩

theorem seat93_5540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5535 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5539 fit),
    True.intro⟩

theorem seat93_5574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3444 fit),
    True.intro⟩

theorem seat93_5575 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1762 fit),
    True.intro⟩

theorem seat93_5583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3245 fit),
    True.intro⟩

theorem seat93_5630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-5,10)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5625 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5629 fit),
    True.intro⟩

theorem seat93_5631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3245 fit),
    True.intro⟩

theorem seat93_5645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 16 (tr a (-6,10)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-6,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5628 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5634 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5644 fit),
    True.intro⟩

theorem seat93_5690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-5,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-5,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5689 fit),
    True.intro⟩

theorem seat93_5691 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,15⟩) :
    Win n 16 (tr a (-5,11)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5342 fit),
    True.intro⟩

theorem seat93_5744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 16 (tr a (-8,11)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-7,10)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5715 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5345 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5743 fit),
    True.intro⟩

theorem seat93_5787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-7,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-7,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5750 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5786 fit),
    True.intro⟩

theorem seat93_5793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-7,11)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-6,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3548 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5792 fit),
    True.intro⟩

theorem seat93_5836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-9,11)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-9,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5835 fit),
    True.intro⟩

theorem seat93_5838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-6,10)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-6,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5788 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5791 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3548 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5792 fit),
    True.intro⟩

theorem seat93_5841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 16 (tr a (-6,10)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,9)) (t:=(4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5840 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3557 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2048 fit),
    True.intro⟩

theorem seat93_5842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 16 (tr a (-8,10)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2211 fit),
    True.intro⟩

theorem seat93_5844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-9,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-9,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5835 fit),
    True.intro⟩

theorem seat93_5856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,15⟩) :
    Win n 16 (tr a (-9,11)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-8,10)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5845 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5849 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5855 fit),
    True.intro⟩

theorem seat93_5942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,15⟩) :
    Win n 16 (tr a (-11,11)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,11)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5857 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5941 fit),
    True.intro⟩

theorem seat93_6028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,11,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5064 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6027 fit),
    True.intro⟩

theorem seat93_6029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3156 fit),
    True.intro⟩

theorem seat93_6034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3156 fit),
    True.intro⟩

theorem seat93_6040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 16 (tr a (-3,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_6096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 16 (tr a (-5,7)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3734 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3756 fit),
    True.intro⟩

theorem seat93_6101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,11⟩) :
    Win n 16 (tr a (-7,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3758 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3771 fit),
    True.intro⟩

theorem seat93_6149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,11⟩) :
    Win n 16 (tr a (-9,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6102 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6148 fit),
    True.intro⟩

theorem seat93_6156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,11⟩) :
    Win n 16 (tr a (-7,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3758 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3771 fit),
    True.intro⟩

theorem seat93_6161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,11⟩) :
    Win n 16 (tr a (-9,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6102 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6148 fit),
    True.intro⟩

theorem seat93_6251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,11⟩) :
    Win n 16 (tr a (-11,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6176 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6250 fit),
    True.intro⟩

theorem seat93_6277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 16 (tr a (-4,9)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2613 fit),
    True.intro⟩

theorem seat93_6304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 16 (tr a (-9,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3889 fit),
    True.intro⟩

theorem seat93_6332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 16 (tr a (-9,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3889 fit),
    True.intro⟩

theorem seat93_6422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,9⟩) :
    Win n 16 (tr a (-11,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6333 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6421 fit),
    True.intro⟩

theorem seat93_6461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,9⟩) :
    Win n 16 (tr a (-11,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6333 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6421 fit),
    True.intro⟩

theorem seat93_6484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,3,8⟩) :
    Win n 16 (tr a (-13,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-12,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6483 fit),
    True.intro⟩

theorem seat93_6497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,9⟩) :
    Win n 16 (tr a (-11,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6333 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6421 fit),
    True.intro⟩

theorem seat93_6589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,5⟩) :
    Win n 16 (tr a (-12,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6588 fit),
    True.intro⟩

theorem seat93_6600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,5⟩) :
    Win n 16 (tr a (-13,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=15) (u:=(-12,3)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6598 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6599 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6588 fit),
    True.intro⟩

theorem seat93_6612 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 16 (tr a (-2,5)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(4,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_640 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_354 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_159 fit),
    True.intro⟩

theorem seat93_6618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 16 (tr a (-3,7)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3735 fit),
    True.intro⟩

theorem seat93_6626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_6661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (0,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    True.intro⟩

theorem seat93_6680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 16 (tr a (-4,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6617 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6678 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6679 fit),
    True.intro⟩

theorem seat93_6777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,12⟩) :
    Win n 16 (tr a (-5,8)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,8)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1831 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2637 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2669 fit),
    True.intro⟩

theorem seat93_6782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,12⟩) :
    Win n 16 (tr a (-7,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2711 fit),
    True.intro⟩

theorem seat93_6797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,12⟩) :
    Win n 16 (tr a (-9,8)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6783 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6784 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6796 fit),
    True.intro⟩

theorem seat93_6818 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,10⟩) :
    Win n 16 (tr a (-7,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4269 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4282 fit),
    True.intro⟩

theorem seat93_6823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 16 (tr a (-8,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4369 fit),
    True.intro⟩

theorem seat93_6843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,10⟩) :
    Win n 16 (tr a (-9,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4299 fit),
    True.intro⟩

theorem seat93_6857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,10⟩) :
    Win n 16 (tr a (-9,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4290 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4299 fit),
    True.intro⟩

theorem seat93_6895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,10⟩) :
    Win n 16 (tr a (-11,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6861 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6894 fit),
    True.intro⟩

theorem seat93_6908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,10⟩) :
    Win n 16 (tr a (-11,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6861 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6894 fit),
    True.intro⟩

theorem seat93_6916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,8⟩) :
    Win n 16 (tr a (-13,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-12,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6909 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6914 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6915 fit),
    True.intro⟩

theorem seat93_6958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 16 (tr a (-8,3)) (tr a (4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-8,3)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6955 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6956 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_6957 fit),
    True.intro⟩

theorem seat93_6960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,7⟩) :
    Win n 16 (tr a (-9,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4519 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4539 fit),
    True.intro⟩

theorem seat93_6963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 16 (tr a (-7,2)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,2)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4478 fit),
    True.intro⟩

theorem seat93_6964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 16 (tr a (-9,2)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4555 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4559 fit),
    True.intro⟩

theorem seat93_6967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 16 (tr a (-8,1)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,2)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4478 fit),
    True.intro⟩

theorem seat93_7004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 16 (tr a (-9,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4374 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4393 fit),
    True.intro⟩

theorem seat93_7032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,8⟩) :
    Win n 16 (tr a (-11,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7005 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7031 fit),
    True.intro⟩

theorem seat93_7034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 16 (tr a (-9,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4374 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4393 fit),
    True.intro⟩

theorem seat93_7041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,8⟩) :
    Win n 16 (tr a (-11,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7005 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7031 fit),
    True.intro⟩

theorem seat93_7050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,5⟩) :
    Win n 16 (tr a (-13,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-12,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6598 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7048 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7049 fit),
    True.intro⟩

theorem seat93_7054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,8⟩) :
    Win n 16 (tr a (-11,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7005 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7031 fit),
    True.intro⟩

#print axioms seat93_7054

end OMA.S_oeis_a225551.SolUpper93
