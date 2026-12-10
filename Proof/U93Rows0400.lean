import U92Receivers
import U93Rows0200
import U93Rows0300

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_46 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_48 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_51 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_56 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_98 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_99 fit),
    True.intro⟩

theorem seat93_103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_131 fit),
    True.intro⟩

theorem seat93_174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_188 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_189 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_190 fit),
    True.intro⟩

theorem seat93_193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,7⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (0,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat93_320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_131 fit),
    True.intro⟩

theorem seat93_332 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat93_673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1367 fit),
    True.intro⟩

theorem seat93_674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1308 fit),
    True.intro⟩

theorem seat93_701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 4 (tr a (0,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_98 fit),
    True.intro⟩

theorem seat93_704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1447 fit),
    True.intro⟩

theorem seat93_706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    True.intro⟩

theorem seat93_740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_245 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_248 fit),
    True.intro⟩

theorem seat93_798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat93_819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 4 (tr a (-2,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-4,5)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_829 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat93_858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_8 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_10 fit),
    True.intro⟩

theorem seat93_861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat93_870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1451 fit),
    True.intro⟩

theorem seat93_874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 4 (tr a (-5,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat93_896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 4 (tr a (-3,2)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_895 fit),
    True.intro⟩

theorem seat93_899 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-4,2)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,2)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat93_903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat93_911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat93_916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 4 (tr a (-2,2)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat93_919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 4 (tr a (-2,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(4,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_918 fit),
    True.intro⟩

theorem seat93_920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 4 (tr a (-2,1)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_47 fit),
    True.intro⟩

theorem seat93_922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 4 (tr a (-3,1)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,0)) (t:=(1,3)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_921 fit),
    True.intro⟩

theorem seat93_929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_928 fit),
    True.intro⟩

theorem seat93_932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,1)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_931 fit),
    True.intro⟩

theorem seat93_933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat93_938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat93_939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1329 fit),
    True.intro⟩

theorem seat93_941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 4 (tr a (-3,2)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_121 fit),
    True.intro⟩

theorem seat93_943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat93_949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_123 fit),
    True.intro⟩

theorem seat93_951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 4 (tr a (-3,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_369 fit),
    True.intro⟩

theorem seat93_1088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1021 fit),
    True.intro⟩

theorem seat93_1097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1308 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1319 fit),
    True.intro⟩

theorem seat93_1100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_1108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,11)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1105 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1107 fit),
    True.intro⟩

theorem seat93_1120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_165 fit),
    True.intro⟩

theorem seat93_1299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_1305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,12⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,12)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1304 fit),
    True.intro⟩

theorem seat93_1309 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    True.intro⟩

theorem seat93_1374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_1467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_1473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_131 fit),
    True.intro⟩

theorem seat93_1474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_1476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_1481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_1484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_1500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,9⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,9)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    True.intro⟩

theorem seat93_1515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_1533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_1617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_1715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,5⟩) :
    Win n 4 (tr a (-1,5)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1713 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1714 fit),
    True.intro⟩

theorem seat93_1727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1532 fit),
    True.intro⟩

theorem seat93_1730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_1735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,12⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-9,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,12)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1329 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1304 fit),
    True.intro⟩

theorem seat93_1746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_1747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,11)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1105 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1107 fit),
    True.intro⟩

theorem seat93_1954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_1962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,13⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-9,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,13)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1961 fit),
    True.intro⟩

theorem seat93_2006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,5⟩) :
    Win n 4 (tr a (0,5)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1532 fit),
    True.intro⟩

theorem seat93_2334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 4 (tr a (-4,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_123 fit),
    True.intro⟩

theorem seat93_2336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 4 (tr a (-2,1)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_895 fit),
    True.intro⟩

theorem seat93_2338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 4 (tr a (-2,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,0)) (t:=(4,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,3⟩) :
    Win n 4 (tr a (-2,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_895 fit),
    True.intro⟩

theorem seat93_2340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 4 (tr a (-3,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,0)) (t:=(1,3)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_921 fit),
    True.intro⟩

theorem seat93_2343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,2⟩) :
    Win n 4 (tr a (-4,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_123 fit),
    True.intro⟩

theorem seat93_2344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 4 (tr a (-4,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_918 fit),
    True.intro⟩

theorem seat93_2376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 4 (tr a (-3,1)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_121 fit),
    True.intro⟩

theorem seat93_2378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 4 (tr a (-4,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_123 fit),
    True.intro⟩

theorem seat93_2382 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_918 fit),
    True.intro⟩

theorem seat93_2425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 4 (tr a (-4,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_918 fit),
    True.intro⟩

theorem seat93_2440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 4 (tr a (-3,0)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2439 fit),
    True.intro⟩

theorem seat93_2482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_73 fit),
    True.intro⟩

theorem seat93_2498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 4 (tr a (-4,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,2⟩) :
    Win n 4 (tr a (-4,0)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 4 (tr a (-4,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 4 (tr a (-2,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,1)) (t:=(2,3)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_895 fit),
    True.intro⟩

theorem seat93_2538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 4 (tr a (-2,1)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_75 fit),
    True.intro⟩

theorem seat93_2543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,2⟩) :
    Win n 4 (tr a (-4,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 4 (tr a (-3,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2439 fit),
    True.intro⟩

theorem seat93_2552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2337 fit),
    True.intro⟩

theorem seat93_2554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 4 (tr a (-3,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2439 fit),
    True.intro⟩

theorem seat93_2754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat93_2759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_2847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat93_2848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_2854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_131 fit),
    True.intro⟩

theorem seat93_2862 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_32 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    True.intro⟩

theorem seat93_2867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1582 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_45 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_53 fit),
    True.intro⟩

theorem seat93_2875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,10⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_717 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_718 fit),
    True.intro⟩

theorem seat93_2887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_2184 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    True.intro⟩

theorem seat93_2890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_38 fit),
    True.intro⟩

theorem seat93_2931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

#print axioms seat93_2931

end OMA.S_oeis_a225551.SolUpper93
