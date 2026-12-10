import U92Receivers
import U93Rows0200
import U93Rows0300
import U93Rows0400

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_47 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1094 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_46 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1101 fit),
    True.intro⟩

theorem seat93_49 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,0)) (children:=[(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_48 fit),
    True.intro⟩

theorem seat93_52 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,4)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1170 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_51 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1172 fit),
    True.intro⟩

theorem seat93_54 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,0)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_48 fit),
    True.intro⟩

theorem seat93_101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat93_104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_103 fit),
    True.intro⟩

theorem seat93_114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_107 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_187 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_110 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_113 fit),
    True.intro⟩

theorem seat93_118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_5 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_11 fit),
    True.intro⟩

theorem seat93_175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_169 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_170 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_174 fit),
    True.intro⟩

theorem seat93_183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_180 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_182 fit),
    True.intro⟩

theorem seat93_187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_182 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_181 fit),
    True.intro⟩

theorem seat93_201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_180 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_29 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_182 fit),
    True.intro⟩

theorem seat93_206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_203 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_205 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1082 fit),
    True.intro⟩

theorem seat93_208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_172 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_170 fit),
    True.intro⟩

theorem seat93_217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_209 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_214 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1320 fit),
    True.intro⟩

theorem seat93_237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_235 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_236 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_635 fit),
    True.intro⟩

theorem seat93_241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_204 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_635 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_13 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_236 fit),
    True.intro⟩

theorem seat93_252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,6)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1355 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_2047 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_256 fit),
    True.intro⟩

theorem seat93_316 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_203 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_205 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1082 fit),
    True.intro⟩

theorem seat93_321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_320 fit),
    True.intro⟩

theorem seat93_333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_322 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_332 fit),
    True.intro⟩

theorem seat93_336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_335 fit),
    True.intro⟩

theorem seat93_337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1082 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_245 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_205 fit),
    True.intro⟩

theorem seat93_613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_48 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1529 fit),
    True.intro⟩

theorem seat93_675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_674 fit),
    True.intro⟩

theorem seat93_679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_674 fit),
    True.intro⟩

theorem seat93_686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-2,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1845 fit),
    True.intro⟩

theorem seat93_698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_697 fit),
    True.intro⟩

theorem seat93_699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat93_702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_110 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_187 fit),
    True.intro⟩

theorem seat93_708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_707 fit),
    True.intro⟩

theorem seat93_720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_709 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_710 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_711 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_719 fit),
    True.intro⟩

theorem seat93_722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_674 fit),
    True.intro⟩

theorem seat93_723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_701 fit),
    True.intro⟩

theorem seat93_733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-3,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1845 fit),
    True.intro⟩

theorem seat93_739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_110 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_187 fit),
    True.intro⟩

theorem seat93_744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat93_824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-4,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_823 fit),
    True.intro⟩

theorem seat93_828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1034 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_830 fit),
    True.intro⟩

theorem seat93_841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_823 fit),
    True.intro⟩

theorem seat93_843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_328 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_332 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    True.intro⟩

theorem seat93_844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 5 (tr a (-3,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_8 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_9 fit),
    True.intro⟩

theorem seat93_846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_847 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat93_850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-5,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1534 fit),
    True.intro⟩

theorem seat93_854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-3,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1956 fit),
    True.intro⟩

theorem seat93_856 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1956 fit),
    True.intro⟩

theorem seat93_857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,10⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_328 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_332 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    True.intro⟩

theorem seat93_859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_858 fit),
    True.intro⟩

theorem seat93_875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-5,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_874 fit),
    True.intro⟩

theorem seat93_881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1536 fit),
    True.intro⟩

theorem seat93_893 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-3,3)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2246 fit),
    True.intro⟩

theorem seat93_897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 5 (tr a (-3,3)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(3,3)) (children:=[(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_894 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_896 fit),
    True.intro⟩

theorem seat93_900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,3⟩) :
    Win n 5 (tr a (-5,3)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_899 fit),
    True.intro⟩

theorem seat93_912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(1,4)) (children:=[(-1,0),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_56 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_910 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_911 fit),
    True.intro⟩

theorem seat93_923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 5 (tr a (-4,2)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_922 fit),
    True.intro⟩

theorem seat93_926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 5 (tr a (-3,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_922 fit),
    True.intro⟩

theorem seat93_927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,1)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_388 fit),
    True.intro⟩

theorem seat93_934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,1)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_930 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_933 fit),
    True.intro⟩

theorem seat93_942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 5 (tr a (-3,3)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(3,2)) (children:=[(-1,0),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_941 fit),
    True.intro⟩

theorem seat93_944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-5,3)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_943 fit),
    True.intro⟩

theorem seat93_946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 5 (tr a (-5,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_943 fit),
    True.intro⟩

theorem seat93_950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,2)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-4,2)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_898 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_896 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_899 fit),
    True.intro⟩

theorem seat93_959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_607 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_608 fit),
    True.intro⟩

theorem seat93_971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-5,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_943 fit),
    True.intro⟩

theorem seat93_990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_674 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_673 fit),
    True.intro⟩

theorem seat93_993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-2,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_701 fit),
    True.intro⟩

theorem seat93_997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat93_998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_1000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1845 fit),
    True.intro⟩

theorem seat93_1017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat93_1023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_701 fit),
    True.intro⟩

theorem seat93_1060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat93_1065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_1068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_701 fit),
    True.intro⟩

theorem seat93_1089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1088 fit),
    True.intro⟩

theorem seat93_1095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_1098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_1109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,12⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1099 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1100 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1108 fit),
    True.intro⟩

theorem seat93_1165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 5 (tr a (-2,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-4,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1534 fit),
    True.intro⟩

theorem seat93_1247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_1248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_822 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_823 fit),
    True.intro⟩

theorem seat93_1277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 5 (tr a (-3,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_1278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-5,6)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_1286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    True.intro⟩

theorem seat93_1306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,12⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-7,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1298 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1299 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1305 fit),
    True.intro⟩

theorem seat93_1308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_1311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,10⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_797 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1309 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_12 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1310 fit),
    True.intro⟩

theorem seat93_1375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1524 fit),
    True.intro⟩

theorem seat93_1395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    True.intro⟩

theorem seat93_1400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1955 fit),
    True.intro⟩

theorem seat93_1402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1309 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat93_1468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-3,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1461 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1462 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1466 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1467 fit),
    True.intro⟩

theorem seat93_1475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1472 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1474 fit),
    True.intro⟩

theorem seat93_1485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1480 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1481 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1483 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1484 fit),
    True.intro⟩

theorem seat93_1487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1466 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1462 fit),
    True.intro⟩

theorem seat93_1488 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1472 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1473 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1474 fit),
    True.intro⟩

theorem seat93_1498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_331 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1474 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1473 fit),
    True.intro⟩

theorem seat93_1519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1514 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1515 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1517 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1518 fit),
    True.intro⟩

theorem seat93_1521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1483 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1484 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1482 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1480 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1481 fit),
    True.intro⟩

theorem seat93_1522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1466 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1462 fit),
    True.intro⟩

theorem seat93_1527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1517 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1514 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1515 fit),
    True.intro⟩

theorem seat93_1529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 5 (tr a (0,4)) (tr a (6,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_19 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_21 fit),
    True.intro⟩

theorem seat93_1537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-7,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-7,9)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1532 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1533 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1534 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1536 fit),
    True.intro⟩

theorem seat93_1716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 5 (tr a (-1,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1715 fit),
    True.intro⟩

theorem seat93_1722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (-7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat93_1725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_607 fit),
    True.intro⟩

theorem seat93_1726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_715 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_719 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_711 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_710 fit),
    True.intro⟩

theorem seat93_1728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem seat93_1736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,13⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-8,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1729 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1730 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1735 fit),
    True.intro⟩

theorem seat93_1748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-6,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_819 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1746 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1747 fit),
    True.intro⟩

theorem seat93_1943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 5 (tr a (0,6)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1715 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1835 fit),
    True.intro⟩

theorem seat93_1963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,13⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-8,3)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1953 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1954 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1958 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1962 fit),
    True.intro⟩

#print axioms seat93_1963

end OMA.S_oeis_a225551.SolUpper93
