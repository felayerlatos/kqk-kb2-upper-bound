import U92Receivers
import U93Rows0700
import U93Rows0701
import U93Rows0800
import U93Rows0801
import U93Rows0900
import U93Rows0901

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_10 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 10 (tr a (-4,4)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1089 fit),
    True.intro⟩

theorem seat93_12 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 10 (tr a (-3,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    True.intro⟩

theorem seat93_29 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 10 (tr a (-3,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_28 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_326 fit),
    True.intro⟩

theorem seat93_37 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_75 fit),
    True.intro⟩

theorem seat93_43 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-2,5)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_75 fit),
    True.intro⟩

theorem seat93_64 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 10 (tr a (-4,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_59 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_60 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_63 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_510 fit),
    True.intro⟩

theorem seat93_77 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_109 fit),
    True.intro⟩

theorem seat93_81 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,3),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_79 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_80 fit),
    True.intro⟩

theorem seat93_135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat93_200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-3,8)) (children:=[(-1,3),(-1,4),(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_198 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_469 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_479 fit),
    True.intro⟩

theorem seat93_223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_209 fit),
    True.intro⟩

theorem seat93_231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_225 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_226 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_230 fit),
    True.intro⟩

theorem seat93_246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,5)) (t:=(3,6)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_255 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_257 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1671 fit),
    True.intro⟩

theorem seat93_267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

theorem seat93_279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_278 fit),
    True.intro⟩

theorem seat93_303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_302 fit),
    True.intro⟩

theorem seat93_311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_308 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_310 fit),
    True.intro⟩

theorem seat93_314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat93_357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-4,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_352 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_356 fit),
    True.intro⟩

theorem seat93_360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_81 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_359 fit),
    True.intro⟩

theorem seat93_362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat93_424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 10 (tr a (-2,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    True.intro⟩

theorem seat93_460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 10 (tr a (-5,3)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_322 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_459 fit),
    True.intro⟩

theorem seat93_461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 10 (tr a (-2,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    True.intro⟩

theorem seat93_462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 10 (tr a (-4,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_9 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1089 fit),
    True.intro⟩

theorem seat93_486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 10 (tr a (-2,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_75 fit),
    True.intro⟩

theorem seat93_583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_232 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_287 fit),
    True.intro⟩

theorem seat93_584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,8⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_2194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_447 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_760 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_75 fit),
    True.intro⟩

theorem seat93_611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 10 (tr a (-5,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-5,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1486 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_43 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_44 fit),
    True.intro⟩

theorem seat93_618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,6⟩) :
    Win n 10 (tr a (-6,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2457 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2458 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_617 fit),
    True.intro⟩

theorem seat93_625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 10 (tr a (-4,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_28 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_326 fit),
    True.intro⟩

theorem seat93_630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,7⟩) :
    Win n 10 (tr a (-4,3)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1502 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_629 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1504 fit),
    True.intro⟩

theorem seat93_632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 10 (tr a (-4,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_319 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_28 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_326 fit),
    True.intro⟩

theorem seat93_667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_302 fit),
    True.intro⟩

theorem seat93_729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    True.intro⟩

theorem seat93_748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_751 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_752 fit),
    True.intro⟩

theorem seat93_772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 10 (tr a (-3,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_769 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_771 fit),
    True.intro⟩

theorem seat93_774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat93_780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_361 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat93_804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 10 (tr a (-5,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,5)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_59 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_60 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_63 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_510 fit),
    True.intro⟩

theorem seat93_815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 10 (tr a (-7,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_807 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_510 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_814 fit),
    True.intro⟩

theorem seat93_838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 10 (tr a (-6,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_835 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_837 fit),
    True.intro⟩

theorem seat93_886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 10 (tr a (-7,6)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-7,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_853 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_885 fit),
    True.intro⟩

theorem seat93_956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 10 (tr a (-7,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-6,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_907 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_955 fit),
    True.intro⟩

theorem seat93_974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 10 (tr a (-9,6)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-8,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_968 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_955 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_973 fit),
    True.intro⟩

theorem seat93_1029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1028 fit),
    True.intro⟩

theorem seat93_1030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1038 fit),
    True.intro⟩

theorem seat93_1040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-2,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_302 fit),
    True.intro⟩

theorem seat93_1049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1043 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1047 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_278 fit),
    True.intro⟩

theorem seat93_1057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1056 fit),
    True.intro⟩

theorem seat93_1076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1074 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1075 fit),
    True.intro⟩

theorem seat93_1087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1086 fit),
    True.intro⟩

theorem seat93_1138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1137 fit),
    True.intro⟩

theorem seat93_1143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1141 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    True.intro⟩

theorem seat93_1147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_1157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1086 fit),
    True.intro⟩

theorem seat93_1158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1043 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1047 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-1,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_233 fit),
    True.intro⟩

theorem seat93_1169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1168 fit),
    True.intro⟩

theorem seat93_1170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_287 fit),
    True.intro⟩

theorem seat93_1172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_1204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1203 fit),
    True.intro⟩

theorem seat93_1213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 10 (tr a (0,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1056 fit),
    True.intro⟩

theorem seat93_1214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_276 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_278 fit),
    True.intro⟩

theorem seat93_1223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,12⟩) :
    Win n 10 (tr a (-1,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1220 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1221 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1222 fit),
    True.intro⟩

theorem seat93_1251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1235 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1242 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1250 fit),
    True.intro⟩

theorem seat93_1268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1074 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1075 fit),
    True.intro⟩

theorem seat93_1269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1043 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1047 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    True.intro⟩

theorem seat93_1272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 10 (tr a (-3,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1050 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1048 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1271 fit),
    True.intro⟩

theorem seat93_1281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1280 fit),
    True.intro⟩

theorem seat93_1282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_127 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_134 fit),
    True.intro⟩

theorem seat93_1284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_1323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-5,7)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1317 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1322 fit),
    True.intro⟩

theorem seat93_1364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1363 fit),
    True.intro⟩

theorem seat93_1368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

theorem seat93_1369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_731 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_747 fit),
    True.intro⟩

theorem seat93_1392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 10 (tr a (-3,7)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-1,4)) (children:=[(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1383 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1391 fit),
    True.intro⟩

theorem seat93_1409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1393 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1408 fit),
    True.intro⟩

theorem seat93_1418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_1420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 10 (tr a (-5,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1417 fit),
    True.intro⟩

theorem seat93_1445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_308 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_310 fit),
    True.intro⟩

theorem seat93_1508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 10 (tr a (-1,6)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1038 fit),
    True.intro⟩

theorem seat93_1512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-1,6)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_1542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 10 (tr a (0,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_245 fit),
    True.intro⟩

theorem seat93_1543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 10 (tr a (-1,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1038 fit),
    True.intro⟩

theorem seat93_1551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,9⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1550 fit),
    True.intro⟩

theorem seat93_1572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 10 (tr a (0,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1568 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1571 fit),
    True.intro⟩

theorem seat93_1576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1573 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1575 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1028 fit),
    True.intro⟩

theorem seat93_1577 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 10 (tr a (-2,8)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1028 fit),
    True.intro⟩

theorem seat93_1583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 10 (tr a (-1,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1582 fit),
    True.intro⟩

theorem seat93_1587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,12⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1568 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1571 fit),
    True.intro⟩

theorem seat93_1593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 10 (tr a (0,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1591 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1592 fit),
    True.intro⟩

theorem seat93_1598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1597 fit),
    True.intro⟩

theorem seat93_1603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1601 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1602 fit),
    True.intro⟩

theorem seat93_1607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1550 fit),
    True.intro⟩

theorem seat93_1613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1086 fit),
    True.intro⟩

theorem seat93_1614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1622 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1634 fit),
    True.intro⟩

theorem seat93_1678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-3,3)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1676 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1592 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1591 fit),
    True.intro⟩

theorem seat93_1679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 10 (tr a (-1,8)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1592 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1591 fit),
    True.intro⟩

theorem seat93_1684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-1,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1681 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1683 fit),
    True.intro⟩

theorem seat93_1687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,12⟩) :
    Win n 10 (tr a (-2,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1582 fit),
    True.intro⟩

theorem seat93_1694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-1,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1681 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1683 fit),
    True.intro⟩

theorem seat93_1695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 10 (tr a (-1,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1591 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1592 fit),
    True.intro⟩

theorem seat93_1700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1699 fit),
    True.intro⟩

theorem seat93_1702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1591 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1592 fit),
    True.intro⟩

theorem seat93_1705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1703 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1704 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_97 fit),
    True.intro⟩

theorem seat93_1707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,12⟩) :
    Win n 10 (tr a (-4,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1365 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1367 fit),
    True.intro⟩

theorem seat93_1711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1074 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1075 fit),
    True.intro⟩

theorem seat93_1712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,10⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat93_1756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1753 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1199 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1755 fit),
    True.intro⟩

theorem seat93_1780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,8)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1774 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1778 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1779 fit),
    True.intro⟩

theorem seat93_1785 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 10 (tr a (-2,8)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1163 fit),
    True.intro⟩

theorem seat93_1786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1699 fit),
    True.intro⟩

theorem seat93_1787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,11⟩) :
    Win n 10 (tr a (-4,8)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1168 fit),
    True.intro⟩

theorem seat93_1789 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1784 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1163 fit),
    True.intro⟩

theorem seat93_1790 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,11⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_728 fit),
    True.intro⟩

theorem seat93_1791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1137 fit),
    True.intro⟩

theorem seat93_1797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,12⟩) :
    Win n 10 (tr a (-3,8)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1137 fit),
    True.intro⟩

theorem seat93_1802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 10 (tr a (-5,8)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1801 fit),
    True.intro⟩

#print axioms seat93_1802

end OMA.S_oeis_a225551.SolUpper93
