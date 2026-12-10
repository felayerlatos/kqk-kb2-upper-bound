import U104Foot0500
import U104Foot0600
import U91Graph08
import U91Graph15
import U91HighGraph00
import U91HighGraph01
import U91HighGraph11
import U91HighGraph24
import U92Plan02
import U92Plan08
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U94Finish
import U95Root
import U96Foot0400
import U96Foot0500
import U96Foot0600
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_1423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat104_1426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_104 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_427 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_433 fit),
    True.intro⟩

theorem seat104_561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_1427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_580 fit),
    True.intro⟩

theorem seat104_1069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1308 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1063 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1068 fit),
    True.intro⟩

theorem seat104_948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1278 fit),
    True.intro⟩

theorem seat104_1305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat104_1308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_270 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_502 fit),
    True.intro⟩

theorem seat104_1311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_270 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_502 fit),
    True.intro⟩

theorem seat104_1313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(1,4)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_326 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_327 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_328 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_187 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    True.intro⟩

theorem seat104_1314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1316 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1317 fit),
    True.intro⟩

theorem seat104_1318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1110 fit),
    True.intro⟩

theorem seat104_1057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_328 fit),
    True.intro⟩

theorem seat104_449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_241 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_251 fit),
    True.intro⟩

theorem seat104_323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_192 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_187 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_328 fit),
    True.intro⟩

theorem seat104_112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_699 fit),
    True.intro⟩

theorem seat104_113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_317 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_148 fit),
    True.intro⟩

theorem seat104_155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_511 fit),
    True.intro⟩

theorem seat104_1235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    True.intro⟩

theorem seat104_1238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1239 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1240 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1749 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_769 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1750 fit),
    True.intro⟩

theorem seat104_1245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1308 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1063 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1068 fit),
    True.intro⟩

theorem seat104_1248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_192 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_187 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_328 fit),
    True.intro⟩

theorem seat104_1249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_68 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_69 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_328 fit),
    True.intro⟩

theorem seat104_161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_163 fit),
    True.intro⟩

theorem seat104_164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_148 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_117 fit),
    True.intro⟩

theorem seat104_165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    True.intro⟩

theorem seat104_1163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat104_499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_511 fit),
    True.intro⟩

theorem seat104_1187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat104_1131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-6,6)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_851 fit),
    True.intro⟩

theorem seat104_550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-6,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat104_1082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_421 fit),
    True.intro⟩

theorem seat104_493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat104_850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_851 fit),
    True.intro⟩

theorem seat104_454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_455 fit),
    True.intro⟩

theorem seat104_456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_697 fit),
    True.intro⟩

theorem seat104_676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_678 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_851 fit),
    True.intro⟩

theorem seat104_471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_419 fit),
    True.intro⟩

theorem seat104_472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_421 fit),
    True.intro⟩

theorem seat104_476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-3,5)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_279 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_360 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_744 fit),
    True.intro⟩

theorem seat104_536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat104_787 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat104_614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat104_621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    True.intro⟩

theorem seat104_623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1066 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1068 fit),
    True.intro⟩

theorem seat104_1830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_1725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_699 fit),
    True.intro⟩

theorem seat104_1726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    True.intro⟩

theorem seat104_1727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_897 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_455 fit),
    True.intro⟩

theorem seat104_917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    True.intro⟩

theorem seat104_918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_419 fit),
    True.intro⟩

theorem seat104_1447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1166 fit),
    True.intro⟩

theorem seat104_1452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-6,6)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_697 fit),
    True.intro⟩

theorem seat104_562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_567 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_569 fit),
    True.intro⟩

theorem seat104_1622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_851 fit),
    True.intro⟩

theorem seat104_1214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1278 fit),
    True.intro⟩

theorem seat104_1631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_1636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2465 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_724 fit),
    True.intro⟩

theorem seat104_1486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-4,5)) (tr a (-5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1193 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_571 fit),
    True.intro⟩

#print axioms seat104_1486

end OMA.S_oeis_a225551.SolUpper104
