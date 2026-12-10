import U104Foot0200
import U104Foot0300
import U104Foot0400
import U91Graph01
import U91Graph20
import U91HighGraph00
import U91HighGraph01
import U91HighGraph11
import U91HighGraph12
import U91HighGraph13
import U91HighGraph16
import U91HighGraph18
import U91HighGraph24
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U94Feet0300
import U94Feet0400
import U94Finish
import U95Root
import U96Foot0300
import U96Foot0400
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_432 fit),
    True.intro⟩

theorem seat104_783 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_90 fit),
    True.intro⟩

theorem seat104_446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_874 fit),
    True.intro⟩

theorem seat104_1063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (6,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    True.intro⟩

theorem seat104_825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(1,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1131 fit),
    True.intro⟩

theorem seat104_326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_145 fit),
    True.intro⟩

theorem seat104_131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_419 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_143 fit),
    True.intro⟩

theorem seat104_465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1836 fit),
    True.intro⟩

theorem seat104_89 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_99 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_90 fit),
    True.intro⟩

theorem seat104_504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_142 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_143 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_324 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_323 fit),
    True.intro⟩

theorem seat104_1239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_320 fit),
    True.intro⟩

theorem seat104_21 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1836 fit),
    True.intro⟩

theorem seat104_539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-4,5)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1836 fit),
    True.intro⟩

theorem seat104_680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,5⟩) :
    Win n 5 (tr a (-2,5)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1876 fit),
    True.intro⟩

theorem seat104_1621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat104_726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 5 (tr a (-5,4)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-5,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2470 fit),
    True.intro⟩

theorem seat104_973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_701 fit),
    True.intro⟩

theorem seat104_1671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,5⟩) :
    Win n 5 (tr a (-1,5)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    True.intro⟩

theorem seat104_1673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_1713 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_174 fit),
    True.intro⟩

theorem seat104_1676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2470 fit),
    True.intro⟩

theorem seat104_1677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_874 fit),
    True.intro⟩

theorem seat104_400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 5 (tr a (-3,5)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1310 fit),
    True.intro⟩

theorem seat104_1371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,6)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_186 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_2055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_185 fit),
    True.intro⟩

theorem seat104_1929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,0)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_1930 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1931 fit),
    True.intro⟩

theorem seat104_3124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (0,5)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

theorem seat104_2489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,4)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_707 fit),
    True.intro⟩

theorem seat104_2491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_524 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_191 fit),
    True.intro⟩

theorem seat104_2493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(3,6)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1392 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1395 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1397 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1398 fit),
    True.intro⟩

theorem seat104_3715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_145 fit),
    True.intro⟩

theorem seat104_3720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 5 (tr a (-2,3)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1658 fit),
    True.intro⟩

theorem seat104_3722 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,6)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_181 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_0 fit),
    True.intro⟩

theorem seat104_3352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 5 (tr a (-2,3)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1658 fit),
    True.intro⟩

theorem seat104_3354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,5⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,5)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_26 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_27 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_24 fit),
    True.intro⟩

theorem seat104_2777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 5 (tr a (0,5)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_100 fit),
    True.intro⟩

#print axioms seat104_2777

end OMA.S_oeis_a225551.SolUpper104
