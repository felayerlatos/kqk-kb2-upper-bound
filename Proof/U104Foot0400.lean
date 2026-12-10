import U104Foot0300
import U91HighGraph00
import U91HighGraph01
import U91HighGraph02
import U91HighGraph11
import U91HighGraph12
import U91HighGraph13
import U91HighGraph15
import U93Rows0200
import U93Rows0300
import U94Finish
import U95Root
import U96Foot0300
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1392 fit),
    True.intro⟩

theorem seat104_90 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem seat104_142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat104_95 fit),
    True.intro⟩

theorem seat104_143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_212 fit),
    True.intro⟩

theorem seat104_1513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1549 fit),
    True.intro⟩

theorem seat104_1072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat104_275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_191 fit),
    True.intro⟩

theorem seat104_1384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat104_1931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat104_2492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1132 fit),
    True.intro⟩

theorem seat104_1395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    True.intro⟩

theorem seat104_3718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_43 fit),
    True.intro⟩

theorem seat104_3719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,3⟩) :
    Win n 4 (tr a (-2,3)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_199 fit),
    True.intro⟩

theorem seat104_3351 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,3⟩) :
    Win n 4 (tr a (-2,3)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_199 fit),
    True.intro⟩

#print axioms seat104_3351

end OMA.S_oeis_a225551.SolUpper104
