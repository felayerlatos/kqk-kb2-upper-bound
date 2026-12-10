import U92Receivers
import U93Rows0100
import U93Rows0200

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_45 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_98 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_99 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    True.intro⟩

theorem seat93_102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (0,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,2)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_106 fit),
    True.intro⟩

theorem seat93_110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_218 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_109 fit),
    True.intro⟩

theorem seat93_115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    True.intro⟩

theorem seat93_122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,4⟩) :
    Win n 3 (tr a (0,4)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat93_129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,8)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_167 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_168 fit),
    True.intro⟩

theorem seat93_170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1333 fit),
    True.intro⟩

theorem seat93_173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,8)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_178 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_179 fit),
    True.intro⟩

theorem seat93_188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-2,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1614 fit),
    True.intro⟩

theorem seat93_189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_202 fit),
    True.intro⟩

theorem seat93_209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,8)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_178 fit),
    True.intro⟩

theorem seat93_210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    True.intro⟩

theorem seat93_216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat93_235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_234 fit),
    True.intro⟩

theorem seat93_251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat93_322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_119 fit),
    True.intro⟩

theorem seat93_324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat93_328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_327 fit),
    True.intro⟩

theorem seat93_329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-3,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_120 fit),
    True.intro⟩

theorem seat93_709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_109 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_218 fit),
    True.intro⟩

theorem seat93_711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat93_715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-7,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_714 fit),
    True.intro⟩

theorem seat93_716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 3 (tr a (-2,2)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat93_895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,3⟩) :
    Win n 3 (tr a (-3,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2244 fit),
    True.intro⟩

theorem seat93_898 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (-3,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_120 fit),
    True.intro⟩

theorem seat93_918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 3 (tr a (-3,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(3,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_917 fit),
    True.intro⟩

theorem seat93_921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-2,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2244 fit),
    True.intro⟩

theorem seat93_928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,3⟩) :
    Win n 3 (tr a (-2,1)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,2)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_40 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_41 fit),
    True.intro⟩

theorem seat93_930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 3 (tr a (-2,1)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2244 fit),
    True.intro⟩

theorem seat93_931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,4⟩) :
    Win n 3 (tr a (-2,1)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2244 fit),
    True.intro⟩

theorem seat93_1099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_325 fit),
    True.intro⟩

theorem seat93_1104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,12⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1103 fit),
    True.intro⟩

theorem seat93_1105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_1106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_1298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_796 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_795 fit),
    True.intro⟩

theorem seat93_1300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat93_1303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1302 fit),
    True.intro⟩

theorem seat93_1310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_1461 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1460 fit),
    True.intro⟩

theorem seat93_1462 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_1463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_1466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1464 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1465 fit),
    True.intro⟩

theorem seat93_1472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1470 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1471 fit),
    True.intro⟩

theorem seat93_1480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1470 fit),
    True.intro⟩

theorem seat93_1482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    True.intro⟩

theorem seat93_1483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1333 fit),
    True.intro⟩

theorem seat93_1514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1464 fit),
    True.intro⟩

theorem seat93_1516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    True.intro⟩

theorem seat93_1517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat93_1518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,9)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_1532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,9)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1531 fit),
    True.intro⟩

theorem seat93_1534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,9⟩) :
    Win n 3 (tr a (0,3)) (tr a (7,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1112 fit),
    True.intro⟩

theorem seat93_1536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1535 fit),
    True.intro⟩

theorem seat93_1713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_71 fit),
    True.intro⟩

theorem seat93_1714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    True.intro⟩

theorem seat93_1724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,4⟩) :
    Win n 3 (tr a (0,4)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_71 fit),
    True.intro⟩

theorem seat93_1729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(7,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_712 fit),
    True.intro⟩

theorem seat93_1734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,13⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-9,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1733 fit),
    True.intro⟩

theorem seat93_1953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(7,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat92_822 fit),
    True.intro⟩

theorem seat93_1955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (8,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_71 fit),
    True.intro⟩

theorem seat93_1958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-9,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-9,3)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_1957 fit),
    True.intro⟩

theorem seat93_1959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,13⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,13)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_1960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,13⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,13)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_2335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,3⟩) :
    Win n 3 (tr a (-2,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(1,3)) (children:=[(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2244 fit),
    True.intro⟩

theorem seat93_2337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,2⟩) :
    Win n 3 (tr a (-3,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(3,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_917 fit),
    True.intro⟩

theorem seat93_2375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 3 (tr a (-2,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(3,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_917 fit),
    True.intro⟩

theorem seat93_2439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 3 (tr a (-2,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,1)) (t:=(3,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_917 fit),
    True.intro⟩

theorem seat93_2846 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2845 fit),
    True.intro⟩

theorem seat93_2853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2852 fit),
    True.intro⟩

theorem seat93_2855 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_2858 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2857 fit),
    True.intro⟩

theorem seat93_2859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_2861 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2844 fit),
    True.intro⟩

theorem seat93_2863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat93_2866 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2865 fit),
    True.intro⟩

theorem seat93_2886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2851 fit),
    True.intro⟩

theorem seat93_2888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    True.intro⟩

theorem seat93_2889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1333 fit),
    True.intro⟩

theorem seat93_2930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2865 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2864 fit),
    True.intro⟩

theorem seat93_2932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    True.intro⟩

theorem seat93_2933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat93_2934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_2948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (7,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(7,10)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2947 fit),
    True.intro⟩

theorem seat93_2950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (8,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_170 fit),
    True.intro⟩

theorem seat93_2952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-9,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-9,10)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2951 fit),
    True.intro⟩

theorem seat93_3282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,12⟩) :
    Win n 3 (tr a (-1,3)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(8,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1101 fit),
    True.intro⟩

theorem seat93_3284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,9,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_170 fit),
    True.intro⟩

theorem seat93_3285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_4746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1121 fit),
    True.intro⟩

theorem seat93_4852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4850 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4851 fit),
    True.intro⟩

theorem seat93_4854 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    True.intro⟩

theorem seat93_4857 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4855 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4856 fit),
    True.intro⟩

theorem seat93_4863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4861 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4862 fit),
    True.intro⟩

theorem seat93_4865 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_4868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4867 fit),
    True.intro⟩

theorem seat93_4869 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_4871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-3,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-3,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4850 fit),
    True.intro⟩

theorem seat93_4880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4861 fit),
    True.intro⟩

theorem seat93_4882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    True.intro⟩

theorem seat93_4885 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-6,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-6,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4884 fit),
    True.intro⟩

theorem seat93_4942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4855 fit),
    True.intro⟩

theorem seat93_4944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    True.intro⟩

theorem seat93_4945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1333 fit),
    True.intro⟩

theorem seat93_4973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    True.intro⟩

theorem seat93_4974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_2 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    True.intro⟩

theorem seat93_4975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (7,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_16 fit),
    True.intro⟩

theorem seat93_4976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4883 fit),
    True.intro⟩

theorem seat93_4983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (8,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(8,11)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4982 fit),
    True.intro⟩

theorem seat93_4985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,9,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (9,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1118 fit),
    True.intro⟩

theorem seat93_4987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-10,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-10,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4986 fit),
    True.intro⟩

theorem seat93_5239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,9,13⟩) :
    Win n 3 (tr a (-1,3)) (tr a (9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(9,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1733 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1731 fit),
    True.intro⟩

theorem seat93_5241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,10,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1121 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1118 fit),
    True.intro⟩

theorem seat93_5245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,15⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-11,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-11,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5242 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,1,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5244 fit),
    True.intro⟩

theorem seat93_5246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,14⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,14)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    True.intro⟩

theorem seat93_5247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,14⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,14)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_28 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_31 fit),
    True.intro⟩

theorem seat93_5358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-10,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-10,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,9,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_5354 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_5357 fit),
    True.intro⟩

#print axioms seat93_5358

end OMA.S_oeis_a225551.SolUpper93
