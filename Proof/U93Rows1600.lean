import U92Receivers
import U93Rows1000
import U93Rows1100
import U93Rows1200
import U93Rows1300
import U93Rows1301
import U93Rows1400
import U93Rows1401
import U93Rows1500
import U93Rows1501

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_22 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 16 (tr a (-1,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_21 fit),
    True.intro⟩

theorem seat93_34 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(3,8)) (children:=[(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_117 fit),
    True.intro⟩

theorem seat93_41 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_36 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_40 fit),
    True.intro⟩

theorem seat93_70 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 16 (tr a (-2,5)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_67 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_69 fit),
    True.intro⟩

theorem seat93_92 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-3,6)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_86 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_687 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_142 fit),
    True.intro⟩

theorem seat93_144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-4,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_86 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_687 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_142 fit),
    True.intro⟩

theorem seat93_147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-2,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(3,8)) (children:=[(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_117 fit),
    True.intro⟩

theorem seat93_149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 16 (tr a (-2,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(3,8)) (children:=[(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_117 fit),
    True.intro⟩

theorem seat93_161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-5,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_365 fit),
    True.intro⟩

theorem seat93_274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_282 fit),
    True.intro⟩

theorem seat93_286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-10,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 16 (tr a (-3,8)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,8),(1,6),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat93_291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-3,8)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat93_292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-5,8)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    True.intro⟩

theorem seat93_370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-3,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (-2,7)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat93_379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 16 (tr a (-3,7)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 16 (tr a (0,5)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_387 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    True.intro⟩

theorem seat93_398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-5,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_83 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_88 fit),
    True.intro⟩

theorem seat93_412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,8⟩) :
    Win n 16 (tr a (-1,4)) (tr a (7,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_21 fit),
    True.intro⟩

theorem seat93_422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 16 (tr a (-1,4)) (tr a (7,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(7,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_874 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_421 fit),
    True.intro⟩

theorem seat93_431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_894 fit),
    True.intro⟩

theorem seat93_436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(5,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_434 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_437 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_435 fit),
    True.intro⟩

theorem seat93_443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 16 (tr a (-4,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_354 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_442 fit),
    True.intro⟩

theorem seat93_449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-5,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_365 fit),
    True.intro⟩

theorem seat93_468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 16 (tr a (-7,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-6,3)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_466 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_467 fit),
    True.intro⟩

theorem seat93_501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(-1,6),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_500 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_861 fit),
    True.intro⟩

theorem seat93_505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 16 (tr a (-2,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_273 fit),
    True.intro⟩

theorem seat93_557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,9⟩) :
    Win n 16 (tr a (-5,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_556 fit),
    True.intro⟩

theorem seat93_574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_569 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_573 fit),
    True.intro⟩

theorem seat93_621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 16 (tr a (-6,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_97 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_610 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_620 fit),
    True.intro⟩

theorem seat93_641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(4,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_640 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_354 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_159 fit),
    True.intro⟩

theorem seat93_643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 16 (tr a (-7,3)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_97 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_610 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_620 fit),
    True.intro⟩

theorem seat93_652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (0,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(2,8)) (children:=[(-1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_651 fit),
    True.intro⟩

theorem seat93_659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(-4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_655 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_656 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_658 fit),
    True.intro⟩

theorem seat93_660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(-3,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_666 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_758 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_760 fit),
    True.intro⟩

theorem seat93_762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 16 (tr a (-3,6)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(-2,8)) (children:=[(-1,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_777 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_979 fit),
    True.intro⟩

theorem seat93_985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_1210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_989 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1209 fit),
    True.intro⟩

theorem seat93_1329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,8)) (tr a (-6,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1328 fit),
    True.intro⟩

theorem seat93_1349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_1429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(-2,8)) (children:=[(-1,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1424 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1428 fit),
    True.intro⟩

theorem seat93_1430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,8)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1328 fit),
    True.intro⟩

theorem seat93_1449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-4,7)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1448 fit),
    True.intro⟩

theorem seat93_1453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat93_1561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_1653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-3,9)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1652 fit),
    True.intro⟩

theorem seat93_1655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 16 (tr a (-3,9)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1654 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    True.intro⟩

theorem seat93_1656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-5,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1328 fit),
    True.intro⟩

theorem seat93_1672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_1673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1654 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    True.intro⟩

theorem seat93_1763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1762 fit),
    True.intro⟩

theorem seat93_1766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,9)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1762 fit),
    True.intro⟩

theorem seat93_1833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 16 (tr a (-5,9)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1829 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1830 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1832 fit),
    True.intro⟩

theorem seat93_2212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 16 (tr a (-7,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1981 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2211 fit),
    True.intro⟩

theorem seat93_2219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_2222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_989 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1209 fit),
    True.intro⟩

theorem seat93_2223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,8)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1328 fit),
    True.intro⟩

theorem seat93_2233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 16 (tr a (-2,9)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_2272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2271 fit),
    True.intro⟩

theorem seat93_2274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-3,9)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1652 fit),
    True.intro⟩

theorem seat93_2287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 16 (tr a (-4,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2280 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2286 fit),
    True.intro⟩

theorem seat93_2314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-4,6)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_2405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 16 (tr a (-5,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_353 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_365 fit),
    True.intro⟩

theorem seat93_2593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 16 (tr a (-7,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2592 fit),
    True.intro⟩

theorem seat93_2602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-4,7)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1448 fit),
    True.intro⟩

theorem seat93_2610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 16 (tr a (-4,8)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1829 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1830 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1831 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1832 fit),
    True.intro⟩

theorem seat93_2614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2613 fit),
    True.intro⟩

theorem seat93_2670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,12⟩) :
    Win n 16 (tr a (-5,8)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,8)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1831 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2637 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2669 fit),
    True.intro⟩

theorem seat93_2712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,12⟩) :
    Win n 16 (tr a (-7,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2711 fit),
    True.intro⟩

theorem seat93_2724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_2784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,9)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2726 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2783 fit),
    True.intro⟩

theorem seat93_2794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_2837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2836 fit),
    True.intro⟩

theorem seat93_2842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_2970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 16 (tr a (-1,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,5)) (children:=[(-1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2969 fit),
    True.intro⟩

theorem seat93_2973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2967 fit),
    True.intro⟩

theorem seat93_3035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,8)) (tr a (0,6)) := by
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

theorem seat93_3043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    True.intro⟩

theorem seat93_3111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3086 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3110 fit),
    True.intro⟩

theorem seat93_3114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-3,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3113 fit),
    True.intro⟩

theorem seat93_3116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 16 (tr a (-1,9)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(1,5)) (children:=[(-1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2969 fit),
    True.intro⟩

theorem seat93_3117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1560 fit),
    True.intro⟩

theorem seat93_3119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2836 fit),
    True.intro⟩

theorem seat93_3146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3145 fit),
    True.intro⟩

theorem seat93_3157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3151 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3156 fit),
    True.intro⟩

theorem seat93_3158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2829 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2836 fit),
    True.intro⟩

theorem seat93_3163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-3,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3162 fit),
    True.intro⟩

theorem seat93_3170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3167 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3168 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3169 fit),
    True.intro⟩

theorem seat93_3173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (4,8)) (tr a (0,6)) := by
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

theorem seat93_3174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 16 (tr a (-2,10)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,8)) (children:=[(-1,6),(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    True.intro⟩

theorem seat93_3175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-3,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3159 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3162 fit),
    True.intro⟩

theorem seat93_3176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1652 fit),
    True.intro⟩

theorem seat93_3180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,12⟩) :
    Win n 16 (tr a (-3,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3034 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3179 fit),
    True.intro⟩

theorem seat93_3246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3245 fit),
    True.intro⟩

theorem seat93_3254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2725 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2726 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2783 fit),
    True.intro⟩

theorem seat93_3263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-4,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3145 fit),
    True.intro⟩

theorem seat93_3264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-4,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2271 fit),
    True.intro⟩

theorem seat93_3337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 16 (tr a (-6,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,9)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2271 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3336 fit),
    True.intro⟩

theorem seat93_3339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 16 (tr a (-3,9)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2270 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2271 fit),
    True.intro⟩

theorem seat93_3445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3444 fit),
    True.intro⟩

theorem seat93_3446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3245 fit),
    True.intro⟩

theorem seat93_3468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,10)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3245 fit),
    True.intro⟩

theorem seat93_3469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 16 (tr a (-5,10)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,9)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2280 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2286 fit),
    True.intro⟩

theorem seat93_3523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 16 (tr a (-7,10)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,9)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3470 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3522 fit),
    True.intro⟩

theorem seat93_3556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 16 (tr a (-7,10)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-7,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3548 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3549 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3555 fit),
    True.intro⟩

theorem seat93_3560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 16 (tr a (-7,10)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,9)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3557 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3559 fit),
    True.intro⟩

theorem seat93_3635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,5,13⟩) :
    Win n 16 (tr a (-9,10)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3602 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3608 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3634 fit),
    True.intro⟩

theorem seat93_3695 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat93_3698 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-3,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(3,9)) (children:=[(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    True.intro⟩

theorem seat93_3721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 16 (tr a (-5,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3699 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3720 fit),
    True.intro⟩

theorem seat93_3757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,11⟩) :
    Win n 16 (tr a (-5,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-5,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3734 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3756 fit),
    True.intro⟩

theorem seat93_3772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,11⟩) :
    Win n 16 (tr a (-7,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3758 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3771 fit),
    True.intro⟩

theorem seat93_3804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 16 (tr a (-7,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2592 fit),
    True.intro⟩

theorem seat93_3890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 16 (tr a (-9,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3889 fit),
    True.intro⟩

theorem seat93_3894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 16 (tr a (-7,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2475 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2592 fit),
    True.intro⟩

theorem seat93_3995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 16 (tr a (-8,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-7,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3914 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3994 fit),
    True.intro⟩

theorem seat93_4028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-1,4)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_21 fit),
    True.intro⟩

theorem seat93_4034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 16 (tr a (-1,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_21 fit),
    True.intro⟩

theorem seat93_4038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,9⟩) :
    Win n 16 (tr a (-3,4)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-3,4)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_425 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_894 fit),
    True.intro⟩

theorem seat93_4068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 16 (tr a (-5,4)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_556 fit),
    True.intro⟩

#print axioms seat93_4068

end OMA.S_oeis_a225551.SolUpper93
