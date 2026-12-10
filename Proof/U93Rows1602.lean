import U92Receivers
import U93Rows1204
import U93Rows1300
import U93Rows1301
import U93Rows1303
import U93Rows1400
import U93Rows1402
import U93Rows1403
import U93Rows1500
import U93Rows1501
import U93Rows1502

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_7114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,5⟩) :
    Win n 16 (tr a (-12,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7113 fit),
    True.intro⟩

theorem seat93_7118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,5⟩) :
    Win n 16 (tr a (-13,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=15) (u:=(-12,2)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7113 fit),
    True.intro⟩

theorem seat93_7134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,6⟩) :
    Win n 16 (tr a (-9,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-9,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4554 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4555 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4559 fit),
    True.intro⟩

theorem seat93_7135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,6⟩) :
    Win n 16 (tr a (-11,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7113 fit),
    True.intro⟩

theorem seat93_7153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,5⟩) :
    Win n 16 (tr a (-11,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-11,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7113 fit),
    True.intro⟩

theorem seat93_7171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,5⟩) :
    Win n 16 (tr a (-13,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-12,1)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7169 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7170 fit),
    True.intro⟩

theorem seat93_7189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-1,5)) (t:=(-2,8)) (children:=[(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_40 fit),
    True.intro⟩

theorem seat93_7191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 16 (tr a (-1,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_646 fit),
    True.intro⟩

theorem seat93_7210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(-2,8)) (children:=[(-1,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7207 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7208 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7209 fit),
    True.intro⟩

theorem seat93_7211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 16 (tr a (-3,7)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-3,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_91 fit),
    True.intro⟩

theorem seat93_7216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 16 (tr a (-3,6)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(-3,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7213 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7215 fit),
    True.intro⟩

theorem seat93_7262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 16 (tr a (-4,8)) (tr a (-3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1328 fit),
    True.intro⟩

theorem seat93_7268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 16 (tr a (-4,7)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_652 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1448 fit),
    True.intro⟩

theorem seat93_7365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (-1,4)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(-3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6660 fit),
    True.intro⟩

theorem seat93_7368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (-1,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    True.intro⟩

theorem seat93_7378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 16 (tr a (-2,5)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(-3,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7372 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7376 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7377 fit),
    True.intro⟩

theorem seat93_7385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 16 (tr a (0,5)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(0,5)) (t:=(3,8)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    True.intro⟩

theorem seat93_7416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 16 (tr a (-4,6)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7408 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7415 fit),
    True.intro⟩

#print axioms seat93_7416

end OMA.S_oeis_a225551.SolUpper93
