import U92Receivers
import U93Rows1100
import U93Rows1104
import U93Rows1105
import U93Rows1200
import U93Rows1204
import U93Rows1303

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_7164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 14 (tr a (-9,0)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,0)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6983 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6991 fit),
    True.intro⟩

theorem seat93_7168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,5⟩) :
    Win n 14 (tr a (-11,0)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,0)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7167 fit),
    True.intro⟩

theorem seat93_7170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,5⟩) :
    Win n 14 (tr a (-12,1)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-12,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7107 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_7111 fit),
    True.intro⟩

theorem seat93_7203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(-2,7)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7202 fit),
    True.intro⟩

theorem seat93_7204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-3,6)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_7208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-4,7)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat93_7214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 14 (tr a (-4,6)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_776 fit),
    True.intro⟩

theorem seat93_7364 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 14 (tr a (-1,4)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,4)) (t:=(-2,7)) (children:=[(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_547 fit),
    True.intro⟩

theorem seat93_7376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 14 (tr a (-3,5)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(-3,7)) (children:=[(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7373 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7374 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7375 fit),
    True.intro⟩

theorem seat93_7415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-4,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,6)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7413 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_7414 fit),
    True.intro⟩

#print axioms seat93_7415

end OMA.S_oeis_a225551.SolUpper93
