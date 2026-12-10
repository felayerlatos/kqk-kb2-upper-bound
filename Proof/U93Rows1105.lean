import U92Receivers
import U93Rows0803
import U93Rows0804
import U93Rows0900
import U93Rows0904
import U93Rows1003
import U93Rows1004
import U93Rows1005

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_7102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,2⟩) :
    Win n 11 (tr a (-9,1)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7018 fit),
    True.intro⟩

theorem seat93_7103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,2⟩) :
    Win n 11 (tr a (-11,1)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6537 fit),
    True.intro⟩

theorem seat93_7105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,2⟩) :
    Win n 11 (tr a (-11,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6537 fit),
    True.intro⟩

theorem seat93_7109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,4⟩) :
    Win n 11 (tr a (-10,0)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7068 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7069 fit),
    True.intro⟩

theorem seat93_7139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,3⟩) :
    Win n 11 (tr a (-9,1)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6450 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6464 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6468 fit),
    True.intro⟩

theorem seat93_7141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,3⟩) :
    Win n 11 (tr a (-10,1)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,1)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6514 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_6516 fit),
    True.intro⟩

theorem seat93_7142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,0)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-9,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6559 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6565 fit),
    True.intro⟩

theorem seat93_7143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,3⟩) :
    Win n 11 (tr a (-9,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7063 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7064 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7066 fit),
    True.intro⟩

theorem seat93_7144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,3⟩) :
    Win n 11 (tr a (-11,0)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-10,0)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7068 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_7069 fit),
    True.intro⟩

theorem seat93_7147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,3⟩) :
    Win n 11 (tr a (-11,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_6537 fit),
    True.intro⟩

theorem seat93_7157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,2,2⟩) :
    Win n 11 (tr a (-12,0)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=10) (u:=(-11,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_7085 fit),
    True.intro⟩

theorem seat93_7161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 11 (tr a (-8,0)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-8,0)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4469 fit),
    True.intro⟩

theorem seat93_7185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 11 (tr a (-4,5)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_23 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_92 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_93 fit),
    True.intro⟩

theorem seat93_7200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 11 (tr a (-2,6)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_110 fit),
    True.intro⟩

theorem seat93_7363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,7⟩) :
    Win n 11 (tr a (-2,4)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,4)) (t:=(-2,6)) (children:=[(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7361 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7362 fit),
    True.intro⟩

theorem seat93_7373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 11 (tr a (-2,5)) (tr a (-2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_77 fit),
    True.intro⟩

theorem seat93_7409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 11 (tr a (-2,6)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_84 fit),
    True.intro⟩

#print axioms seat93_7409

end OMA.S_oeis_a225551.SolUpper93
