import U92Plan09

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat92_1000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 24 (tr a (-6,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-5,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_987 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_982 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_999 fit),
    True.intro⟩

theorem seat92_1001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,12⟩) :
    Win n 26 (tr a (-6,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_883 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1000 fit),
    True.intro⟩

theorem seat92_1002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,12⟩) :
    Win n 28 (tr a (-4,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=27) (u:=(-5,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_957 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_986 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_719 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1001 fit),
    True.intro⟩

theorem seat92_1003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 19 (tr a (-4,5)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_352 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_448 fit),
    True.intro⟩

theorem seat92_1004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,12⟩) :
    Win n 26 (tr a (-4,5)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-5,6)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_883 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1000 fit),
    True.intro⟩

theorem seat92_1005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 23 (tr a (-5,5)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-4,6)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_998 fit),
    True.intro⟩

theorem seat92_1006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,9,12⟩) :
    Win n 27 (tr a (-6,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=26) (u:=(-5,5)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_1003 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1004 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_1005 fit),
    True.intro⟩

#print axioms seat92_1006

end OMA.S_oeis_a225551.SolUpper92
