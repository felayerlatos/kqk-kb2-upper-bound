import U92Plan08

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat92_900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,8,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_890 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_899 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_872 fit),
    True.intro⟩

theorem seat92_901 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,8,12⟩) :
    Win n 20 (tr a (-5,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_889 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_880 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_900 fit),
    True.intro⟩

theorem seat92_902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,9,12⟩) :
    Win n 24 (tr a (-5,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-4,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_881 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_901 fit),
    True.intro⟩

theorem seat92_903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,12⟩) :
    Win n 25 (tr a (-5,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_720 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_882 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_902 fit),
    True.intro⟩

theorem seat92_904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_98 fit),
    True.intro⟩

theorem seat92_905 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 16 (tr a (-3,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_427 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_430 fit),
    True.intro⟩

theorem seat92_906 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 17 (tr a (-4,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,5)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_904 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2295 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_2296 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_905 fit),
    True.intro⟩

theorem seat92_907 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,10⟩) :
    Win n 18 (tr a (-4,6)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2096 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_693 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_906 fit),
    True.intro⟩

theorem seat92_908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-4,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat92_909 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_697 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_698 fit),
    True.intro⟩

theorem seat92_910 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_521 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_840 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_909 fit),
    True.intro⟩

theorem seat92_911 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 12 (tr a (-3,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_696 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_697 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_698 fit),
    True.intro⟩

theorem seat92_912 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat92_913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_299 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_630 fit),
    True.intro⟩

theorem seat92_914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 11 (tr a (-4,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_846 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_847 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat92_915 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_850 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_914 fit),
    True.intro⟩

theorem seat92_916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,10⟩) :
    Win n 14 (tr a (-4,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat92_917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_916 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat92_918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 20 (tr a (-5,6)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-5,6)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_908 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_917 fit),
    True.intro⟩

theorem seat92_919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 15 (tr a (-4,5)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_124 fit),
    True.intro⟩

theorem seat92_920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 19 (tr a (-4,5)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_352 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_706 fit),
    True.intro⟩

theorem seat92_921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 13 (tr a (-4,5)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_645 fit),
    True.intro⟩

theorem seat92_922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 18 (tr a (-5,5)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,5)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_649 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2116 fit),
    True.intro⟩

theorem seat92_923 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 22 (tr a (-5,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_459 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_537 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_568 fit),
    True.intro⟩

theorem seat92_924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 23 (tr a (-6,6)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-5,5)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_923 fit),
    True.intro⟩

theorem seat92_925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,9,12⟩) :
    Win n 25 (tr a (-7,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-6,6)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_918 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_924 fit),
    True.intro⟩

theorem seat92_926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,10,12⟩) :
    Win n 26 (tr a (-5,4)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-6,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_719 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_903 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_925 fit),
    True.intro⟩

theorem seat92_927 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,11⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_613 fit),
    True.intro⟩

theorem seat92_928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 20 (tr a (-3,4)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,4)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_388 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_440 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_449 fit),
    True.intro⟩

theorem seat92_929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 19 (tr a (-2,5)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_434 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_439 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_352 fit),
    True.intro⟩

theorem seat92_930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 18 (tr a (-1,6)) (tr a (-6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,6)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_655 fit),
    True.intro⟩

theorem seat92_931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 19 (tr a (0,6)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,6)) (t:=(5,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_930 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_350 fit),
    True.intro⟩

theorem seat92_932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (8,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_888 fit),
    True.intro⟩

theorem seat92_934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 16 (tr a (-5,8)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-4,7)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_249 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_555 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_326 fit),
    True.intro⟩

theorem seat92_935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 17 (tr a (-4,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat92_936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat92_937 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (8,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(8,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_932 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_936 fit),
    True.intro⟩

theorem seat92_938 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (-10,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_939 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-11,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_888 fit),
    True.intro⟩

theorem seat92_940 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-11,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat92_941 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-10,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-10,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_940 fit),
    True.intro⟩

theorem seat92_942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 20 (tr a (0,7)) (tr a (7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(-9,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_937 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_941 fit),
    True.intro⟩

theorem seat92_943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_421 fit),
    True.intro⟩

theorem seat92_944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (7,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_421 fit),
    True.intro⟩

theorem seat92_945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat92_946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 16 (tr a (-3,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_887 fit),
    True.intro⟩

theorem seat92_947 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-3,7)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_694 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_945 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_946 fit),
    True.intro⟩

theorem seat92_948 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,8)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_488 fit),
    True.intro⟩

theorem seat92_949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_888 fit),
    True.intro⟩

theorem seat92_950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat92_951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(6,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_949 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_950 fit),
    True.intro⟩

theorem seat92_952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,10⟩) :
    Win n 20 (tr a (-2,7)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(7,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_937 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_951 fit),
    True.intro⟩

theorem seat92_953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,11,10⟩) :
    Win n 21 (tr a (0,6)) (tr a (6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-1,7)) (t:=(6,10)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_942 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_952 fit),
    True.intro⟩

theorem seat92_954 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,10⟩) :
    Win n 22 (tr a (-2,5)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-1,6)) (t:=(5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_931 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_953 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_531 fit),
    True.intro⟩

theorem seat92_955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,10⟩) :
    Win n 23 (tr a (-3,4)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-3,5)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_954 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_537 fit),
    True.intro⟩

theorem seat92_956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,11⟩) :
    Win n 24 (tr a (-4,4)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-4,4)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_955 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_569 fit),
    True.intro⟩

theorem seat92_957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 25 (tr a (-4,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=24) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_683 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_704 fit),
    True.intro⟩

theorem seat92_958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 24 (tr a (-2,6)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-2,6)) (t:=(4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_670 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_682 fit),
    True.intro⟩

theorem seat92_959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,11⟩) :
    Win n 21 (tr a (0,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_674 fit),
    True.intro⟩

theorem seat92_960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,11⟩) :
    Win n 14 (tr a (-2,7)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat92_961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_865 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_866 fit),
    True.intro⟩

theorem seat92_962 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 21 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_961 fit),
    True.intro⟩

theorem seat92_963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 21 (tr a (-1,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_872 fit),
    True.intro⟩

theorem seat92_964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,11⟩) :
    Win n 18 (tr a (-2,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_660 fit),
    True.intro⟩

theorem seat92_965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 22 (tr a (-2,7)) (tr a (-1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,7)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_963 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_964 fit),
    True.intro⟩

theorem seat92_966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 23 (tr a (-1,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=22) (u:=(-1,7)) (t:=(0,11)) (children:=[(-1,9),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_965 fit),
    True.intro⟩

theorem seat92_967 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-7,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_873 fit),
    True.intro⟩

theorem seat92_968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_873 fit),
    True.intro⟩

theorem seat92_969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,12⟩) :
    Win n 23 (tr a (-1,7)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_968 fit),
    True.intro⟩

theorem seat92_970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 22 (tr a (-2,7)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,7)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_963 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_964 fit),
    True.intro⟩

theorem seat92_971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,11⟩) :
    Win n 15 (tr a (-2,7)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat92_972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 21 (tr a (-2,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_871 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_872 fit),
    True.intro⟩

theorem seat92_973 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 21 (tr a (-3,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_961 fit),
    True.intro⟩

theorem seat92_974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 22 (tr a (-3,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_973 fit),
    True.intro⟩

theorem seat92_975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 22 (tr a (-1,8)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_873 fit),
    True.intro⟩

theorem seat92_976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,13,12⟩) :
    Win n 23 (tr a (0,8)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(0,8)) (t:=(3,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_975 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_865 fit),
    True.intro⟩

theorem seat92_977 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 20 (tr a (-2,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_870 fit),
    True.intro⟩

theorem seat92_978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,12,12⟩) :
    Win n 24 (tr a (-2,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-1,8)) (t:=(4,11)) (children:=[(-1,10),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_977 fit),
    True.intro⟩

theorem seat92_979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_864 fit),
    True.intro⟩

theorem seat92_980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 21 (tr a (-3,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(1,11)) (children:=[(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_961 fit),
    True.intro⟩

theorem seat92_981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 22 (tr a (-4,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_891 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_979 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_980 fit),
    True.intro⟩

theorem seat92_982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 23 (tr a (-4,7)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-3,8)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_981 fit),
    True.intro⟩

theorem seat92_983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,12⟩) :
    Win n 25 (tr a (-3,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_978 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_982 fit),
    True.intro⟩

theorem seat92_984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 26 (tr a (-2,6)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-2,7)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,13,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_969 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_974 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_983 fit),
    True.intro⟩

theorem seat92_985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,12⟩) :
    Win n 25 (tr a (-4,6)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-3,7)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_877 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_978 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_982 fit),
    True.intro⟩

theorem seat92_986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,12⟩) :
    Win n 27 (tr a (-4,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_720 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_883 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_985 fit),
    True.intro⟩

theorem seat92_987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 18 (tr a (-4,7)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_702 fit),
    True.intro⟩

theorem seat92_988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_604 fit),
    True.intro⟩

theorem seat92_989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat92_990 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_98 fit),
    True.intro⟩

theorem seat92_991 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_47 fit),
    True.intro⟩

theorem seat92_992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_244 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_991 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_167 fit),
    True.intro⟩

theorem seat92_993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 13 (tr a (-3,5)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_990 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_356 fit),
    True.intro⟩

theorem seat92_994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 17 (tr a (-4,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,5)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_904 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_993 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_647 fit),
    True.intro⟩

theorem seat92_995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 18 (tr a (-3,6)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(0,6),(0,8),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_692 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_988 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_693 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_432 fit),
    True.intro⟩

theorem seat92_996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 17 (tr a (-3,6)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_692 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_432 fit),
    True.intro⟩

theorem seat92_997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 18 (tr a (-4,6)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_988 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_693 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_994 fit),
    True.intro⟩

theorem seat92_998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 22 (tr a (-4,6)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,7)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_972 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_973 fit),
    True.intro⟩

theorem seat92_999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 23 (tr a (-5,7)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-4,6)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat92_998 fit),
    True.intro⟩

#print axioms seat92_999

end OMA.S_oeis_a225551.SolUpper92
