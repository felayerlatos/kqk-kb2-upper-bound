import U91HighGraph19

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_2000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1993 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1999 fit),
    True.intro⟩

theorem highSeat91_2001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1043 fit),
    True.intro⟩

theorem highSeat91_2002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1978 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1009 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1010 fit),
    True.intro⟩

theorem highSeat91_2003 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_986 fit),
    True.intro⟩

theorem highSeat91_2004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2000 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2001 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2003 fit),
    True.intro⟩

theorem highSeat91_2005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1998 fit),
    True.intro⟩

theorem highSeat91_2006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1992 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2004 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2005 fit),
    True.intro⟩

theorem highSeat91_2007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1402 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1404 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1405 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1166 fit),
    True.intro⟩

theorem highSeat91_2008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1937 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_944 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1941 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1942 fit),
    True.intro⟩

theorem highSeat91_2009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1289 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1290 fit),
    True.intro⟩

theorem highSeat91_2010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1168 fit),
    True.intro⟩

theorem highSeat91_2011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 11 (tr a (-3,7)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1141 fit),
    True.intro⟩

theorem highSeat91_2012 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 13 (tr a (-3,7)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2009 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2011 fit),
    True.intro⟩

theorem highSeat91_2013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,12⟩) :
    Win n 14 (tr a (-1,8)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(3,8)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1913 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1950 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2012 fit),
    True.intro⟩

theorem highSeat91_2014 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 14 (tr a (-1,8)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1812 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1814 fit),
    True.intro⟩

theorem highSeat91_2015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-1,6)) (tr a (-4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,6)) (t:=(2,8)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1931 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1306 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1934 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1935 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1936 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1943 fit),
    True.intro⟩

theorem highSeat91_2016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,12⟩) :
    Win n 13 (tr a (0,7)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,6)) (t:=(3,8)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2015 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1931 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1305 fit),
    True.intro⟩

theorem highSeat91_2017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,12⟩) :
    Win n 10 (tr a (0,7)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(3,8)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1304 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1305 fit),
    True.intro⟩

theorem highSeat91_2018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,8)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1946 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1305 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1936 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1947 fit),
    True.intro⟩

theorem highSeat91_2019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,7)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1948 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    True.intro⟩

theorem highSeat91_2020 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2018 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    True.intro⟩

theorem highSeat91_2021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,12⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1390 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1409 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1410 fit),
    True.intro⟩

theorem highSeat91_2022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    True.intro⟩

theorem highSeat91_2023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,12⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8)) (children:=[(-1,4),(-1,6),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2013 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2021 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2022 fit),
    True.intro⟩

theorem highSeat91_2024 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,12⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2014 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2022 fit),
    True.intro⟩

theorem highSeat91_2025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 13 (tr a (-2,8)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,8)) (children:=[(-1,4),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1390 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1410 fit),
    True.intro⟩

theorem highSeat91_2026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2019 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2020 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2022 fit),
    True.intro⟩

theorem highSeat91_2027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,10,12⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2023 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2024 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2026 fit),
    True.intro⟩

theorem highSeat91_2028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,12⟩) :
    Win n 17 (tr a (-1,9)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(0,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,10,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2027 fit),
    True.intro⟩

theorem highSeat91_2029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1291 fit),
    True.intro⟩

theorem highSeat91_2030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 14 (tr a (-2,8)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1389 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1411 fit),
    True.intro⟩

theorem highSeat91_2031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 15 (tr a (-2,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1416 fit),
    True.intro⟩

theorem highSeat91_2032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(-1,6),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2029 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2030 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2031 fit),
    True.intro⟩

theorem highSeat91_2033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 18 (tr a (-2,9)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2028 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2032 fit),
    True.intro⟩

theorem highSeat91_2034 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 19 (tr a (-3,9)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2033 fit),
    True.intro⟩

theorem highSeat91_2035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 20 (tr a (-1,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2034 fit),
    True.intro⟩

theorem highSeat91_2036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 16 (tr a (-2,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1413 fit),
    True.intro⟩

theorem highSeat91_2037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 21 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2036 fit),
    True.intro⟩

theorem highSeat91_2038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 16 (tr a (-3,9)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=15) (u:=(-2,8)) (t:=(1,10)) (children:=[(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1413 fit),
    True.intro⟩

theorem highSeat91_2039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-2,9)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2038 fit),
    True.intro⟩

theorem highSeat91_2040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 20 (tr a (-3,9)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2034 fit),
    True.intro⟩

theorem highSeat91_2041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,14,12⟩) :
    Win n 21 (tr a (-1,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=20) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2040 fit),
    True.intro⟩

theorem highSeat91_2042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 19 (tr a (-3,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2033 fit),
    True.intro⟩

theorem highSeat91_2043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 22 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(2,11)) (children:=[(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2042 fit),
    True.intro⟩

theorem highSeat91_2044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,12⟩) :
    Win n 23 (tr a (-1,8)) (tr a (-6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2043 fit),
    True.intro⟩

theorem highSeat91_2045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,12⟩) :
    Win n 23 (tr a (-1,8)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=22) (u:=(-1,8)) (t:=(-2,11)) (children:=[(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2043 fit),
    True.intro⟩

theorem highSeat91_2046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,12⟩) :
    Win n 24 (tr a (-1,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-16,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2045 fit),
    True.intro⟩

theorem highSeat91_2047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,15,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1432 fit),
    True.intro⟩

theorem highSeat91_2048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 19 (tr a (-3,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1441 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1444 fit),
    True.intro⟩

theorem highSeat91_2049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-2,8)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1422 fit),
    True.intro⟩

theorem highSeat91_2050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2034 fit),
    True.intro⟩

theorem highSeat91_2051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,14,12⟩) :
    Win n 24 (tr a (-3,7)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=23) (u:=(-2,8)) (t:=(3,11)) (children:=[(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2049 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2050 fit),
    True.intro⟩

theorem highSeat91_2052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,15,12⟩) :
    Win n 25 (tr a (-3,6)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-2,7)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1811 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2047 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2051 fit),
    True.intro⟩

theorem highSeat91_2053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,15,12⟩) :
    Win n 20 (tr a (-1,7)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1432 fit),
    True.intro⟩

theorem highSeat91_2054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-3,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1422 fit),
    True.intro⟩

theorem highSeat91_2055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,14,12⟩) :
    Win n 21 (tr a (-3,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2053 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2054 fit),
    True.intro⟩

theorem highSeat91_2056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-3,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_857 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1015 fit),
    True.intro⟩

theorem highSeat91_2057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1194 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1196 fit),
    True.intro⟩

theorem highSeat91_2058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,14,12⟩) :
    Win n 21 (tr a (-2,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2053 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2054 fit),
    True.intro⟩

theorem highSeat91_2059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 14 (tr a (-2,7)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1144 fit),
    True.intro⟩

theorem highSeat91_2060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-2,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1422 fit),
    True.intro⟩

theorem highSeat91_2061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1045 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    True.intro⟩

theorem highSeat91_2062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 15 (tr a (-2,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1148 fit),
    True.intro⟩

theorem highSeat91_2063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 16 (tr a (-3,7)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2062 fit),
    True.intro⟩

theorem highSeat91_2064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 18 (tr a (-4,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2059 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2060 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2063 fit),
    True.intro⟩

theorem highSeat91_2065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 22 (tr a (-3,5)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-3,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2057 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2064 fit),
    True.intro⟩

theorem highSeat91_2066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_856 fit),
    True.intro⟩

theorem highSeat91_2067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 15 (tr a (-2,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1188 fit),
    True.intro⟩

theorem highSeat91_2068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 14 (tr a (-3,5)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1183 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1610 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1613 fit),
    True.intro⟩

theorem highSeat91_2069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,12⟩) :
    Win n 19 (tr a (-1,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1807 fit),
    True.intro⟩

theorem highSeat91_2070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 16 (tr a (-2,6)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,6)) (t:=(1,9)) (children:=[(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1746 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1747 fit),
    True.intro⟩

theorem highSeat91_2071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 20 (tr a (-3,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-2,6)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2069 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2070 fit),
    True.intro⟩

theorem highSeat91_2072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 21 (tr a (-4,5)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=20) (u:=(-3,5)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2066 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2068 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2071 fit),
    True.intro⟩

theorem highSeat91_2073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,12,12⟩) :
    Win n 23 (tr a (-5,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-4,5)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2056 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2065 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2072 fit),
    True.intro⟩

theorem highSeat91_2074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 24 (tr a (-4,6)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=23) (u:=(-4,6)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1440 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-19,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2073 fit),
    True.intro⟩

theorem highSeat91_2075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1292 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1412 fit),
    True.intro⟩

theorem highSeat91_2076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,13,12⟩) :
    Win n 17 (tr a (-2,8)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2038 fit),
    True.intro⟩

theorem highSeat91_2077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,7)) (t:=(1,10)) (children:=[(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2062 fit),
    True.intro⟩

theorem highSeat91_2078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2075 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2077 fit),
    True.intro⟩

theorem highSeat91_2079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,12⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2014 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2022 fit),
    True.intro⟩

theorem highSeat91_2080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1416 fit),
    True.intro⟩

theorem highSeat91_2081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,12,12⟩) :
    Win n 14 (tr a (-2,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1389 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1411 fit),
    True.intro⟩

theorem highSeat91_2082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1148 fit),
    True.intro⟩

theorem highSeat91_2083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 13 (tr a (-1,7)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,7)) (t:=(2,8)) (children:=[(-1,4),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2017 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1390 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1409 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1410 fit),
    True.intro⟩

theorem highSeat91_2084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 12 (tr a (-2,7)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1129 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1142 fit),
    True.intro⟩

theorem highSeat91_2085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 13 (tr a (-2,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1146 fit),
    True.intro⟩

theorem highSeat91_2086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,12⟩) :
    Win n 14 (tr a (-3,8)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(-1,5),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2085 fit),
    True.intro⟩

theorem highSeat91_2087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,12⟩) :
    Win n 16 (tr a (-3,8)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,8)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2081 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2082 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,6,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2086 fit),
    True.intro⟩

theorem highSeat91_2088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 20 (tr a (-4,8)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2079 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2080 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,11,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2087 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2042 fit),
    True.intro⟩

theorem highSeat91_2089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 21 (tr a (-5,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=20) (u:=(-4,8)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2050 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2088 fit),
    True.intro⟩

theorem highSeat91_2090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 25 (tr a (-5,6)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=24) (u:=(-4,7)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2089 fit),
    True.intro⟩

theorem highSeat91_2091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,14,12⟩) :
    Win n 26 (tr a (-5,5)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=25) (u:=(-4,6)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1802 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,15,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2074 fit),
    link91 (d:=1) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2090 fit),
    True.intro⟩

theorem highSeat91_2092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-2,6)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_891 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_946 fit),
    True.intro⟩

theorem highSeat91_2093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1146 fit),
    True.intro⟩

theorem highSeat91_2094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_854 fit),
    True.intro⟩

theorem highSeat91_2095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-3,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(1,8)) (children:=[(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1749 fit),
    True.intro⟩

theorem highSeat91_2096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 14 (tr a (-3,6)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2092 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2093 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2095 fit),
    True.intro⟩

theorem highSeat91_2097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_957 fit),
    True.intro⟩

theorem highSeat91_2098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,9⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_856 fit),
    True.intro⟩

theorem highSeat91_2099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-2,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1168 fit),
    True.intro⟩

#print axioms highSeat91_2099

end OMA.S_oeis_a225551.SolUpper91
