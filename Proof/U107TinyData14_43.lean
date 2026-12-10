import U107TinyData14_28
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_33
import U107TinyData14_34
import U107TinyData14_35
import U107TinyData14_36
import U107TinyData14_38
import U107TinyData14_39
import U107TinyData14_40
import U91Base
import U93Rows1600
import U93Rows1601
import U93Rows1700
import U93Rows1701
import U96Foot1700

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1978 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,9)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(2,9)) (t:=(-3,8))
    (children:=[(-1,7),(0,6),(1,6),(1,7)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1786 room, tinyNode107_14_1787 room, tinyNode107_14_1789 room, tinyNode107_14_1790 room, True.intro⟩

theorem tinyNode107_14_1979 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-5,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(2,10)) (t:=(-2,7))
    (children:=[(-1,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1803 room, tinyNode107_14_1804 room, tinyNode107_14_1805 room, True.intro⟩

theorem tinyNode107_14_1980 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-14,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5540 g))

theorem tinyNode107_14_1981 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-12,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3176 g))

theorem tinyNode107_14_1982 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3175 g))

theorem tinyNode107_14_1983 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-12,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3180 g))

theorem tinyNode107_14_1984 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5508 g))

theorem tinyNode107_14_1985 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3173 g))

theorem tinyNode107_14_1986 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3174 g))

theorem tinyNode107_14_1987 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,9)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-2) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5213 g))

theorem tinyNode107_14_1988 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-4,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(2,10)) (t:=(-2,7))
    (children:=[(-1,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1803 room, tinyNode107_14_1804 room, tinyNode107_14_1805 room, True.intro⟩

theorem tinyNode107_14_1989 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-3,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-13,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5172 g))

theorem tinyNode107_14_1990 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-3,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=-1) (m:=true) (c:=⟨-12,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3114 g))

theorem tinyNode107_14_1991 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3111 g))

theorem tinyNode107_14_1992 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-3,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3035 g))

theorem tinyNode107_14_1993 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-3,8)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3043 g))

theorem tinyNode107_14_1994 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (-1,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=0) (m:=true) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2973 g))

theorem tinyNode107_14_1995 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (2,9)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=16) (d:=1) (m:=true) (c:=⟨-7,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_4829 g))

theorem tinyNode107_14_1996 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (3,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=15) (u:=(2,10)) (t:=(-3,6))
    (children:=[(-2,3),(-2,4),(-1,3),(-1,5),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1574 room) (by decide)), (liftBudget (tinyNode107_14_1575 room) (by decide)), (liftBudget (tinyNode107_14_1576 room) (by decide)), (liftBudget (tinyNode107_14_1577 room) (by decide)), tinyNode107_14_1800 room, tinyNode107_14_1801 room, True.intro⟩

theorem tinyNode107_14_1997 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,10)) (tr a (3,6)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=15) (u:=(2,10)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1575 room) (by decide)), tinyNode107_14_1800 room, tinyNode107_14_1801 room, True.intro⟩

theorem tinyNode107_14_1998 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,11)) (tr a (-1,6)) (tr a (1,3)) := by
  apply checkedMove91 (k:=15) (u:=(2,10)) (t:=(-1,6))
    (children:=[(0,2),(0,3),(0,4),(1,2),(2,2),(2,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1289 room) (by decide)), (liftBudget (tinyNode107_14_1583 room) (by decide)), (liftBudget (tinyNode107_14_1584 room) (by decide)), (liftBudget (tinyNode107_14_1290 room) (by decide)), (liftBudget (tinyNode107_14_1291 room) (by decide)), tinyNode107_14_1806 room, True.intro⟩

theorem tinyNode107_14_1999 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,11)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1538 room) (by decide)), tinyNode107_14_1769 room, tinyNode107_14_1770 room, tinyNode107_14_1772 room, (liftBudget (tinyNode107_14_1539 room) (by decide)), (liftBudget (tinyNode107_14_1540 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2000 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,11)) (tr a (3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,10)) (t:=(3,6))
    (children:=[(0,4),(0,5),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1771 room, tinyNode107_14_1772 room, (liftBudget (tinyNode107_14_1541 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2001 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,11)) (tr a (3,10)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(2,11)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1590 room) (by decide)), (liftBudget (tinyNode107_14_1591 room) (by decide)), tinyNode107_14_1810 room, tinyNode107_14_1811 room, True.intro⟩

theorem tinyNode107_14_2002 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 16 (tr a (2,11)) (tr a (3,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(2,11)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1812 room, tinyNode107_14_1813 room, tinyNode107_14_1814 room, True.intro⟩

theorem tinyNode107_14_2003 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10))
    (children:=[(-2,5),(-2,6),(-1,5),(-1,7),(0,5),(0,6),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1608 room) (by decide)), (liftBudget (tinyNode107_14_1342 room) (by decide)), (liftBudget (tinyNode107_14_1343 room) (by decide)), (liftBudget (tinyNode107_14_1609 room) (by decide)), (liftBudget (tinyNode107_14_1610 room) (by decide)), tinyNode107_14_1823 room, tinyNode107_14_1824 room, True.intro⟩

theorem tinyNode107_14_2004 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(1,10))
    (children:=[(-2,6),(-1,6),(0,6),(0,7),(0,8)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1318 room) (by decide)), (liftBudget (tinyNode107_14_1599 room) (by decide)), tinyNode107_14_1817 room, tinyNode107_14_1818 room, tinyNode107_14_1819 room, True.intro⟩

theorem tinyNode107_14_2005 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(1,10))
    (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1598 room) (by decide)), (liftBudget (tinyNode107_14_1599 room) (by decide)), tinyNode107_14_1816 room, (liftBudget (tinyNode107_14_1600 room) (by decide)), tinyNode107_14_1818 room, True.intro⟩

theorem tinyNode107_14_2006 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (0,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_4219 g))

theorem tinyNode107_14_2007 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,9)) (tr a (2,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(-4,10))
    (children:=[(-3,6),(-3,7),(-2,6),(-1,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1323 room) (by decide)), tinyNode107_14_1820 room, (liftBudget (tinyNode107_14_1603 room) (by decide)), (liftBudget (tinyNode107_14_1324 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2008 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,9))
    (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1822 room, (liftBudget (tinyNode107_14_1339 room) (by decide)), (liftBudget (tinyNode107_14_1607 room) (by decide)), (liftBudget (tinyNode107_14_1340 room) (by decide)), (liftBudget (tinyNode107_14_1341 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2009 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(2,8))
    (children:=[(-1,6),(-1,7),(0,5),(0,7),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1834 room, tinyNode107_14_1835 room, tinyNode107_14_1836 room, tinyNode107_14_1837 room, (liftBudget (tinyNode107_14_1638 room) (by decide)), tinyNode107_14_1838 room, True.intro⟩

theorem tinyNode107_14_2010 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=-1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2971 g))

theorem tinyNode107_14_2011 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(1,10))
    (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1319 room) (by decide)), (liftBudget (tinyNode107_14_1598 room) (by decide)), (liftBudget (tinyNode107_14_1599 room) (by decide)), (liftBudget (tinyNode107_14_1320 room) (by decide)), tinyNode107_14_1817 room, True.intro⟩

theorem tinyNode107_14_2012 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(1,10))
    (children:=[(-1,5),(-1,6),(-1,7),(0,5),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1598 room) (by decide)), (liftBudget (tinyNode107_14_1599 room) (by decide)), tinyNode107_14_1816 room, (liftBudget (tinyNode107_14_1600 room) (by decide)), tinyNode107_14_1818 room, True.intro⟩

theorem tinyNode107_14_2013 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10))
    (children:=[(-1,7),(0,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1609 room) (by decide)), tinyNode107_14_1824 room, True.intro⟩

theorem tinyNode107_14_2014 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,10)) (tr a (1,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(2,8))
    (children:=[(0,5),(0,7),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1836 room, tinyNode107_14_1837 room, (liftBudget (tinyNode107_14_1638 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2015 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,10)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-12,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5205 g))

theorem tinyNode107_14_2016 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,10)) (tr a (1,8)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=1) (m:=false) (c:=⟨-11,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_4219 g))

theorem tinyNode107_14_2017 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,11)) (tr a (-3,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,3),(1,5),(2,3),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1411 room) (by decide)), (liftBudget (tinyNode107_14_1659 room) (by decide)), (liftBudget (tinyNode107_14_1412 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2018 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,11)) (tr a (-3,6)) (tr a (1,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6))
    (children:=[(0,4),(0,5),(1,4),(2,4),(2,5)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1656 room) (by decide)), (liftBudget (tinyNode107_14_1657 room) (by decide)), (liftBudget (tinyNode107_14_1658 room) (by decide)), tinyNode107_14_1856 room, tinyNode107_14_1857 room, True.intro⟩

theorem tinyNode107_14_2019 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-2,11)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-2,11)) (t:=(1,6))
    (children:=[(-1,3),(-1,5),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1842 room, tinyNode107_14_1843 room, (liftBudget (tinyNode107_14_1639 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2020 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,9)) (tr a (1,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=17) (d:=0) (m:=false) (c:=⟨-10,10,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1671 g))

theorem tinyNode107_14_2021 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-3,4)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,8))
    (children:=[(-2,5),(-1,5),(-1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1660 room) (by decide)), tinyNode107_14_1858 room, tinyNode107_14_1859 room, True.intro⟩

theorem tinyNode107_14_2022 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,8))
    (children:=[(-1,5),(-1,7),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1863 room, tinyNode107_14_1864 room, (liftBudget (tinyNode107_14_1669 room) (by decide)), True.intro⟩

theorem tinyNode107_14_2023 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 17 (tr a (-1,10)) (tr a (0,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(0,10))
    (children:=[(-3,6),(-2,6),(-1,6),(-1,7)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1328 room) (by decide)), (liftBudget (tinyNode107_14_1604 room) (by decide)), (liftBudget (tinyNode107_14_1329 room) (by decide)), tinyNode107_14_1821 room, True.intro⟩

#print axioms tinyNode107_14_2023
end OMA.S_oeis_a225551.SolUpper107
