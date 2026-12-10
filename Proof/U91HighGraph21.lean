import U91HighGraph20

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_2100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_941 fit),
    True.intro⟩

theorem highSeat91_2101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,7⟩) :
    Win n 9 (tr a (-2,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_989 fit),
    True.intro⟩

theorem highSeat91_2102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 10 (tr a (-3,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(1,7)) (children:=[(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2100 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2101 fit),
    True.intro⟩

theorem highSeat91_2103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-3,5)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2102 fit),
    True.intro⟩

theorem highSeat91_2104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (-3,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1169 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1438 fit),
    True.intro⟩

theorem highSeat91_2105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 17 (tr a (-4,6)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,5)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2097 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2103 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2104 fit),
    True.intro⟩

theorem highSeat91_2106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-4,6)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2096 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2105 fit),
    True.intro⟩

theorem highSeat91_2107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 12 (tr a (-3,5)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_980 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_995 fit),
    True.intro⟩

theorem highSeat91_2108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,10⟩) :
    Win n 14 (tr a (-4,5)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1755 fit),
    True.intro⟩

theorem highSeat91_2109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1251 fit),
    True.intro⟩

theorem highSeat91_2110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,10⟩) :
    Win n 20 (tr a (-5,6)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-4,5)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2107 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2109 fit),
    True.intro⟩

theorem highSeat91_2111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,12⟩) :
    Win n 21 (tr a (-5,6)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=20) (u:=(-5,6)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1445 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2110 fit),
    True.intro⟩

theorem highSeat91_2112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 15 (tr a (-4,5)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1202 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1760 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1761 fit),
    True.intro⟩

theorem highSeat91_2113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,11⟩) :
    Win n 19 (tr a (-4,5)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1251 fit),
    True.intro⟩

theorem highSeat91_2114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 13 (tr a (-4,5)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_979 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1014 fit),
    True.intro⟩

theorem highSeat91_2115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-4,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1195 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1434 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1439 fit),
    True.intro⟩

theorem highSeat91_2116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-5,5)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1249 fit),
    True.intro⟩

theorem highSeat91_2117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 18 (tr a (-5,5)) (tr a (1,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,5)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2114 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2115 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2116 fit),
    True.intro⟩

theorem highSeat91_2118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 22 (tr a (-5,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-5,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1252 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,9,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1800 fit),
    True.intro⟩

theorem highSeat91_2119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,13,12⟩) :
    Win n 23 (tr a (-6,6)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-5,5)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7),(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2112 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,11⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2118 fit),
    True.intro⟩

theorem highSeat91_2120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,13,12⟩) :
    Win n 26 (tr a (-7,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=25) (u:=(-6,6)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2090 fit),
    link91 (d:=0) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2119 fit),
    True.intro⟩

theorem highSeat91_2121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,14,12⟩) :
    Win n 27 (tr a (-5,4)) (tr a (2,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=26) (u:=(-6,5)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1801 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-19,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2120 fit),
    True.intro⟩

theorem highSeat91_2122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_327 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_328 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_400 fit),
    True.intro⟩

theorem highSeat91_2123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 16 (tr a (-4,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_227 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_274 fit),
    True.intro⟩

theorem highSeat91_2124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 15 (tr a (-6,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_746 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_274 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_750 fit),
    True.intro⟩

theorem highSeat91_2125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 17 (tr a (-5,4)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2124 fit),
    True.intro⟩

theorem highSeat91_2126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_752 fit),
    True.intro⟩

theorem highSeat91_2127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_728 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_729 fit),
    True.intro⟩

theorem highSeat91_2128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_148 fit),
    True.intro⟩

theorem highSeat91_2129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,6)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_184 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_186 fit),
    True.intro⟩

theorem highSeat91_2133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_437 fit),
    True.intro⟩

theorem highSeat91_2134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_187 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_188 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_482 fit),
    True.intro⟩

theorem highSeat91_2135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_230 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_231 fit),
    True.intro⟩

theorem highSeat91_2136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2134 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2135 fit),
    True.intro⟩

theorem highSeat91_2137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    True.intro⟩

theorem highSeat91_2138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_198 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_215 fit),
    True.intro⟩

theorem highSeat91_2139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    True.intro⟩

theorem highSeat91_2140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    True.intro⟩

theorem highSeat91_2141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (0,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_44 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_43 fit),
    True.intro⟩

theorem highSeat91_2142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2141 fit),
    True.intro⟩

theorem highSeat91_2143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_437 fit),
    True.intro⟩

theorem highSeat91_2144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 6 (tr a (-1,4)) (tr a (-4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(0,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2143 fit),
    True.intro⟩

theorem highSeat91_2145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2132 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_187 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_188 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2139 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_182 fit),
    True.intro⟩

theorem highSeat91_2146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_187 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_188 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_182 fit),
    True.intro⟩

theorem highSeat91_2147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2134 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2138 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2135 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2129 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2146 fit),
    True.intro⟩

theorem highSeat91_2148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2138 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2135 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2146 fit),
    True.intro⟩

theorem highSeat91_2149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-1,6)) (children:=[(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2136 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2137 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2148 fit),
    True.intro⟩

theorem highSeat91_2150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2131 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2138 fit),
    True.intro⟩

theorem highSeat91_2151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-1,6)) (children:=[(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2150 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2148 fit),
    True.intro⟩

theorem highSeat91_2152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2151 fit),
    True.intro⟩

theorem highSeat91_2153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2151 fit),
    True.intro⟩

theorem highSeat91_2154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (0,6)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2147 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2136 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2137 fit),
    True.intro⟩

theorem highSeat91_2155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (0,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2150 fit),
    True.intro⟩

theorem highSeat91_2156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2154 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2155 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_657 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_658 fit),
    True.intro⟩

theorem highSeat91_2157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_654 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_655 fit),
    True.intro⟩

theorem highSeat91_2158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2152 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2153 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2157 fit),
    True.intro⟩

theorem highSeat91_2159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_167 fit),
    True.intro⟩

theorem highSeat91_2160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_62 fit),
    True.intro⟩

theorem highSeat91_2161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(3,6)) (children:=[(-1,4),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2159 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2160 fit),
    True.intro⟩

theorem highSeat91_2162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_218 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_219 fit),
    True.intro⟩

theorem highSeat91_2163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2156 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2162 fit),
    True.intro⟩

theorem highSeat91_2164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2158 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2163 fit),
    True.intro⟩

theorem highSeat91_2165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_147 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_145 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_146 fit),
    True.intro⟩

theorem highSeat91_2168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2165 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2167 fit),
    True.intro⟩

theorem highSeat91_2169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_83 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_91 fit),
    True.intro⟩

theorem highSeat91_2170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 8 (tr a (0,5)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_559 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_564 fit),
    True.intro⟩

theorem highSeat91_2171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 7 (tr a (0,4)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_562 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_93 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_46 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_558 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_57 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_94 fit),
    True.intro⟩

theorem highSeat91_2172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 6 (tr a (0,4)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(2,2)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_210 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_213 fit),
    True.intro⟩

theorem highSeat91_2173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_596 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_599 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_600 fit),
    True.intro⟩

theorem highSeat91_2174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,4)) (t:=(1,8)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2173 fit),
    True.intro⟩

theorem highSeat91_2175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_230 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_231 fit),
    True.intro⟩

theorem highSeat91_2176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(2,8)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2168 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2169 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2175 fit),
    True.intro⟩

theorem highSeat91_2177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_167 fit),
    True.intro⟩

theorem highSeat91_2178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (0,6)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_565 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_567 fit),
    True.intro⟩

theorem highSeat91_2179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2179 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_152 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_153 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_338 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_162 fit),
    True.intro⟩

theorem highSeat91_2181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_152 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_153 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_162 fit),
    True.intro⟩

theorem highSeat91_2182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_151 fit),
    True.intro⟩

theorem highSeat91_2183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (4,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_28 fit),
    True.intro⟩

theorem highSeat91_2184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-6,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_2185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,8)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2184 fit),
    True.intro⟩

theorem highSeat91_2186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_18 fit),
    True.intro⟩

theorem highSeat91_2187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,8⟩) :
    Win n 4 (tr a (0,3)) (tr a (4,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-1,3)) (children:=[(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_66 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_44 fit),
    True.intro⟩

theorem highSeat91_2188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 5 (tr a (-1,3)) (tr a (3,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_71 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_75 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_80 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_76 fit),
    True.intro⟩

theorem highSeat91_2189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,8⟩) :
    Win n 5 (tr a (-1,3)) (tr a (3,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_71 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_75 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_78 fit),
    True.intro⟩

theorem highSeat91_2190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,3)) (t:=(4,8)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2185 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2189 fit),
    True.intro⟩

theorem highSeat91_2191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_42 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_46 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_57 fit),
    True.intro⟩

theorem highSeat91_2192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_67 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_45 fit),
    True.intro⟩

theorem highSeat91_2193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,8⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,8)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2183 fit),
    True.intro⟩

theorem highSeat91_2194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,12⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_595 fit),
    True.intro⟩

theorem highSeat91_2195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,12⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,12)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_595 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_598 fit),
    True.intro⟩

theorem highSeat91_2196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,12⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-10,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem highSeat91_2197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,12⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,12)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2196 fit),
    True.intro⟩

theorem highSeat91_2198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,12⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,12)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2197 fit),
    True.intro⟩

theorem highSeat91_2199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_202 fit),
    True.intro⟩

#print axioms highSeat91_2199

end OMA.S_oeis_a225551.SolUpper91
