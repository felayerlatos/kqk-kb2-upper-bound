import U91HighGraph24

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_2500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,8⟩) :
    Win n 16 (tr a (-3,4)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-2,5)) (t:=(4,8)) (children:=[(-1,7),(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_652 fit),
    True.intro⟩

theorem highSeat91_2501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 17 (tr a (-5,3)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2405 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2500 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2122 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2443 fit),
    True.intro⟩

theorem highSeat91_2502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 16 (tr a (-7,3)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-6,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2442 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2443 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2477 fit),
    True.intro⟩

theorem highSeat91_2503 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,8⟩) :
    Win n 18 (tr a (-7,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,3)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2501 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2502 fit),
    True.intro⟩

theorem highSeat91_2504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 19 (tr a (-6,4)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-6,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2478 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2503 fit),
    True.intro⟩

theorem highSeat91_2505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,12,12⟩) :
    Win n 23 (tr a (-6,4)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=22) (u:=(-6,4)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2125 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,13,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2504 fit),
    True.intro⟩

#print axioms highSeat91_2505

end OMA.S_oeis_a225551.SolUpper91
