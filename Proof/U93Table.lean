import U92Receivers
import U93Rows2600
import U93Rows2700
import U93Rows2800
import U93Rows2900
import U93Rows3100

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem gate7r12F93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,16,13⟩) :
    After n 29 (tr a (0,4)) (tr a (7,12)) (tr a (6,10)) :=
  checkedAfter91 (children:=[(5,9),(5,11),(6,9)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_650 fit),
    link91 (d:=5) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4025 fit),
    link91 (d:=6) (m:=false) (c:=⟨-15,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4026 fit),
    True.intro⟩

theorem gate7r12T93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,16,13⟩) :
    After n 29 (tr a (0,4)) (tr a (7,12)) (tr a (5,11)) :=
  checkedAfter91 (children:=[(4,10),(4,11),(6,10)]) g (by decide) ⟨
    link91 (d:=4) (m:=false) (c:=⟨-15,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4124 fit),
    link91 (d:=4) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4307 fit),
    link91 (d:=6) (m:=false) (c:=⟨-14,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4319 fit),
    True.intro⟩

theorem gate8r13F93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,19,15⟩) :
    After n 31 (tr a (0,4)) (tr a (8,13)) (tr a (7,11)) :=
  checkedAfter91 (children:=[(6,10),(6,12),(7,10)]) g (by decide) ⟨
    link91 (d:=6) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4566 fit),
    link91 (d:=6) (m:=false) (c:=⟨-19,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6610 fit),
    link91 (d:=7) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6651 fit),
    True.intro⟩

theorem gate8r13T93 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,18,15⟩) :
    After n 31 (tr a (0,4)) (tr a (8,13)) (tr a (6,12)) :=
  checkedAfter91 (children:=[(5,11),(5,12),(7,11)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-18,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6673 fit),
    link91 (d:=5) (m:=false) (c:=⟨-19,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6926 fit),
    link91 (d:=7) (m:=false) (c:=⟨-18,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7182 fit),
    True.intro⟩

theorem highReply093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,16,13⟩) :
    Win n 28 (tr a (0,4)) (tr a (7,12)) (tr a (5,11)) := by
  simpa [place91] using (link91 (d:=5) (m:=false)
    (c:=⟨-17,11,13⟩) g (by decide) (by decide : 28≤28) (fun _ fit=>seat93_4025 fit))

theorem highReply193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,16,13⟩) :
    Win n 28 (tr a (0,4)) (tr a (7,12)) (tr a (4,11)) := by
  simpa [place91] using (link91 (d:=4) (m:=false)
    (c:=⟨-17,12,13⟩) g (by decide) (by decide : 28≤28) (fun _ fit=>seat93_4307 fit))

theorem highReply293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,18,15⟩) :
    Win n 31 (tr a (0,4)) (tr a (7,13)) (tr a (5,12)) := by
  simpa [place91] using (link91 (d:=5) (m:=false)
    (c:=⟨-19,13,15⟩) g (by decide) (by decide : 31≤31) (fun _ fit=>seat93_7357 fit))

theorem highReply393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,15,13⟩) :
    Win n 29 (tr a (0,4)) (tr a (7,13)) (tr a (4,11)) := by
  simpa [place91] using (link91 (d:=4) (m:=false)
    (c:=⟨-18,11,13⟩) g (by decide) (by decide : 29≤29) (fun _ fit=>seat93_7446 fit))

theorem highReply493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,17,15⟩) :
    Win n 31 (tr a (0,4)) (tr a (7,13)) (tr a (4,12)) := by
  simpa [place91] using (link91 (d:=4) (m:=false)
    (c:=⟨-19,13,15⟩) g (by decide) (by decide : 31≤31) (fun _ fit=>seat93_7466 fit))

theorem highReply593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,17,13⟩) :
    Win n 29 (tr a (0,4)) (tr a (7,13)) (tr a (6,11)) := by
  simpa [place91] using (link91 (d:=6) (m:=false)
    (c:=⟨-18,11,13⟩) g (by decide) (by decide : 29≤29) (fun _ fit=>seat93_7485 fit))

def house7r1293 : Hull91 := ⟨-13,16,13⟩

theorem recv7r1293 {n : ℕ} {a : ℤ} {s : Bool}
    (g : Room91 n a house7r1293) :
    After n 29 (tr a (0,4)) (tr a (7,12))
      (tr a (if s then (5,11) else (6,10))) := by
  cases s
  · have fit : Room91 n a ⟨-12,16,13⟩ := by simp [Room91,house7r1293] at *;omega
    simpa using gate7r12F93 fit
  · have fit : Room91 n a ⟨-13,16,13⟩ := by simp [Room91,house7r1293] at *;omega
    simpa using gate7r12T93 fit

def house8r1393 : Hull91 := ⟨-14,19,15⟩

theorem recv8r1393 {n : ℕ} {a : ℤ} {s : Bool}
    (g : Room91 n a house8r1393) :
    After n 31 (tr a (0,4)) (tr a (8,13))
      (tr a (if s then (6,12) else (7,11))) := by
  cases s
  · have fit : Room91 n a ⟨-13,19,15⟩ := by simp [Room91,house8r1393] at *;omega
    simpa using gate8r13F93 fit
  · have fit : Room91 n a ⟨-14,18,15⟩ := by simp [Room91,house8r1393] at *;omega
    simpa using gate8r13T93 fit

#print axioms gate7r12F93
#print axioms gate7r12T93
#print axioms gate8r13F93
#print axioms gate8r13T93
#print axioms highReply093
#print axioms highReply193
#print axioms highReply293
#print axioms highReply393
#print axioms highReply493
#print axioms highReply593
#print axioms recv7r1293
#print axioms recv8r1393

end OMA.S_oeis_a225551.SolUpper93
