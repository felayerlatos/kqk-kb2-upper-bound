import InteriorCopy
namespace OMA.S_oeis_a225551.CopyClock
open StraightTurn TimedHandoff KnightRun DeepArrival InteriorCopy
open private p37 p38 p40 p41 p42 p44 p45 p48 p122 p125 p126 p128 p130 p133 p134 p137 p138 p140 p141 p145 p147 p150 p152 p155 p158 p161 p162 p164 p165 p169 p171 p176 p178 p287 p290 p291 p299 p302 p304 p305 p308 p309 p313 p314 p317 p318 from Certificates
theorem plant_1_0 {n : ℕ} {c y : ℤ} (room : c+4 < n) (cw : 3 ≤ c) (p : Cell c 3 0 y) :
    Win n 5 (1,4) (c,3) (0,y) := by
  let m : ℤ := if 0+2=c then 3 else 2
  have ofst : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  apply plant (m:=m) room p (by dsimp [m];split_ifs <;> omega) ofst _ (by omega)
  have frame : Fits n 0 ⟨0,5,7,true⟩ := by norm_num [Fits];omega
  unfold Cell at p
  have ys : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases ofst with hm|hm <;> rw [hm] <;> rcases ys with rfl|rfl|rfl
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (2,3) (0,0) [((1,0),p37),((1,1),p38)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (2,3) (0,1) [((0,0),p40),((0,2),p41),((1,0),p37),((1,1),p38)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (2,3) (0,2) [((1,1),p38)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (3,3) (0,0) [((0,1),p42),((1,0),p44)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (3,3) (0,1) [((0,2),p45),((1,0),p44),((1,2),p48)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (1,4) (3,3) (0,2) [((0,1),p42),((1,2),p48)] (by decide)

theorem plant_1_1 {n : ℕ} {c y : ℤ} (room : c+4 < n) (cw : 3 ≤ c) (p : Cell c 3 1 y) :
    Win n 5 (1,4) (c,3) (1,y) := by
  let m : ℤ := if 1+2=c then 3 else 2
  have ofst : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  apply plant (m:=m) room p (by dsimp [m];split_ifs <;> omega) ofst _ (by omega)
  have frame : Fits n 1 ⟨-1,5,7,true⟩ := by norm_num [Fits];omega
  unfold Cell at p
  have ys : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases ofst with hm|hm <;> rw [hm] <;> rcases ys with rfl|rfl|rfl
  · simpa [EdgeBridge.tr] using after_sound frame 4 (0,4) (2,3) (0,0) [((-1,1),p122),((1,0),p125),((1,1),p126)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (0,4) (2,3) (0,1) [((-1,1),p122),((-1,2),p128),((0,0),p130),((0,2),p133),((1,0),p125),((1,1),p126)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (0,4) (2,3) (0,2) [((-1,1),p122),((-1,2),p128),((1,1),p126)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 4 (0,4) (3,3) (0,0) [((-1,0),p134),((-1,1),p137),((0,1),p138),((1,0),p140)] (by decide)
  · dsimp [m] at hm;split_ifs at hm <;> omega
  · simpa [EdgeBridge.tr] using after_sound frame 4 (0,4) (3,3) (0,2) [((-1,1),p137),((-1,2),p141),((0,1),p138),((1,2),p145)] (by decide)

theorem plant_2_1 {n : ℕ} {c y : ℤ} (room : c+4 < n) (cw : 3 ≤ c) (p : Cell c 3 1 y) :
    Win n 6 (2,4) (c,3) (1,y) := by
  let m : ℤ := if 1+2=c then 3 else 2
  have ofst : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  apply plant (m:=m) room p (by dsimp [m];split_ifs <;> omega) ofst _ (by omega)
  have frame : Fits n 1 ⟨-1,5,7,true⟩ := by norm_num [Fits];omega
  unfold Cell at p
  have ys : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases ofst with hm|hm <;> rw [hm] <;> rcases ys with rfl|rfl|rfl
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (2,3) (0,0) [((-1,1),p147),((1,0),p150),((1,1),p152)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (2,3) (0,1) [((-1,1),p147),((-1,2),p155),((0,0),p158),((0,2),p161),((1,0),p150),((1,1),p152)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (2,3) (0,2) [((-1,1),p147),((-1,2),p155),((1,1),p152)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (3,3) (0,0) [((-1,0),p162),((-1,1),p164),((0,1),p165),((1,0),p169)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (3,3) (0,1) [((-1,0),p162),((-1,1),p164),((-1,2),p171),((0,2),p176),((1,0),p169),((1,2),p178)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (1,4) (3,3) (0,2) [((-1,1),p164),((-1,2),p171),((0,1),p165),((1,2),p178)] (by decide)

theorem plant_2_2 {n : ℕ} {c y : ℤ} (room : c+4 < n) (cw : 3 ≤ c) (p : Cell c 3 2 y) :
    Win n 6 (2,4) (c,3) (2,y) := by
  let m : ℤ := if 2+2=c then 3 else 2
  have ofst : m=2 ∨ m=3 := by dsimp [m];split_ifs <;> omega
  apply plant (m:=m) room p (by dsimp [m];split_ifs <;> omega) ofst _ (by omega)
  have frame : Fits n 2 ⟨-2,5,7,true⟩ := by norm_num [Fits];omega
  unfold Cell at p
  have ys : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases ofst with hm|hm <;> rw [hm] <;> rcases ys with rfl|rfl|rfl
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (2,3) (0,0) [((-1,1),p287),((1,0),p290),((1,1),p291)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (2,3) (0,1) [((-1,1),p287),((-1,2),p299),((0,0),p302),((0,2),p304),((1,0),p290),((1,1),p291)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (2,3) (0,2) [((-1,1),p287),((-1,2),p299),((1,1),p291)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (3,3) (0,0) [((-1,0),p305),((-1,1),p308),((0,1),p309),((1,0),p313)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (3,3) (0,1) [((-1,0),p305),((-1,1),p308),((-1,2),p314),((0,2),p317),((1,0),p313),((1,2),p318)] (by decide)
  · simpa [EdgeBridge.tr] using after_sound frame 5 (0,4) (3,3) (0,2) [((-1,1),p308),((-1,2),p314),((0,1),p309),((1,2),p318)] (by decide)

end OMA.S_oeis_a225551.CopyClock
