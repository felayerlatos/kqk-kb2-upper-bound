import U105Edges
import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 4096
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false

private theorem westNode105_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 7 0) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 10 7) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 1) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have id : lane96_543∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have cash : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 9 8) :
    Win n k (add45 z (3,3)) (add45 z (-1,4)) z := by
  have id : lane96_507∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_507 := by simp [room96,lane96_507];omega
  have cash : 2*z.2+lane96_507.g.p≤(k:ℤ) := by simp [lane96_507];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 8 9) :
    Win n k (add45 z (1,2)) (add45 z (-3,2)) z := by
  have id : lane96_125∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_125 := by simp [room96,lane96_125];omega
  have cash : 2*z.2+lane96_125.g.p≤(k:ℤ) := by simp [lane96_125];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 9 9) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have id : lane96_583∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have cash : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 7 8) :
    Win n k (add45 z (1,3)) (add45 z (-2,4)) z := by
  have id : lane96_213∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_213 := by simp [room96,lane96_213];omega
  have cash : 2*z.2+lane96_213.g.p≤(k:ℤ) := by simp [lane96_213];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 8 2) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 7) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 9 4) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have id : lane96_561∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have cash : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 9 3) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 8 9) :
    Win n k (add45 z (1,3)) (add45 z (-2,3)) z := by
  have id : lane96_115∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_115 := by simp [room96,lane96_115];omega
  have cash : 2*z.2+lane96_115.g.p≤(k:ℤ) := by simp [lane96_115];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 9 3) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have id : lane96_547∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have cash : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 6 4) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 5) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 10 9) :
    Win n k (add45 z (3,2)) (add45 z (-1,2)) z := by
  have id : lane96_131∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_131 := by simp [room96,lane96_131];omega
  have cash : 2*z.2+lane96_131.g.p≤(k:ℤ) := by simp [lane96_131];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 7 4) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 10 9) :
    Win n k (add45 z (3,3)) (add45 z (-1,5)) z := by
  have id : lane96_601∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_601 := by simp [room96,lane96_601];omega
  have cash : 2*z.2+lane96_601.g.p≤(k:ℤ) := by simp [lane96_601];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 6 4) :
    Win n k (add45 z (2,1)) (add45 z (-1,2)) z := by
  have id : lane96_235∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_235 := by simp [room96,lane96_235];omega
  have cash : 2*z.2+lane96_235.g.p≤(k:ℤ) := by simp [lane96_235];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 5) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have id : lane96_603∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have cash : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 0) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have id : lane96_543∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have cash : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 6) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have id : lane96_257∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have cash : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 5) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have id : lane96_589∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have cash : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 10 4) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 5) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have id : lane96_237∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_237 := by simp [room96,lane96_237];omega
  have cash : 2*z.2+lane96_237.g.p≤(k:ℤ) := by simp [lane96_237];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 10 8) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 8 4) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 7 2) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 9 5) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 9 6) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 7 2) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 8) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 10 5) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 8) :
    Win n k (add45 z (2,3)) (add45 z (-2,4)) z := by
  have id : lane96_283∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_283 := by simp [room96,lane96_283];omega
  have cash : 2*z.2+lane96_283.g.p≤(k:ℤ) := by simp [lane96_283];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 8) :
    Win n k (add45 z (2,3)) (add45 z (-1,4)) z := by
  have id : lane96_233∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_233 := by simp [room96,lane96_233];omega
  have cash : 2*z.2+lane96_233.g.p≤(k:ℤ) := by simp [lane96_233];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 6 6) :
    Win n k (add45 z (1,2)) (add45 z (-2,3)) z := by
  have id : lane96_227∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_227 := by simp [room96,lane96_227];omega
  have cash : 2*z.2+lane96_227.g.p≤(k:ℤ) := by simp [lane96_227];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 9 7) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 9 9) :
    Win n k (add45 z (2,3)) (add45 z (-1,3)) z := by
  have id : lane96_211∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_211 := by simp [room96,lane96_211];omega
  have cash : 2*z.2+lane96_211.g.p≤(k:ℤ) := by simp [lane96_211];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 6) :
    Win n k (add45 z (2,2)) (add45 z (-2,3)) z := by
  have id : lane96_505∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_505 := by simp [room96,lane96_505];omega
  have cash : 2*z.2+lane96_505.g.p≤(k:ℤ) := by simp [lane96_505];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 5) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have id : lane96_237∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_237 := by simp [room96,lane96_237];omega
  have cash : 2*z.2+lane96_237.g.p≤(k:ℤ) := by simp [lane96_237];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 4) :
    Win n k (add45 z (1,2)) (add45 z (-4,3)) z := by
  have id : lane96_551∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_551 := by simp [room96,lane96_551];omega
  have cash : 2*z.2+lane96_551.g.p≤(k:ℤ) := by simp [lane96_551];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 7) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have id : lane96_585∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have cash : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 7 3) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 3) :
    Win n k (add45 z (3,0)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(2,1))
      (u:=(3,1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,1) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_27 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_13 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_26 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 7) :
    Win n k (add45 z (3,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(2,3))
      (u:=(3,1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,1) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_29 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_31 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_25 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 7 3) :
    Win n k (add45 z (2,0)) (add45 z (-3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-3,2))
      (u:=(2,1)) (v:=(-3,2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (-3,2)=[(0,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_20 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (-3,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_40 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-4,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_0 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (3,0)=(2,1) := by decide
      have eqQ : add45 (-1,1) (-2,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_9 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 9 5) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have id : lane96_603∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have cash : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 7 4) :
    Win n k (add45 z (3,-1)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-1,2))
      (u:=(2,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-1,2)=[(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_39 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 8) :
    Win n k (add45 z (2,2)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(1,4))
      (u:=(2,2)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,2) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_37 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_11 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,3)=(2,2) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 7 2) :
    Win n k (add45 z (3,0)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(3,1))
      (u:=(3,0)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,0) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_2 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_42 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_12 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,1)=(3,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 7) :
    Win n k (add45 z (2,2)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(1,3))
      (u:=(2,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_35 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (1,2)=(2,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_18 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,1)=(2,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_34 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_6 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,3)=(2,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 6 4) :
    Win n k (add45 z (2,0)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(1,2))
      (u:=(2,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-1,2)=[(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_24 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 9 3) :
    Win n k (add45 z (4,0)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,0)) (q:=(-1,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_23 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,2)=(4,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_0 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,0)=(4,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_9 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,2)=(4,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 6) :
    Win n k (add45 z (2,0)) (add45 z (-2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-2,3))
      (u:=(2,0)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_36 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 9 8) :
    Win n k (add45 z (3,2)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(2,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_41 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_19 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_17 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_22 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_5 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 6) :
    Win n k (add45 z (3,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(2,3))
      (u:=(3,1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,1) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_28 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_8 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_1 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 5) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have id : lane96_589∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have cash : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westNode105_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 9 8) :
    Win n k (add45 z (3,1)) (add45 z (-1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(-1,4))
      (u:=(3,2)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_41 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_19 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_17 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_22 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_5 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 7) :
    Win n k (add45 z (2,1)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(1,3))
      (u:=(2,1)) (v:=(1,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (1,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_21 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,1)=(2,1) := by decide
      have eqQ : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_31 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 1) :
    Win n k (add45 z (2,-1)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-2,1))
      (u:=(2,0)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_7 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 1) :
    Win n k (add45 z (2,-1)) (add45 z (-3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(-3,1))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_0 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_30 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 8 8) :
    Win n k (add45 z (2,1)) (add45 z (-2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(-2,4))
      (u:=(2,1)) (v:=(-2,1)) (f₀:=(1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (-2,1)=[(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_4 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_15 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 7) :
    Win n k (add45 z (3,2)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(2,3))
      (u:=(3,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_38 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_16 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_33 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 8 4) :
    Win n k (add45 z (3,1)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(3,2))
      (u:=(3,1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,1) (2,1)=[(-1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_10 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_14 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_32 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 3) :
    Win n k (add45 z (3,-1)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(2,1))
      (u:=(2,0)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (2,1)=[(-1,0),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_49 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_63 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 8 4) :
    Win n k (add45 z (3,0)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(3,2))
      (u:=(3,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,0) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_46 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,1)=(3,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_59 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,-1)=(3,0) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_56 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 8 7) :
    Win n k (add45 z (3,0)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(2,3))
      (u:=(3,0)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,0) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_53 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_47 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,-1)=(3,0) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_57 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,1)=(3,0) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_61 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 7 7) :
    Win n k (add45 z (2,0)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(1,3))
      (u:=(2,1)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (1,3)=[(-1,0),(0,1),(0,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_55 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,1)=(2,1) := by decide
      have eqQ : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_51 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (1,2)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_48 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_54 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 7 2) :
    Win n k (add45 z (3,-1)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(3,1))
      (u:=(3,-1)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,-1) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_60 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,-1)=(3,-1) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_45 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,0)=(3,-1) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_52 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,0)=(3,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westNode105_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 6 3) :
    Win n k (add45 z (3,-2)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-2)) (q:=(2,1))
      (u:=(2,-1)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,-1) (2,1)=[(-1,0),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westNode105_68 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,-1)=(2,-1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westNode105_65 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w


/-- One long *vertical* queen move after exchanging the actual board's
axes. The depth may vary from 9 all the way up to s−3. This is not a
fixed-height terminal table. -/
theorem westContact105 {n : ℕ} {s x d : ℤ} (big : 14≤s ∧ (n:ℤ)=2*s+3)
    (range : 9≤x ∧ x≤s-3) (lag : -1≤d ∧ d≤1) :
    Win n (2*s).toNat (x+d,s+1) (s+3,s) (x,s-1) := by
  let z : P45 := (s-1,x)
  have move : WMove n (s+1,x+d) (s,s+3) z (s+1,x+d) (s,x+2) := by
    right
    refine ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,
      by simp [z,Prod.ext_iff] <;> omega,(0,-1),by decide,(s+1-x).toNat,by omega,
      by simp [Prod.ext_iff] <;> omega,?_⟩
    intro j low high E
    simp [z,Prod.ext_iff] at E
    omega
  have paird : d=-1 ∨ d=0 ∨ d=1 := by omega
  have after : After n (2*s-1).toNat (s+1,x+d) (s,x+2) z := by
    rcases paird with rfl|rfl|rfl
    · have sameW : ((s+1,x+(-1)):P45)=add45 z (2,-1) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (1,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (2,-1)) (add45 z (1,2)) z (add45 z (-1,-1)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (2,-1) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_67 fit
        have eqW : add45 (0,-1) (2,0)=(2,-1) := by decide
        have eqQ : add45 (0,-1) (1,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 6 3 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_69 fit
        have eqW : add45 (-1,1) (3,-2)=(2,-1) := by decide
        have eqQ : add45 (-1,1) (2,1)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,-1)) 8 2 8 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_66 fit
        have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
        have eqQ : add45 (-1,-1) (2,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
    · have sameW : ((s+1,x+(0)):P45)=add45 z (2,0) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (1,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (2,0)) (add45 z (1,2)) z (add45 z (-1,-1)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (2,0) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_58 fit
        have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
        have eqQ : add45 (0,-1) (1,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 6 3 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_64 fit
        have eqW : add45 (-1,1) (3,-1)=(2,0) := by decide
        have eqQ : add45 (-1,1) (2,1)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,-1)) 8 2 8 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_44 fit
        have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
        have eqQ : add45 (-1,-1) (2,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
    · have sameW : ((s+1,x+(1)):P45)=add45 z (2,1) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (1,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (2,1)) (add45 z (1,2)) z (add45 z (-1,-1)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (2,1) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_50 fit
        have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
        have eqQ : add45 (0,-1) (1,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 6 3 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_43 fit
        have eqW : add45 (-1,1) (3,0)=(2,1) := by decide
        have eqQ : add45 (-1,1) (2,1)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,-1):P45)≠(1,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,-1)) 8 2 8 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westNode105_62 fit
        have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
        have eqQ : add45 (-1,-1) (2,3)=(1,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m

  have w : Win n ((2*s-1).toNat+1) (s+1,x+d) (s,s+3) z := ⟨_,_,move,after⟩
  have clock : (2*s).toNat=(2*s-1).toNat+1 := by omega
  rw [clock]
  exact swapWin w

#print axioms westContact105
end OMA.S_oeis_a225551.SolUpper105
