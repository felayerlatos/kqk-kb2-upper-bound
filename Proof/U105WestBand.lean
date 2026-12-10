import U105Edges
import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
open EdgeBridge (After)
set_option maxRecDepth 4096
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false

private theorem westBandNode105_0 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 6) :
    Win n k (add45 z (-1,2)) (add45 z (1,3)) z := by
  have id : lane104_596∈topBook104.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane104_596 := by simp [room96,lane104_596];omega
  have cash : 2*z.2+lane104_596.g.p≤(k:ℤ) := by simp [lane104_596];omega
  exact topWin104 bn id (by omega) mr cash north

private theorem westBandNode105_1 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 8) :
    Win n k (add45 z (-1,2)) (add45 z (1,4)) z := by
  have id : lane96_230∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_230 := by simp [room96,lane96_230];omega
  have cash : 2*z.2+lane96_230.g.p≤(k:ℤ) := by simp [lane96_230];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_2 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 8) :
    Win n k (add45 z (-1,3)) (add45 z (1,4)) z := by
  have id : lane104_232∈topBook104.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane104_232 := by simp [room96,lane104_232];omega
  have cash : 2*z.2+lane104_232.g.p≤(k:ℤ) := by simp [lane104_232];omega
  exact topWin104 bn id (by omega) mr cash north

private theorem westBandNode105_3 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 10 10) :
    Win n k (add45 z (-1,3)) (add45 z (1,5)) z := by
  have id : lane96_220∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_220 := by simp [room96,lane96_220];omega
  have cash : 2*z.2+lane96_220.g.p≤(k:ℤ) := by simp [lane96_220];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_4 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 6) :
    Win n k (add45 z (0,2)) (add45 z (2,3)) z := by
  have id : lane104_544∈topBook104.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane104_544 := by simp [room96,lane104_544];omega
  have cash : 2*z.2+lane104_544.g.p≤(k:ℤ) := by simp [lane104_544];omega
  exact topWin104 bn id (by omega) mr cash north

private theorem westBandNode105_5 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 8) :
    Win n k (add45 z (0,2)) (add45 z (2,4)) z := by
  have id : lane96_762∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_762 := by simp [room96,lane96_762];omega
  have cash : 2*z.2+lane96_762.g.p≤(k:ℤ) := by simp [lane96_762];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_6 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 8) :
    Win n k (add45 z (0,3)) (add45 z (2,4)) z := by
  have id : lane104_542∈topBook104.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane104_542 := by simp [room96,lane104_542];omega
  have cash : 2*z.2+lane104_542.g.p≤(k:ℤ) := by simp [lane104_542];omega
  exact topWin104 bn id (by omega) mr cash north

private theorem westBandNode105_7 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 11 10) :
    Win n k (add45 z (0,3)) (add45 z (2,5)) z := by
  have id : lane96_40∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_40 := by simp [room96,lane96_40];omega
  have cash : 2*z.2+lane96_40.g.p≤(k:ℤ) := by simp [lane96_40];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_8 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 6) :
    Win n k (add45 z (1,2)) (add45 z (-4,3)) z := by
  have id : lane96_551∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_551 := by simp [room96,lane96_551];omega
  have cash : 2*z.2+lane96_551.g.p≤(k:ℤ) := by simp [lane96_551];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_9 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 7) :
    Win n k (add45 z (1,2)) (add45 z (-4,3)) z := by
  have id : lane96_551∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_551 := by simp [room96,lane96_551];omega
  have cash : 2*z.2+lane96_551.g.p≤(k:ℤ) := by simp [lane96_551];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_10 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 7 9 11) :
    Win n k (add45 z (1,2)) (add45 z (-3,2)) z := by
  have id : lane96_125∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_125 := by simp [room96,lane96_125];omega
  have cash : 2*z.2+lane96_125.g.p≤(k:ℤ) := by simp [lane96_125];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_11 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 6) :
    Win n k (add45 z (1,2)) (add45 z (-2,3)) z := by
  have id : lane96_227∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_227 := by simp [room96,lane96_227];omega
  have cash : 2*z.2+lane96_227.g.p≤(k:ℤ) := by simp [lane96_227];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_12 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 5 7 8) :
    Win n k (add45 z (1,2)) (add45 z (-2,3)) z := by
  have id : lane96_227∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_227 := by simp [room96,lane96_227];omega
  have cash : 2*z.2+lane96_227.g.p≤(k:ℤ) := by simp [lane96_227];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_13 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 8) :
    Win n k (add45 z (1,2)) (add45 z (3,4)) z := by
  have id : lane96_219∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_219 := by simp [room96,lane96_219];omega
  have cash : 2*z.2+lane96_219.g.p≤(k:ℤ) := by simp [lane96_219];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_14 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 7 9 11) :
    Win n k (add45 z (1,3)) (add45 z (-2,3)) z := by
  have id : lane96_115∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_115 := by simp [room96,lane96_115];omega
  have cash : 2*z.2+lane96_115.g.p≤(k:ℤ) := by simp [lane96_115];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_15 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 8) :
    Win n k (add45 z (1,3)) (add45 z (-2,4)) z := by
  have id : lane96_213∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_213 := by simp [room96,lane96_213];omega
  have cash : 2*z.2+lane96_213.g.p≤(k:ℤ) := by simp [lane96_213];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_16 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 6 8 10) :
    Win n k (add45 z (1,3)) (add45 z (-2,4)) z := by
  have id : lane96_213∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_213 := by simp [room96,lane96_213];omega
  have cash : 2*z.2+lane96_213.g.p≤(k:ℤ) := by simp [lane96_213];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_17 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 8) :
    Win n k (add45 z (1,3)) (add45 z (3,4)) z := by
  have id : lane104_57∈topBook104.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane104_57 := by simp [room96,lane104_57];omega
  have cash : 2*z.2+lane104_57.g.p≤(k:ℤ) := by simp [lane104_57];omega
  exact topWin104 bn id (by omega) mr cash north

private theorem westBandNode105_18 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 12 10) :
    Win n k (add45 z (1,3)) (add45 z (3,5)) z := by
  have id : lane96_215∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_215 := by simp [room96,lane96_215];omega
  have cash : 2*z.2+lane96_215.g.p≤(k:ℤ) := by simp [lane96_215];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_19 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 11 10) :
    Win n k (add45 z (1,4)) (add45 z (-2,5)) z := by
  have id : lane96_187∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_187 := by simp [room96,lane96_187];omega
  have cash : 2*z.2+lane96_187.g.p≤(k:ℤ) := by simp [lane96_187];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_20 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 2) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have id : lane96_543∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have cash : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_21 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 2) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have id : lane96_543∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have cash : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_22 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 3) :
    Win n k (add45 z (2,0)) (add45 z (-3,1)) z := by
  have id : lane96_543∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_543 := by simp [room96,lane96_543];omega
  have cash : 2*z.2+lane96_543.g.p≤(k:ℤ) := by simp [lane96_543];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_23 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 4) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_24 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 4) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_25 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 5) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_26 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 5) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_27 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 9) :
    Win n k (add45 z (2,1)) (add45 z (-3,2)) z := by
  have id : lane96_537∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_537 := by simp [room96,lane96_537];omega
  have cash : 2*z.2+lane96_537.g.p≤(k:ℤ) := by simp [lane96_537];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_28 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 7) :
    Win n k (add45 z (2,1)) (add45 z (-2,3)) z := by
  have id : lane96_589∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_589 := by simp [room96,lane96_589];omega
  have cash : 2*z.2+lane96_589.g.p≤(k:ℤ) := by simp [lane96_589];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_29 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 4) :
    Win n k (add45 z (2,1)) (add45 z (-1,2)) z := by
  have id : lane96_235∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_235 := by simp [room96,lane96_235];omega
  have cash : 2*z.2+lane96_235.g.p≤(k:ℤ) := by simp [lane96_235];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_30 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 6) :
    Win n k (add45 z (2,1)) (add45 z (-1,2)) z := by
  have id : lane96_235∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_235 := by simp [room96,lane96_235];omega
  have cash : 2*z.2+lane96_235.g.p≤(k:ℤ) := by simp [lane96_235];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_31 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have id : lane96_237∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_237 := by simp [room96,lane96_237];omega
  have cash : 2*z.2+lane96_237.g.p≤(k:ℤ) := by simp [lane96_237];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_32 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 7) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have id : lane96_237∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_237 := by simp [room96,lane96_237];omega
  have cash : 2*z.2+lane96_237.g.p≤(k:ℤ) := by simp [lane96_237];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_33 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 8) :
    Win n k (add45 z (2,1)) (add45 z (-1,3)) z := by
  have id : lane96_237∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_237 := by simp [room96,lane96_237];omega
  have cash : 2*z.2+lane96_237.g.p≤(k:ℤ) := by simp [lane96_237];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_34 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 6) :
    Win n k (add45 z (2,2)) (add45 z (-3,-2)) z := by
  have id : lane96_517∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_517 := by simp [room96,lane96_517];omega
  have cash : 2*z.2+lane96_517.g.p≤(k:ℤ) := by simp [lane96_517];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_35 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 6) :
    Win n k (add45 z (2,2)) (add45 z (-2,3)) z := by
  have id : lane96_505∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_505 := by simp [room96,lane96_505];omega
  have cash : 2*z.2+lane96_505.g.p≤(k:ℤ) := by simp [lane96_505];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_36 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (2,2)) (add45 z (-2,3)) z := by
  have id : lane96_505∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_505 := by simp [room96,lane96_505];omega
  have cash : 2*z.2+lane96_505.g.p≤(k:ℤ) := by simp [lane96_505];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_37 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 8) :
    Win n k (add45 z (2,2)) (add45 z (-2,3)) z := by
  have id : lane96_505∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_505 := by simp [room96,lane96_505];omega
  have cash : 2*z.2+lane96_505.g.p≤(k:ℤ) := by simp [lane96_505];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_38 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 9) :
    Win n k (add45 z (2,2)) (add45 z (-2,4)) z := by
  have id : lane96_585∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_585 := by simp [room96,lane96_585];omega
  have cash : 2*z.2+lane96_585.g.p≤(k:ℤ) := by simp [lane96_585];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_39 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 6) :
    Win n k (add45 z (2,2)) (add45 z (-1,3)) z := by
  have id : lane96_229∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_229 := by simp [room96,lane96_229];omega
  have cash : 2*z.2+lane96_229.g.p≤(k:ℤ) := by simp [lane96_229];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_40 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 6) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_41 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 6) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_42 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_43 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 9) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_44 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 10) :
    Win n k (add45 z (2,2)) (add45 z (1,2)) z := by
  have id : lane96_255∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_255 := by simp [room96,lane96_255];omega
  have cash : 2*z.2+lane96_255.g.p≤(k:ℤ) := by simp [lane96_255];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_45 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 8) :
    Win n k (add45 z (2,3)) (add45 z (-3,-1)) z := by
  have id : lane96_515∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_515 := by simp [room96,lane96_515];omega
  have cash : 2*z.2+lane96_515.g.p≤(k:ℤ) := by simp [lane96_515];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_46 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 8) :
    Win n k (add45 z (2,3)) (add45 z (-3,4)) z := by
  have id : lane96_577∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_577 := by simp [room96,lane96_577];omega
  have cash : 2*z.2+lane96_577.g.p≤(k:ℤ) := by simp [lane96_577];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_47 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 9) :
    Win n k (add45 z (2,3)) (add45 z (-3,4)) z := by
  have id : lane96_577∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_577 := by simp [room96,lane96_577];omega
  have cash : 2*z.2+lane96_577.g.p≤(k:ℤ) := by simp [lane96_577];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_48 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 8) :
    Win n k (add45 z (2,3)) (add45 z (-2,4)) z := by
  have id : lane96_283∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_283 := by simp [room96,lane96_283];omega
  have cash : 2*z.2+lane96_283.g.p≤(k:ℤ) := by simp [lane96_283];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_49 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 9) :
    Win n k (add45 z (2,3)) (add45 z (-2,4)) z := by
  have id : lane96_283∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_283 := by simp [room96,lane96_283];omega
  have cash : 2*z.2+lane96_283.g.p≤(k:ℤ) := by simp [lane96_283];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_50 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 10) :
    Win n k (add45 z (2,3)) (add45 z (-2,4)) z := by
  have id : lane96_283∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_283 := by simp [room96,lane96_283];omega
  have cash : 2*z.2+lane96_283.g.p≤(k:ℤ) := by simp [lane96_283];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_51 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 10 11) :
    Win n k (add45 z (2,3)) (add45 z (-2,5)) z := by
  have id : lane96_583∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_583 := by simp [room96,lane96_583];omega
  have cash : 2*z.2+lane96_583.g.p≤(k:ℤ) := by simp [lane96_583];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_52 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 6 10 11) :
    Win n k (add45 z (2,3)) (add45 z (-1,3)) z := by
  have id : lane96_211∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_211 := by simp [room96,lane96_211];omega
  have cash : 2*z.2+lane96_211.g.p≤(k:ℤ) := by simp [lane96_211];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_53 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 8) :
    Win n k (add45 z (2,3)) (add45 z (-1,4)) z := by
  have id : lane96_233∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_233 := by simp [room96,lane96_233];omega
  have cash : 2*z.2+lane96_233.g.p≤(k:ℤ) := by simp [lane96_233];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_54 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 10) :
    Win n k (add45 z (2,3)) (add45 z (-1,4)) z := by
  have id : lane96_233∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_233 := by simp [room96,lane96_233];omega
  have cash : 2*z.2+lane96_233.g.p≤(k:ℤ) := by simp [lane96_233];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_55 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 8) :
    Win n k (add45 z (2,3)) (add45 z (1,3)) z := by
  have id : lane96_511∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_511 := by simp [room96,lane96_511];omega
  have cash : 2*z.2+lane96_511.g.p≤(k:ℤ) := by simp [lane96_511];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_56 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 4 12 10) :
    Win n k (add45 z (2,4)) (add45 z (-1,5)) z := by
  have id : lane96_707∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_707 := by simp [room96,lane96_707];omega
  have cash : 2*z.2+lane96_707.g.p≤(k:ℤ) := by simp [lane96_707];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_57 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 9 2) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_58 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 2) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_59 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 3) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_60 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_61 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (3,0)) (add45 z (-2,1)) z := by
  have id : lane96_539∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_539 := by simp [room96,lane96_539];omega
  have cash : 2*z.2+lane96_539.g.p≤(k:ℤ) := by simp [lane96_539];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_62 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 4) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have id : lane96_541∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have cash : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_63 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have id : lane96_541∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have cash : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_64 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 5) :
    Win n k (add45 z (3,0)) (add45 z (-1,2)) z := by
  have id : lane96_541∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_541 := by simp [room96,lane96_541];omega
  have cash : 2*z.2+lane96_541.g.p≤(k:ℤ) := by simp [lane96_541];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_65 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 4) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_66 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_67 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 6) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_68 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 9) :
    Win n k (add45 z (3,1)) (add45 z (-1,2)) z := by
  have id : lane96_243∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_243 := by simp [room96,lane96_243];omega
  have cash : 2*z.2+lane96_243.g.p≤(k:ℤ) := by simp [lane96_243];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_69 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (3,1)) (add45 z (-1,3)) z := by
  have id : lane96_603∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_603 := by simp [room96,lane96_603];omega
  have cash : 2*z.2+lane96_603.g.p≤(k:ℤ) := by simp [lane96_603];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_70 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have id : lane96_257∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have cash : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_71 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
    Win n k (add45 z (3,1)) (add45 z (2,1)) z := by
  have id : lane96_257∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_257 := by simp [room96,lane96_257];omega
  have cash : 2*z.2+lane96_257.g.p≤(k:ℤ) := by simp [lane96_257];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_72 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have id : lane96_561∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have cash : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_73 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 6) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have id : lane96_561∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have cash : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_74 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 7) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have id : lane96_561∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have cash : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_75 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
    Win n k (add45 z (3,2)) (add45 z (-2,3)) z := by
  have id : lane96_561∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_561 := by simp [room96,lane96_561];omega
  have cash : 2*z.2+lane96_561.g.p≤(k:ℤ) := by simp [lane96_561];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_76 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 11 11) :
    Win n k (add45 z (3,2)) (add45 z (-1,2)) z := by
  have id : lane96_131∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_131 := by simp [room96,lane96_131];omega
  have cash : 2*z.2+lane96_131.g.p≤(k:ℤ) := by simp [lane96_131];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_77 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 8) :
    Win n k (add45 z (3,3)) (add45 z (-2,4)) z := by
  have id : lane96_591∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_591 := by simp [room96,lane96_591];omega
  have cash : 2*z.2+lane96_591.g.p≤(k:ℤ) := by simp [lane96_591];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_78 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 9) :
    Win n k (add45 z (3,3)) (add45 z (-2,4)) z := by
  have id : lane96_591∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_591 := by simp [room96,lane96_591];omega
  have cash : 2*z.2+lane96_591.g.p≤(k:ℤ) := by simp [lane96_591];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_79 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 12 8) :
    Win n k (add45 z (3,3)) (add45 z (-1,4)) z := by
  have id : lane96_507∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_507 := by simp [room96,lane96_507];omega
  have cash : 2*z.2+lane96_507.g.p≤(k:ℤ) := by simp [lane96_507];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_80 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 9) :
    Win n k (add45 z (3,3)) (add45 z (-1,4)) z := by
  have id : lane96_507∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_507 := by simp [room96,lane96_507];omega
  have cash : 2*z.2+lane96_507.g.p≤(k:ℤ) := by simp [lane96_507];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_81 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 10) :
    Win n k (add45 z (3,3)) (add45 z (-1,4)) z := by
  have id : lane96_507∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_507 := by simp [room96,lane96_507];omega
  have cash : 2*z.2+lane96_507.g.p≤(k:ℤ) := by simp [lane96_507];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_82 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 5 11 11) :
    Win n k (add45 z (3,3)) (add45 z (-1,5)) z := by
  have id : lane96_601∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_601 := by simp [room96,lane96_601];omega
  have cash : 2*z.2+lane96_601.g.p≤(k:ℤ) := by simp [lane96_601];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_83 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
    Win n k (add45 z (3,3)) (add45 z (2,3)) z := by
  have id : lane96_513∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_513 := by simp [room96,lane96_513];omega
  have cash : 2*z.2+lane96_513.g.p≤(k:ℤ) := by simp [lane96_513];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_84 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 9 2) :
    Win n k (add45 z (4,0)) (add45 z (-2,1)) z := by
  have id : lane96_825∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_825 := by simp [room96,lane96_825];omega
  have cash : 2*z.2+lane96_825.g.p≤(k:ℤ) := by simp [lane96_825];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_85 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 11 4) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have id : lane96_547∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have cash : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_86 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 4) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have id : lane96_547∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have cash : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_87 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 5) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have id : lane96_547∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have cash : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_88 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
    Win n k (add45 z (4,1)) (add45 z (-1,2)) z := by
  have id : lane96_547∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_547 := by simp [room96,lane96_547];omega
  have cash : 2*z.2+lane96_547.g.p≤(k:ℤ) := by simp [lane96_547];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_89 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 4) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_90 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 4) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_91 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 5) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_92 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 7) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_93 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 8) :
    Win n k (add45 z (4,1)) (add45 z (3,1)) z := by
  have id : lane96_611∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_611 := by simp [room96,lane96_611];omega
  have cash : 2*z.2+lane96_611.g.p≤(k:ℤ) := by simp [lane96_611];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_94 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (4,2)) (add45 z (-2,-3)) z := by
  have id : lane96_807∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_807 := by simp [room96,lane96_807];omega
  have cash : 2*z.2+lane96_807.g.p≤(k:ℤ) := by simp [lane96_807];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_95 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (4,2)) (add45 z (-2,3)) z := by
  have id : lane96_793∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_793 := by simp [room96,lane96_793];omega
  have cash : 2*z.2+lane96_793.g.p≤(k:ℤ) := by simp [lane96_793];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_96 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (4,2)) (add45 z (-1,-2)) z := by
  have id : lane96_607∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_607 := by simp [room96,lane96_607];omega
  have cash : 2*z.2+lane96_607.g.p≤(k:ℤ) := by simp [lane96_607];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_97 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 12 6) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_98 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_99 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 7) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_100 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 7) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_101 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 8) :
    Win n k (add45 z (4,2)) (add45 z (-1,3)) z := by
  have id : lane96_565∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_565 := by simp [room96,lane96_565];omega
  have cash : 2*z.2+lane96_565.g.p≤(k:ℤ) := by simp [lane96_565];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_102 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 6) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_103 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 6) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_104 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 7) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_105 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 9) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_106 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 10) :
    Win n k (add45 z (4,2)) (add45 z (3,2)) z := by
  have id : lane96_609∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_609 := by simp [room96,lane96_609];omega
  have cash : 2*z.2+lane96_609.g.p≤(k:ℤ) := by simp [lane96_609];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_107 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 12 8) :
    Win n k (add45 z (4,3)) (add45 z (-2,4)) z := by
  have id : lane96_3∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_3 := by simp [room96,lane96_3];omega
  have cash : 2*z.2+lane96_3.g.p≤(k:ℤ) := by simp [lane96_3];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_108 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 2 12 8) :
    Win n k (add45 z (4,3)) (add45 z (-1,4)) z := by
  have id : lane96_599∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_599 := by simp [room96,lane96_599];omega
  have cash : 2*z.2+lane96_599.g.p≤(k:ℤ) := by simp [lane96_599];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_109 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 9) :
    Win n k (add45 z (4,3)) (add45 z (-1,4)) z := by
  have id : lane96_599∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_599 := by simp [room96,lane96_599];omega
  have cash : 2*z.2+lane96_599.g.p≤(k:ℤ) := by simp [lane96_599];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_110 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 6 3 13 10) :
    Win n k (add45 z (4,4)) (add45 z (-2,-1)) z := by
  have id : lane96_805∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_805 := by simp [room96,lane96_805];omega
  have cash : 2*z.2+lane96_805.g.p≤(k:ℤ) := by simp [lane96_805];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_111 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 11 4) :
    Win n k (add45 z (5,1)) (add45 z (-1,2)) z := by
  have id : lane96_829∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_829 := by simp [room96,lane96_829];omega
  have cash : 2*z.2+lane96_829.g.p≤(k:ℤ) := by simp [lane96_829];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_112 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 12 6) :
    Win n k (add45 z (5,2)) (add45 z (-1,-3)) z := by
  have id : lane96_821∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_821 := by simp [room96,lane96_821];omega
  have cash : 2*z.2+lane96_821.g.p≤(k:ℤ) := by simp [lane96_821];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_113 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 12 6) :
    Win n k (add45 z (5,2)) (add45 z (-1,3)) z := by
  have id : lane96_827∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_827 := by simp [room96,lane96_827];omega
  have cash : 2*z.2+lane96_827.g.p≤(k:ℤ) := by simp [lane96_827];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_114 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 13 8) :
    Win n k (add45 z (5,3)) (add45 z (-1,4)) z := by
  have id : lane96_795∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_795 := by simp [room96,lane96_795];omega
  have cash : 2*z.2+lane96_795.g.p≤(k:ℤ) := by simp [lane96_795];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_115 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 7) :
    Win n k (add45 z (0,2)) (add45 z (1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,2)) (q:=(1,3))
      (u:=(-1,2)) (v:=(1,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (-1,2) (1,3)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_4 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (0,2)=(-1,2) := by decide
      have eqQ : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_2 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have eqQ : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_6 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have eqQ : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_116 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 9) :
    Win n k (add45 z (0,3)) (add45 z (1,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(0,3)) (q:=(1,4))
      (u:=(-1,2)) (v:=(1,4)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (-1,2) (1,4)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_5 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (0,2)=(-1,2) := by decide
      have eqQ : add45 (-1,0) (2,4)=(1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_3 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (-1,3)=(-1,2) := by decide
      have eqQ : add45 (0,-1) (1,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_7 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (0,3)=(-1,2) := by decide
      have eqQ : add45 (-1,-1) (2,5)=(1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_117 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 3 5 4) :
    Win n k (add45 z (1,-2)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,-2)) (q:=(-2,1))
      (u:=(2,-1)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,-1) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_64 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_118 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 7) :
    Win n k (add45 z (1,2)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,2)) (q:=(2,3))
      (u:=(0,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (0,2) (2,3)=[(1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_0 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (-1,2)=(0,2) := by decide
      have eqQ : add45 (1,0) (1,3)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_6 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (0,3)=(0,2) := by decide
      have eqQ : add45 (0,-1) (2,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_2 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (-1,3)=(0,2) := by decide
      have eqQ : add45 (1,-1) (1,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_17 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (1,3)=(0,2) := by decide
      have eqQ : add45 (-1,-1) (3,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_119 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 9) :
    Win n k (add45 z (1,3)) (add45 z (2,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(1,3)) (q:=(2,4))
      (u:=(0,2)) (v:=(2,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (0,2) (2,4)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_1 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (-1,2)=(0,2) := by decide
      have eqQ : add45 (1,0) (1,4)=(2,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_13 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (1,2)=(0,2) := by decide
      have eqQ : add45 (-1,0) (3,4)=(2,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_7 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (0,3)=(0,2) := by decide
      have eqQ : add45 (0,-1) (2,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_3 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (-1,3)=(0,2) := by decide
      have eqQ : add45 (1,-1) (1,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_18 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (1,3)=(0,2) := by decide
      have eqQ : add45 (-1,-1) (3,5)=(2,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_120 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 8) :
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
      have w := westBandNode105_68 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_121 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 8) :
    Win n k (add45 z (2,0)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(-1,3))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_61 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_27 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_122 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 6) :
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
      have w := westBandNode105_32 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_123 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 7) :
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
      have w := westBandNode105_33 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_124 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 3) :
    Win n k (add45 z (2,0)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,0)) (q:=(3,1))
      (u:=(2,0)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_65 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_125 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 10) :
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
      have w := westBandNode105_10 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_76 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_126 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 7) :
    Win n k (add45 z (2,1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(1,2))
      (u:=(2,2)) (v:=(1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,2) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_55 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (1,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_70 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (3,1)=(2,2) := by decide
      have eqQ : add45 (-1,1) (2,1)=(1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_83 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,3)=(2,2) := by decide
      have eqQ : add45 (-1,-1) (2,3)=(1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_127 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 9) :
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
      have w := westBandNode105_71 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,1)=(2,1) := by decide
      have eqQ : add45 (-1,0) (2,1)=(1,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_44 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (1,2)=(1,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_128 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
    Win n k (add45 z (2,1)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(3,2))
      (u:=(2,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (-1,2)=[(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_39 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_11 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_129 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 9) :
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
      have w := westBandNode105_12 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (1,2)=(2,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_30 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,1)=(2,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_54 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_16 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,3)=(2,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_130 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 5 9 10) :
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
      have w := westBandNode105_52 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_14 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,3)=(2,2) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_131 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 7) :
    Win n k (add45 z (2,2)) (add45 z (3,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,2)) (q:=(3,3))
      (u:=(2,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_11 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (1,2)=(2,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_29 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,1)=(2,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_53 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,3)=(2,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_15 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,3)=(2,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_132 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 9) :
    Win n k (add45 z (2,3)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,3)) (q:=(3,4))
      (u:=(2,3)) (v:=(-1,4)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,3) (-1,4)=[(1,0),(0,1),(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_15 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (1,3)=(2,3) := by decide
      have eqQ : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_39 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,2)=(2,3) := by decide
      have eqQ : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_56 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,4)=(2,3) := by decide
      have eqQ : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_11 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (1,2)=(2,3) := by decide
      have eqQ : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_19 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,4)=(2,3) := by decide
      have eqQ : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_133 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 3) :
    Win n k (add45 z (3,-1)) (add45 z (-3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-3,1))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_57 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_23 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_134 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (3,-1)) (add45 z (-3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-3,1))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_59 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_25 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_135 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 3) :
    Win n k (add45 z (3,-1)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-2,1))
      (u:=(2,-1)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,-1) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_62 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_136 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (3,-1)) (add45 z (-2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(-2,1))
      (u:=(2,-1)) (v:=(-2,1)) (f₀:=(-1,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,-1) (-2,1)=[(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_63 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_137 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 6) :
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
      have w := westBandNode105_31 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_138 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (3,0)) (add45 z (-3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(-3,1))
      (u:=(2,0)) (v:=(-3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (-3,1)=[(-1,0),(0,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_59 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (-2,1)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_25 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (-3,2)=(-3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_139 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
    Win n k (add45 z (3,0)) (add45 z (-3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(-3,2))
      (u:=(2,1)) (v:=(-3,2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (-3,2)=[(0,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_20 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (-3,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_8 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-4,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_57 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (3,0)=(2,1) := by decide
      have eqQ : add45 (-1,1) (-2,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_72 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_140 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 6) :
    Win n k (add45 z (3,0)) (add45 z (-3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(-3,2))
      (u:=(2,1)) (v:=(-3,2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (-3,2)=[(0,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_22 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (-3,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_9 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (-4,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_59 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (3,0)=(2,1) := by decide
      have eqQ : add45 (-1,1) (-2,1)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_74 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (-2,3)=(-3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_141 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 5) :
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
      have w := westBandNode105_89 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_40 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_102 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_142 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 3) :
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
      have w := westBandNode105_21 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_24 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_86 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,1)=(3,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_143 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 4) :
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
      have w := westBandNode105_22 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_25 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_87 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,1)=(3,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_144 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 9 3) :
    Win n k (add45 z (3,0)) (add45 z (4,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(4,1))
      (u:=(3,0)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,0) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_20 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_23 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_85 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,1)=(3,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_145 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 2 8 6) :
    Win n k (add45 z (3,1)) (add45 z (-3,2)) z := by
  have id : lane96_841∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_841 := by simp [room96,lane96_841];omega
  have cash : 2*z.2+lane96_841.g.p≤(k:ℤ) := by simp [lane96_841];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_146 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 7) :
    Win n k (add45 z (3,1)) (add45 z (-2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(-2,3))
      (u:=(3,2)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-2,3)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_98 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,2)=(3,2) := by decide
      have eqQ : add45 (-1,0) (-1,3)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_77 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-2,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_24 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-3,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_46 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-3,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_86 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (4,1)=(3,2) := by decide
      have eqQ : add45 (-1,1) (-1,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_108 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,3)=(3,2) := by decide
      have eqQ : add45 (-1,-1) (-1,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_147 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
    Win n k (add45 z (3,1)) (add45 z (-2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(-2,3))
      (u:=(3,2)) (v:=(-2,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-2,3)=[(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_100 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,2)=(3,2) := by decide
      have eqQ : add45 (-1,0) (-1,3)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_78 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-2,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_26 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-3,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_47 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-3,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_88 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (4,1)=(3,2) := by decide
      have eqQ : add45 (-1,1) (-1,2)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_109 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,3)=(3,2) := by decide
      have eqQ : add45 (-1,-1) (-1,4)=(-2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_148 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 10) :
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
      have w := westBandNode105_38 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_69 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_82 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_28 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_51 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_149 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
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
      have w := westBandNode105_92 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_43 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_105 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_150 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 9) :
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
      have w := westBandNode105_93 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_44 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_106 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_151 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 5) :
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
      have w := westBandNode105_90 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_41 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_103 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_152 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 6) :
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
      have w := westBandNode105_91 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_42 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
      have eqQ : add45 (1,-1) (1,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_104 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_153 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 5) :
    Win n k (add45 z (3,1)) (add45 z (4,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,1)) (q:=(4,2))
      (u:=(3,1)) (v:=(-2,2)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,1) (-2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_23 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,1)=(3,1) := by decide
      have eqQ : add45 (1,0) (-3,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_85 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
      have eqQ : add45 (-1,0) (-1,2)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_57 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,0)=(3,1) := by decide
      have eqQ : add45 (0,1) (-2,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_72 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,2)=(3,1) := by decide
      have eqQ : add45 (0,-1) (-2,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_20 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,0)=(3,1) := by decide
      have eqQ : add45 (1,1) (-3,1)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_97 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,2)=(3,1) := by decide
      have eqQ : add45 (-1,-1) (-1,3)=(-2,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_154 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 9) :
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
      have w := westBandNode105_37 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_67 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_81 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_50 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_155 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 4 10 10) :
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
      have w := westBandNode105_38 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,4)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_69 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_82 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_28 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,1)=(3,2) := by decide
      have eqQ : add45 (1,1) (-2,3)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_51 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,5)=(-1,4) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_156 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 7) :
    Win n k (add45 z (3,2)) (add45 z (4,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,2)) (q:=(4,3))
      (u:=(3,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_35 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_65 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_79 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_48 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_157 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 3 11 9) :
    Win n k (add45 z (3,3)) (add45 z (3,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,3)) (q:=(3,4))
      (u:=(3,3)) (v:=(-2,-1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,3) (-2,-1)=[(1,0),(1,1),(-1,1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_45 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,3)=(3,3) := by decide
      have eqQ : add45 (1,0) (-3,-1)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_34 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,2)=(3,3) := by decide
      have eqQ : add45 (1,1) (-3,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_96 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (4,2)=(3,3) := by decide
      have eqQ : add45 (-1,1) (-1,-2)=(-2,-1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_158 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 7) :
    Win n k (add45 z (4,1)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(-1,3))
      (u:=(3,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_35 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_65 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_79 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_48 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_159 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 2 10 8) :
    Win n k (add45 z (4,1)) (add45 z (-1,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(-1,3))
      (u:=(3,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_36 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,2)=(3,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_66 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,1)=(3,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_80 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,3)=(3,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_49 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,3)=(3,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_160 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 7) :
    Win n k (add45 z (4,1)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(3,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_101 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,2)=(4,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_60 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,0)=(4,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_75 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,2)=(4,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_161 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 5) :
    Win n k (add45 z (4,1)) (add45 z (4,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(4,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_98 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,2)=(4,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_58 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,0)=(4,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_73 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,2)=(4,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_162 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 11 5) :
    Win n k (add45 z (5,0)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(5,0)) (q:=(-1,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_97 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,2)=(4,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_57 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,0)=(4,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_72 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,2)=(4,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_163 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 6) :
    Win n k (add45 z (5,0)) (add45 z (-1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(5,0)) (q:=(-1,2))
      (u:=(4,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_99 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,2)=(4,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_59 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,0)=(4,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_74 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,2)=(4,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_164 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 6) :
    Win n k (add45 z (5,1)) (add45 z (-1,2)) z := by
  have id : lane96_829∈topBook96.toList := by decide
  obtain ⟨bn,hy,hl,hr,pay,north⟩ := fit
  have mr : room96 n z lane96_829 := by simp [room96,lane96_829];omega
  have cash : 2*z.2+lane96_829.g.p≤(k:ℤ) := by simp [lane96_829];omega
  exact topWin96 bn id (by omega) mr cash north

private theorem westBandNode105_165 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 (-1) 11 5) :
    Win n k (add45 z (5,1)) (add45 z (5,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(5,1)) (q:=(5,2))
      (u:=(5,1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (5,1) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_113 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (5,2)=(5,1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_84 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (4,0)=(5,1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_95 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (4,2)=(5,1) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_166 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 0 12 7) :
    Win n k (add45 z (5,2)) (add45 z (5,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(5,2)) (q:=(5,3))
      (u:=(5,2)) (v:=(-1,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (5,2) (-1,3)=[(1,0),(0,1),(0,-1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_95 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (4,2)=(5,2) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_111 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (5,1)=(5,2) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_114 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (5,3)=(5,2) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_107 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (4,3)=(5,2) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_167 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 7 1 13 9) :
    Win n k (add45 z (5,3)) (add45 z (5,4)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(5,3)) (q:=(5,4))
      (u:=(5,3)) (v:=(-1,-2)) (f₀:=(0,1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (5,3) (-1,-2)=[(0,1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_112 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (5,2)=(5,3) := by decide
      have eqQ : add45 (0,1) (-1,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_94 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (4,2)=(5,3) := by decide
      have eqQ : add45 (1,1) (-2,-3)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_110 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (4,4)=(5,3) := by decide
      have eqQ : add45 (1,-1) (-2,-1)=(-1,-2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_168 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 3 7 7) :
    Win n k (add45 z (2,-1)) (add45 z (1,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(1,2))
      (u:=(2,-1)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,-1) (-1,2)=[(0,-1),(1,1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_121 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,0)=(2,-1) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_117 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (1,-2)=(2,-1) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_169 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 4) :
    Win n k (add45 z (2,-1)) (add45 z (2,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,-1)) (q:=(2,1))
      (u:=(2,0)) (v:=(2,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (2,1)=[(-1,0),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_142 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_151 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_170 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 4 8 9) :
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
      have w := westBandNode105_149 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,1)=(2,1) := by decide
      have eqQ : add45 (-1,0) (2,3)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_122 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (1,2)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_130 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (1,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_155 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (2,4)=(1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_171 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 8) :
    Win n k (add45 z (2,1)) (add45 z (2,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(2,1)) (q:=(2,3))
      (u:=(1,2)) (v:=(2,3)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (1,2) (2,3)=[(1,0),(-1,0),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_115 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (0,2)=(1,2) := by decide
      have eqQ : add45 (1,0) (1,3)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_131 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (2,2)=(1,2) := by decide
      have eqQ : add45 (-1,0) (3,3)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_119 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (1,3)=(1,2) := by decide
      have eqQ : add45 (0,-1) (2,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_116 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (0,3)=(1,2) := by decide
      have eqQ : add45 (1,-1) (1,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_128 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (2,1)=(1,2) := by decide
      have eqQ : add45 (-1,1) (3,2)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_132 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (2,3)=(1,2) := by decide
      have eqQ : add45 (-1,-1) (3,4)=(2,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_172 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 5) :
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
      have w := westBandNode105_143 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_152 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_173 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 4) :
    Win n k (add45 z (3,-1)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,-1)) (q:=(3,1))
      (u:=(2,0)) (v:=(3,1)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,0) (3,1)=[(-1,0),(0,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_144 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,0)=(2,0) := by decide
      have eqQ : add45 (-1,0) (4,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_128 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,1)=(2,0) := by decide
      have eqQ : add45 (0,-1) (3,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_153 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,1)=(2,0) := by decide
      have eqQ : add45 (-1,-1) (4,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_174 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 3 9 9) :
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
      have w := westBandNode105_120 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,0)=(3,0) := by decide
      have eqQ : add45 (1,0) (-2,3)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_137 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,-1)=(3,0) := by decide
      have eqQ : add45 (0,1) (-1,2)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_148 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,1)=(3,0) := by decide
      have eqQ : add45 (0,-1) (-1,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_125 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (-2,4)=(-1,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_175 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 6) :
    Win n k (add45 z (3,0)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(3,0)) (q:=(3,2))
      (u:=(2,1)) (v:=(3,2)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (2,1) (3,2)=[(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_153 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,1)=(2,1) := by decide
      have eqQ : add45 (-1,0) (4,2)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_124 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (2,0)=(2,1) := by decide
      have eqQ : add45 (0,1) (3,1)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_131 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (2,2)=(2,1) := by decide
      have eqQ : add45 (0,-1) (3,3)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_118 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (1,2)=(2,1) := by decide
      have eqQ : add45 (1,-1) (2,3)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_144 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (3,0)=(2,1) := by decide
      have eqQ : add45 (-1,1) (4,1)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_156 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,2)=(2,1) := by decide
      have eqQ : add45 (-1,-1) (4,3)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_176 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 5) :
    Win n k (add45 z (4,-1)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,-1)) (q:=(3,1))
      (u:=(4,-1)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,-1) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_134 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (3,-1)=(4,-1) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_140 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,0)=(4,-1) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_163 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (5,0)=(4,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_177 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 (-1) 9 4) :
    Win n k (add45 z (4,-1)) (add45 z (4,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,-1)) (q:=(4,1))
      (u:=(4,-1)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,-1) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_133 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (3,-1)=(4,-1) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_139 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,0)=(4,-1) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_162 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (5,0)=(4,-1) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_178 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 5) :
    Win n k (add45 z (4,0)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,0)) (q:=(3,1))
      (u:=(4,0)) (v:=(-2,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,0) (-2,1)=[(1,0),(1,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_138 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (3,0)=(4,0) := by decide
      have eqQ : add45 (1,0) (-3,1)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_145 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,1)=(4,0) := by decide
      have eqQ : add45 (1,-1) (-3,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_164 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (5,1)=(4,0) := by decide
      have eqQ : add45 (-1,-1) (-1,2)=(-2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_179 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 7) :
    Win n k (add45 z (4,0)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,0)) (q:=(3,2))
      (u:=(4,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,0) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_159 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,1)=(4,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_136 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,-1)=(4,0) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_147 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,1)=(4,0) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_180 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 0 10 6) :
    Win n k (add45 z (4,0)) (add45 z (4,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,0)) (q:=(4,2))
      (u:=(4,0)) (v:=(-1,2)) (f₀:=(0,-1)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,0) (-1,2)=[(0,-1),(1,1),(1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_158 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (4,1)=(4,0) := by decide
      have eqQ : add45 (0,-1) (-1,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_135 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,-1)=(4,0) := by decide
      have eqQ : add45 (1,1) (-2,1)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_146 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,1)=(4,0) := by decide
      have eqQ : add45 (1,-1) (-2,3)=(-1,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_181 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 8 1 11 8) :
    Win n k (add45 z (4,1)) (add45 z (4,3)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,1)) (q:=(4,3))
      (u:=(4,2)) (v:=(4,3)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (4,2) (4,3)=[(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_166 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (5,2)=(4,2) := by decide
      have eqQ : add45 (-1,0) (5,3)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_161 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (4,1)=(4,2) := by decide
      have eqQ : add45 (0,1) (4,2)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_151 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (3,1)=(4,2) := by decide
      have eqQ : add45 (1,1) (3,2)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_157 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (3,3)=(4,2) := by decide
      have eqQ : add45 (1,-1) (3,4)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_165 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (5,1)=(4,2) := by decide
      have eqQ : add45 (-1,1) (5,2)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_167 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (5,3)=(4,2) := by decide
      have eqQ : add45 (-1,-1) (5,4)=(4,3) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_182 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 1 7 5) :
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
      have w := westBandNode105_173 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (3,-1)=(2,-1) := by decide
      have eqQ : add45 (-1,0) (3,1)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_175 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (3,0)=(2,-1) := by decide
      have eqQ : add45 (-1,-1) (3,2)=(2,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_183 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 10 0 8 5) :
    Win n k (add45 z (4,-2)) (add45 z (3,1)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,-2)) (q:=(3,1))
      (u:=(3,-1)) (v:=(3,1)) (f₀:=(1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,-1) (3,1)=[(1,0),(-1,0),(0,-1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_169 (nextBridgeFit102 (f:=(1,0)) fit)
      have eqW : add45 (1,0) (2,-1)=(3,-1) := by decide
      have eqQ : add45 (1,0) (2,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_177 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,-1)=(3,-1) := by decide
      have eqQ : add45 (-1,0) (4,1)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_175 (nextBridgeFit102 (f:=(0,-1)) fit)
      have eqW : add45 (0,-1) (3,0)=(3,-1) := by decide
      have eqQ : add45 (0,-1) (3,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_180 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,0)=(3,-1) := by decide
      have eqQ : add45 (-1,-1) (4,2)=(3,1) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w

private theorem westBandNode105_184 {n k : ℕ} {z : P45}
    (fit : bridgeFit102 n k z 9 1 9 7) :
    Win n k (add45 z (4,-1)) (add45 z (3,2)) z := by
  cases k with
  | zero => simp [bridgeFit102] at fit;omega
  | succ k =>
    refine stepBridge102 (z:=z) (w:=(4,-1)) (q:=(3,2))
      (u:=(3,0)) (v:=(3,2)) (f₀:=(-1,0)) (by decide)
      (boardBridge102 fit (by decide)) (boardBridge102 fit (by decide))
      (by decide) (boardBridge102 fit (by decide)) ?_
    intro f hf
    have e : replies94 (3,0) (3,2)=[(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] := by decide
    rw [e] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_180 (nextBridgeFit102 (f:=(-1,0)) fit)
      have eqW : add45 (-1,0) (4,0)=(3,0) := by decide
      have eqQ : add45 (-1,0) (4,2)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_173 (nextBridgeFit102 (f:=(0,1)) fit)
      have eqW : add45 (0,1) (3,-1)=(3,0) := by decide
      have eqQ : add45 (0,1) (3,1)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_169 (nextBridgeFit102 (f:=(1,1)) fit)
      have eqW : add45 (1,1) (2,-1)=(3,0) := by decide
      have eqQ : add45 (1,1) (2,1)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_171 (nextBridgeFit102 (f:=(1,-1)) fit)
      have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
      have eqQ : add45 (1,-1) (2,3)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_177 (nextBridgeFit102 (f:=(-1,1)) fit)
      have eqW : add45 (-1,1) (4,-1)=(3,0) := by decide
      have eqQ : add45 (-1,1) (4,1)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w
    · refine ⟨by decide,?_⟩
      have w := westBandNode105_181 (nextBridgeFit102 (f:=(-1,-1)) fit)
      have eqW : add45 (-1,-1) (4,1)=(3,0) := by decide
      have eqQ : add45 (-1,-1) (4,3)=(3,2) := by decide
      simpa only [←shiftAssoc94,eqW,eqQ] using w


/-- One long *vertical* queen move after exchanging the actual board's
axes. The depth may vary from 9 all the way up to s−4. This is not a
fixed-height terminal table. -/
theorem westBand105 {n : ℕ} {s x d : ℤ} (big : 14≤s ∧ (n:ℤ)=2*s+3)
    (range : 9≤x ∧ x≤s-4) (lag : -1≤d ∧ d≤1) :
    Win n (2*s).toNat (x+d,s+1) (s+3,s) (x,s-2) := by
  let z : P45 := (s-2,x)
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
    · have sameW : ((s+1,x+(-1)):P45)=add45 z (3,-1) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (2,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (3,-1)) (add45 z (2,2)) z (add45 z (-1,0)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (3,-1) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e|e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,0)) 9 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_168 fit
        have eqW : add45 (1,0) (2,-1)=(3,-1) := by decide
        have eqQ : add45 (1,0) (1,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,0)) 9 1 9 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_184 fit
        have eqW : add45 (-1,0) (4,-1)=(3,-1) := by decide
        have eqQ : add45 (-1,0) (3,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,1)) 10 1 7 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_182 fit
        have eqW : add45 (0,1) (3,-2)=(3,-1) := by decide
        have eqQ : add45 (0,1) (2,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 9 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_174 fit
        have eqW : add45 (0,-1) (3,0)=(3,-1) := by decide
        have eqQ : add45 (0,-1) (2,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,-1)) 8 4 8 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_170 fit
        have eqW : add45 (1,-1) (2,0)=(3,-1) := by decide
        have eqQ : add45 (1,-1) (1,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 8 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_183 fit
        have eqW : add45 (-1,1) (4,-2)=(3,-1) := by decide
        have eqQ : add45 (-1,1) (3,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
    · have sameW : ((s+1,x+(0)):P45)=add45 z (3,0) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (2,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (3,0)) (add45 z (2,2)) z (add45 z (-1,0)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (3,0) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e|e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,0)) 9 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_123 fit
        have eqW : add45 (1,0) (2,0)=(3,0) := by decide
        have eqQ : add45 (1,0) (1,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,0)) 9 1 9 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_179 fit
        have eqW : add45 (-1,0) (4,0)=(3,0) := by decide
        have eqQ : add45 (-1,0) (3,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,1)) 10 1 7 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_172 fit
        have eqW : add45 (0,1) (3,-1)=(3,0) := by decide
        have eqQ : add45 (0,1) (2,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 9 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_150 fit
        have eqW : add45 (0,-1) (3,1)=(3,0) := by decide
        have eqQ : add45 (0,-1) (2,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,-1)) 8 4 8 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_127 fit
        have eqW : add45 (1,-1) (2,1)=(3,0) := by decide
        have eqQ : add45 (1,-1) (1,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 8 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_176 fit
        have eqW : add45 (-1,1) (4,-1)=(3,0) := by decide
        have eqQ : add45 (-1,1) (3,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
    · have sameW : ((s+1,x+(1)):P45)=add45 z (3,1) := by simp [z,add45] <;> omega
      have sameQ : (s,x+2)=add45 z (2,2) := by simp [z,add45] <;> omega
      rw [sameW,sameQ]
      have alive : BMove n (add45 z (3,1)) (add45 z (2,2)) z (add45 z (-1,0)) :=
        replyShift94.mpr ⟨by simp [OnBoard,z,add45];omega,by decide⟩
      refine ⟨Or.inr ⟨_,alive⟩,?_⟩
      intro b bm
      let f : P45 := (b.1-z.1,b.2-z.2)
      have eq : add45 z f=b := by simp [f,add45]
      rw [←eq] at bm ⊢
      have a := (replyShift94.mp bm).2
      have R : replies94 (3,1) (2,2)=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)] := by decide
      rw [R] at a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with e|e|e|e|e|e
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,0)) 9 3 7 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_126 fit
        have eqW : add45 (1,0) (2,1)=(3,1) := by decide
        have eqQ : add45 (1,0) (1,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,0):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,0)) 9 1 9 7 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_160 fit
        have eqW : add45 (-1,0) (4,1)=(3,1) := by decide
        have eqQ : add45 (-1,0) (3,2)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,1)) 10 1 7 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_141 fit
        have eqW : add45 (0,1) (3,0)=(3,1) := by decide
        have eqQ : add45 (0,1) (2,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((0,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (0,-1)) 8 3 9 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_154 fit
        have eqW : add45 (0,-1) (3,2)=(3,1) := by decide
        have eqQ : add45 (0,-1) (2,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((1,-1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (1,-1)) 8 4 8 9 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_129 fit
        have eqW : add45 (1,-1) (2,2)=(3,1) := by decide
        have eqQ : add45 (1,-1) (1,3)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m
      · rw [e]
        refine ⟨fun E=> (by decide : ((-1,1):P45)≠(2,2)) (shiftEq94.mp E),?_⟩
        have fit : bridgeFit102 n (2*s-1).toNat (add45 z (-1,1)) 10 0 8 5 := by
          simp [bridgeFit102,z,add45]
          omega
        have m := westBandNode105_178 fit
        have eqW : add45 (-1,1) (4,0)=(3,1) := by decide
        have eqQ : add45 (-1,1) (3,1)=(2,2) := by decide
        simpa only [←shiftAssoc94,eqW,eqQ] using m

  have w : Win n ((2*s-1).toNat+1) (s+1,x+d) (s,s+3) z := ⟨_,_,move,after⟩
  have clock : (2*s).toNat=(2*s-1).toNat+1 := by omega
  rw [clock]
  exact swapWin w

#print axioms westBand105
end OMA.S_oeis_a225551.SolUpper105
