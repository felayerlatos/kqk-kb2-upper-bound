import FastNorthPlan
import U110Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def packedDeepNodes : ByteArray := (include_str "north-deep-plan.txt").toUTF8
def packedDeepHeads : ByteArray := (include_str "north-deep-head.txt").toUTF8
def deepTri (bs : ByteArray) (i : ℕ) : ℕ :=
  digit110 bs i + 64 * digit110 bs (i+1) + 4096 * digit110 bs (i+2)
def deepSigned (bs : ByteArray) (i : ℕ) : ℤ := (digit110 bs i:ℤ)-8

def decodeDeep : (d : ℕ) → ℕ → NorthPlan d
  | 0, i =>
      let raw := deepTri packedDeepNodes (32*i+1)
      .leaf (decide (raw%2=1)) (raw/2)
  | d+1, i =>
    let s:=32*i
    if digit110 packedDeepNodes s=0 then
      let raw := deepTri packedDeepNodes (s+1)
      .leaf (decide (raw%2=1)) (raw/2)
    else
      let u : P := (deepSigned packedDeepNodes (s+1),deepSigned packedDeepNodes (s+2))
      let v : P := (deepSigned packedDeepNodes (s+3),deepSigned packedDeepNodes (s+4))
      .step u v fun f=>decodeDeep d (deepTri packedDeepNodes (s+5+3*slot110 f))

def selectDeep (w : P) (p c : ℤ) : FastNorthChoice :=
  let off := 29*((((w.2-5).toNat*9+(w.1+4).toNat)*3+(p+3).toNat)*10+(c-1).toNat)
  if digit110 packedDeepHeads off=0 then
    .hold (decodeDeep 7 (deepTri packedDeepHeads (off+2)))
  else
    .across (deepSigned packedDeepHeads (off+1))
      (EdgeBridge.neighbors zero110 |>.map fun z=>(z,decodeDeep 7 (deepTri packedDeepHeads (off+2+3*slot110 z))))

end OMA.S_oeis_a225551.NearWestTrial
