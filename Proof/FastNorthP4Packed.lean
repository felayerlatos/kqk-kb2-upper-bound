import FastNorthDeepPacked
namespace OMA.S_oeis_a225551.NearWestTrial
open SolUpper110
def packedP4Nodes : ByteArray := (include_str "north-p4-plan.txt").toUTF8
def packedP4Heads : ByteArray := (include_str "north-p4-head.txt").toUTF8
def decodeP4 : (d : ℕ) → ℕ → NorthPlan d
  | 0, i =>
      let raw := deepTri packedP4Nodes (32*i+1)
      .leaf (decide (raw%2=1)) (raw/2)
  | d+1, i =>
    let s:=32*i
    if digit110 packedP4Nodes s=0 then
      let raw := deepTri packedP4Nodes (s+1)
      .leaf (decide (raw%2=1)) (raw/2)
    else
      let u : P := (deepSigned packedP4Nodes (s+1),deepSigned packedP4Nodes (s+2))
      let v : P := (deepSigned packedP4Nodes (s+3),deepSigned packedP4Nodes (s+4))
      .step u v fun f=>decodeP4 d (deepTri packedP4Nodes (s+5+3*slot110 f))

def packedP4Plan (j g c : ℤ) : NorthPlan 7 :=
  decodeP4 7 (deepTri packedP4Heads (3*(((g-6).toNat*7+(j+3).toNat)*3+(c-1).toNat)))
end OMA.S_oeis_a225551.NearWestTrial
