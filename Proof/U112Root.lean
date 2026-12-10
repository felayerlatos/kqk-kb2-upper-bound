import U112Walk

namespace OMA.S_oeis_a225551.SolUpper112
open KnightRun Shared SolUpper98 SolUpper100 SolUpper105 SolUpper106 SolUpper107 SolUpper108 SolUpper109 SolUpper110 SolUpper111
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000

def late112 (n k : ℕ) (w q b : P) : Prop :=
  room112 n b.1 b.2 ∧ k≤n-3 ∧ 2*b.2+8≤(k:ℤ) ∧ 2*b.1≤(k:ℤ) ∧
  w=(b.1-1,b.2+5) ∧ q=(b.1+1,b.2+4)

theorem lateWin112 {n k : ℕ} {w q b : P} (h : late112 n k w q b) : Win n k w q b := by
  obtain ⟨room,cap,north,west,ww,qq⟩ := h
  rcases b with ⟨x,y⟩
  rw [ww,qq]
  exact afterOldRecut112 room cap north west

def bypassFourth112 (t : ℕ) (x y : ℤ) : Prop :=
  bypassThird111 t x y ∨ fourthCapped112 t x y

/-- Exact combined proof cut. Outside the pre-cut bypass, the
recut clause is still an overapproximation of the reached menu. -/
def leftRemainder112 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
    sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y → i≤(t:ℤ)-1 →
    ¬closedAt105 ((t:ℤ)-2) i x y → 1≤y → y≤(t:ℤ)-5 →
    ¬bypassFourth112 t x y →
    ∀ j c f g : ℤ, OnBoard (board98 t) (j,y+3) → 3≤c → c<(board98 t:ℤ) →
      1≤c-f → c-f≤4 → |j-f|≤3 → sw100 (board98 t) c (y+2) f g →
      2≤f → (g≠0 ∨ y+2≤6) → ¬northReady106 t y f g →
      ¬diagReady106 t y j c f g →
      (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
      ¬pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g →
      ¬hookReady108 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j c f g →
      ¬namedHigh110 t (y+2) j c f g → ¬recutBand110 t 3 (y+2) j c f g →
      ¬axisReady111 (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g) →
      ¬late112 (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g) →
      Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem leftCombined112 {t : ℕ} (big : 16≤t) (R : leftRemainder112 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply rootLeftWithCap112 big
  intro i x y wo near sw cap old
  by_cases high : (t:ℤ)-4≤y
  · exact highMissingClosed106 big i x y wo near sw high old
  by_cases bypass : bypassFourth112 t x y
  · rcases bypass with ⟨size,hy,f⟩|fourth
    · subst y
      exact thirdRowWide111 size near f sw
    · exact fourthReachable112 fourth cap near sw
  let s : ℤ := (t:ℤ)-2
  have geo : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
  have lo : 1≤y := by
    have positive := sw.1.2.2.1
    have hn : y≠0 := fun h=>old (Or.inl h)
    omega
  have hi : y≤(t:ℤ)-5 := by omega
  have sz : 1≤y ∧ y≤s-3 := by dsimp [s];omega
  have wr : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have qc : s+3=(t:ℤ)+1 := by dsimp [s];omega
  have K : (2*s).toNat=2*t-4 := by dsimp [s];omega
  rw [←K,←wr,←qc]
  apply dropRecutNotWest105 geo (by rwa [wr]) near (by rwa [qc]) sz
  intro j c f g w cl ch fl fh ln box nz money
  let v : ℤ := y+2
  let k : ℕ := (s+y).toNat
  change Win (board98 t) k (j,y+3) (c,v) (f,g)
  have vk : 3≤v ∧ v≤s-1 := by dsimp [v];omega
  have vW : v+1=y+3 := by dsimp [v];omega
  have kR : (s+v-2).toNat=k := by dsimp [v,k];omega
  have kC : recutClock109 ((t:ℤ)-2) (y+2) ((3:ℕ):ℤ)=k := by dsimp [recutClock109,s,k];congr 1 <;> omega
  have W : OnBoard (board98 t) (j,v+1) := by rwa [vW]
  have G : 0≤g ∧ g≤v-1 := ⟨box.1.2.2.1,by have b:=box.2.2.1;dsimp [v];omega⟩
  have f0 : 2≤f ∨ f=1 := by have b:=box.1.1;omega
  rcases f0 with fp|rfl
  swap
  · have j0 : 0≤j ∧ j≤4 := by have jw:=w.1;simp [abs_le] at ln;omega
    have a := oneFileClosed106 geo vk j0 ⟨cl,by omega⟩ G
    simpa only [vW,kR] using a
  by_cases ng : g=0 ∧ 7≤v
  · obtain ⟨rfl,top⟩ := ng
    have a := trueNorthDeep106 geo ⟨top,vk.2⟩ W ⟨cl,ch⟩ ⟨box.1.1,fl,fh,ln⟩
    simpa only [vW,kR] using a
  have ng0 : g≠0 ∨ y+2≤6 := by dsimp [v] at ng;omega
  by_cases nr : northReady106 t y f g
  · obtain ⟨top,depth,lip,left,right⟩ := nr
    have v0 : 3≤v ∧ v≤s-14 := by dsimp [s,v];omega
    have g0 : 9≤g ∧ v-2≤g ∧ g<v := by dsimp [v] at *;omega
    have a := northFlankFromDeep106 geo v0 ln ⟨fl,fh⟩ g0 ⟨left,right⟩
    simpa only [vW,kR] using a
  by_cases dg : diagReady106 t y j c f g
  · obtain ⟨fx,gy,side,cf,cg,pat⟩ := dg
    have N : 14≤(board98 t:ℤ) ∧ (k:ℤ)+16≤2*(board98 t:ℤ) := by
      simp [board98,s,k];omega
    have a := diagonalReceivers106 N ⟨fx,gy,side⟩ ⟨cf,cg⟩ pat
    convert a using 1 <;> simp [v,Prod.ext_iff] <;> omega
  by_cases pv : pivotReady107 (board98 t) k v j f g
  · exact (by simpa only [vW] using pivotClosed107 W (Or.inl box) pv)
  by_cases hk : hookReady108 (board98 t) k v j c f g
  · exact (by simpa only [vW] using wingWin108 W hk)
  by_cases named : namedHigh110 t (y+2) j c f g
  · have a := namedHighWin110 (p:=3) (by decide) named
    rw [kC,show y+2+1=y+3 by omega] at a
    exact a
  by_cases rb : recutBand110 t 3 (y+2) j c f g
  · have a := recutBandWin110 rb
    rw [kC,show y+2+1=y+3 by omega] at a
    exact a
  by_cases ax : axisReady111 (board98 t) k (j,y+3) (c,v) (f,g)
  · exact axisReadyWin111 ax
  by_cases rescue : late112 (board98 t) k (j,y+3) (c,v) (f,g)
  · exact lateWin112 rescue
  exact R i x y wo near sw cap old lo hi bypass j c f g w cl ch fl fh ln box fp ng0 nr dg (by dsimp [s] at money;omega) pv hk named rb ax rescue

#print axioms leftCombined112
end OMA.S_oeis_a225551.SolUpper112
