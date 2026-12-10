import L82KingFee

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82
open private prefixStart68 uniform68 from L68Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 900000

local macro "g83f" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,shift38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74,width45,loc72,diagC69,add45,sub45] at * <;> omega))

/-- Settle on an actual physical floor, without asking to restore
a previous deeper frame. The symbols j, p count already played
King and Queen moves respectively, and k is the original tail. -/
theorem endDepth83 {l j k p : ℕ} {s h : ℤ} {w q b : P45}
    (big : 9≤l) (small : 2≤h ∧ h≤6) (slack : s≤0)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)+s≤w.1+w.2)
    (hold : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-h))) q k w b)
    (st : Start (2*l+1) w q b) (win : Win (2*l+1) k w q b) :
    5*(l:ℤ)+2*s-h-3+2*(p:ℤ)≤2*((p+j+k:ℕ):ℤ) := by
  let e : ℤ := 2*(l:ℤ)+s-(j:ℤ)
  have edge : Edge (2*l+1) e w := by dsimp [e]; g83f
  have front := uniform68.mp edge
  let G := uf71 ((l:ℤ)-h-1)
  have same : uf71 ((l:ℤ)-h)=(fun a => G a+1) := by funext a; simp [G,uf71]
  rw [same] at hold
  obtain ⟨r⟩ := fundOne82 (by intro a; simp [G,uf71]; omega)
    (by simp [G,uf71,width45]; omega) hold st win
  have res := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front
    (m:=(l:ℤ)-h-1) (fun _=>le_rfl) r.cut r.funded
  dsimp [e] at res
  omega

theorem remountDepth83 {l k : ℕ} {h : ℤ} {w q b : P45}
    (big : 9≤l) (hh : 3≤h ∧ h≤6)
    (deep : floors45 (2*l+1) (uf71 ((l:ℤ)-h+2)) b)
    (no : q≠b) (gap : Apart w b) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-h)) w q b := by
  have eq : (fun s : Side42 => uf71 ((l:ℤ)-h) s+2)=uf71 ((l:ℤ)-h+2) := rfl
  exact remount45 (by intro s; g83f) (by g83f) (eq.symm ▸ deep) no gap

/-- Continuation after a genuine already-paid White Queen move.
The threshold is run only on future moves, with the real cap
inherited from the selected reply, not the weaker original cap. -/
theorem gatedPaidFund83 {l p j k : ℕ} {d c extra : ℤ} {w q b : P45} (big : 9≤l)
    (dd : 2≤d ∧ d≤4) (cc : 1≤c ∧ c≤4) (_paid : 1≤p)
    (_boost : 0≤extra ∧ extra≤1) (value : 6+extra≤2*d-c+2*(p:ℤ)) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (low : below74 (l:ℤ) d w) (pp : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) q b)
    (st : Start (2*l+1) w q b) (win : Win (2*l+1) k w q b) :
    5*(l:ℤ)-6+extra≤2*((p+j+k:ℕ):ℤ) := by
  have init : Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+(c+((0:ℕ):ℤ))) q b := by simpa using pp
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  rcases followThreshold74 (t:=(j:ℤ)) board (by omega) dd.1 cap
    (LowLine74.nil low : LowLine74 (2*l+1) (l:ℤ) d w q b 0 0 w q b) st.2.2.1 init win with wall|out
  · omega
  obtain ⟨x⟩ := out
  have tr := earlyPath74 x
  have caps := rootLineCaps38 tr
  have time := x.spent
  have cross := x.above
  let e : ℤ := 2*(l:ℤ)+d-4-(j:ℤ)-(x.kingCount:ℤ)
  have edge : Edge (2*l+1) e x.w := by dsimp [e]; g83f
  have front : ∀ s, e≤sideDist42 (2*l+1) s x.w := uniform68.mp edge
  have here := prefixStart68 st tr
  by_cases z : 4≤(l:ℤ)-c-(x.z:ℤ)
  · let F := frame74 (l:ℤ) (c+(x.z:ℤ))
    have ff (s : Side42) : F s=(l:ℤ)-c-2-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have eq : hot74 (l:ℤ) (c+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨fin⟩ := fundOne82 (by intro s; rw [ff]; omega)
      (by simp [F,width45,frame74,uf71]; omega) hold here x.tail
    have r := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front (fun s => (ff s).ge)
      fin.cut fin.funded
    dsimp [EarlyCut74.kingCount,e] at r
    omega
  · have r := approachEnd42 (by omega : 2≤2*l+1) here (fun s _ => front s) x.tail
    dsimp [EarlyCut74.kingCount,e] at r
    omega

/-- Reply to the exact first Queen relocation that defeated the
old L-2 contract after either of the two named King openings.
Use the proven L-3 continuation. No demand to regain L-2. -/
theorem kingDropClock83 {l j k : ℕ} (big : 9≤l) (spent : l≤j)
    (st : Start (2*l+1) (loc72 l (-1,0)) (1,0) (loc72 l (1,2)))
    (all : ∀ f, BMove (2*l+1) (loc72 l (-1,0)) (loc72 l (1,0)) (loc72 l (1,2)) f →
      f≠loc72 l (1,0) ∧ Win (2*l+1) k (loc72 l (-1,0)) (loc72 l (1,0)) f) :
    5*(l:ℤ)-6+2*((j-l:ℕ):ℤ)≤2*((j+1+k:ℕ):ℤ) := by
  have mv : WMove (2*l+1) (loc72 l (-1,0)) (1,0) (loc72 l (1,2)) (loc72 l (-1,0)) (loc72 l (1,0)) :=
    (kingEarlyFee82 (k:=1) big (by decide)).1
  obtain ⟨f,rep,poss⟩ := kingEarlyFeeLoseOne82 (k:=k) big
  obtain ⟨no,tail⟩ := all f rep
  have here := stepStart st mv rep no
  let e : ℤ := (l:ℤ)-1
  let G := uf71 ((l:ℤ)-4)
  have front (s : Side42) : e≤sideDist42 (2*l+1) s (loc72 l (-1,0)) :=
    by cases s <;> dsimp [e] <;> g83f
  have same : uf71 ((l:ℤ)-3)=(fun a => G a+1) := by funext a; simp [G,uf71]; omega
  have hold := poss.resolve_left no
  rw [same] at hold
  obtain ⟨r⟩ := fundOne82 (by intro s; simp [G,uf71]; omega)
    (by simp [G,uf71,width45]; omega) hold here tail
  have res := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front (m:=(l:ℤ)-4)
    (fun _=>le_rfl) r.cut r.funded
  dsimp [e] at res
  omega

theorem kingDropTarget83 {l j k : ℕ} (big : 9≤l) (spent : l≤j) (extra : l%2=1 ∨ l<j)
    (st : Start (2*l+1) (loc72 l (-1,0)) (1,0) (loc72 l (1,2)))
    (all : ∀ f, BMove (2*l+1) (loc72 l (-1,0)) (loc72 l (1,0)) (loc72 l (1,2)) f →
      f≠loc72 l (1,0) ∧ Win (2*l+1) k (loc72 l (-1,0)) (loc72 l (1,0)) f) :
    5*(l:ℤ)-5≤2*((j+1+k:ℕ):ℤ) := by
  have t := kingDropClock83 big spent st all
  omega

#print axioms endDepth83
#print axioms remountDepth83
#print axioms gatedPaidFund83
#print axioms kingDropClock83
#print axioms kingDropTarget83
end OMA.S_oeis_a225551.SolLower83
