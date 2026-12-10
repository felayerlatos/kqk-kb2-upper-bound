import L71Geo

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false

local macro "num71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,Edge,Cap38,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))

def sponsorBox71 : List P45 := [(0,0),(0,1),(1,0),(1,1)]

/-- On the repeating east class even the named paid reply has a
different pane, one column inward. Every cell really has stock.
It serves *any length* of King-only pursuit with the Queen fixed. -/
theorem eastSponsor71 {l k : ℕ} {x : ℤ} {w : P45}
    (inner : 5≤x) (room : x+5≤(l:ℤ)) :
    let G := uf71 ((l:ℤ)-x-2)
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => G s+1))
      (pt71 l (x+5) 2) k w (pt71 l (x+1) 1) := by
  dsimp only
  have pane := reserveCertified69 (by decide : reserveCheck69 (5,2) sponsorBox71=true)
  have fit (a : P45) (ha : a∈sponsorBox71) :
      floors45 (2*l+1) (fun s => uf71 ((l:ℤ)-x-2) s+1) (add45 (pt71 l x 0) a) := by
    simp [sponsorBox71] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num71
  have h := keepTranslated71 (k:=k) (O:=pt71 l x 0) (w:=w) (by intro s; num71)
    pane fit (by decide : ((1,1):P45)∈sponsorBox71)
  simpa [add45,pt71,add_assoc] using h

structure DonorExit71 (n T : ℕ) (A Q0 B0 : P45) (M F R : R45) (Z P : ℕ) where
  j : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  line : RootLine38 n A Q0 B0 j 1 w q b
  time : j+1+k=T
  bill : Bill68 M (dec68 F none) R (Z+1) P
  warm : Warm70 n k (dec68 F none) w q b
  start : Start n w q b
  win : Win n k w q b

private theorem followSponsor71 {n j k Z P : ℕ} {A Q0 B0 w q b : P45} {M F R : R45}
    (hist : RootLine38 n A Q0 B0 j 0 w q b)
    (deep : ∀ s, 2≤F s) (wide : width45 n F)
    (hold : Keep45 n (floors45 n (fun s => F s+1)) q k w b)
    (bill : Bill68 M F R Z P) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (DonorExit71 n (j+k) A Q0 B0 M F R Z P) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|Qm
    · have e := K.1
      subst Q
      have mv : WMove n w q b U q := Or.inl K
      obtain ⟨f,rep,safe⟩ := keepKing45 hold K.2.2.1 K.2.2.2.1
        (apart41 K.2.2.2.2.1 K.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all f rep
      have time : j+1+k=j+(k+1) := by omega
      exact time ▸ ih (hist.king mv rep noc) (safe.resolve_left noc)
        (stepStart st mv rep noc) tail
    · have e := Qm.1
      subst U
      have mv : WMove n w q b w Q := Or.inr Qm
      have stock : Stock68 n F b := keepAt45 hold
      have front (s : Side42) : F s≤sideDist42 n s b := by
        have h := stock s
        omega
      have apart := apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      obtain ⟨f,rep,h⟩ := reuseStock68 (k:=k) deep wide front Qm.2.2.2.1 apart stock
      obtain ⟨noc,tail⟩ := all f rep
      obtain ⟨keep,phys⟩ := h.resolve_left noc
      exact ⟨⟨j,k,w,Q,f,hist.queen mv (changed41 Qm.2.2.2.2) rep noc,
        by omega,billFree68 bill,⟨phys,keep⟩,stepStart st mv rep noc,tail⟩⟩

/-- An immediately preceding charge backed by this stronger Keep
can use the first actual subsequent Queen move as a distinct ordinary
donor, through any King pursuit allowed by the original clock.
A still-deep frame cannot thin in the intervening King turns. -/
theorem sponsorExit71 {n T Z P : ℕ} {w q b : P45} {M F R : R45}
    (deep : ∀ s, 2≤F s) (wide : width45 n F)
    (hold : Keep45 n (floors45 n (fun s => F s+1)) q T w b)
    (bill : Bill68 M F R Z P) (st : Start n w q b) (win : Win n T w q b) :
    Nonempty (DonorExit71 n T w q b M F R Z P) := by
  simpa only [Nat.zero_add] using followSponsor71 RootLine38.nil deep wide hold bill st win

/-- Explicit BMove for the paid seat as used in eastSponsor71. The
other possibility is inwardBilled71, which can avoid the fee entirely. -/
theorem pickedSponsor71 {l k : ℕ} {x : ℤ}
    (inner : 5≤x) (room : x+5≤(l:ℤ)) :
    let G := uf71 ((l:ℤ)-x-2)
    let q := pt71 l (x+5) 2
    let w := pt71 l (x-2) (-1)
    let f := pt71 l (x+1) 1
    BMove (2*l+1) w q (pt71 l x 0) f ∧ f≠q ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => G s+1)) q k w f := by
  dsimp only
  have r := reply71 (l:=l) (x:=x-2) (y:=(-1)) (a:=x+5) (b:=2) (c:=x) (d:=0)
    (e:=x+1) (f:=1) (by num71) (by num71) (by num71) (by num71)
  exact ⟨r.1,r.2,eastSponsor71 inner room⟩

#print axioms eastSponsor71
#print axioms sponsorExit71
#print axioms pickedSponsor71
end OMA.S_oeis_a225551.SolLower71