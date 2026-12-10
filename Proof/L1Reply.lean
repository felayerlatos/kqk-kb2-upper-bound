module
public import R22Head
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower1
open KnightRun Shared
set_option linter.unnecessarySeqFocus false
abbrev Sq := ℤ×ℤ
abbrev Pt := Sq

def Edge (n : ℕ) (m : ℤ) (b : Sq) : Prop :=
  m≤b.1 ∧ b.1+m<n ∧ m≤b.2 ∧ b.2+m<n

abbrev Apart (p q : Sq) :=
  p.1+2≤q.1 ∨ q.1+2≤p.1 ∨ p.2+2≤q.2 ∨ q.2+2≤p.2

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge] <;> omega))

private abbrev Free (q p : Sq) :=
  q.1≠p.1 ∧ q.2≠p.2 ∧ q.1-q.2≠p.1-p.2 ∧ q.1+q.2≠p.1+p.2

/-- Re-elaboration of HalfPlane.tiles0's geometric proof with the same
    light rule imports as rim22. This does not import the old upper or
    geodesic proof trees together. -/
private def strip0 (p : Pt) := -2 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0
private theorem tiles0 (q : Pt) (nz : q ≠ (0,0)) :
    (KAdj (0,0) q ∧ q.2 ≤ 0) ∨
    ∃ a f : Pt, strip0 a ∧ strip0 f ∧ KAdj (0,0) a ∧ KAdj a f ∧ Free q a ∧ Free q f := by
  by_cases c0 : q.1-q.2 = -1
  · by_cases c1 : q.1 = -1
    · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
    · by_cases c2 : q.1 = -2
      · right; refine ⟨(1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,Prod.ext_iff] at *; omega
      · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
        simp [Free,Prod.ext_iff] at *; omega
  · by_cases c1 : q.1 = -1
    · by_cases c2 : q.2 = -1
      · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1+q.2 = -3
        · right; refine ⟨(1,-1),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1+q.2 = 1
          · right; refine ⟨(0,-1),(1,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,Prod.ext_iff] at *; omega
          · right; refine ⟨(0,-1),(1,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,Prod.ext_iff] at *; omega
    · by_cases c2 : q.2 = 0
      · by_cases c3 : q.1 = -2
        · right; refine ⟨(0,-1),(1,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
          simp [Free,Prod.ext_iff] at *; omega
        · by_cases c4 : q.1 = 1
          · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
          · right; refine ⟨(-1,-1),(0,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,Prod.ext_iff] at *; omega
      · by_cases c3 : q.1+q.2 = -1
        · by_cases c4 : q.1 = -2
          · right; refine ⟨(1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
            simp [Free,Prod.ext_iff] at *; omega
          · by_cases c5 : q.2 = -1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,Prod.ext_iff] at *; omega
        · by_cases c4 : q.2 = -1
          · by_cases c5 : q.1 = 1
            · left; simp [KAdj,abs_le,Prod.ext_iff] at *; omega
            · right; refine ⟨(-1,0),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
              simp [Free,Prod.ext_iff] at *; omega
          · by_cases c5 : q.1 = -2
            · by_cases c6 : q.1+q.2 = 1
              · right; refine ⟨(-1,-1),(0,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,Prod.ext_iff] at *; omega
              · by_cases c7 : q.1-q.2 = 1
                · right; refine ⟨(1,-1),(0,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,Prod.ext_iff] at *; omega
                · right; refine ⟨(0,-1),(1,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                  simp [Free,Prod.ext_iff] at *; omega
            · by_cases c6 : q.1+q.2 = -3
              · right; refine ⟨(-1,-1),(-2,0),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,Prod.ext_iff] at *; omega
              · right; refine ⟨(-1,0),(-2,-1),by unfold strip0; decide,by unfold strip0; decide,by unfold KAdj; decide,by unfold KAdj; decide,?_⟩
                simp [Free,Prod.ext_iff] at *; omega

def CrossBlock (q : Sq) (x y : ℤ) : Prop :=
  q=(x-2,y+1) ∨ q=(x-1,y+2)

private def Uncovered (q p : Sq) : Prop := p=q ∨ ¬DefenseLine q p

private theorem noUncovered {q p : Sq} (h : ¬Uncovered q p) : p≠q ∧ DefenseLine q p := by
  exact ⟨fun a => h (Or.inl a),by by_contra a; exact h (Or.inr a)⟩

/-- Of the three north-west neighbors, all are covered without a capture
    exactly at the two offset queen placements (excluding B itself). -/
private theorem crossBlockOnly {q : Sq} {x y : ℤ} (ne : q≠(x,y))
    (a : ¬Uncovered q (x-1,y)) (b : ¬Uncovered q (x-1,y+1))
    (c : ¬Uncovered q (x,y+1)) : CrossBlock q x y := by
  obtain ⟨u,v⟩ := q
  have ha := noUncovered a
  have hb := noUncovered b
  have hc := noUncovered c
  simp [CrossBlock,DefenseLine,Prod.ext_iff] at ha hb hc ne ⊢
  omega

theorem noEastNoLoss {n : ℕ} {w q : Sq} {x y : ℤ}
    (high : y+3≤w.2) (room : 1≤x ∧ x+1<n ∧ 0≤y ∧ y+1<n)
    (ne : q≠(x,y)) (block : ¬CrossBlock q x y) :
    ∃ f g, BMove n w q (x,y) (f,g) ∧ f≤x ∧ y≤g := by
  have put (f g : ℤ) (adj : KAdj (x,y) (f,g))
      (rg : 0≤f ∧ f≤x ∧ y≤g ∧ g≤y+1) (ok : Uncovered q (f,g)) :
      ∃ F G, BMove n w q (x,y) (F,G) ∧ F≤x ∧ y≤G := by
    refine ⟨f,g,⟨by geo,adj,by geo,by geo,ok.imp id centre_not_attacked⟩,rg.2.1,rg.2.2.1⟩
  by_cases a : Uncovered q (x-1,y)
  · exact put _ _ (by geo) (by omega) a
  by_cases b : Uncovered q (x-1,y+1)
  · exact put _ _ (by geo) (by omega) b
  by_cases c : Uncovered q (x,y+1)
  · exact put _ _ (by geo) (by omega) c
  exact False.elim (block (crossBlockOnly ne a b c))

private theorem remoteMask {n : ℕ} {i h u v x y f g : ℤ}
    (hi : y+3≤h ∧ v<h) (rng : 1≤x ∧ x+1<n ∧ 1≤y ∧ y+1<n)
    (away : ¬KAdj (x,y) (u,v)) :
    BMove n (i,h) (u,v) (x,y) (f,g) ↔
      KAdj (x,y) (f,g) ∧ ¬DefenseLine (u,v) (f,g) := by
  constructor
  · rintro ⟨_,step,_,_,safe⟩
    have e := step
    simp [KAdj,abs_le] at e
    have nc : (f,g)≠(u,v) := by intro same; apply away; rwa [same] at step
    exact ⟨step,fun a => (safe.resolve_left nc) (defense_attack_box a nc (Or.inr (by dsimp;omega)))⟩
  · intro ⟨step,off⟩
    have e := step
    simp [KAdj,abs_le] at e
    exact ⟨by geo,step,by geo,by geo,Or.inr (centre_not_attacked off)⟩

theorem westBlockMask {n : ℕ} {i h x y f g : ℤ}
    (hi : y+3≤h) (rng : 1≤x ∧ x+1<n ∧ 1≤y ∧ y+1<n) :
    BMove n (i,h) (x-2,y+1) (x,y) (f,g) ↔
      (f=x-1 ∧ g=y-1) ∨ (f=x+1 ∧ (g=y-1 ∨ g=y)) := by
  rw [remoteMask (by omega) rng (by geo)]
  geo

theorem highBlockMask {n : ℕ} {i h x y f g : ℤ}
    (hi : y+3≤h) (rng : 1≤x ∧ x+1<n ∧ 1≤y ∧ y+1<n) :
    BMove n (i,h) (x-1,y+2) (x,y) (f,g) ↔
      (f=x ∧ g=y-1) ∨ (f=x+1 ∧ (g=y-1 ∨ g=y+1)) := by
  rw [remoteMask (by omega) rng (by geo)]
  geo

/-- On the actual protected margin there is a real king move for which
    no single reply keeps the depth AND the zero-credit east ledger.
    The two individually possible choices are both legal. -/
theorem sharpAtFloor {n : ℕ} {d : ℤ} (pos : 1≤d) (size : 2*d+5≤(n:ℤ)) :
    let b : Sq := (d+2,d)
    let q : Sq := (d,d+1)
    let w : Sq := (d+1,d+4)
    let W : Sq := (d+2,d+4)
    Start n w q b ∧ WMove n w q b W q ∧
      BMove n W q b (d+3,d) ∧ Edge n d (d+3,d) ∧
      BMove n W q b (d+1,d-1) ∧ ¬Edge n d (d+1,d-1) ∧
      (∀ f, BMove n W q b f → f.1≤b.1 → ¬Edge n d f) := by
  dsimp
  have s : Start n (d+1,d+4) (d,d+1) (d+2,d) := by
    refine ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩
  have spec := fun f g => westBlockMask (n:=n) (i:=d+2) (h:=d+4) (x:=d+2) (y:=d)
    (f:=f) (g:=g) (by omega) (by omega)
  simp only [show d+2-2=d by omega] at spec
  refine ⟨s,by left;geo,?_,by geo,?_,by geo,?_⟩
  · exact (spec (d+3) d).2 (by omega)
  · exact (spec (d+1) (d-1)).2 (by omega)
  · rintro ⟨f,g⟩ r p
    have mask := (spec f g).1 r
    dsimp at p
    unfold Edge
    dsimp
    omega

/-- The upper strip is a reflected HalfPlane.tiles0. Both seats are at
    true depth d, with x at most x_anchor+1, not x_anchor+2. -/
structure NorthSeat (n : ℕ) (d x y : ℤ) (q a b : Sq) : Prop where
  edgeA : Edge n d a
  edgeB : Edge n d b
  fileA : a.1≤x+1
  fileB : b.1≤x+1
  rankA : y≤a.2 ∧ a.2≤y+1
  rankB : y≤b.2 ∧ b.2≤y+1
  offA : ¬DefenseLine q a
  offB : ¬DefenseLine q b
  step : KAdj a b

theorem seatNorth {n : ℕ} {d x y : ℤ} {w q : Sq}
    (d0 : 0≤d) (box : d+2≤x ∧ x+d+1<n ∧ d≤y ∧ y+d+1<n)
    (high : y+3≤w.2) (ne : q≠(x,y)) :
    ∃ a, BMove n w q (x,y) a ∧ (a=q ∨ ∃ f, NorthSeat n d x y q a f) := by
  let v : Sq := (q.1-x,y-q.2)
  have nz : v≠(0,0) := by simp [v,Prod.ext_iff] at *;omega
  rcases tiles0 v nz with ⟨adj,lo⟩ | ⟨a,f,aa,ff,ba,af,oa,of_⟩
  · simp [v,KAdj,abs_le,Prod.ext_iff] at adj lo
    exact ⟨q,⟨by geo,by geo,by geo,by geo,Or.inl rfl⟩,Or.inl rfl⟩
  · let A : Sq := (x+a.1,y-a.2)
    let F : Sq := (x+f.1,y-f.2)
    simp [strip0] at aa ff
    have eA : Edge n d A := by simp [A,Edge];omega
    have eF : Edge n d F := by simp [F,Edge];omega
    have ca : ¬DefenseLine q A := by
      simp [Free,v,DefenseLine,A] at *;omega
    have cf : ¬DefenseLine q F := by
      simp [Free,v,DefenseLine,F] at *;omega
    have SA : KAdj (x,y) A := by simp [KAdj,abs_le,Prod.ext_iff,A] at ba ⊢;omega
    have SB : KAdj A F := by simp [KAdj,abs_le,Prod.ext_iff,A,F] at af ⊢;omega
    have aOn : OnBoard n A := by unfold Edge at eA;geo
    exact ⟨A,⟨aOn,SA,by simp [A];geo,by simp [A];geo,Or.inr (centre_not_attacked ca)⟩,
      Or.inr ⟨F,⟨eA,eF,by simp [A];omega,by simp [F];omega,by simp [A];omega,
         by simp [F];omega,ca,cf,SB⟩⟩⟩

theorem stayNorth {n : ℕ} {d x y : ℤ} {w q a f : Sq}
    (d0 : 0≤d) (seats : NorthSeat n d x y q a f)
    (high : y+3≤w.2) :
    BMove n w q a f ∧ NorthSeat n d x y q f a := by
  obtain ⟨ea,ef,xa,xf,ya,yf,oa,of_,step⟩:=seats
  exact ⟨⟨by unfold Edge at ef;geo,step,by geo,by geo,Or.inr (centre_not_attacked of_)⟩,
    ⟨ef,ea,xf,xa,yf,ya,of_,oa,by simp [KAdj,abs_le,Prod.ext_iff] at step ⊢;omega⟩⟩

#print axioms noEastNoLoss
#print axioms westBlockMask
#print axioms highBlockMask
#print axioms sharpAtFloor
#print axioms seatNorth
#print axioms stayNorth
end OMA.S_oeis_a225551.SolLower1
