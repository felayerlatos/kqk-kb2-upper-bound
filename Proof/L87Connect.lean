import L87Credit
import L86Link

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68
  SolLower69 SolLower71 SolLower72 SolLower81 SolLower84 SolLower85 SolLower86
open private changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2250000

local macro "g87s" : tactic =>
  `(tactic| (simp [floors45, sideDist42, add45, sub45, shapeQ81, Prod.ext_iff,
    OnBoard, KAdj, Apart, abs_le, DefenseLine, pay81, Room81, Window81] at * <;> omega))

/-- These are chess moves and exact Black menus; no direction is
chosen after observing the later Black reply. The second King
answer is unique *among those that still obey the old south
floor*. The other two moves remain legal chess moves. -/
theorem shortCornerMenus87 {n : ℕ} {O f g : P45} {F : R45} {e : ℤ}
    (dir : e= -1 ∨ e=1)
    (r : BMove n (add45 O (-e,-1)) (add45 O (2*e,1)) (add45 O (e,-1)) f)
    (t : BMove n O (add45 O (2*e,1)) f g)
    (south : F .south=O.2) (kept : floors45 n (pay81 F) g) :
    f=add45 O (e,-2) ∧ g=add45 O (0,-2) := by
  have same : O=add45 O (0,0) := by g87s
  rcases dir with rfl|rfl
  · have men := classifyLocal69 (by decide : replies69 (1,-1) (-2,1) (-1,-1) [(-1,-2)]=true)
        (by simpa using r)
    have eq : f=add45 O (-1,-2) := by
      simp at men
      rw [←men,addSub61]
    have t' : BMove n (add45 O (0,0)) (add45 O (-2,1)) (add45 O (-1,-2)) g := by simpa [←same,←eq] using t
    have men2 := classifyLocal69 (by decide :
      replies69 (0,0) (-2,1) (-1,-2) [(-1,-3),(0,-3),(0,-2)]=true) t'
    have lo := kept .south
    simp at men2
    refine ⟨by simpa using eq,?_⟩
    rcases men2 with z|z|z <;> g87s
  · have men := classifyLocal69 (by decide : replies69 (-1,-1) (2,1) (1,-1) [(1,-2)]=true)
        (by simpa using r)
    have eq : f=add45 O (1,-2) := by
      simp at men
      rw [←men,addSub61]
    have t' : BMove n (add45 O (0,0)) (add45 O (2,1)) (add45 O (1,-2)) g := by simpa [←same,←eq] using t
    have men2 := classifyLocal69 (by decide :
      replies69 (0,0) (2,1) (1,-2) [(0,-3),(0,-2),(1,-3)]=true) t'
    have lo := kept .south
    simp at men2
    refine ⟨by simpa using eq,?_⟩
    rcases men2 with z|z|z <;> g87s

/-- After the two paid relocations in the corner test, each actual
reply enters a funded mouth. The third-gap conclusion has no
finite-board or finite-Keep-horizon hypothesis. -/
theorem shiftedMouth87 {n r : ℕ} {O f : P45} {F : R45}
    (pos : 1≤r) (before : floors45 n F O) (south : F .south=O.2)
    (dep : ∀ a, 2*(r:ℤ)+5≤F a)
    (rep : BMove n O (add45 O (0,-1)) (add45 O (0,-2)) f) :
    FundPlan87 n (fun a=>F a-4) 3 O (add45 O (0,-1)) f := by
  let B := add45 O (0,-2)
  have W : add45 B (0,2)=O := by dsimp [B];g87s
  have Q : add45 B shapeQ81=add45 O (0,-1) := by dsimp [B];g87s
  have M := pairOpensMouth86 before south dep
  have real : BMove n (add45 B (0,2)) (add45 B shapeQ81) B f := by simpa [W,Q,B] using rep
  have hi : B.2+2≤O.2 := by dsimp [B];g87s
  apply fundMouth87
  rcases mouthMenu81 real with l|r
  · rw [l,←Q]
    exact mouthQuietWindow87 pos M (Or.inl rfl) hi
  · rw [r,←Q]
    exact mouthQuietWindow87 pos M (Or.inr rfl) hi

/-- Once a record is credited, an actual four-face reply exists
for every legal relocation. It is not a relabelled Black move.
RunStock starts again on this same line, so the entire following
consecutive-Queen segment can again be played without extra fees. -/
theorem affordableFour87 {n k : ℕ} {M : R45} {x : Seat87} {Q : P45}
    (book : Bill68 M x.F x.R x.z x.p) (st : Start n x.w x.q x.b)
    (deep : ∀ s, 2≤x.F s) (room : width45 n x.F)
    (front : floors45 n x.F x.b)
    (m : WMove n x.w x.q x.b x.w Q) :
    BMove n x.w Q x.b Q ∨
    ∃ f,Turn87 n M x x.w Q f .four ∧
      Keep45 n (floors45 n (after87 x x.w Q f .four).F) Q k x.w f ∧
      RunStock87 n (after87 x x.w Q f .four).F x.w f := by
  obtain ⟨f,r,held⟩ := payStock68 deep room front (noBQueen84 m) (apartStart84 st)
  rcases held with rfl|⟨hold,warm⟩
  · exact Or.inl r
  · by_cases no : f≠Q
    · have diff : Q≠x.q := by
        intro eq
        subst Q
        rcases m with km|qm
        · exact km.2.2.1.1 rfl
        · exact changed41 qm.2.2.2.2 rfl
      exact Or.inr ⟨f,⟨m,r,no,⟨rfl,diff⟩,billClose68 book⟩,hold,Or.inl warm⟩
    · have eq : f=Q := by simpa using no
      exact Or.inl (eq ▸ r)

/-- The settlement accepts the new legal-game receipts, on the
original extra j white turns at lower85's deep King crossover.
Existence of a closing Rule87 is an explicit remaining hypothesis. -/
theorem conditionalDeepSettlement87 {l j k : ℕ} {w q b : P45}
    {I : Seat87 → (Side42 → Meter87) → Prop}
    (big : 9≤l) (caps : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (reach : 2*(l:ℤ)≤w.1+w.2)
    (rule : Rule87 (2*l+1) (uf71 ((l:ℤ)-3)) I)
    (mem : I ⟨w,q,b,uf71 ((l:ℤ)-3),fun _=>0,0,0,0⟩ (fun _=>.empty))
    (start : Start (2*l+1) w q b)
    (keep : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) q k w b)
    (win : Win (2*l+1) k w q b) :
    98*(l:ℤ)-143≤39*((j+k:ℕ):ℤ) := by
  let A : Seat87 := ⟨w,q,b,uf71 ((l:ℤ)-3),fun _=>0,0,0,0⟩
  have book : Bill68 (uf71 ((l:ℤ)-3)) A.F A.R A.z A.p := by
    simp [A,Bill68,total68]
  obtain ⟨out⟩ := runFromEntry87 (A:=A) rule mem book start keep win
  have front (a : Side42) : 2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) a w := by
    cases a <;> simp [sideDist42] <;> omega
  have due := settleRule87 (e:=2*(l:ℤ)-(j:ℤ)) (m:=(l:ℤ)-3) (by omega)
    (by simp [A]) front (fun _=>le_rfl) out
  simp [A] at due
  omega

#print axioms shortCornerMenus87
#print axioms shiftedMouth87
#print axioms affordableFour87
#print axioms conditionalDeepSettlement87
end OMA.S_oeis_a225551.SolLower87
