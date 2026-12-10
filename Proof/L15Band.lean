module
public import L15Tile
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower15
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13 SolLower14
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def DiagPair (n : ℕ) (m H : ℤ) (q b : P) : Prop :=
  ∃ a, TwoSeats n m q b a ∧ diag b≤H ∧ diag a≤H

theorem diagApart {w b : P} (p : diag b+3≤diag w) : Apart w b := by
  unfold diag at p
  simp [Apart]
  omega

theorem diagWidth {n : ℕ} {m H : ℤ} {q b : P} (pair : DiagPair n m H q b) :
    2*m+1≤H := by
  obtain ⟨a,⟨eb,ea,adj,_,_⟩,hb,ha⟩ := pair
  simp [Edge,diag,Prod.ext_iff,KAdj] at *
  omega

theorem diagRoom {n : ℕ} {m H : ℤ} {q b : P} (pair : DiagPair n m H q b) :
    2*m+2≤(n:ℤ) := by
  obtain ⟨a,⟨eb,ea,adj,_,_⟩,_,_⟩ := pair
  simp [Edge,Prod.ext_iff,KAdj] at *
  omega

private theorem edgeBoard {n : ℕ} {m : ℤ} {b : P} (nonneg : 0≤m) (e : Edge n m b) : OnBoard n b := by
  simp [Edge,OnBoard] at e ⊢
  omega

private theorem takeOnRay {n : ℕ} {w q b : P} (on : OnBoard n q)
    (adj : KAdj b q) (sep : Apart w q) : BMove n w q b q := by
  refine ⟨on,adj,?_,?_,Or.inl rfl⟩
  · intro e
    rw [e] at sep
    simp [Apart] at sep
  · intro e
    simp [Apart,KAdj,abs_le,Prod.ext_iff] at sep e
    omega

theorem diagWalk {n : ℕ} {m H : ℤ} {w q b : P} (nonneg : 0≤m)
    (sep : H+3≤diag w) (p : DiagPair n m H q b) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ DiagPair n m H q f := by
  obtain ⟨a,t,hb,ha⟩ := p
  have ne : a≠q := by intro e; subst a; exact t.2.2.2.2 (Or.inl rfl)
  exact ⟨a,replyOffRay (edgeBoard nonneg t.2.1) t.2.2.1 (diagApart (by omega)) t.2.2.2.2,
    ne,b,twoSeatsSwap t,ha,hb⟩

private theorem translatedReply {n : ℕ} {m H : ℤ} {w b v f a : P}
    (pos : 1≤m) (sep : H+3≤diag w) (hb : diag b≤H)
    (ef : Edge n (m-1) (tile b f)) (ea : Edge n (m-1) (tile b a))
    (hf : diag f≤0) (ha : diag a≤0)
    (kf : KAdj (0,0) f) (ka : KAdj f a) (ff : Free v f) (fa : Free v a) :
    ∃ F, BMove n w (tile b v) b F ∧ F≠tile b v ∧ DiagPair n (m-1) H (tile b v) F := by
  have ka' : KAdj (tile b f) (tile b a) := by simp [KAdj,abs_le,tile,Prod.ext_iff] at ka ⊢; omega
  have kf' : KAdj b (tile b f) := by simp [KAdj,abs_le,tile,Prod.ext_iff] at kf ⊢; omega
  have ff' : Free (tile b v) (tile b f) := by simp [Free,DefenseLine,tile] at ff ⊢; omega
  have fa' : Free (tile b v) (tile b a) := by simp [Free,DefenseLine,tile] at fa ⊢; omega
  have sf : diag (tile b f)≤H := by simp [diag,tile] at hf hb ⊢; omega
  have sa : diag (tile b a)≤H := by simp [diag,tile] at ha hb ⊢; omega
  have apart := diagApart (w:=w) (b:=tile b f) (by omega)
  have ne : tile b f≠tile b v := by intro e; rw [e] at ff'; exact ff' (Or.inl rfl)
  exact ⟨tile b f,replyOffRay (edgeBoard (by omega) ef) kf' apart ff',ne,tile b a,
    ⟨ef,ea,ka',ff',fa'⟩,sf,sa⟩

private theorem nearFloor {n : ℕ} {m : ℤ} {b d : P}
    (eb : Edge n m b) (x : RearTile d) : Edge n (m-1) (tile b d) := by
  simp [Edge,tile] at eb ⊢
  unfold RearTile at x
  omega

private theorem localCaptureAdj {b v : P} (adj : KAdj (0,0) v) : KAdj b (tile b v) := by
  simp [KAdj,abs_le,tile,Prod.ext_iff] at adj ⊢
  omega

private theorem guardedFront {b v w : P} {H : ℤ} (hb : diag b≤H) (sep : H+3≤diag w)
    (adj : KAdj (0,0) v) (low : diag v≤1) (guard : ¬diag (tile b v)+3≤diag w) :
    diag b=H ∧ (v=(0,1) ∨ v=(1,0)) := by
  simp only [diag,tile,Prod.fst,Prod.snd] at hb sep low guard ⊢
  simp only [KAdj,abs_le,Prod.ext_iff,Prod.fst,Prod.snd] at adj
  simp only [Prod.ext_iff,Prod.fst,Prod.snd]
  omega

local macro "small" : tactic =>
  `(tactic| (simp [diag,KAdj,abs_le,Prod.ext_iff,Free,DefenseLine,Edge,tile] <;> omega))

private theorem avoidFront {n : ℕ} {m H : ℤ} {w b v : P} (pos : 1≤m) (sep : H+3≤diag w)
    (face : diag b=H) (wth : 2*m+1≤H) (eb : Edge n m b) (front : v=(0,1) ∨ v=(1,0)) :
    ∃ F, BMove n w (tile b v) b F ∧ F≠tile b v ∧ DiagPair n (m-1) H (tile b v) F := by
  have ea := nearFloor eb (d:=(-1,-1)) (by unfold RearTile diag; decide)
  have slack : m+1≤b.1 ∨ m+1≤b.2 := by
    unfold Edge at eb
    unfold diag at face
    omega
  have hb : diag b≤H := by omega
  simp only [Edge] at eb
  rcases front with e|e <;> subst v
  · rcases slack with x|y
    · exact translatedReply (v:=(0,1)) (f:=(-1,-1)) (a:=(-2,0)) pos sep hb ea (by small)
        (by small) (by small) (by small) (by small) (by small) (by small)
    · exact translatedReply (v:=(0,1)) (f:=(-1,-1)) (a:=(-1,-2)) pos sep hb ea (by small)
        (by small) (by small) (by small) (by small) (by small) (by small)
  · rcases slack with x|y
    · exact translatedReply (v:=(1,0)) (f:=(-1,-1)) (a:=(-2,-1)) pos sep hb ea (by small)
        (by small) (by small) (by small) (by small) (by small) (by small)
    · exact translatedReply (v:=(1,0)) (f:=(-1,-1)) (a:=(0,-2)) pos sep hb ea (by small)
        (by small) (by small) (by small) (by small) (by small) (by small)

/-- The actual legal queen rays never exhaust this diagonal band.
A forward adjacent queen may be guarded. In exactly that geometry
the old pair provides one unit of inward width on at least one axis,
so a two-step partner still costs just one floor layer. -/
theorem diagQueen {n : ℕ} {m H : ℤ} {w q b Q : P} (pos : 1≤m)
    (p : DiagPair n m H q b) (sep : H+3≤diag w) (on : OnBoard n Q) (ne : Q≠b) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨ f≠Q ∧ DiagPair n (m-1) H Q f) := by
  obtain ⟨v,rfl⟩ := unTile b Q
  have nz : v≠(0,0) := by intro e; subst v; apply ne; simp [tile,Prod.ext_iff]
  have wth := diagWidth p
  obtain ⟨a,t,hb,_⟩ := p
  have eb := t.1
  rcases diagonalTile v nz with ⟨adj,low⟩|⟨F,A,rf,ra,kf,ka,ff,fa⟩
  · by_cases safe : diag (tile b v)+3≤diag w
    · exact ⟨tile b v,takeOnRay on (localCaptureAdj adj) (diagApart safe),Or.inl rfl⟩
    · obtain ⟨face,front⟩ := guardedFront hb sep adj low safe
      obtain ⟨F,r,nf,new⟩ := avoidFront pos sep face wth eb front
      exact ⟨F,r,Or.inr ⟨nf,new⟩⟩
  · obtain ⟨f,r,nf,new⟩ := translatedReply pos sep hb (nearFloor eb rf) (nearFloor eb ra)
        rf.2.2.2.2 ra.2.2.2.2 kf ka ff fa
    exact ⟨f,r,Or.inr ⟨nf,new⟩⟩

#print axioms diagWidth
#print axioms diagWalk
#print axioms diagQueen
end OMA.S_oeis_a225551.SolLower15


