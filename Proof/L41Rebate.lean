import L40Diameter

namespace OMA.S_oeis_a225551.SolLower41

open KnightRun Shared SolLower1 SolLower38

abbrev Hold41 := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Hold
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev P41 := ℤ × ℤ

def depth41 (n : ℕ) (w : P41) : ℤ :=
  min (min w.1 ((n:ℤ)-1-w.1)) (min w.2 ((n:ℤ)-1-w.2))

theorem edgeDepth41 {n : ℕ} {e : ℤ} {w : P41} :
    Edge n e w ↔ e≤depth41 n w := by
  simp only [Edge,depth41,le_min_iff]
  omega

def bit41 (last : Bool) : ℕ := if last then 1 else 0

/-- Real reachable play, with independent King, Queen and QQ counts.
The marker pertains to the previous move of THIS segment. -/
inductive Tape41 (n : ℕ) (A P C : P41) :
    ℕ → ℕ → ℕ → Bool → P41 → P41 → P41 → Prop
  | nil : Tape41 n A P C 0 0 0 false A P C
  | king {j z a : ℕ} {last : Bool} {w q b U f : P41} :
      Tape41 n A P C j z a last w q b →
      WMove n w q b U q → BMove n U q b f → f≠q →
      Tape41 n A P C (j+1) z a false U q f
  | queen {j z a : ℕ} {last : Bool} {w q b Q f : P41} :
      Tape41 n A P C j z a last w q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      Tape41 n A P C j (z+1) (a+bit41 last) true w Q f

/-- A cut on the same continuation, with a genuine remaining win.
rebate counts paid relocations using actual surplus, not turns from
another line. It includes all successive Queen moves in this prefix. -/
structure Cut41 (n : ℕ) (A P C : P41) (T : ℕ) where
  j : ℕ
  z : ℕ
  qq : ℕ
  rebate : ℕ
  last : Bool
  k : ℕ
  w : P41
  q : P41
  b : P41
  tape : Tape41 n A P C j z qq last w q b
  time : j+z+k=T
  coversQQ : qq≤rebate
  tail : Win n k w q b

/-- Nonprogress to the closest of ALL edges, with the initial e
supplied by the old first-contact argument. -/
def debt41 {n A P C T} (e : ℤ) (s : Cut41 n A P C T) : ℤ :=
  (s.j:ℤ)+depth41 n s.w-e

private theorem apart41 {w b : P41} (ne : w≠b) (gap : ¬KAdj w b) : Apart w b := by
  simp [KAdj,Apart,Prod.ext_iff,abs_le] at *
  omega

private theorem pos41 {w b : P41} (p : Apart w b) : w≠b ∧ ¬KAdj w b := by
  simp [KAdj,Apart,Prod.ext_iff,abs_le] at *
  omega

private theorem replyApart41 {n : ℕ} {w q b f : P41} (m : BMove n w q b f) : Apart w f := by
  have a := apart41 m.2.2.1 m.2.2.2.1
  simp [Apart] at a ⊢
  omega

private theorem edgeHop41 {n : ℕ} {e : ℤ} {p q : P41} (orig : Edge n e p)
    (step : KAdj p q) : Edge n (e-1) q := by
  simp [Edge,KAdj,abs_le] at *
  omega

private theorem edgeMono41 {n : ℕ} {e f : ℤ} {p : P41} (h : Edge n e p) (z : f≤e) :
    Edge n f p := (edgeDepth41).2 (le_trans z (edgeDepth41.mp h))

private theorem changed41 {blk : P41 → Prop} {q Q : P41} (h : Reach blk q Q) : Q≠q := by
  intro e
  subst Q
  obtain ⟨d,hd,k,kp,eq,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at eq <;> omega

private theorem face41 {n k : ℕ} (hn : 5≤n) {w q b : P41}
    (hb : OnBoard n b) (hq : OnBoard n q) (sep : Apart w b)
    (safe : ¬Attacked w q b) (win : Win n k w q b) :
    depth41 n w≤(k:ℤ)+1 := by
  have face := OMA.S_oeis_a225551.RefugeBridge.LayerDominance.sharpFace hn hb (pos41 sep).1 (pos41 sep).2 hq safe win
  by_contra! out
  have on := edgeDepth41.mpr (show (k:ℤ)+2≤depth41 n w by omega)
  unfold Edge at on
  omega

/-- Actual depth automatically has one extra unit immediately after
a queen reset. Even when the preceding move was a king move, spend
that bonus if the actual seat still possesses it. -/
private theorem run41 {n k j z a r : ℕ} {e M m : ℤ} {last : Bool} {A P C w q b : P41}
    (hn : 5≤n) (room : 2*m+6≤(n:ℤ))
    (past : Tape41 n A P C j z a last w q b)
    (count : a≤r) (spent : M-m=2*(z:ℤ)-(r:ℤ))
    (wk : Edge n (e-(j:ℤ)) w) (hb : OnBoard n b) (hq : OnBoard n q)
    (sep : Apart w b) (safe : ¬Attacked w q b)
    (carry : last=true → Edge n (m+1) b) (held : Hold41 n m q k w b)
    (win : Win n k w q b) :
    ∃ t : Cut41 n A P C (j+z+k), 0≤debt41 e t ∧
      2*e+M-3+(t.rebate:ℤ)+2*debt41 e t≤2*((j+z+k:ℕ):ℤ) := by
  classical
  induction k generalizing j z a r m last w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases near : m≤1
    · refine ⟨⟨j,z,a,r,last,k+1,w,q,b,past,rfl,count,win⟩,?_⟩
      have face := face41 hn hb hq sep safe win
      have dt := edgeDepth41.mp wk
      simp only [debt41]
      omega
    obtain ⟨U,Q,mv,_,all⟩ := win
    rcases mv with km|qm
    · have same := km.1; subst Q
      obtain ⟨f,rep,stay⟩ := held.2 U km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨nc,tail⟩ := all f rep
      have want : Edge n (e-((j+1:ℕ):ℤ)) U := by
        have d := edgeHop41 wk km.2.2.1
        exact edgeMono41 d (by omega)
      have t := ih (j:=j+1) (z:=z) (a:=a) (r:=r) (m:=m) (last:=false)
        room (past.king (Or.inl km) rep nc) count spent want rep.1 hq
        (replyApart41 rep) (rep.2.2.2.2.resolve_left nc)
        (by simp) (stay.resolve_left nc) tail
      have tim : (j+1+z+k)=(j+z+(k+1)) := by omega
      exact tim ▸ t
    · have same := qm.1; subst U
      let δ : ℕ := if Edge n (m+1) b then 1 else 0
      have δlo : bit41 last≤δ := by
        cases last
        · simp [bit41]
        · simp [bit41,δ,carry rfl]
      have δhi : δ≤1 := by
        dsimp [δ]
        split <;> decide
      have actual : Edge n (m+(δ:ℤ)) b := by
        dsimp [δ]
        split
        · assumption
        · simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using held.1
      let new := m+(δ:ℤ)-2
      obtain ⟨f,rep,stay⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo (n:=n) (m:=new) (w:=w) (b:=b) (q:=Q) k
        (by dsimp [new];omega) (by dsimp [new];omega)
        (edgeMono41 actual (by dsimp [new];omega)) qm.2.2.2.1 sep
      obtain ⟨nc,tail⟩ := all f rep
      have phys : Edge n (new+1) f := edgeMono41 (edgeHop41 actual rep.2.1) (by dsimp [new];omega)
      have t := ih (j:=j) (z:=z+1) (a:=a+bit41 last) (r:=r+δ) (m:=new) (last:=true)
        (by dsimp [new];omega) (past.queen (Or.inr qm) (changed41 qm.2.2.2.2) rep nc)
        (by omega) (by dsimp [new];omega) wk rep.1 qm.2.1 (replyApart41 rep)
        (rep.2.2.2.2.resolve_left nc) (fun _ => phys) (stay.resolve_left nc) tail
      have tim : (j+(z+1)+k)=(j+z+(k+1)) := by omega
      exact tim ▸ t

/-- Identical input geometry to the old capped interior lemma, but the
price includes the rebates actually obtained before the depth cut.
No tape from an alternative branch is used. -/
theorem interiorRebate41 {n k : ℕ} {w q b : P41} {e g : ℤ}
    (hn : 5≤n) (capacity : 2*g+2≤(n:ℤ)) (wk : Edge n e w) (bk : Edge n g b)
    (hb : OnBoard n b) (hq : OnBoard n q) (nc : q≠b) (sep : Apart w b)
    (safe : ¬Attacked w q b) (win : Win n k w q b) :
    ∃ t : Cut41 n w q b k, 0≤debt41 e t ∧
      2*e+g-5+(t.rebate:ℤ)+2*debt41 e t≤2*(k:ℤ) := by
  by_cases shallow : g≤1
  · refine ⟨⟨0,0,0,0,false,k,w,q,b,Tape41.nil,by simp,by decide,win⟩,?_⟩
    have face := face41 hn hb hq sep safe win
    have ew := edgeDepth41.mp wk
    simp only [debt41]
    omega
  have base : Edge n (g-2) b := edgeMono41 bk (by omega)
  have start : Hold41 n (g-2) q k w b := by
    cases k with
    | zero => exact base
    | succ k =>
      refine ⟨base,?_⟩
      intro U _ _ apart
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo k (by omega) (by omega) (by simpa [Edge,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] using bk) nc apart
  have zero := run41 (j:=0) (z:=0) (a:=0) (r:=0) (last:=false) (M:=g-2)
    (m:=g-2) hn (by omega) Tape41.nil (by decide) (by omega) (by simpa using wk)
    hb hq sep safe (by simp) start win
  have eq : 0+0+k=k := by simp
  rw [eq] at zero
  obtain ⟨t,debt,bill⟩ := zero
  exact ⟨t,debt,by omega⟩

#print axioms edgeDepth41
#print axioms interiorRebate41
end OMA.S_oeis_a225551.SolLower41
