import CornerHold
namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
open private kingSeparation from JointLower
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
private theorem reachCapped {n : ℕ} (hn : 5 ≤ n) {w q b : Pt} {k : ℕ} {e m : ℤ}
    (room : 2*m+2 ≤ (n:ℤ)) (nonneg : 0 ≤ m) (hw : Edge n e w) (hb : OnBoard n b) (hq : OnBoard n q)
    (apart : Apart w b) (safe : ¬Attacked w q b) (held : Hold n m q k w b)
    (win : Win n k w q b) : 2*e+m-3 ≤ 2*(k:ℤ) := by
  induction k generalizing e m w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases shallow : m ≤ 1
    · have face:=LayerDominance.sharpFace hn hb (by rintro rfl;unfold Apart at apart;omega)
        (by simp [Apart,KAdj,abs_le] at *;omega) hq safe win
      unfold Edge at hw;omega
    obtain ⟨base,stay⟩:=held
    obtain ⟨u,v,move,_,all⟩:=win
    rcases move with ⟨eq,_,walk,ne,no,sep⟩|⟨eq,on,ne,other,_⟩
    · subst v
      obtain ⟨f,bm,p⟩:=stay u walk ne (kingSeparation no sep)
      have ⟨miss,tail⟩:=all f bm
      have gap:=kingSeparation (Ne.symm bm.2.2.1) (fun h=>bm.2.2.2.1 (centre_king_symm h))
      have inc := walk
      simp only [KAdj,abs_le] at inc
      have lower:=ih (e:=e-1) (m:=m) room nonneg (by unfold Edge at *;omega) bm.1 hq gap
        (bm.2.2.2.2.resolve_left miss) (p.resolve_left miss) tail
      omega
    · subst u
      obtain ⟨f,bm,p⟩:=resetTwo (n:=n) (b:=b) k (m:=m-2) (by omega) (by unfold Edge at base;omega) (by simpa using base) other apart
      have ⟨miss,tail⟩:=all f bm
      have gap:=kingSeparation (Ne.symm bm.2.2.1) (fun h=>bm.2.2.2.1 (centre_king_symm h))
      have lower:=ih (e:=e) (m:=m-2) (by omega) (by omega) hw bm.1 on gap
        (bm.2.2.2.2.resolve_left miss) (p.resolve_left miss) tail
      omega

theorem interiorCapped {n k : ℕ} (hn : 5 ≤ n) {w q b : Pt} {e g : ℤ}
    (room : 2*g+2 ≤ (n:ℤ)) (hw : Edge n e w) (hg : Edge n g b) (hb : OnBoard n b) (hq : OnBoard n q)
    (qb : q≠b) (apart : Apart w b) (safe : ¬Attacked w q b) (win : Win n k w q b) :
    2*e+g-5 ≤ 2*(k:ℤ) := by
  by_cases shallow : g ≤ 1
  · have face:=LayerDominance.sharpFace hn hb (by rintro rfl;unfold Apart at apart;omega)
      (by simp [Apart,KAdj,abs_le] at *;omega) hq safe win
    unfold Edge at hw;omega
  have pos : 0 ≤ g-2 := by omega
  have fresh : Hold n (g-2) q k w b := by
    have base : Edge n (g-2) b := by unfold Edge at *;omega
    cases k with
    | zero => exact base
    | succ k =>
      refine ⟨base,?_⟩
      intro u _ _ far
      exact resetTwo (n:=n) (b:=b) k pos (by unfold Edge at hg;omega) (by simpa using hg) qb far
  have lower:=reachCapped hn (by omega) pos hw hb hq apart safe fresh win
  omega


/-- On 2h+1 squares cap the guarantee at h-1, even when the king revisits
(h,h). For any horizon a king-only run holds m, and a queen move costs two. -/
theorem oddReset {h : ℕ} {m : ℤ} {w q b : Pt} (r : ℕ)
    (mature : 2 ≤ m) (cap : m ≤ (h:ℤ)-1) (hb : Edge (2*h+1) m b)
    (ne : q≠b) (sep : Apart w b) :
    ∃ f, BMove (2*h+1) w q b f ∧ (f=q ∨ Hold (2*h+1) (m-2) q r w f) :=
  resetTwo r (by omega) (by omega) (by simpa using hb) ne sep

theorem oddInterior {h k : ℕ} (big : 2 ≤ h) {w q b : Pt} {e g : ℤ}
    (hw : Edge (2*h+1) e w) (hg : Edge (2*h+1) g b) (hb : OnBoard (2*h+1) b)
    (hq : OnBoard (2*h+1) q) (qb : q≠b) (apart : Apart w b)
    (safe : ¬Attacked w q b) (win : Win (2*h+1) k w q b) :
    2*e+min g ((h:ℤ)-1)-5 ≤ 2*(k:ℤ) := by
  exact interiorCapped (by omega) (by omega) hw (by unfold Edge at *;omega) hb hq qb apart safe win
#print axioms oddReset
#print axioms oddInterior
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
