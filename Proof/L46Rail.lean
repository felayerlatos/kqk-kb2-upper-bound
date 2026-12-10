import L46Tile

namespace OMA.S_oeis_a225551.SolLower46
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem adjSwap46 {a b : P45} (h : KAdj a b) : KAdj b a := by
  simp [KAdj,Prod.ext_iff,abs_le] at h ⊢
  omega

private theorem belowMove46 {n : ℕ} {v : View46} {w q b f : P45}
    (board : OnBoard n f) (hop : KAdj b f)
    (gap : (view46 n v f).2+2≤(view46 n v w).2)
    (safe : f=q ∨ ¬Attacked w q f) : BMove n w q b f := by
  refine ⟨board,hop,?_,?_,safe⟩
  · intro eq
    rw [eq] at gap
    omega
  · intro a
    have d := (viewAdj46 n v f w).2 a
    simp [KAdj,abs_le] at d
    omega

private theorem cap46 {n : ℕ} {v : View46} {w q b : P45}
    (onQ : OnBoard n q) (rail : (view46 n v b).2≤1)
    (far : 4≤(view46 n v w).2) (a : KAdj q b) : BMove n w q b q := by
  have d := (viewAdj46 n v q b).2 a
  simp [KAdj,abs_le] at d
  exact belowMove46 (v:=v) onQ (adjSwap46 a) (by omega) (Or.inl rfl)

structure RailSeats46 (n : ℕ) (v : View46) (m : ℤ) (q f g : P45) : Prop where
  onF : OnBoard n f
  onG : OnBoard n g
  bottomF : (view46 n v f).2≤1
  bottomG : (view46 n v g).2≤1
  floorF : m≤sideDist42 n (target46 v) f
  floorG : m≤sideDist42 n (target46 v) g
  adj : KAdj f g
  freeF : ¬DefenseLine q f
  freeG : ¬DefenseLine q g

def Rail46 (n : ℕ) (v : View46) (m : ℤ) (q b : P45) : Prop :=
  ∃ g, RailSeats46 n v m q b g

theorem railSwap46 {n : ℕ} {v : View46} {m : ℤ} {q f g : P45}
    (s : RailSeats46 n v m q f g) : RailSeats46 n v m q g f :=
  ⟨s.onG,s.onF,s.bottomG,s.bottomF,s.floorG,s.floorF,adjSwap46 s.adj,s.freeG,s.freeF⟩

/-- One true Black answer gives two interchangeable rail seats.
Both simultaneously keep the surviving face at m-1. -/
theorem dockPair46 {n : ℕ} {v : View46} {m : ℤ} {w q b : P45}
    (old : OnBoard n b) (onQ : OnBoard n q) (far : 3≤(view46 n v w).2)
    (rail : (view46 n v b).2≤1) (room : 3≤(view46 n v b).1)
    (stock : m≤sideDist42 n (target46 v) b) (pos : 1≤m)
    (nq : q≠b) (apart : ¬KAdj q b) :
    ∃ f, BMove n w q b f ∧ Rail46 n v (m-1) q f := by
  let x := (view46 n v b).1
  let d := (view46 n v b).2
  let Q := local46 x (view46 n v q)
  let real : P45→P45 := fun p=>put46 n v (shift46 x p)
  have boardB := (viewBoard46 n v b).2 old
  have boardQ := (viewBoard46 n v q).2 onQ
  have pivot : shift46 x (0,d)=view46 n v b := by simp [shift46,x,d,Prod.ext_iff]
  have showSlot (p : P45) : view46 n v (real p)=shift46 x p := by simp [real]
  have neq : Q≠(0,d) := by
    intro e
    have same := congrArg (shift46 x) e
    have now : view46 n v q=view46 n v b := by simpa only [Q,shiftLocal46,pivot] using same
    exact nq (by simpa only [putView46] using congrArg (put46 n v) now)
  have distant : ¬KAdj Q (0,d) := by
    intro h
    have now := (shiftAdj46 x Q (0,d)).2 h
    exact apart ((viewAdj46 n v q b).1 (by simpa only [Q,shiftLocal46,pivot] using now))
  obtain ⟨f,g,hop,p⟩ := allOffsets46 (d:=d) (q:=Q)
    ⟨boardB.2.2.1,rail⟩ boardQ.2.2.1 neq distant
  have fit (z : P45) (ok : Slot46 z) :
      OnBoard n (real z) ∧ (view46 n v (real z)).2≤1 ∧
        m-1≤sideDist42 n (target46 v) (real z) := by
    have bk := viewTarget46 n v b
    have zm := viewTarget46 n v (real z)
    rw [showSlot] at zm
    refine ⟨?_,?_,?_⟩
    · apply (viewBoard46 n v (real z)).1
      rw [showSlot]
      have lb : 3≤x := room
      have ub : x<(n:ℤ) := boardB.2.1
      have bn : (n:ℤ)-1-x=sideDist42 n (target46 v) b := bk
      simp [OnBoard,shift46,Slot46] at ok ⊢
      omega
    · rw [showSlot]
      exact ok.2.2.2
    · have bn : (n:ℤ)-1-x=sideDist42 n (target46 v) b := bk
      simp [shift46,Slot46] at zm ok
      omega
  have free (z : P45) (off : ¬DefenseLine Q z) : ¬DefenseLine q (real z) := by
    intro conflict
    have a := (viewLine46 n v q (real z)).2 conflict
    rw [showSlot] at a
    apply off
    apply (shiftLine46 x Q z).1
    simpa only [Q,shiftLocal46] using a
  have got (a z : P45) (h : KAdj a z) : KAdj (real a) (real z) := by
    apply (viewAdj46 n v (real a) (real z)).1
    rw [showSlot,showSlot]
    exact (shiftAdj46 x a z).2 h
  have first : KAdj b (real f) := by
    apply (viewAdj46 n v b (real f)).1
    rw [showSlot,←pivot]
    exact (shiftAdj46 x (0,d) f).2 hop
  have fs := fit f p.atF
  have gs := fit g p.atG
  have ff := free f p.freeF
  have fg := free g p.freeG
  exact ⟨real f,belowMove46 (v:=v) fs.1 first (by have b := fs.2.1; omega)
    (Or.inr (centre_not_attacked ff)),
    ⟨real g,fs.1,gs.1,fs.2.1,gs.2.1,fs.2.2,gs.2.2,got f g p.between,ff,fg⟩⟩

private theorem farAfter46 {n k : ℕ} {v : View46} {w q b U Q : P45}
    (before : ((k+1:ℕ):ℤ)+2≤(view46 n v w).2) (mv : WMove n w q b U Q) :
    (k:ℤ)+2≤(view46 n v U).2 := by
  have step : (view46 n v w).2-1≤(view46 n v U).2 := by
    simpa only [viewY46] using whiteSide42 (retired46 v) mv
  omega

/-- No knowledge of White's next move is used. At an already-held
pair any King round just swaps seats. Every new Queen is charged
one layer, with no repair, even after arbitrarily long King runs. -/
theorem railBill46 {n k : ℕ} {v : View46} {m : ℤ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (far : (k:ℤ)+2≤(view46 n v w).2)
    (hold : Rail46 n v m q b) :
    m+sideDist42 n (target46 v) w-1≤(k:ℤ) := by
  induction k generalizing m w q b with
  | zero => exact win.elim
  | succ k ih =>
    have can := onlyExists46 nn only st win
    have wcap := can.2
    by_cases thin : m≤0
    · omega
    obtain ⟨g,p⟩ := hold
    have stock := p.floorF
    have due := can.1
    have nextPos : 1≤k := by omega
    obtain ⟨U,Q,h,_,all⟩ := win
    have fNew := farAfter46 far h
    rcases h with km|qm
    · have eq := km.1; subst Q
      have mv : WMove n w q b U q := Or.inl km
      have f : BMove n U q b g := belowMove46 (v:=v) p.onG p.adj
        (by have h := p.bottomG; omega) (Or.inr (centre_not_attacked p.freeG))
      obtain ⟨noc,win'⟩ := all g f
      have ans := ih (stepStart st mv f noc) win' (onlyStep46 only mv f) fNew
        ⟨b,railSwap46 p⟩
      have lost := whiteSide42 (target46 v) mv
      omega
    · have eq := qm.1; subst U
      have mv : WMove n w q b w Q := Or.inr qm
      by_cases cap : KAdj Q b
      · have rep := cap46 (v:=v) (w:=w) qm.2.1 p.bottomF (by omega) cap
        exact ((all Q rep).1 rfl).elim
      have room := railRoom46 st.1 far can
      obtain ⟨f,rep,keep⟩ := dockPair46 (v:=v) (m:=m) (w:=w) p.onF qm.2.1 (by omega)
        p.bottomF room stock (by omega) qm.2.2.2.1 cap
      obtain ⟨noc,win'⟩ := all f rep
      have ans := ih (stepStart st mv rep noc) win' (onlyStep46 only mv rep) fNew keep
      omega

/-- Dock directly from a real 0/1 seat, not assuming a previous
pair. A first King move may cost one additional layer, once.
The resulting clock is already valid at the entrance. -/
theorem wallBill46 {n k : ℕ} {v : View46} {m : ℤ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (far : (k:ℤ)+2≤(view46 n v w).2)
    (rail : (view46 n v b).2≤1) (stock : m≤sideDist42 n (target46 v) b) :
    m+sideDist42 n (target46 v) w-2≤(k:ℤ) := by
  cases k with
  | zero => exact win.elim
  | succ k =>
    have can := onlyExists46 nn only st win
    have wcap := can.2
    by_cases thin : m≤0
    · omega
    have due := can.1
    have nextPos : 1≤k := by omega
    have room := railRoom46 st.1 far can
    obtain ⟨U,Q,h,_,all⟩ := win
    have fNew := farAfter46 far h
    have onQ : OnBoard n Q := by
      rcases h with a|a
      · rw [a.1]; exact st.2.1
      · exact a.2.1
    have different : Q≠b := by
      rcases h with a|a
      · rw [a.1]; exact st.2.2.2.2.1
      · exact a.2.2.2.1
    have noCap : ¬KAdj Q b := by
      intro a
      rcases h with km|qm
      · rw [km.1] at a
        exact st.2.2.2.2.2.2.2 (nearQueen46 a)
      · have now : 4≤(view46 n v U).2 := by rw [qm.1]; omega
        exact (all Q (cap46 (v:=v) onQ rail now a)).1 rfl
    obtain ⟨f,rep,hold⟩ := dockPair46 (v:=v) (m:=m) (w:=U) st.2.2.1 onQ (by omega)
      rail room stock (by omega) different noCap
    obtain ⟨noc,win'⟩ := all f rep
    have ans := railBill46 nn (stepStart st h rep noc) win' (onlyStep46 only h rep) fNew hold
    have lost := whiteSide42 (target46 v) h
    omega

#print axioms dockPair46
#print axioms railSwap46
#print axioms railBill46
#print axioms wallBill46
end OMA.S_oeis_a225551.SolLower46
