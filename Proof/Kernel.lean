import Result
namespace OMA.S_oeis_a225551.TimedHandoff
open StraightTurn KnightRun
open EdgeBridge (tr up offset raw raw_ok near travel near_ok travel_ok)
abbrev Pt := ℤ × ℤ
def box (p : Pt) := decide (|p.1| ≤ 5 ∧ |p.2| ≤ 5)
def whiteFree (w q b W Q : Pt) : Bool :=
  (decide (Q=q) && box W && near w W && decide (W≠q ∧ W≠b) && !near W b) ||
  (decide (W=w) && box Q && decide (Q≠w ∧ Q≠b) && travel w b q Q)

private theorem travelOff {a h : ℤ} {w b q s : Pt} : travel w b q s=true ↔
    Reach (fun t => t=offset a h w ∨ t=offset a h b) (offset a h q) (offset a h s) := by
  rw [@travel_ok a]
  unfold Reach
  simp only [Slide,offset]
  have pt (k : ℕ) (v : Pt) : ((up h (tr a q)).1+k*v.1,(up h (tr a q)).2+k*v.2) =
      up h ((tr a q).1+k*v.1,(tr a q).2+k*v.2) := by simp [up,add_assoc]
  simp only [pt,EdgeBridge.up_eq]
theorem whiteFree_ok {a h : ℤ} {w q b W Q : Pt} {n : ℕ}
    (space : 5 ≤ a ∧ a+5 < n ∧ 5 ≤ h ∧ h+5 < n) (legal : whiteFree w q b W Q = true) :
    WMove n (offset a h w) (offset a h q) (offset a h b) (offset a h W) (offset a h Q) := by
  have onboard (p : Pt) (hb : box p=true) : OnBoard n (offset a h p) := by
    simp [box,abs_le] at hb;simp [OnBoard,offset,tr,up];omega
  simp only [whiteFree,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at legal
  simp only [WMove,ne_eq,offset,EdgeBridge.up_eq,EdgeBridge.tr_eq,EdgeBridge.near_up,← near_ok]
  rcases legal with ⟨⟨⟨⟨he,on⟩,adj⟩,ne⟩,safe⟩|⟨⟨⟨he,on⟩,ne⟩,reach⟩
  · exact Or.inl ⟨he,onboard _ on,adj,ne.1,ne.2,by simp [safe]⟩
  · exact Or.inr ⟨he,onboard _ on,ne.1,ne.2,travelOff.mp reach⟩

structure Sig where
  w : Pt
  q : Pt
  W : Pt
  Q : Pt
  u : ℕ
  kids : List ℕ
  deriving Inhabited
def recenter (z p : Pt) : Pt := (z.1+p.1,z.2+p.2)
def sigOK (row : ℕ → Sig) (N i : ℕ) : Bool :=
  let s := row i
  let rs := raw s.W s.Q (0,0)
  whiteFree s.w s.q (0,0) s.W s.Q && !rs.isEmpty && rs.all fun z =>
    decide (z≠s.Q) && s.kids.any fun j =>
      let d := row j
      decide (j < N ∧ s.W=recenter z d.w ∧ s.Q=recenter z d.q ∧ 1+3*z.2+d.u ≤ s.u)

def Margins (n : ℕ) (a h d : ℤ) := 15+d ≤ a ∧ a+(15+d) < n ∧ h+(15+d) < n
theorem descent (row : ℕ → Sig) (N : ℕ) (cert : ∀ i < N, sigOK row N i=true)
    {n : ℕ} (base : ∀ i < N, ∀ a : ℤ, Margins n a 4 0 →
      Win n 13 (offset a 4 (row i).w) (offset a 4 (row i).q) (a,4))
    (k : ℕ) (i : ℕ) (hi : i < N) (a h : ℤ) (floor : 4 ≤ h)
    (bank : 3*(h-4)+(row i).u ≤ k) (room : Margins n a h (3*(h-4)+(row i).u)) :
    Win n (k+13) (offset a h (row i).w) (offset a h (row i).q) (a,h) := by
  induction k generalizing i a h with
  | zero =>
    have eq : h=4 := by omega
    subst h
    exact base i hi a (by unfold Margins at *;omega)
  | succ k ih =>
    by_cases low : h=4
    · subst h
      exact liftBudget (base i hi a (by unfold Margins at *;omega)) (by omega)
    have certi := cert i hi
    simp only [sigOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at certi
    obtain ⟨⟨wm,live⟩,all⟩ := certi
    have space : 5 ≤ a ∧ a+5 < n ∧ 5 ≤ h ∧ h+5 < n := by unfold Margins at room;omega
    have zeroP : offset a h (0,0)=(a,h) := by simp [offset,tr,up]
    rw [Nat.succ_add]
    refine ⟨_,_,by simpa only [zeroP] using whiteFree_ok space wm,?_,?_⟩
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : raw (row i).W (row i).Q (0,0) ≠ [])
      have st := (EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1)
      simp [near,abs_le] at st
      exact Or.inr ⟨offset a h z,by rw [← zeroP];apply raw_ok.2;exact ⟨by simp [OnBoard,offset,tr,up];omega,hz⟩⟩
    · intro dest move
      let z : Pt := (dest.1-a,dest.2-h)
      have ez : dest=offset a h z := by simp [z,offset,up,tr]
      rw [ez,← zeroP] at move
      have hz := (raw_ok.1 move).2
      obtain ⟨nonq,found⟩ := all z hz
      rw [List.any_eq_true] at found
      obtain ⟨j,_,ok⟩ := found
      simp only [decide_eq_true_eq] at ok
      obtain ⟨hj,hw,hq,cost⟩ := ok
      have st := (EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1)
      simp [near,abs_le] at st
      have translate (p : Pt) : offset a h (recenter z p)=offset (a+z.1) (h+z.2) p := by
        simp [offset,tr,up,recenter,add_assoc]
      refine ⟨by rw [ez];simpa [offset] using nonq,?_⟩
      rw [hw,hq,translate,translate,ez]
      exact ih j hj (a+z.1) (h+z.2) (by omega) (by omega) (by unfold Margins at *;omega)

structure Leaf where
  w : Pt
  q : Pt
  b : Pt
  W : Pt
  Q : Pt
  d : ℕ
  kids : List ℕ
  deriving Inhabited
def frame : Window := ⟨-10,10,14,false⟩
def leafOK (row : ℕ → Leaf) (N i : ℕ) : Bool :=
  let s := row i
  let zs := allowed frame s.W s.Q s.b
  decide (0 < s.d) && whiteOK frame s.w s.q s.b s.W s.Q && guarded frame s.b &&
    (EdgeBridge.atk s.W s.Q s.b || !zs.isEmpty) && zs.all fun z => decide (z≠s.Q) &&
      s.kids.any fun j => let t := row j
                          decide (j < N ∧ t.w=s.W ∧ t.q=s.Q ∧ t.b=z ∧ t.d < s.d)
theorem bottom (row : ℕ → Leaf) (N : ℕ) (cert : ∀ i < N, leafOK row N i=true)
    {n a} (fit : Fits n a frame) (k i : ℕ) (bound : i < N) (fuel : (row i).d ≤ k) :
    Win n k (tr a (row i).w) (tr a (row i).q) (tr a (row i).b) := by
  induction k generalizing i with
  | zero =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have := h.1.1.1.1;omega
  | succ k ih =>
    have h := cert i bound
    simp only [leafOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,legal⟩,guard⟩,live⟩,all⟩ := h
    refine ⟨_,_,white_of fit legal,?_,?_⟩
    · rcases live with hit|alive
      · exact Or.inl (EdgeBridge.atk_ok.mp hit)
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using alive :
          allowed frame (row i).W (row i).Q (row i).b ≠ [])
        exact Or.inr ⟨tr a z,(replies_iff fit guard).1 hz⟩
    · intro dest move
      obtain ⟨z,rfl⟩ := EdgeBridge.unshift a dest
      obtain ⟨nonq,found⟩ := all z ((replies_iff fit guard).2 move)
      rw [List.any_eq_true] at found
      obtain ⟨j,_,ok⟩ := found
      simp only [decide_eq_true_eq] at ok
      obtain ⟨hj,hw,hq,hb,cost⟩ := ok
      exact ⟨by simpa using nonq,by rw [← hw,← hq,← hb];exact ih j hj (by omega)⟩
#print axioms descent
#print axioms bottom
end OMA.S_oeis_a225551.TimedHandoff
