import L74Loss
import L73Near

namespace OMA.S_oeis_a225551.SolLower75
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower73 SolLower74
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def cap75 (after : Bool) : ℤ := if after then 5 else 4
def localBox75 (r : ℤ) (p : P45) : Prop := -r≤p.1 ∧ p.1≤r ∧ -r≤p.2 ∧ p.2≤r
instance (r : ℤ) (p : P45) : Decidable (localBox75 r p) := by unfold localBox75; infer_instance

abbrev centered75 (l : ℕ) (p : P45) := sub45 ((l:ℤ),(l:ℤ)) p

/-- Strict heat on real moves. In phase false all White moves
are allowed. The first actual Queen begins phase true. In that
phase we test every King move before the SECOND actual Queen.
Thus failure is already an obstruction to two fully heated exits,
without even testing the second Queen. -/
def Held75 (l : ℕ) : ℕ → Bool → P45 → P45 → P45 → Prop
  | 0, a, _, _, b => localBox75 (cap75 a) (centered75 l b)
  | k+1, a, q, w, b => localBox75 (cap75 a) (centered75 l b) ∧
    ∀ U Q, WMove (2*l+1) w q b U Q → (Q=q ∨ a=false) →
      ∃ f, BMove (2*l+1) U Q b f ∧ (f=Q ∨ Held75 l k (a || decide (Q≠q)) Q U f)

theorem shortenHeld75 {l i k : ℕ} {a : Bool} {q w b : P45}
    (small : i≤k) (h : Held75 l k a q w b) : Held75 l i a q w b := by
  induction i generalizing k a q w b with
  | zero =>
    cases k
    · exact h
    · exact h.1
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨h.1,?_⟩
      intro U Q move permit
      obtain ⟨f,r,c⟩ := h.2 U Q move permit
      exact ⟨f,r,c.imp id (fun x => ih (by omega) x)⟩

def qCheck75 (w q b V : P45) : Bool :=
  decide (localBox75 9 V ∧ V≠w ∧ V≠b ∧ V≠q) &&
    dirs.any (fun d => (List.range 19).any (fun k =>
      decide (0<k ∧ V=walkRay69 q d k) &&
        (List.range k).all (fun i => decide
          (i=0 ∨ (walkRay69 q d i≠w ∧ walkRay69 q d i≠b)))))

def moveCheck75 (w q b U V : P45) : Bool :=
  if V=q then decide (localBox75 9 U ∧ KAdj w U ∧ U≠q ∧ ¬close57 U b)
  else decide (U=w) && qCheck75 w q b V

local macro "geo75" : tactic =>
  `(tactic| (simp [atL74,localBox75,OnBoard,add45,sub45,abs_le,KAdj,close57,Prod.ext_iff,
    walkRay69] at * <;> omega))

private theorem moveSound75 {l : ℕ} (big : 9≤l) {w q b U V : P45}
    (h : moveCheck75 w q b U V=true) :
    WMove (2*l+1) (atL74 l w) (atL74 l q) (atL74 l b) (atL74 l U) (atL74 l V) := by
  by_cases same : V=q
  · subst V
    have checked : localBox75 9 U ∧ KAdj w U ∧ U≠q ∧ ¬close57 U b := by
      simpa [moveCheck75] using h
    obtain ⟨inn,adj,nq,away⟩ := checked
    exact Or.inl ⟨rfl,by geo75,by geo75,by geo75,by geo75,by geo75⟩
  · have check : (decide (U=w) && qCheck75 w q b V)=true := by
      simpa only [moveCheck75,if_neg same] using h
    obtain ⟨uw,qc⟩ := Bool.and_eq_true_iff.mp check
    have e : U=w := of_decide_eq_true uw
    subst U
    obtain ⟨introCheck,ray⟩ := Bool.and_eq_true_iff.mp qc
    obtain ⟨on,dw,db,_⟩ : localBox75 9 V ∧ V≠w ∧ V≠b ∧ V≠q :=
      of_decide_eq_true introCheck
    obtain ⟨d,hd,ds⟩ := List.any_eq_true.mp ray
    obtain ⟨k,_,gs⟩ := List.any_eq_true.mp ds
    obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp gs
    obtain ⟨kp,eq⟩ : 0<k ∧ V=walkRay69 q d k := of_decide_eq_true start
    refine Or.inr ⟨rfl,by geo75,by geo75,by geo75,d,hd,k,kp,by rw [eq]; geo75,?_⟩
    intro i small lim hit
    have z : i=0 ∨ (walkRay69 q d i≠w ∧ walkRay69 q d i≠b) :=
      of_decide_eq_true (List.all_eq_true.mp rest i (List.mem_range.mpr lim))
    rcases z with h|⟨a,c⟩
    · omega
    · rcases hit with X|X <;> geo75

inductive Failure75 where
  | out
  | move (U Q : P45) (replies : List (P45 × Failure75))

def check75 : ℕ → Bool → P45 → P45 → P45 → Failure75 → Bool
  | _, a, _, _, b, .out => decide (¬localBox75 (cap75 a) b)
  | 0, _, _, _, _, .move _ _ _ => false
  | k+1, a, q, w, b, .move U Q rows =>
    decide (Q=q ∨ a=false) && moveCheck75 w q b U Q && cover73 U Q b (rows.map Prod.fst) &&
      rows.all (fun r => decide (r.1≠Q) && check75 k (a || decide (Q≠q)) Q U r.1 r.2)

theorem checkSound75 {l k : ℕ} (big : 9≤l) {a : Bool} {q w b : P45} {tree : Failure75}
    (cert : check75 k a q w b tree=true) : ¬Held75 l k a (atL74 l q) (atL74 l w) (atL74 l b) := by
  induction k generalizing a w q b tree with
  | zero =>
    cases tree with
    | out =>
      have no : ¬localBox75 (cap75 a) b := of_decide_eq_true cert
      intro h
      exact no (by simpa [Held75,centered75,atL74,subAdd61] using h)
    | move => simp [check75] at cert
  | succ k ih =>
    cases tree with
    | out =>
      have no : ¬localBox75 (cap75 a) b := of_decide_eq_true cert
      intro h
      exact no (by simpa [centered75,atL74,subAdd61] using h.1)
    | move U Q rows =>
      obtain ⟨aa,lower⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨bb,cover⟩ := Bool.and_eq_true_iff.mp aa
      obtain ⟨allow,mv⟩ := Bool.and_eq_true_iff.mp bb
      have permitted : Q=q ∨ a=false := of_decide_eq_true allow
      have go : atL74 l Q=atL74 l q ∨ a=false := permitted.imp (congrArg (atL74 l)) id
      have phase : (a || decide (atL74 l Q≠atL74 l q))=(a || decide (Q≠q)) := by
        have inj : atL74 l Q=atL74 l q ↔ Q=q := by
          constructor
          · intro h
            simpa [atL74,centered75,subAdd61] using congrArg (centered75 l) h
          · exact congrArg (atL74 l)
        simp [inj]
      intro hold
      obtain ⟨f,rep,ans⟩ := hold.2 _ _ (moveSound75 big mv) go
      have listed := coverSound73 cover rep
      obtain ⟨⟨z,p⟩,mem,eq⟩ := List.mem_map.mp listed
      have ff : atL74 l z=f := by
        change add45 ((l:ℤ),(l:ℤ)) z=f
        rw [show z=centered75 l f from eq,addSub61]
      obtain ⟨neq,child⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp lower _ mem)
      have dist : z≠Q := of_decide_eq_true neq
      rcases ans with hit|good
      · exact dist (by simpa [atL74,centered75,subAdd61] using congrArg (centered75 l) (ff.trans hit))
      · exact ih child (by simpa only [ff,phase] using good)


/-- The checker contracts are actual true-edge margins of the
same odd board, not a replacement board or a new clock. -/
theorem boxFloor75 {l : ℕ} {a : Bool} {b : P45} :
    localBox75 (cap75 a) (centered75 l b) ↔ floors45 (2*l+1) (uf71 ((l:ℤ)-cap75 a)) b := by
  constructor
  · intro h side
    cases side <;> simp [localBox75,centered75,sub45,sideDist42,uf71] at h ⊢ <;> omega
  · intro h
    have e := h .east
    have w := h .west
    have s := h .south
    have n := h .north
    simp [localBox75,centered75,sub45,sideDist42,uf71] at e w s n ⊢
    omega

#print axioms boxFloor75
#print axioms shortenHeld75
#print axioms checkSound75
end OMA.S_oeis_a225551.SolLower75
