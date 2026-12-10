import L48Tile

namespace OMA.S_oeis_a225551.SolLower48
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower46 SolLower47
open private addFan47 addHop47 reverseHop47 from L47Fan
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def Clear48 (n : ℕ) (v : View46) (w b : P45) : Prop :=
   3≤|(view46 n v b).1-(view46 n v w).1| ∨
   4≤|(view46 n v b).2-(view46 n v w).2|

private def apartAt48 (n : ℕ) (v : View46) (w b : P45) : Prop :=
   2≤|(view46 n v b).1-(view46 n v w).1| ∨
   2≤|(view46 n v b).2-(view46 n v w).2|

private theorem reply48 {n : ℕ} {v : View46} {w q b f : P45}
    (board : OnBoard n f) (hop : KAdj b f) (safe : f=q ∨ ¬Attacked w q f)
    (far : apartAt48 n v w f) : BMove n w q b f := by
  refine ⟨board,hop,?_,?_,safe⟩
  · intro e
    simp [apartAt48,e] at far
  · intro a
    have z := (viewAdj46 n v f w).2 a
    rcases far with x|y
    · have q := z.2.1
      omega
    · have q := z.2.2
      omega

private theorem clearBox48 {n : ℕ} {v : View46} {w b f : P45}
    (far : Clear48 n v w b)
    (dx : |(view46 n v f).1-(view46 n v b).1|≤1)
    (dy : |(view46 n v f).2-(view46 n v b).2|≤2) : apartAt48 n v w f := by
  unfold apartAt48
  rcases far with x|y
  · left
    by_contra! h
    have p := abs_le.mp dx
    have q := abs_le.mp (by omega : |(view46 n v f).1-(view46 n v w).1|≤1)
    have z : |(view46 n v b).1-(view46 n v w).1|≤2 := abs_le.mpr (by omega)
    omega
  · right
    by_contra! h
    have p := abs_le.mp dy
    have q := abs_le.mp (by omega : |(view46 n v f).2-(view46 n v w).2|≤1)
    have z : |(view46 n v b).2-(view46 n v w).2|≤3 := abs_le.mpr (by omega)
    omega

def TileRoom48 (n : ℕ) (v : View46) (b : P45) : Prop :=
   1≤(view46 n v b).1 ∧ 2≤(view46 n v b).2 ∧ (view46 n v b).2+2<(n:ℤ)

structure Vertical48 (n : ℕ) (v : View46) (m : ℤ) (q b f : P45) : Prop where
  onB : OnBoard n b
  onF : OnBoard n f
  edgeB : m≤sideDist42 n (target46 v) b
  edgeF : m≤sideDist42 n (target46 v) f
  col : (view46 n v b).1=(view46 n v f).1
  hop : KAdj b f
  freeB : ¬DefenseLine q b
  freeF : ¬DefenseLine q f

def Park48 (n : ℕ) (v : View46) (m : ℤ) (q b : P45) : Prop :=
    ∃ f, Vertical48 n v m q b f

private theorem verticalSwap48 {n : ℕ} {v : View46} {m : ℤ} {q b f : P45}
    (h : Vertical48 n v m q b f) : Vertical48 n v m q f b :=
    ⟨h.onF,h.onB,h.edgeF,h.edgeB,h.col.symm,reverseHop47 h.hop,h.freeF,h.freeB⟩

/-- On a Queen turn one paid layer buys another two-seat vertical
park. No assumption on the old Queen ray or on her direction of
travel. Only the specified exceptional landing can move the King
toward the sole live face in this construction. -/
theorem retile48 {n : ℕ} {v : View46} {w q b : P45} {m : ℤ}
    (m1 : 1≤m) (stock : m≤sideDist42 n (target46 v) b)
    (room : TileRoom48 n v b) (far : Clear48 n v w b) (onQ : OnBoard n q) (ne : q≠b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Park48 n v (m-1) q f ∧
      (sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f ∨
        sub45 (view46 n v b) (view46 n v q)=(-2,0))) := by
  by_cases near : KAdj q b
  · have hd := (viewAdj46 n v q b).2 near
    have sa : apartAt48 n v w q :=
      clearBox48 far hd.2.1 (by have a := hd.2.2; omega)
    exact ⟨q,reply48 onQ (reverseHop47 near) (Or.inl rfl) sa,Or.inl rfl⟩
  let o := view46 n v b
  let Q := sub45 o (view46 n v q)
  let real : P45→P45 := fun t=>put46 n v (add45 o t)
  have atQ : add45 o Q=view46 n v q := by simp [o,Q,add45,sub45,Prod.ext_iff]
  have old : add45 o (0,0)=view46 n v b := by simp [o,add45,Prod.ext_iff]
  have showAt (t : P45) : view46 n v (real t)=add45 o t := viewPut46 n v _
  have neq : Q≠(0,0) := by
    intro e
    have z := congrArg (add45 o) e
    rw [atQ,old] at z
    exact ne (by simpa only [putView46] using congrArg (put46 n v) z)
  have outside : ¬KAdj Q (0,0) := by
    intro h
    have z := (addHop47 o Q (0,0)).2 h
    rw [atQ,old] at z
    exact near ((viewAdj46 n v q b).1 z)
  obtain ⟨f,g,p,bill⟩ := lateralTile48 neq outside
  have t := abs_le.mp p.first.2.1
  have fx : -1≤f.1 ∧ f.1≤1 := by omega
  have fy := abs_le.mp p.first.2.2
  have gx : -1≤g.1 ∧ g.1≤1 := by have eq := p.same; omega
  have bw := viewTarget46 n v b
  have fit (z : P45) (x : -1≤z.1 ∧ z.1≤1) (y : -2≤z.2 ∧ z.2≤2) :
      OnBoard n (real z) ∧ m-1≤sideDist42 n (target46 v) (real z) ∧ apartAt48 n v w (real z) := by
    have zh := viewTarget46 n v (real z)
    have ⟨roomX,roomY,roomR⟩ := room
    rw [showAt] at zh
    refine ⟨(viewBoard46 n v (real z)).1 ?_,?_,clearBox48 far ?_ ?_⟩
    · rw [showAt]
      simp [shift46,OnBoard,add45,o]
      omega
    · simp [add45,o] at zh
      omega
    · rw [showAt]
      simp [add45,o]
      exact abs_le.mpr x
    · rw [showAt]
      simp [add45,o]
      exact abs_le.mpr y
  have free (z : P45) (away : ¬DefenseLine Q z) : ¬DefenseLine q (real z) := by
    intro d
    have h := (viewLine46 n v q (real z)).2 d
    rw [showAt,←atQ] at h
    exact away ((addFan47 o Q z).1 h)
  have first : KAdj b (real f) := by
    apply (viewAdj46 n v b (real f)).1
    rw [showAt,←old]
    exact (addHop47 _ _ _).2 p.first
  have fa := fit f fx (by omega)
  have ga := fit g gx p.band
  have fs := free f p.freeF
  have gs := free g p.freeG
  have both : KAdj (real f) (real g) := by
    apply (viewAdj46 n v (real f) (real g)).1
    rw [showAt,showAt]
    exact (addHop47 _ _ _).2 p.pair
  refine ⟨real f,reply48 fa.1 first (Or.inr (centre_not_attacked fs)) fa.2.2,
    Or.inr ⟨⟨real g,fa.1,ga.1,fa.2.1,ga.2.1,?_,both,fs,gs⟩,?_⟩⟩
  · rw [showAt,showAt]
    simp [add45,p.same]
  · rcases bill with z|z
    · left
      have h := viewTarget46 n v (real f)
      rw [showAt] at h
      simp [add45,o] at h
      omega
    · exact Or.inr z

/-- At a King turn the existing partner trades only a rank, not a
file. The matched count is exactly zero, even if the White king
advanced toward the face. -/
theorem parkKing48 {n : ℕ} {v : View46} {m : ℤ} {w U q b : P45}
    (p : Park48 n v m q b)
    (clear : 2≤|(view46 n v b).1-(view46 n v U).1| ∨
       3≤|(view46 n v b).2-(view46 n v U).2|) :
    ∃ f, BMove n U q b f ∧ Park48 n v m q f ∧
      jointStep47 n (target46 v) w U b f=0 := by
  obtain ⟨f,p⟩ := p
  have g : apartAt48 n v U f := by
    rcases clear with x|y
    · left
      simpa only [p.col] using x
    · right
      by_contra! h
      have m := (viewAdj46 n v b f).2 p.hop
      have z := abs_le.mp m.2.2
      have yd := abs_le.mp (by omega : |(view46 n v f).2-(view46 n v U).2|≤1)
      have bad : |(view46 n v b).2-(view46 n v U).2|≤2 := abs_le.mpr (by omega)
      omega
  have eq : sideDist42 n (target46 v) b=sideDist42 n (target46 v) f := by
    rw [←viewTarget46,←viewTarget46,p.col]
  exact ⟨f,reply48 p.onF p.hop (Or.inr (centre_not_attacked p.freeF)) g,
    ⟨b,verticalSwap48 p⟩,by unfold jointStep47; split <;> omega⟩

#print axioms retile48
#print axioms parkKing48
end OMA.S_oeis_a225551.SolLower48
