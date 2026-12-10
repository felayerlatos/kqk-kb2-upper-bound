import NearWestCore
import U112Curtain

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun Shared SolUpper103 SolUpper110 SolUpper112
open EdgeBridge (After neighbor_ok near)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 16000000

/-- This first slide uses the entire true board; it is not a step of
the finite certificate. The king may be further back than row four. -/
theorem slideDownNW {n : ℕ} {x y c h j : ℤ} (x0 : 1≤x) (y0 : 1≤y)
    (gc : 8≤c) (gh : 3≤h) (gj : |j|≤1) (col : x+c<n) (row : y<n) :
    WMove n (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110)
      (shift110 x y (j,h+1)) (shift110 x y (c,-1)) := by
  simp only [abs_le] at gj
  right
  refine ⟨rfl,by simp [OnBoard,shift110];omega,?_,?_,?_⟩
  · simp [shift110,Prod.ext_iff] <;> omega
  · simp [shift110,zero110,Prod.ext_iff] <;> omega
  · refine ⟨(0,-1),by decide,(h+1).toNat,by omega,?_,?_⟩
    · simp [shift110,Prod.ext_iff] <;> omega
    · intro l lo hi
      simp [shift110,zero110,Prod.ext_iff]
      omega

/-- Exact menu including x=1: from there Black is allowed to touch
the genuine file x=0. Radius-based clipping is not used. -/
theorem firstMenuNW {n : ℕ} {x y c h j : ℤ} (x0 : 1≤x) (y0 : 1≤y)
    (gh : 3≤h) (far : 8≤c) (ends : x+1<n ∧ y+1<n) (d : P) :
    BMove n (shift110 x y (j,h+1)) (shift110 x y (c,-1)) (shift110 x y zero110)
      (shift110 x y d) ↔ d∈first112 := by
  rcases d with ⟨f,g⟩
  constructor
  · rintro ⟨ob,adj,_,_,safe⟩
    have nd : shift110 x y (f,g)≠shift110 x y (c,-1) := by
      simp [KAdj,abs_le,zero110,shift110,Prod.ext_iff] at adj ⊢;omega
    have go : g≠-1 := by
      intro hg
      have ray : DefenseLine (shift110 x y (c,-1)) (shift110 x y (f,g)) := by
        simp [DefenseLine,shift110,hg]
      have attack := defense_attack_box (wk:=shift110 x y (j,h+1)) ray nd
        (Or.inr (by simp [shift110,hg];omega))
      exact (safe.resolve_left nd) attack
    simp [first112,Prod.ext_iff]
    simp [KAdj,abs_le,shift110,zero110,Prod.ext_iff] at adj
    omega
  · intro md
    have h' : -1≤f ∧ f≤1 ∧ 0≤g ∧ g≤1 ∧ (f≠0 ∨ g≠0) := by
      simp [first112,Prod.ext_iff] at md
      omega
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [OnBoard,shift110];omega
    · simp [KAdj,shift110,zero110,Prod.ext_iff,abs_le];omega
    · simp [shift110,Prod.ext_iff] <;> omega
    · simp [KAdj,shift110,Prod.ext_iff,abs_le];omega
    · apply centre_not_attacked
      simp [DefenseLine,shift110];omega

theorem firstBoundsNW {d : P} (m : d∈first112) :
    -1≤d.1 ∧ d.1≤1 ∧ 0≤d.2 ∧ d.2≤1 := by
  rcases d with ⟨f,g⟩
  simp [first112,Prod.ext_iff] at m
  simp
  omega

theorem slideAcrossNW {n : ℕ} {x y c h j : ℤ} (x0 : 1≤x) (y0 : 1≤y)
    (gh : 3≤h) (far : 8≤c) (col : x+c<n) (row : y<n)
    {d : P} (allowed : d∈first112) :
    WMove n (shift110 x y (j,h+1)) (shift110 x y (c,-1)) (shift110 x y d)
      (shift110 x y (j,h+1)) (shift110 x y (settle112 d)) := by
  rcases d with ⟨f,g⟩
  have h' := firstBoundsNW allowed
  simp only [Prod.fst,Prod.snd] at h'
  right
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [OnBoard,shift110,settle112];omega
  · simp [shift110,settle112,Prod.ext_iff] <;> omega
  · simp [shift110,settle112,Prod.ext_iff] <;> omega
  · refine ⟨(-1,0),by decide,(c-(f+2-g)).toNat,by omega,?_,?_⟩
    · simp [shift110,settle112,Prod.ext_iff] <;> omega
    · intro l lh hl
      simp [shift110,Prod.ext_iff]
      omega

abbrev EntryIndexNW := ℤ → ℤ → ℤ → P → P → ℕ

def secondMenuNW (x h j : ℤ) (d : P) : List P :=
  menu110 x 1 (j,h+1) (settle112 d) d

def dockOKNW (T : Read110) (N idx : ℕ) (x h j : ℤ) (d f : P) : Prop :=
  idx<N ∧ f≠settle112 d ∧
  ((T idx).x:ℤ)=x+f.1 ∧
  (T idx).w=minus110 (j,h+1) f ∧
  (T idx).q=minus110 (settle112 d) f ∧
  ((T idx).rank:ℤ)≤2*x+5

instance (T : Read110) (N idx : ℕ) (x h j : ℤ) (d f : P) :
    Decidable (dockOKNW T N idx x h j d f) := by unfold dockOKNW;infer_instance

def entryCheckNW (T : Read110) (N : ℕ) (lookup : EntryIndexNW) (x h j : ℤ) : Bool :=
  first112.all fun d =>
    let xs := secondMenuNW x h j d
    (!xs.isEmpty) && xs.all (fun f => decide (dockOKNW T N (lookup x h j d f) x h j d f))

theorem secondBoundsNW {x h j : ℤ} {d f : P} (a : d∈first112)
    (m : f∈secondMenuNW x h j d) : -1≤f.2 ∧ f.2≤2 := by
  have child := (List.mem_filter.mp m).1
  have close := neighbor_ok.mp child
  simp only [near,decide_eq_true_eq,abs_le] at close
  have z := firstBoundsNW a
  omega

/-- One white move down and one white move across. The ensuing
all-replies certificate is sound at every sufficiently padded height.
The claimed bound is 2*x+7 from before either queen move. -/
theorem cutSoundNW (T : Read110) (N : ℕ)
    (pack : ∀ j<N, tailCheckNW T N j=true) (lookup : EntryIndexNW)
    {n : ℕ} {x y c h j : ℤ}
    (large : 21≤n) (x0 : 1≤x) (far : 8≤c) (gh : 3≤h) (gj : |j|≤1)
    (col : x+c<n) (low : 2*x+13≤y) (high : y+2*x+14<n)
    (checked : entryCheckNW T N lookup x h j=true) :
    Win n (2*x+7).toNat (shift110 x y (j,h+1)) (shift110 x y (c,h))
      (shift110 x y zero110) := by
  let k := (2*x+5).toNat
  have kt : (k:ℤ)=2*x+5 := by dsimp [k];omega
  have clk : (2*x+7).toNat=k+1+1 := by omega
  have menu1 (d : P) := firstMenuNW (n:=n) (x:=x) (y:=y) (c:=c) (h:=h) (j:=j)
    x0 (by omega) gh far (by omega) d
  rw [clk]
  refine ⟨_,_,slideDownNW x0 (by omega) far gh gj col (by omega),?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),(menu1 (-1,0)).2 (by decide)⟩
  · intro d0 dm
    obtain ⟨d,rfl⟩ := unshift110 x y d0
    have d0 := (menu1 d).1 dm
    have db := firstBoundsNW d0
    have not_capture : d≠(c,-1) := by
      intro same
      rw [same] at db
      simp only [Prod.fst,Prod.snd] at db
      omega
    refine ⟨fun eq=>not_capture (shiftInj110.mp eq),?_⟩
    have menu2 (f : P) : f∈secondMenuNW x h j d ↔
        BMove n (shift110 x y (j,h+1)) (shift110 x y (settle112 d))
          (shift110 x y d) (shift110 x y f) :=
      verticalMenu (by omega) (by omega) (by omega)
    have guard := List.all_eq_true.mp checked d d0
    simp only [Bool.and_eq_true] at guard
    obtain ⟨live,children⟩ := guard
    refine ⟨_,_,slideAcrossNW x0 (by omega) gh far col (by omega) d0,?_,?_⟩
    · obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
      exact Or.inr ⟨shift110 x y u,(menu2 u).1 mem⟩
    · intro f0 fm
      obtain ⟨f,rfl⟩ := unshift110 x y f0
      have f0 := (menu2 f).2 fm
      have fb := secondBoundsNW d0 f0
      let i := lookup x h j d f
      have a : dockOKNW T N i x h j d f :=
        of_decide_eq_true (List.all_eq_true.mp children f f0)
      obtain ⟨idx,nc,xx,ww,qq,bill⟩ := a
      refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
      have w := tailSoundNW T N pack n large (T i).rank (y:=y+f.2)
        idx rfl (by omega) (by omega)
      rw [xx,ww,qq,linkShift110,linkShift110] at w
      have B : (x+f.1,y+f.2)=shift110 x y f := rfl
      rw [B] at w
      exact liftBudget w (by omega)

#print axioms cutSoundNW
end OMA.S_oeis_a225551.NearWestTrial
