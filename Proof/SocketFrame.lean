import SolRules

namespace OMA.S_oeis_a225551.WindowsSol.SocketFrame
open EdgeBridge (along ray bound bound_ok atk travel near neighbors neighbor_ok)
open KnightRun
abbrev P := ℤ × ℤ

def shift110 (x y : ℤ) (p : P) : P := (x+p.1,y+p.2)
def plus110 (p q : P) : P := (p.1+q.1,p.2+q.2)
def minus110 (p q : P) : P := (p.1-q.1,p.2-q.2)

@[simp] theorem shiftInj110 {x y : ℤ} {p q : P} :
    shift110 x y p=shift110 x y q ↔ p=q := by simp [shift110,Prod.ext_iff]

theorem stepShift110 {x y : ℤ} {p d : P} {k : ℕ} :
    along (shift110 x y p) d k=shift110 x y (along p d k) := by
  simp [along,shift110,add_assoc]

theorem unshift110 (x y : ℤ) (p : P) : ∃ q, p=shift110 x y q :=
  ⟨(p.1-x,p.2-y), by simp [shift110]⟩

theorem rayShift110 {x y : ℤ} {f : P → Prop} {blk : P → Bool} {q s : P}
    (hf : ∀ p, f (shift110 x y p) ↔ blk p=true) :
    ray blk q s=true ↔ Slide f (shift110 x y q) (shift110 x y s) := by
  simp only [ray,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨d,hd,k,_,⟨hk,he⟩,hh⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change shift110 x y s = along (shift110 x y q) d k
      rw [stepShift110,he]
    · intro j hj hjk
      change ¬f (along (shift110 x y q) d j)
      rw [stepShift110,hf]
      rcases hh j hjk with h|h <;> simp_all
  · rintro ⟨d,hd,k,hk,he,hh⟩
    change shift110 x y s = along (shift110 x y q) d k at he
    rw [stepShift110,shiftInj110] at he
    refine ⟨d,hd,k,by have := bound_ok hd he; omega,⟨hk,he⟩,?_⟩
    intro j hjk
    by_cases hj : j=0
    · exact Or.inl hj
    · have h := hh j (by omega) hjk
      change ¬f (along (shift110 x y q) d j) at h
      rw [stepShift110,hf] at h
      exact Or.inr (by simpa using h)

theorem attackShift110 {x y : ℤ} {w q b : P} :
    atk w q b=true ↔ Attacked (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  unfold atk Attacked Reach
  exact rayShift110 (by intro p; simp)

theorem travelShift110 {x y : ℤ} {w q b t : P} :
    travel w b q t=true ↔
      Reach (fun p => p=shift110 x y w ∨ p=shift110 x y b) (shift110 x y q) (shift110 x y t) :=
  rayShift110 (by intro p; simp)

theorem nearShift110 {x y : ℤ} {p q : P} :
    near p q=true ↔ KAdj (shift110 x y p) (shift110 x y q) := by
  simp [near,KAdj,shift110,Prod.ext_iff,abs_le]; omega

def geomWhite110 (w q b u t : P) : Bool :=
  (decide (t=q) && near w u && decide (u≠q ∧ u≠b) && !near u b) ||
  (decide (u=w) && decide (t≠w ∧ t≠b) && travel w b q t)

theorem whiteShift110 {n : ℕ} {x y : ℤ} {w q b u t : P}
    (boardW : OnBoard n (shift110 x y u)) (boardQ : OnBoard n (shift110 x y t))
    (step : geomWhite110 w q b u t=true) :
    WMove n (shift110 x y w) (shift110 x y q) (shift110 x y b) (shift110 x y u) (shift110 x y t) := by
  simp only [geomWhite110,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at step
  simp only [WMove,ne_eq,shiftInj110,←nearShift110,←travelShift110]
  rcases step with ⟨⟨⟨hq,hm⟩,hn⟩,hs⟩|⟨⟨hw,hn⟩,hs⟩
  · exact Or.inl ⟨hq, boardW, hm, hn.1, hn.2, by simp [hs]⟩
  · exact Or.inr ⟨hw,boardQ,hn.1,hn.2,hs⟩

def floors110 (x y : ℤ) (p : P) : Bool := decide (0≤x+p.1 ∧ 0≤y+p.2)
def menu110 (x y : ℤ) (w q b : P) : List P :=
  (neighbors b).filter fun z => floors110 x y z && decide (z≠w) && !near z w &&
    (decide (z=q) || !atk w q z)

theorem blackShift110 {n : ℕ} {x y : ℤ} {w q b z : P}
    (far : x+b.1+1 < (n:ℤ) ∧ y+b.2+1 < n) :
    z ∈ menu110 x y w q b ↔ BMove n (shift110 x y w) (shift110 x y q) (shift110 x y b) (shift110 x y z) := by
  simp only [menu110,List.mem_filter,neighbor_ok,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',BMove,ne_eq,shiftInj110,←nearShift110,←attackShift110]
  constructor
  · rintro ⟨adj,⟨⟨⟨lo,ne⟩,sep⟩,safe⟩⟩
    refine ⟨?_,adj,ne,by simp [sep],safe.imp id (by intro h; simp [h])⟩
    simp only [floors110,decide_eq_true_eq] at lo
    simp only [near,decide_eq_true_eq,abs_le] at adj
    simp only [OnBoard,shift110]
    omega
  · rintro ⟨ob,adj,ne,sep,safe⟩
    refine ⟨adj,⟨⟨⟨?_,ne⟩,by cases h : near z w <;> simp_all⟩,?_⟩⟩
    · simp only [OnBoard,shift110] at ob
      simpa [floors110] using And.intro ob.1 ob.2.2.1
    · exact safe.imp id (by intro h; cases e : atk w q z <;> simp_all)

theorem linkShift110 (x y : ℤ) (d p : P) :
    shift110 (x+d.1) (y+d.2) (minus110 p d)=shift110 x y p := by
  simp [shift110,minus110]

#print axioms whiteShift110
#print axioms blackShift110
#print axioms linkShift110
end OMA.S_oeis_a225551.WindowsSol.SocketFrame
