import L68Basis
import L45Run

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
open private legalOff57 from L57Vane
open private boardFrom45 from L45Rect
open private pos41 from L41Rebate
set_option linter.unnecessarySeqFocus false

def farK68 (w b : P45) : Prop :=
  w.1+3≤b.1 ∨ b.1+3≤w.1 ∨ w.2+3≤b.2 ∨ b.2+3≤w.2

instance (w b : P45) : Decidable (farK68 w b) := by unfold farK68; infer_instance

def dec68 (F : R45) (s : Option Side42) : R45 := fun t =>
  F t-1-(if s=some t then 1 else 0)

theorem widthDown68 {n : ℕ} {F G : R45} (h : width45 n F)
    (red : ∀ s, G s≤F s) : width45 n G := by
  have a := red .west
  have b := red .east
  have c := red .south
  have d := red .north
  unfold width45 at *
  omega

private theorem away68 {w b z : P45} (far : farK68 w b) (a : KAdj (0,0) z) :
    ¬close57 (add45 b z) w := by
  simp [farK68,KAdj,close57,add45,abs_le] at * <;> omega

private theorem adj68 (b : P45) {z : P45} (a : KAdj (0,0) z) :
    KAdj b (add45 b z) := by
  simp [KAdj,add45,Prod.ext_iff,abs_le] at * <;> omega

private theorem keepStatic68 {n k : ℕ} {F : R45} {q w b : P45} {R : List P45}
    (shape : Static61 q R) (on : ∀ p ∈ R, OnBoard n p)
    (cover : ∀ p ∈ R, floors45 n F p) (hb : b∈R) :
    Keep45 n (floors45 n F) q k w b := by
  induction k generalizing w b with
  | zero => exact cover b hb
  | succ k ih =>
    refine ⟨cover b hb,?_⟩
    intro U _ _ gap
    have sep := pos41 (show Apart U b from gap)
    obtain ⟨f,rep,_,hf⟩ := staticStep61 hb shape on (kingFar61 sep.1 sep.2)
    exact ⟨f,rep,Or.inr (ih hf)⟩

theorem playSeatAt68 {n k : ℕ} {G : R45} {w q b : P45} {d : ℤ} {a : Seat68}
    (away : ¬close57 (add45 b a.lead) w) (nonneg : ∀ s, 0≤G s) (v : SeatGood68 (sub45 b q) d a)
    (fit : ∀ z, box68 a.dir d z → floors45 n G (add45 b z)) :
    BMove n w q b (add45 b a.lead) ∧ add45 b a.lead≠q ∧
      Keep45 n (floors45 n G) q k w (add45 b a.lead) := by
  let f := add45 b a.lead
  let R := a.cells.map (add45 b)
  have cover (p : P45) (hp : p∈R) : floors45 n G p := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact fit z (v.2.2.1 z hz)
  have mem : f∈R := List.mem_map.mpr ⟨a.lead,v.2.1,rfl⟩
  have on (p : P45) (hp : p∈R) : OnBoard n p := boardFrom45 nonneg (cover p hp)
  have ray : ¬DefenseLine q f :=
    fun bad => v.2.2.2.1 a.lead v.2.1 ((rayShift61 b q a.lead).mpr bad)
  obtain ⟨r,nq⟩ := legalOff57 (on f mem) (adj68 b v.1) away ray
  exact ⟨r,nq,keepStatic68 (staticShift61 v.2.2.2) on cover mem⟩

private theorem fitSmall68 {n : ℕ} {F : R45} {b z : P45} {a : Side42}
    (front : floors45 n F b) (g : box68 a 2 z) :
    floors45 n (dec68 F (some a)) (add45 b z) := by
  intro u
  have base := front u
  cases a <;> cases u <;> simp [box68,dec68,add45,sideDist42] at g base ⊢ <;> omega

private theorem fitLarge68 {n : ℕ} {F : R45} {b z : P45} {a : Side42}
    (front : floors45 n F b) (extra : F a+2≤sideDist42 n a b)
    (g : box68 a 3 z) :
    floors45 n (dec68 F none) (add45 b z) := by
  intro u
  have base := front u
  cases a <;> cases u <;> simp [box68,dec68,add45,sideDist42] at g base extra ⊢ <;> omega

def Mount68 (n k : ℕ) (G : R45) (w q b : P45) : Prop :=
  ∃ f, BMove n w q b f ∧ (f=q ∨ Keep45 n (floors45 n G) q k w f)

/-- At one real remount either no additional face is charged, or Black
can choose from two different faces. Every chosen option is one legal reply
that preserves all four new floors through arbitrary King moves. -/
theorem farMount68 {n k : ℕ} {F : R45} {w q b : P45}
    (far : farK68 w b) (deep : ∀ s, 2≤F s)
    (room : width45 n F) (front : floors45 n F b) (nq : q≠b) :
    Mount68 n k (dec68 F none) w q b ∨
      ∃ a c, a≠c ∧ Mount68 n k (dec68 F (some a)) w q b ∧
        Mount68 n k (dec68 F (some c)) w q b := by
  by_cases near : farVec68 (sub45 b q)
  · have small (a : Seat68) (shape : SeatGood68 (sub45 b q) 2 a) :
        Mount68 n k (dec68 F (some a.dir)) w q b := by
      obtain ⟨r,_,held⟩ := playSeatAt68 (k:=k) (away68 far shape.1) (by intro s; have g := deep s; unfold dec68; split <;> omega)
        shape (fun _ g => fitSmall68 front g)
      exact ⟨_,r,Or.inr held⟩
    have large (a : Seat68) (shape : SeatGood68 (sub45 b q) 3 a)
        (stock : F a.dir+2≤sideDist42 n a.dir b) : Mount68 n k (dec68 F none) w q b := by
      obtain ⟨r,_,held⟩ := playSeatAt68 (k:=k) (away68 far shape.1) (by intro s; have g := deep s; simp [dec68]; omega)
        shape (fun _ g => fitLarge68 front stock g)
      exact ⟨_,r,Or.inr held⟩
    by_cases ax : axisH68 (sub45 b q)
    · obtain ⟨a,c,sa,sc,ha,hc⟩ := axisSeatsH68 ax
      left
      by_cases opt : F .south+2≤sideDist42 n .south b
      · exact large a ha (by rwa [sa])
      · apply large c hc
        rw [sc]
        have h := room.2
        simp [sideDist42] at opt ⊢
        omega
    · by_cases vx : axisV68 (sub45 b q)
      · obtain ⟨a,c,sa,sc,ha,hc⟩ := axisSeatsV68 vx
        left
        by_cases opt : F .west+2≤sideDist42 n .west b
        · exact large a ha (by rwa [sa])
        · apply large c hc
          rw [sc]
          have h := room.1
          simp [sideDist42] at opt ⊢
          omega
      · obtain ⟨a,c,ne,ha,hc⟩ := regularSeats68 ⟨near,ax,vx⟩
        exact Or.inr ⟨a.dir,c.dir,ne,small a ha,small c hc⟩
  · left
    have adj : KAdj b q := by
      simp [farVec68,sub45,KAdj,abs_le] at near ⊢
      exact ⟨Ne.symm nq,by omega⟩
    have away : ¬close57 q w := by
      simp [farK68,KAdj,close57,abs_le] at far adj ⊢ <;> omega
    have on : OnBoard n q := by
      apply boardFrom45 (F:=dec68 F none) (fun s => by have h := deep s; simp [dec68]; omega)
      intro s
      have a := (abs_le.mp (kingSide42 (n:=n) s adj)).2
      have h := front s
      simp [dec68]
      omega
    refine ⟨q,⟨on,adj,?_,fun h => away h.2,Or.inl rfl⟩,Or.inl rfl⟩
    intro h
    apply away
    simp [h,close57]

theorem closeMount68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (room : width45 n F) (front : floors45 n F b)
    (nq : q≠b) (apart : Apart w b) :
    Mount68 n k (fun s => F s-2) w q b := by
  apply remount45 (fun s => by have h := deep s; omega) (widthDown68 room (fun _ => by simp))
    (fun s => by simpa using front s) nq apart

#print axioms farMount68
#print axioms closeMount68
end OMA.S_oeis_a225551.SolLower68