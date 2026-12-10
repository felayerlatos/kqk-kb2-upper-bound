import SkewImports
namespace OMA.S_oeis_a225551.Skew
open KnightRun

/-- After pushing the queen west one file the old black king is immediately
diagonal to it. Protection is essential because capture is a real black move. -/
theorem protected_replies {n : ℕ} {w : Sq} {c r x y : ℤ}
    (back : rear w c r) (guard : KAdj (c,r) w) :
    BMove n w (c,r) (c-1,r-1) (x,y) ↔ OnBoard n (x,y) ∧
    ((x=c-2 ∧ y=r-1) ∨ (x=c-1 ∧ y=r-2)) := by
  constructor
  · rintro ⟨on,st,_,wk,safe⟩
    have cap : (x,y)≠(c,r) := fun e => wk (e.symm ▸ guard)
    have miss := safe.resolve_left cap
    simp [KAdj,Prod.ext_iff,abs_le] at st
    have fx : x≠c := by
      rintro rfl; exact miss (southFile back (by simp [Prod.ext_iff] at cap;omega))
    have fy : y≠r := by
      rintro rfl
      apply miss
      refine ⟨(-1,0),by decide,(c-x).toNat,by omega,?_,?_⟩
      · simp [Prod.ext_iff]; omega
      · intro j hj _; unfold rear at back; simp [Prod.ext_iff];omega
    have dg : c-x≠r-y := fun he => miss (southDiag back (by omega) he)
    exact ⟨on,by omega⟩
  · rintro ⟨on,h⟩
    have hr := back
    unfold rear at hr
    refine ⟨on,by simp [KAdj,Prod.ext_iff,abs_le];omega,by simp [Prod.ext_iff];omega,
      by simp [KAdj,Prod.ext_iff,abs_le];omega,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

/-- When the black king starts to the right, horizontal pursuit at rank 3 is
charged to the remaining distance to the end U of the actual live interval. -/
private theorem right_chase {n : ℕ} (U : ℕ) (hv : 3 ≤ (U:ℤ)+2 ∧ (U:ℤ)+2 < n)
    (d i : ℕ) (span : i+d=U) (b : ℤ) (hb : 0 ≤ b ∧ b ≤ U) (right : (i:ℤ) ≤ b) :
    Win n (d+2) ((i:ℤ),3) ((U:ℤ)+2,1) (b,0) := by
  induction d generalizing i b with
  | zero =>
    apply Rail.rail_win_two (by omega) (Or.inl (by omega)) (k:=b) (by omega)
      (by simp [abs_le];omega) (railLive hv (by omega))
    intro f hf;have := hf.2.2.1;simp [abs_le];omega
  | succ d ih =>
    by_cases close : b ≤ (i:ℤ)+1
    · apply liftBudget (k:=2) _ (by omega)
      apply Rail.rail_win_two (by omega) (Or.inl (by omega)) (k:=b) (by omega)
        (by simp [abs_le];omega) (railLive hv (by omega))
      intro f hf;have := hf.2.2.1;simp [abs_le];omega
    · have leg : WMove n ((i:ℤ),3) ((U:ℤ)+2,1) (b,0) (((i+1:ℕ):ℤ),3) ((U:ℤ)+2,1) := by
        left; refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le]; omega
      have spec := fun x y => Rail.rail_replies n ((i+1:ℕ):ℤ) ((U:ℤ)+2) b x y
        (r:=3) (Or.inl (by omega)) (by omega) (by decide)
      obtain ⟨g,hg⟩ := railLive hv (b:=b) (by omega)
      refine ⟨_,_,leg,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
      rintro ⟨f,y⟩ m
      obtain ⟨rfl,hf⟩ := (spec _ _).1 m
      have land := railLeft (b:=b) (v:=(U:ℤ)+2) (by omega) hf
      exact ⟨by simp,ih (i+1) (by omega) f (by omega) (by have := hf.2.2.1;omega)⟩

private theorem inside_rail {n : ℕ} (i U t : ℕ) (inside : i ≤ U)
    (hv : 3 ≤ (U:ℤ)+2 ∧ (U:ℤ)+2 < n) (high : (t:ℤ)+3 < n)
    (b : ℤ) (hb : 0 ≤ b ∧ b ≤ U) :
    Win n (t+U+2) ((i:ℤ),(t:ℤ)+3) ((U:ℤ)+2,1) (b,0) := by
  induction t generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    by_cases hi : b ≤ i
    · exact liftBudget (chase hv i (by omega) b (by omega) hi) (by omega)
    · exact liftBudget (right_chase U hv (U-i) i (by omega) b hb (by omega)) (by omega)
  | succ t ih =>
    let y : ℤ := (t:ℤ)+3
    have leg : WMove n ((i:ℤ),(t.succ:ℤ)+3) ((U:ℤ)+2,1) (b,0) ((i:ℤ),y) ((U:ℤ)+2,1) := by
      left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [y,OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have spec := fun x z => Rail.rail_replies n (i:ℤ) ((U:ℤ)+2) b x z (r:=y)
      (Or.inl (by omega)) (by omega) (by dsimp [y];omega)
    obtain ⟨g,hg⟩ := railLive hv (b:=b) (by omega)
    rw [Nat.succ_add]
    refine ⟨_,_,leg,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
    rintro ⟨f,z⟩ m
    obtain ⟨rfl,hf⟩ := (spec _ _).1 m
    have land := railLeft (b:=b) (v:=(U:ℤ)+2) (by omega) hf
    exact ⟨by simp,ih (by omega) f (by omega)⟩

private theorem narrow {n : ℕ} (hn : 3 < n) (d i t : ℕ) (hi : i < n) (hy : (t:ℤ)+3 < n)
    (fund : max (i-1) t ≤ d) (b : ℤ) (hb : 0 ≤ b ∧ b ≤ 1) :
    Win n (d+2) ((i:ℤ),(t:ℤ)+3) (3,1) (b,0) := by
  induction d generalizing i t b with
  | zero =>
    have ht : t=0 := by omega
    subst t
    simp only [Nat.cast_zero,zero_add]
    apply Rail.rail_win_two (by omega) (Or.inl (by omega)) (k:=b) (by omega)
      (by simp [abs_le];omega) (railLive (by omega) (by omega))
    intro f hf;have := hf.2.2.1;simp [abs_le];omega
  | succ d ih =>
    by_cases ready : i ≤ 1 ∧ t=0
    · obtain ⟨_,rfl⟩ := ready
      simp only [Nat.cast_zero,zero_add]
      apply liftBudget (k:=2) _ (by omega)
      apply Rail.rail_win_two (by omega) (Or.inl (by omega)) (k:=b) (by omega)
        (by simp [abs_le];omega) (railLive (by omega) (by omega))
      intro f hf;have := hf.2.2.1;simp [abs_le];omega
    · let I := if i ≤ 1 then i else i-1
      let T := t-1
      have facts : I < n ∧ ((T:ℤ)+3) < n ∧ max (I-1) T ≤ d ∧
          (I≠i ∨ T≠t) ∧ I ≤ i ∧ i ≤ I+1 ∧ T ≤ t ∧ t ≤ T+1 := by
        dsimp [I,T];split_ifs <;> omega
      have leg : WMove n ((i:ℤ),(t:ℤ)+3) (3,1) (b,0) ((I:ℤ),(T:ℤ)+3) (3,1) := by
        left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
      have spec := fun x y => Rail.rail_replies n (I:ℤ) 3 b x y (r:=(T:ℤ)+3)
        (Or.inl (by omega)) (by omega) (by omega)
      obtain ⟨g,hg⟩ := railLive (n:=n) (v:=3) (b:=b) (by omega) (by omega)
      refine ⟨_,_,leg,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
      rintro ⟨f,y⟩ m
      obtain ⟨rfl,hf⟩ := (spec _ _).1 m
      have land := railLeft (v:=3) (by omega : b+2 ≤ 3) hf
      exact ⟨by simp,ih I T (by omega) (by omega) (by omega) f (by omega)⟩

def sealCost (i t U : ℕ) := if U=1 then max (i-1) t+3 else max (max t i) (t+U)+3

/-- This bound applies only after proving a legal seal onto the actual second rank.
The endpoint U is the last black file of its non-singleton rail. -/
theorem edge {n : ℕ} (i t U : ℕ) (b : ℤ) (old : Sq) (hi : i < n) (high : (t:ℤ)+3 < n)
    (hv : 3 ≤ (U:ℤ)+2 ∧ (U:ℤ)+2 < n) (hb : 0 ≤ b ∧ b ≤ U)
    (place : WMove n ((i:ℤ),(t:ℤ)+3) old (b,0) ((i:ℤ),(t:ℤ)+3) ((U:ℤ)+2,1)) :
    Win n (sealCost i t U) ((i:ℤ),(t:ℤ)+3) old (b,0) := by
  have spec := fun x y => Rail.rail_replies n (i:ℤ) ((U:ℤ)+2) b x y (r:=(t:ℤ)+3)
    (Or.inl (by omega)) (by omega) (by omega)
  obtain ⟨g,hg⟩ := railLive hv (b:=b) (by omega)
  unfold sealCost
  split_ifs with thin
  · subst U
    refine ⟨_,_,place,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
    rintro ⟨f,y⟩ m
    obtain ⟨rfl,hf⟩ := (spec _ _).1 m
    have land := railLeft (v:=3) (by omega : b+2 ≤ 3) hf
    exact ⟨by simp,narrow (by omega) _ i t hi high (by omega) f (by omega)⟩
  refine ⟨_,_,place,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
  rintro ⟨f,y⟩ m
  obtain ⟨rfl,hf⟩ := (spec _ _).1 m
  have land := railLeft (b:=b) (v:=(U:ℤ)+2) (by omega) hf
  refine ⟨by simp,?_⟩
  by_cases ins : i ≤ U
  · exact liftBudget (inside_rail i U t ins hv high f (by omega)) (by omega)
  · exact liftBudget (paidFollow hv t i hi high f land (by omega)) (by omega)

private theorem sealEdge {n i j u h : ℕ} {b : ℤ} (hi : i < n) (hj : 3 ≤ j ∧ j < n)
    (height : h=2 ∨ h=3) (room : u+h-1 < n) (endpt : 3 ≤ u+h-1)
    (hb : 0 ≤ b ∧ b ≤ (u:ℤ)+h-3) :
    Win n (sealCost i (j-3) (u+h-3)) ((i:ℤ),(j:ℤ)) ((u:ℤ),(h:ℤ)) (b,0) := by
  let U := u+h-3
  let t := j-3
  have hu : (U:ℤ)+2=(u:ℤ)+h-1 := by dsimp [U];omega
  have ht : (t:ℤ)+3=(j:ℤ) := by dsimp [t];omega
  have leg : WMove n ((i:ℤ),(j:ℤ)) ((u:ℤ),(h:ℤ)) (b,0) ((i:ℤ),(j:ℤ)) ((U:ℤ)+2,1) := by
    right; refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,?_⟩
    rcases height with rfl|rfl
    · exact ⟨(1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l hl hl';omega⟩
    · refine ⟨(1,-1),by decide,2,by decide,by simp [Prod.ext_iff];omega,?_⟩
      intro l hl hl';have : l=1 := by omega
      subst l;simp [Prod.ext_iff];omega
  have H := edge (n:=n) i t U b ((u:ℤ),(h:ℤ)) hi (by omega) (by omega)
    (by omega) (by simpa [ht] using leg)
  simpa [ht] using H

abbrev king (i j : ℕ) : Sq := ((i:ℤ),(j:ℤ))
def clock (i j c r : ℕ) := min i j + c + r
def skew (i j : ℕ) : Prop := i ≤ j+2 ∧ j ≤ i+2

/-- A paid real keeper step. Either coordinate may change direction, provided
the smaller one decreases and the destination keeps the two local rays clear. -/
def Keeper (i j c r I J : ℕ) : Prop :=
  skew I J ∧ 3 ≤ min I J ∧ min I J < min i j ∧ KAdj (king i j) (king I J) ∧ (c < I ∨ r < J)

/-- Only queen moves following outward flight may start with the king on the
queen's rank. They remove that coincidence immediately, before Black replies. -/
def Stage (n L i j c r : ℕ) (b : Sq) : Prop :=
  (2 ≤ c ∧ 2 ≤ r ∧ c+r ≤ L ∧ (c < i ∨ r < j) ∧ b=((c:ℤ)-2,(r:ℤ)-1)) ∨
  (1 ≤ c ∧ 3 ≤ r ∧ c+r ≤ L+1 ∧ (c < i ∨ r ≤ j) ∧ OnBoard n b ∧
    (b.1=(c:ℤ)-1 ∨ b.1=(c:ℤ)-2) ∧ b.2=(r:ℤ)-3)

/-- An outstanding contact has neither the paid diagonal king move nor a
protected westward queen push. The king coordinate order is part of the state. -/
def Hard (n L : ℕ) : Prop :=
  ∀ i j c r : ℕ, skew i j → 3 ≤ min i j → i < n → j < n → c+2 < n → r+2 < n →
    3 ≤ c → 2 ≤ r → c+r ≤ L → (c < i ∨ r < j) →
    ¬(∃ I J, I < n ∧ J < n ∧ Keeper i j c r I J) → ¬KAdj ((c:ℤ)-1,(r:ℤ)) (king i j) →
    Win n (clock i j c r) (king i j) (king c r) ((c:ℤ)-2,(r:ℤ)-1)

theorem iterate {n L : ℕ} (finish : Hard n L) (k i j c r : ℕ) (b : Sq)
    (off : skew i j) (height : 3 ≤ min i j) (wi : i < n) (wj : j < n)
    (qc : c+2 < n) (qr : r+2 < n) (fund : clock i j c r ≤ k) (stage : Stage n L i j c r b) :
    Win n k (king i j) (king c r) b := by
  unfold clock at fund
  induction k generalizing i j c r b with
  | zero => omega
  | succ k ih =>
    have normal (I J C R : ℕ) (u v : Sq) (sk : skew I J) (ht : 3 ≤ min I J)
        (hi : I < n) (hj : J < n) (hc : C+2 < n) (hr : R+2 < n) (pc : 1 ≤ C) (pr : 3 ≤ R)
        (sum : C+R ≤ L) (back : C < I ∨ R < J) (paid : min I J+C+R ≤ k)
        (leg : WMove n u v ((C:ℤ)-1,(R:ℤ)-2) (king I J) (king C R)) :
        Win n (k+1) u v ((C:ℤ)-1,(R:ℤ)-2) := by
      have rear0 : rear (king I J) C R := by change (C:ℤ) < I ∨ (R:ℤ) < J;omega
      have spec := fun x y => @replies n (king I J) C R x y rear0
      have board : OnBoard n ((C:ℤ)-1,(R:ℤ)-3) := by simp [OnBoard];omega
      refine ⟨_,_,leg,Or.inr ⟨_,(spec _ _).2 ⟨board,Or.inr ⟨Or.inl rfl,rfl⟩⟩⟩,?_⟩
      rintro ⟨x,y⟩ move
      obtain ⟨on,t|f⟩ := (spec _ _).1 move
      · obtain ⟨rfl,rfl⟩ := t
        refine ⟨by simp [king],ih I J C R _ sk ht hi hj hc hr paid (Or.inl ?_)⟩
        exact ⟨by simp [OnBoard] at on;omega,by omega,sum,back,rfl⟩
      · obtain ⟨side,rfl⟩ := f
        refine ⟨by simp [king],ih I J C R _ sk ht hi hj hc hr paid (Or.inr ?_)⟩
        exact ⟨pc,pr,by omega,by omega,on,side,rfl⟩
    rcases stage with ⟨hc,hr,sum,back,rfl⟩ | ⟨hc,hr,sum,back,board,side,hy⟩
    · by_cases rim : c=2
      · subst c
        have H := sealEdge (n:=n) (i:=j) (j:=i) (u:=r) (h:=2) (b:=(r:ℤ)-1)
          wj (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
        apply liftBudget (swapWin H)
        unfold skew at off;unfold sealCost;split_ifs <;> omega
      · by_cases march : ∃ I J, I < n ∧ J < n ∧ Keeper i j c r I J
        · obtain ⟨I,J,hi,hj,sk,ht,dec,adj,behind⟩ := march
          have leg : WMove n (king j i) (king r c) ((r:ℤ)-1,(c:ℤ)-2) (king J I) (king r c) := by
            left; refine ⟨rfl,by simp [OnBoard];omega,?_,?_,?_,?_⟩
            · simp [king,KAdj,Prod.ext_iff,abs_le] at adj ⊢;omega
            · simp [king,Prod.ext_iff];omega
            · simp [king,Prod.ext_iff];omega
            · simp [king,KAdj,Prod.ext_iff,abs_le];omega
          have H := normal J I r c (king j i) (king r c) (by unfold skew at sk ⊢;omega)
            (by omega) hj hi qr qc (by omega) (by omega) (by omega) (by omega) (by omega) leg
          exact swapWin H
        · by_cases guard : KAdj ((c:ℤ)-1,(r:ℤ)) (king i j)
          · let C := c-1
            have cc : (C:ℤ)=(c:ℤ)-1 := by dsimp [C];omega
            have back' : rear (king i j) C r := by change (C:ℤ) < i ∨ (r:ℤ) < j;omega
            have gd : KAdj ((C:ℤ),(r:ℤ)) (king i j) := by simpa [cc] using guard
            have leg : WMove n (king i j) (king c r) ((c:ℤ)-2,(r:ℤ)-1) (king i j) (king C r) := by
              right;refine ⟨rfl,by simp [OnBoard];omega,by simp [king,Prod.ext_iff];omega,by simp [king];omega,?_⟩
              exact ⟨(-1,0),by decide,1,by decide,by simp [king,Prod.ext_iff,cc];omega,by intro l hl hl';omega⟩
            have spec := fun x y => @protected_replies n (king i j) C r x y back' gd
            have same : (C:ℤ)-1=(c:ℤ)-2 := by omega
            have live : OnBoard n ((C:ℤ)-2,(r:ℤ)-1) := by simp [OnBoard];omega
            rw [← same] at leg ⊢
            refine ⟨_,_,leg,Or.inr ⟨_,(spec _ _).2 ⟨live,Or.inl ⟨rfl,rfl⟩⟩⟩,?_⟩
            rintro ⟨x,y⟩ move
            obtain ⟨_,h|h⟩ := (spec _ _).1 move
            · obtain ⟨rfl,rfl⟩ := h
              refine ⟨by simp [king],ih i j C r _ off height wi wj (by omega) qr (by omega) (Or.inl ?_)⟩
              exact ⟨by omega,hr,by omega,by omega,rfl⟩
            · obtain ⟨rfl,rfl⟩ := h
              have H := ih j i r C (((r:ℤ)-2,(C:ℤ)-1)) (by unfold skew at off ⊢;omega) (by omega)
                wj wi qr (by omega) (by omega) (Or.inl ⟨hr,by omega,by omega,by omega,rfl⟩)
              exact ⟨by simp [king],swapWin H⟩
          · exact liftBudget (finish i j c r off height wi wj qc qr (by omega) hr sum back march guard) fund
    · rcases b with ⟨x,y⟩
      change y=_ at hy
      change x=_ ∨ x=_ at side
      subst y
      by_cases rim : r=3
      · subst r
        have H := sealEdge (n:=n) (i:=i) (j:=j) (u:=c) (h:=3) (b:=x)
          wi (by omega) (Or.inr rfl) (by omega) (by omega) (by simp [OnBoard] at board;omega)
        apply liftBudget H
        unfold skew at off;unfold sealCost;split_ifs <;> omega
      · let C := (x+1).toNat
        let R := r-1
        have cx : (C:ℤ)=x+1 := by dsimp [C];simp [OnBoard] at board;omega
        have ry : (R:ℤ)=(r:ℤ)-1 := by dsimp [R];omega
        have leg : WMove n (king i j) (king c r) (x,(r:ℤ)-3) (king i j) (king C R) := by
          right; refine ⟨rfl,by simp [OnBoard];omega,by simp [king,Prod.ext_iff];omega,
            by simp [king,Prod.ext_iff];omega,?_⟩
          rcases side with H|H
          · exact ⟨(0,-1),by decide,1,by decide,by simp [king,Prod.ext_iff,cx,ry];omega,by intro l hl hl';omega⟩
          · exact ⟨(-1,-1),by decide,1,by decide,by simp [king,Prod.ext_iff,cx,ry];omega,by intro l hl hl';omega⟩
        have H := normal i j C R (king i j) (king c r) off height wi wj (by omega) (by omega)
          (by simp [OnBoard] at board;omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [cx,ry,sub_sub] using leg)
        convert H using 1; simp [cx,ry];omega

/-- Each of the four square_gate leaves is an outward node, with exactly its
remaining white budget. Every eventual hard handoff has a smaller queen sum. -/
theorem four_exits {n s : ℕ} (hs : 4 ≤ s) (room : s+2 < n) (done : Hard n (2*s-1)) :
    Win n (3*s+1) (king (s+1) (s+1)) (king s s) ((s:ℤ)-2,(s:ℤ)-1) := by
  have H := @square_gate n (3*s-1) (s:ℤ) (by omega) (by omega)
  have lft (y : ℤ) (side : y=(s:ℤ)-1 ∨ y=(s:ℤ)-2) :
      Win n (3*s-1+1) ((s:ℤ),(s:ℤ)+1) (king s s) ((s:ℤ)-3,y) := by
    have h := iterate done (3*s-1+1) (s+1) s s s (y,(s:ℤ)-3)
      (by unfold skew;omega) (by omega) (by omega) (by omega) room room
      (by unfold clock;omega) (Or.inr ⟨by omega,by omega,by omega,by omega,
        by simp [OnBoard];omega,side,rfl⟩)
    simpa [king] using swapWin h
  have down (x : ℤ) (side : x=(s:ℤ)-1 ∨ x=(s:ℤ)-2) :
      Win n (3*s-1) ((s:ℤ)-1,(s:ℤ)) (king s s) (x,(s:ℤ)-3) := by
    have h := iterate done (3*s-1) (s-1) s s s (x,(s:ℤ)-3)
      (by unfold skew;omega) (by omega) (by omega) (by omega) room room
      (by unfold clock;omega) (Or.inr ⟨by omega,by omega,by omega,by omega,
        by simp [OnBoard];omega,side,rfl⟩)
    convert h using 1; simp [king];omega
  convert H lft down using 1 <;> simp [king]; omega

theorem base_three {n : ℕ} (hn : 5 < n) :
    Win n 8 (4,4) (3,3) (1,2) := by
  apply @square_gate n 6 3 (by decide) (by omega)
  · intro y hy
    have H := sealEdge (n:=n) (i:=4) (j:=3) (u:=3) (h:=3) (b:=y)
      (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) (by omega)
    exact liftBudget (swapWin H) (by decide)
  · intro x hx
    have H := sealEdge (n:=n) (i:=2) (j:=3) (u:=3) (h:=3) (b:=x)
      (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) (by omega)
    exact liftBudget H (by decide)

/-- The shape seen after the resistant straight flight, also on unequal queen
files and ranks. Swapping axes changes the orientation of the knight offset. -/
def Home (n c r : ℕ) : Prop :=
  Win n (min c r+1+c+r) (king (c+1) (r+1)) (king c r) ((c:ℤ)-2,(r:ℤ)-1)

/-- Removing only the smaller king coordinate creates an arbitrary signed skew.
On the return, both legal replies to the protected check give smaller Homes.
The other two replies are outward cuts and must still be paid independently. -/
theorem asymmetric_gate {n c r : ℕ} (cr : r ≤ c) (hc : 3 ≤ c) (hr : 2 ≤ r) (on : c+1 < n)
    (out : ∀ y : ℤ, y=(r:ℤ)-1 ∨ y=(r:ℤ)-2 →
      Win n (c+2*r) (king (c+1) r) (king c r) ((c:ℤ)-3,y))
    (wide : Home n c (r-1)) (tall : 3 ≤ r → Home n (r-1) c) : Home n c r := by
  let w := king (c+1) r
  have leg : WMove n (king (c+1) (r+1)) (king c r) ((c:ℤ)-2,(r:ℤ)-1) w (king c r) := by
    left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [w,king,OnBoard,KAdj,Prod.ext_iff] <;> omega
  have spec (x y : ℤ) := @replies n w.swap r c y x
    (Or.inr (by simp [w,king]))
  have live : BMove n w (king c r) ((c:ℤ)-2,(r:ℤ)-1) ((c:ℤ)-1,(r:ℤ)-2) :=
    exchangeBlack ((spec _ _).2 ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩)
  unfold Home
  rw [show min c r+1+c+r=(c+2*r)+1 by omega]
  refine ⟨_,_,leg,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨_,ret|escape⟩ := (spec x y).1 (exchangeBlack m)
  · obtain ⟨rfl,rfl⟩ := ret
    refine ⟨by simp [king],?_⟩
    let R := r-1
    have yr : (R:ℤ)=(r:ℤ)-1 := by dsimp [R];omega
    have leg2 : WMove n w (king c r) ((c:ℤ)-1,(r:ℤ)-2) w (king c R) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [w,king,Prod.ext_iff],by simp [king,Prod.ext_iff];omega,?_⟩
      exact ⟨(0,-1),by decide,1,by decide,by simp [king,Prod.ext_iff,yr];omega,by intro l hl hl';omega⟩
    have back : rear w c R := Or.inl (by simp [w])
    have guard : KAdj (king c R) w := by simp [w,king,KAdj,Prod.ext_iff,abs_le];omega
    have replies2 (x y : ℤ) := @protected_replies n w c R x y back guard
    have live2 := (replies2 ((c:ℤ)-2) ((R:ℤ)-1)).2 ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩
    have idx : (r:ℤ)-2=(R:ℤ)-1 := by omega
    rw [idx] at leg2 ⊢
    rw [show c+2*r=(min c R+1+c+R)+1 by omega]
    refine ⟨_,_,leg2,Or.inr ⟨_,live2⟩,?_⟩
    rintro ⟨f,g⟩ m2
    obtain ⟨board,h|h⟩ := (replies2 f g).1 m2
    · obtain ⟨rfl,rfl⟩ := h
      refine ⟨by simp [king],?_⟩
      change Win n _ _ _ _ at wide
      convert wide using 1; simp [w,king];omega
    · obtain ⟨rfl,rfl⟩ := h
      refine ⟨by simp [king],?_⟩
      specialize tall (by simp [OnBoard] at board;omega)
      change Win n _ _ _ _ at tall
      convert swapWin tall using 1 <;> simp [w,king,R] <;> omega
  · obtain ⟨side,rfl⟩ := escape
    exact ⟨by simp [king],out y side⟩

/-- Even allowing any king step in the width-two band does not pay a move at
this cut. The westward queen push leaves its destination two files from WK. -/
theorem gap_two_stop (r : ℕ) :
    (¬ ∃ I J, Keeper (r+3) (r+1) (r+2) r I J) ∧
    ¬KAdj (((r+2:ℕ):ℤ)-1,(r:ℤ)) (king (r+3) (r+1)) := by
  constructor
  · rintro ⟨I,J,band,_,dec,step,rear0⟩
    simp [skew] at band
    simp [KAdj,king,Prod.ext_iff,abs_le] at step
    omega
  · simp [KAdj,king,Prod.ext_iff,abs_le]

private theorem opposed_rect {n : ℕ} {c r x y : ℤ} :
    BMove n (c-1,r) (c,r) (c-1,r-2) (x,y) ↔
    OnBoard n (x,y) ∧ (x=c-1 ∨ x=c-2) ∧ y=r-3 := by
  constructor
  · rintro ⟨on,st,_,guard,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st guard
    have miss := safe.resolve_left (by simp [Prod.ext_iff];omega)
    have fx : x≠c := by
      rintro rfl;apply miss
      refine ⟨(0,-1),by decide,(r-y).toNat,by omega,?_,?_⟩
      · simp [Prod.ext_iff];omega
      · intro l hl _;simp [Prod.ext_iff];omega
    have dg : c-x≠r-y := by
      intro he;apply miss
      refine ⟨(-1,-1),by decide,(c-x).toNat,by omega,?_,?_⟩
      · simp [Prod.ext_iff];omega
      · intro l hl _;simp [Prod.ext_iff];omega
    exact ⟨on,by omega,by omega⟩
  · rintro ⟨on,h,rfl⟩
    refine ⟨on,by simp [KAdj,Prod.ext_iff,abs_le];omega,by simp,by simp [KAdj],Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

/-- The remaining outward positions have only three relative white king offsets.
Each is stated in its own physical downward orientation. -/
def Flights (n L : ℕ) : Prop :=
  ∀ i j c r : ℕ, 1 ≤ c → 3 ≤ r → c+r ≤ L → c+2 < n → r+2 < n →
    ((i=c ∧ j=r+1) ∨ (i=c+1 ∧ j=r) ∨ (i+1=c ∧ j=r)) →
    ∀ x : ℤ, (x=(c:ℤ)-1 ∨ x=(c:ℤ)-2) → OnBoard n (x,(r:ℤ)-3) →
    Win n (clock i j c r) (king i j) (king c r) (x,(r:ℤ)-3)

private theorem north_long {n L c r : ℕ} (flights : Flights n L) (hc : 3 ≤ c)
    (cr : c < r) (sum : c+r ≤ L) (board : r+2 < n) : Home n c r := by
  let w := king c (r+1)
  have leg : WMove n (king (c+1) (r+1)) (king c r) ((c:ℤ)-2,(r:ℤ)-1) w (king c r) := by
    left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [w,king,OnBoard,KAdj,Prod.ext_iff] <;> omega
  have spec (x y : ℤ) := @replies n w.swap r c y x (Or.inl (by simp [w,king]))
  have live : BMove n w (king c r) ((c:ℤ)-2,(r:ℤ)-1) ((c:ℤ)-1,(r:ℤ)-2) :=
    exchangeBlack ((spec _ _).2 ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩)
  unfold Home
  rw [show min c r+1+c+r=(c+c+r)+1 by omega]
  refine ⟨_,_,leg,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨on,ret|out⟩ := (spec x y).1 (exchangeBlack m)
  · obtain ⟨rfl,rfl⟩ := ret
    refine ⟨by simp [king],?_⟩
    have second : WMove n w (king c r) ((c:ℤ)-1,(r:ℤ)-2) ((c:ℤ)-1,(r:ℤ)) (king c r) := by
      left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [w,king,OnBoard,KAdj,Prod.ext_iff] <;> omega
    have live2 := (@opposed_rect n c r ((c:ℤ)-1) ((r:ℤ)-3)).2 ⟨by simp [OnBoard];omega,Or.inl rfl,rfl⟩
    rw [show c+c+r=(clock (c-1) r c r)+1 by unfold clock;omega]
    refine ⟨_,_,second,Or.inr ⟨_,live2⟩,?_⟩
    rintro ⟨f,g⟩ m2
    obtain ⟨bon,side,rfl⟩ := opposed_rect.1 m2
    have H := flights (c-1) r c r (by omega) (by omega) sum (by omega) board
      (Or.inr (Or.inr ⟨by omega,rfl⟩)) f side bon
    refine ⟨by simp [king],?_⟩
    convert H using 1; simp [king];omega
  · obtain ⟨side,rfl⟩ := out
    have H := flights (r+1) c r c (by omega) hc (by omega) board (by omega)
      (Or.inr (Or.inl ⟨rfl,rfl⟩)) y side on
    refine ⟨by simp [king],?_⟩
    convert swapWin H using 1 <;> simp [clock,w,king]; omega

/-- Arbitrary king skew at the aligned queen contact. Every unresolved white
node is an outward flight of one of three specified types; the smaller Home
after a protected check is eliminated by induction, including both boundaries. -/
theorem home_to_flights {n L : ℕ} (flights : Flights n L) (c r : ℕ) (hc : 2 ≤ c)
    (hr : 1 ≤ r) (real : 3 ≤ c ∨ 2 ≤ r) (sum : c+r ≤ L) (cx : c+2 < n) (ry : r+2 < n) : Home n c r := by
  induction t : c+r using Nat.strong_induction_on generalizing c r with
  | h t ih =>
    by_cases thin : c=2
    · subst c
      have hr2 : 2 ≤ r := by omega
      have H := sealEdge (n:=n) (i:=r+1) (j:=3) (u:=r) (h:=2) (b:=(r:ℤ)-1)
        (by omega) (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
      apply liftBudget (swapWin H)
      unfold sealCost;split_ifs <;> omega
    · by_cases floor : r=1
      · subst r
        have leg : WMove n (king (c+1) 2) (king c 1) ((c:ℤ)-2,0) (king c 3) (king c 1) := by
          left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [king,OnBoard,KAdj,Prod.ext_iff]; omega
        have v := fun x y => Rail.rail_replies n (c:ℤ) c ((c:ℤ)-2) x y (r:=3)
          (Or.inl (by omega)) (by omega) (by decide)
        obtain ⟨g,hg⟩ := railLive (n:=n) (v:=c) (b:=(c:ℤ)-2) (by omega) (by omega)
        unfold Home
        rw [show min c 1+1+c+1=(c+2)+1 by omega]
        refine ⟨_,_,leg,Or.inr ⟨(g,0),(v _ _).2 ⟨rfl,hg⟩⟩,?_⟩
        rintro ⟨f,y⟩ m
        obtain ⟨rfl,hf⟩ := (v _ _).1 m
        have land := railLeft (v:=c) (by omega : (c:ℤ)-2+2 ≤ c) hf
        exact ⟨by simp [king],chase (by omega) c (by omega) f land (by omega)⟩
      · by_cases long : r ≤ c
        · apply asymmetric_gate long (by omega) (by omega) (by omega)
          · intro y side
            have H := flights r (c+1) r c (by omega) (by omega) (by omega) ry cx
              (Or.inl ⟨rfl,rfl⟩) y side (by simp [OnBoard];omega)
            convert swapWin H using 1 <;> simp [clock,king]; omega
          · exact ih (c+(r-1)) (by omega) c (r-1) (by omega) (by omega) (by omega) (by omega) cx (by omega) rfl
          · intro h
            exact ih ((r-1)+c) (by omega) (r-1) c (by omega) (by omega) (by omega) (by omega) (by omega) cx rfl
        · exact north_long flights (by omega) (by omega) sum ry

/-- Two explicit obligations for the combined reduction. -/
def Other (n L : ℕ) : Prop :=
  ∀ i j c r : ℕ, skew i j → 3 ≤ min i j → i < n → j < n → c+2 < n → r+2 < n →
    3 ≤ c → 2 ≤ r → c+r ≤ L → (c < i ∨ r < j) →
    ¬(∃ I J, I < n ∧ J < n ∧ Keeper i j c r I J) → ¬KAdj ((c:ℤ)-1,(r:ℤ)) (king i j) →
    ¬(i=c+1 ∧ j=r+1) →
    Win n (clock i j c r) (king i j) (king c r) ((c:ℤ)-2,(r:ℤ)-1)

def Outside (n L : ℕ) : Prop :=
  ∀ i j c r : ℕ, 1 ≤ c → 3 ≤ r → c+r ≤ L → c+2 < n → r+2 < n →
    ((i=c ∧ j=r+1) ∨ (i=c+1 ∧ j=r) ∨ (i+1=c ∧ j=r)) →
    ¬(skew i j ∧ 3 ≤ min i j) → ∀ x : ℤ,
    (x=(c:ℤ)-1 ∨ x=(c:ℤ)-2) → OnBoard n (x,(r:ℤ)-3) →
    Win n (clock i j c r) (king i j) (king c r) (x,(r:ℤ)-3)

/-- Composing the two recursions loses no tempo. Reentering through an outward
node lowers the upper bound on the queen sum of every subsequent hard cut. -/
theorem combine {n L : ℕ} (other : Other n L) (outside : Outside n L) : Hard n L := by
  have aux (D : ℕ) (top : D ≤ L) : Hard n D := by
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro i j c r sk ht hi hj qc qr hc hr sum back noMove noCheck
      by_cases aligned : i=c+1 ∧ j=r+1
      · obtain ⟨rfl,rfl⟩ := aligned
        have F : Flights n (c+r) := by
          intro I J C R pc pr size bx by' pos x side board
          by_cases inBand : skew I J ∧ 3 ≤ min I J
          · have K := ih (C+R-1) (by omega) (by omega)
            apply iterate K _ I J C R _ inBand.1 inBand.2 (by omega) (by omega) bx by' (by omega)
            exact Or.inr ⟨pc,pr,by omega,by omega,board,side,rfl⟩
          · exact outside I J C R pc pr (by omega) bx by' pos inBand x side board
        have W := home_to_flights F c r (by omega) (by omega) (by omega) (by omega) qc qr
        apply liftBudget W
        unfold clock;omega
      · exact other i j c r sk ht hi hj qc qr hc hr (by omega) back noMove noCheck aligned
  exact aux L (by omega)

theorem square_reduction {n s : ℕ} (hs : 4 ≤ s) (on : s+2 < n)
    (other : Other n (2*s-1)) (outside : Outside n (2*s-1)) :
    Win n (3*s+1) (king (s+1) (s+1)) (king s s) ((s:ℤ)-2,(s:ℤ)-1) :=
  four_exits hs on (combine other outside)

/-- The actual gap-three outward leaf after the resistant L1 word. The number
of diagonal queen restores equals the decrease of its file. At the first turn,
one such unit suffices to reenter the width-two program; an all-straight turn
retains its exact clock. A run reaching the physical edge is paid in full. -/
theorem gap_three_flight {n s : ℕ} (hs : 4 ≤ s) (room : s+2 < n)
    (done : Hard n (2*s-3))
    (straight : ∀ j : ℕ, j ≤ s-4 →
      Win n (j+(2*s-1)) (king (s-2) (s+1)) ((s:ℤ)-2,(j:ℤ)+3) ((s:ℤ)-4,(j:ℤ)+2)) :
    Win n (3*s-4) (king (s-2) (s+1)) ((s:ℤ)-2,(s:ℤ)) ((s:ℤ)-3,(s:ℤ)-3) := by
  let w := king (s-2) (s+1)
  let d := s-4
  let c : ℤ := (s:ℤ)-2
  have sd : (d:ℤ)=(s:ℤ)-4 := by dsimp [d];omega
  have sc : ((s-2:ℕ):ℤ)=c := by dsimp [c];omega
  have start : WMove n w (c,(s:ℤ)) (c-1,(d:ℤ)+1) w (c,(d:ℤ)+3) := by
    right;refine ⟨rfl,by simp [OnBoard,c];omega,by simp [w,king,Prod.ext_iff];omega,by simp,?_⟩
    exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l hl hl';omega⟩
  have H := @segment n d (2*s-1) w w (c,(s:ℤ)) c (by simp [OnBoard,c];omega)
    (by dsimp [c];omega) (Or.inr (by simp [w];omega)) start
  apply liftBudget (k:=d+(2*s-1)+1) _ (by dsimp [d];omega)
  convert H ?_ ?_ using 1 <;> try (simp [c,sd,w];omega)
  · intro j u hj lo hi board
    by_cases fixed : u=c
    · subst u
      convert straight j hj using 1; simp [c];omega
    · let U := u.toNat
      let R := j+3
      have uu : (U:ℤ)=u := by dsimp [U];simp [OnBoard] at board;omega
      have rr : (R:ℤ)=(j:ℤ)+3 := by dsimp [R]
      have bounds : 2 ≤ U ∧ U ≤ s-3 ∧ R ≤ s-1 ∧ 5 ≤ s := by
        simp [OnBoard,c] at board hi fixed;omega
      by_cases rim : U=2
      · have h := sealEdge (n:=n) (i:=s+1) (j:=s-2) (u:=R) (h:=2) (b:=(R:ℤ)-1)
          (by omega) (by omega) (Or.inl rfl) (by omega) (by dsimp [R];omega) (by omega)
        have win := swapWin h
        apply liftBudget (k:=sealCost (s+1) (s-2-3) (R+2-3)) _ (by unfold sealCost;split_ifs <;> omega)
        convert win using 1 <;> simp [king,w,rr] <;> omega
      · have leg : WMove n w (u,(j:ℤ)+3) (u-2,(j:ℤ)+2) (king (s-2) s) (u,(j:ℤ)+3) := by
          left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [w,king,OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
        have back : rear (king s (s-2)) R U := Or.inl (by simp;omega)
        have spec (x y : ℤ) := @replies n (king s (s-2)) R U y x back
        have live : BMove n (king (s-2) s) (u,(j:ℤ)+3) (u-2,(j:ℤ)+2) (u-3,(j:ℤ)+2) := by
          have v := exchangeBlack ((spec ((U:ℤ)-3) ((R:ℤ)-1)).2
            ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩)
          convert v using 1 <;> simp [uu,rr,king] <;> omega
        rw [show j+(2*s-1)=(j+(2*s-2))+1 by omega]
        refine ⟨_,_,leg,Or.inr ⟨_,live⟩,?_⟩
        rintro ⟨x,y⟩ m
        have mm : BMove n (king s (s-2)) (king R U) ((R:ℤ)-1,(U:ℤ)-2) (y,x) := by
          convert exchangeBlack m using 1 <;> simp [king,uu,rr]
          all_goals omega
        obtain ⟨on,turn|out⟩ := (spec x y).1 mm
        have stage : Stage n (2*s-3) s (s-2) R U (y,x) := by
          -- This branch is the turn of the transposed knight.
          exact Or.inl ⟨by omega,by omega,by omega,by omega,by simp [Prod.ext_iff];omega⟩
        all_goals
          try have stage : Stage n (2*s-3) s (s-2) R U (y,x) :=
              Or.inr ⟨by omega,by omega,by omega,by omega,on,out.1,out.2⟩
          have win := iterate done (j+(2*s-2)) s (s-2) R U (y,x)
            (by unfold skew;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by unfold clock;omega) stage
          refine ⟨by simp [Prod.ext_iff] ; omega,?_⟩
          convert swapWin win using 1 <;> simp [king,rr,uu]
  · intro u x lo hi side on
    let U := u.toNat
    have uu : (U:ℤ)=u := by dsimp [U];simp [OnBoard] at on;omega
    have lim : U ≤ s-2 ∧ 1 ≤ U := by dsimp [c] at hi;simp [OnBoard] at on;omega
    have win := sealEdge (n:=n) (i:=s-2) (j:=s+1) (u:=U) (h:=3) (b:=x)
      (by omega) (by omega) (Or.inr rfl) (by omega) (by omega) (by simp [OnBoard] at on;omega)
    apply liftBudget (k:=sealCost (s-2) (s+1-3) (U+3-3)) _ (by unfold sealCost;split_ifs <;> omega)
    simpa [king,w,uu] using win

#print axioms gap_three_flight

#print axioms combine
#print axioms square_reduction

#print axioms home_to_flights

#print axioms asymmetric_gate
#print axioms gap_two_stop

#print axioms four_exits
#print axioms base_three

#print axioms iterate

#print axioms protected_replies
#print axioms edge
end OMA.S_oeis_a225551.Skew
