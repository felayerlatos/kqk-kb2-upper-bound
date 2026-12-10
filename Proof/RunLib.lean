import Rail
namespace OMA.S_oeis_a225551.KnightRun
abbrev Sq := ℤ × ℤ
def rear (w : Sq) (c r : ℤ) : Prop := c < w.1 ∨ r < w.2

private theorem hitShape {w : Sq} {c r x y : ℤ} (h : Attacked w (c,r) (x,y)) :
    x=c ∨ y=r ∨ x-c=y-r ∨ x-c=r-y := by
  obtain ⟨d,hd,k,_,he,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at he <;> omega

private theorem file {w : Sq} {c r y : ℤ} (hr : rear w c r) (h : y<r) :
    Attacked w (c,r) (c,y) := by
  refine ⟨(0,-1),by decide,(r-y).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff]; omega
  · intro j hj _; unfold rear at hr; simp [Prod.ext_iff]; omega

private theorem diag {w : Sq} {c r x y : ℤ} (hr : rear w c r) (h : x<c) (he : c-x=r-y) :
    Attacked w (c,r) (x,y) := by
  refine ⟨(-1,-1),by decide,(c-x).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff]; omega
  · intro j hj _; unfold rear at hr; simp [Prod.ext_iff]; omega

/-- An exact description with board clipping, including when the retreat runs along a side. -/
theorem replies {n : ℕ} {w : Sq} {c r x y : ℤ} (hr : rear w c r) :
    BMove n w (c,r) (c-1,r-2) (x,y) ↔ OnBoard n (x,y) ∧
    ((x=c-2 ∧ y=r-1) ∨ ((x=c-1 ∨ x=c-2) ∧ y=r-3)) := by
  constructor
  · rintro ⟨hb,st,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st
    have nc : (x,y) ≠ (c,r) := by simp [Prod.ext_iff]; omega
    have miss := safe.resolve_left nc
    have fx : x≠c := by rintro rfl; exact miss (file hr (by omega))
    have dg : c-x ≠ r-y := fun he => miss (diag hr (by omega) he)
    exact ⟨hb,by omega⟩
  · rintro ⟨hb,h⟩
    have hr' := hr
    unfold rear at hr'
    refine ⟨hb,?_,?_,?_,Or.inr ?_⟩
    · simp [KAdj,Prod.ext_iff,abs_le]; omega
    · simp [Prod.ext_iff]; omega
    · simp [KAdj,Prod.ext_iff,abs_le]; omega
    · intro a; have := hitShape a; omega

private theorem restore {n : ℕ} {w : Sq} {c r x : ℤ} (hr : rear w c r)
    (on : OnBoard n (x+1,r-1)) (side : x=c-1 ∨ x=c-2) :
    WMove n w (c,r) (x,r-3) w (x+1,r-1) := by
  unfold rear at hr
  refine Or.inr ⟨rfl,on,by simp [Prod.ext_iff];omega,by simp,?_⟩
  rcases side with rfl|rfl
  · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j hj hj';omega⟩
  · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j hj hj';omega⟩

/-- d+1 is the black king's starting rank. A single white action normalizes the
position. Each non-turning reply drops a rank. A turn at rank j+2 after the
black move has j+tail white moves left. The allowed queen file records drift. -/
theorem segment {n d tail : ℕ} {w w₀ q₀ : Sq} {c : ℤ}
    (qw : OnBoard n (c,(d:ℤ)+3)) (col : 1≤c) (behind : rear w c ((d:ℤ)+3))
    (first : WMove n w₀ q₀ (c-1,(d:ℤ)+1) w (c,(d:ℤ)+3))
    (turn : ∀ (j : ℕ) (u : ℤ), j≤d → c-((d:ℤ)-j)≤u → u≤c →
      OnBoard n (u-2,(j:ℤ)+2) → Win n (j+tail) w (u,(j:ℤ)+3) (u-2,(j:ℤ)+2))
    (edge : ∀ (u x : ℤ), c-(d:ℤ)≤u → u≤c → (x=u-1 ∨ x=u-2) →
      OnBoard n (x,0) → Win n tail w (u,3) (x,0)) :
    Win n (d+tail+1) w₀ q₀ (c-1,(d:ℤ)+1) := by
  induction d generalizing c w₀ q₀ with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at *
    have spec := fun x y => @replies n w c 3 x y behind
    have live : OnBoard n (c-1,0) := by simp [OnBoard] at qw ⊢; omega
    refine ⟨w,_,first,Or.inr ⟨(c-1,0),(spec _ _).2 ⟨live,Or.inr ⟨Or.inl rfl,rfl⟩⟩⟩,?_⟩
    rintro ⟨x,y⟩ m
    obtain ⟨on,t|f⟩ := (spec _ _).1 m
    · obtain ⟨rfl,rfl⟩ := t
      exact ⟨by simp,by simpa using turn 0 c (by omega) (by omega) (by omega) on⟩
    · obtain ⟨side,rfl⟩ := f
      exact ⟨by simp,edge c x (by omega) (by omega) side on⟩
  | succ d ih =>
    let r : ℤ := (d:ℤ)+4
    change OnBoard n (c,r) at qw
    change rear w c r at behind
    have spec := fun x y => @replies n w c r x y behind
    have live : OnBoard n (c-1,r-3) := by simp [OnBoard,r] at qw ⊢; omega
    have pos : (d.succ:ℤ)+1=r-2 := by dsimp [r];omega
    have rank : (d.succ:ℤ)+3=r := by dsimp [r];omega
    rw [pos,rank] at first
    rw [pos]
    refine ⟨w,_,first,Or.inr ⟨(c-1,r-3),(spec _ _).2 ⟨live,Or.inr ⟨Or.inl rfl,rfl⟩⟩⟩,?_⟩
    rintro ⟨x,y⟩ m
    obtain ⟨on,t|f⟩ := (spec _ _).1 m
    · obtain ⟨rfl,rfl⟩ := t
      refine ⟨by simp,?_⟩
      convert turn (d+1) c (by omega) (by omega) (by omega) (by convert on using 1; simp [r]; omega) using 1 <;> simp [r] <;> omega
    · obtain ⟨side,rfl⟩ := f
      have nextOn : OnBoard n (x+1,r-1) := by simp [OnBoard,r] at on qw ⊢; omega
      have nextRear : rear w (x+1) (r-1) := by unfold rear at *;omega
      have legal := restore behind nextOn side
      refine ⟨by simp,?_⟩
      convert ih (c:=x+1) (w₀:=w) (q₀:=(c,r))
        (by convert nextOn using 1; simp [r]; omega)
        (by simp [OnBoard] at on;omega)
        (by convert nextRear using 1; simp [r]; omega)
        (by convert legal using 1 <;> simp [r] <;> omega)
        (fun j u hj lo hi board => turn j u (by omega) (by omega) (by omega) board)
        (fun u v lo hi h board => edge u v (by omega) (by omega) h board) using 1 <;> first | omega | (simp [r]; omega)

/-- At the turn one actual king step realizes the tempo without crossing either
active queen ray. Either rear coordinate suffices, also after exchanging axes. -/
theorem switch_step {n : ℕ} {w z : Sq} {c r : ℤ} (on : OnBoard n z)
    (step : KAdj w z) (hr : rear z c r) :
    WMove n w (c,r) (c-2,r-1) z (c,r) := by
  unfold rear at hr
  exact Or.inl ⟨rfl,on,step,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
    by simp [KAdj,Prod.ext_iff,abs_le];omega⟩

private theorem raiseOne {n k : ℕ} {w q b : Sq} (h : Win n k w q b) : Win n (k+1) w q b := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨w',q',legal,live,all⟩ := h
    exact ⟨w',q',legal,live,fun s m => ⟨(all s m).1,ih (all s m).2⟩⟩

private theorem raiseTo {n k l : ℕ} {w q b : Sq} (h : Win n k w q b) (le : k≤l) :
    Win n l w q b := by
  induction le with
  | refl => exact h
  | step _ ih => exact raiseOne ih

private theorem alive {n : ℕ} {v b : ℤ} (hv : 3≤v ∧ v<n) (hb : 0≤b ∧ b+2≤v) :
    ∃ f, Rail.Escape n b v f := by
  by_cases p : b=0
  · exact ⟨b+1,by unfold Rail.Escape Rail.Far;omega⟩
  · exact ⟨b-1,by unfold Rail.Escape Rail.Far;omega⟩

private theorem in_left {n : ℕ} {v b f : ℤ} (hb : b+2≤v) (hf : Rail.Escape n b v f) :
    0≤f ∧ f+2≤v := by unfold Rail.Escape Rail.Far at hf; omega

/-- Chase along rank 3 (zero based). If the black king runs away to file zero,
every paid king step removes a file from the remaining pursuit budget. -/
theorem chase {n : ℕ} {v : ℤ} (hv : 3≤v ∧ v<n) (a : ℕ) (ha : a<n)
    (b : ℤ) (hb : 0≤b ∧ b+2≤v) (behind : b≤a) :
    Win n (a+2) ((a:ℤ),3) (v,1) (b,0) := by
  induction a generalizing b with
  | zero =>
    apply Rail.rail_win_two (by omega) (Or.inl hb.2) (k:=b) (by omega) (by simp [abs_le]; omega) (alive hv hb)
    intro f hf; have := hf.2.2.1; simp [abs_le];omega
  | succ a ih =>
    by_cases close : (a.succ:ℤ)-b≤1
    · apply raiseTo (k:=2) _ (by omega)
      apply Rail.rail_win_two (by omega) (Or.inl hb.2) (k:=b) (by omega) (by simp [abs_le];omega) (alive hv hb)
      intro f hf; have := hf.2.2.1; simp [abs_le];omega
    · have legal : WMove n ((a.succ:ℤ),3) (v,1) (b,0) ((a:ℤ),3) (v,1) := by
        left; exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
          by simp,by simp,by simp [KAdj]⟩
      have spec := fun x y => Rail.rail_replies n (a:ℤ) v b x y (r:=3) (Or.inl hb.2) (by omega) (by decide)
      obtain ⟨g,hg⟩ := alive hv hb
      refine ⟨_,_,legal,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
      rintro ⟨f,y⟩ m
      obtain ⟨rfl,hf⟩ := (spec _ _).1 m
      exact ⟨by simp,ih (by omega) f (in_left hb.2 hf) (by have := hf.2.2.1;omega)⟩

/-- While descending, the king can track the last black file as soon as it is
within one file. Otherwise both its altitude and its file decrease together. -/
private theorem follow {n : ℕ} {v : ℤ} (hv : 3≤v ∧ v<n) (t : ℕ) (a : ℕ) (ha : a<n)
    (high : (t:ℤ)+3<n) (b : ℤ) (hb : 0≤b ∧ b+2≤v) (ahead : b≤(a:ℤ)+1) :
    Win n (max t a+2) ((a:ℤ),(t:ℤ)+3) (v,1) (b,0) := by
  -- Once adjacent in file, choosing the previous black file preserves adjacency
  -- even if the black king reverses direction on its rail.
  have shadow (s : ℕ) (i j : ℤ) (ion : 0 ≤ i ∧ i<n) (hgt : (s:ℤ)+3<n)
      (live : 0≤j ∧ j+2≤v) (close : |i-j|≤1) :
      Win n (s+2) (i,(s:ℤ)+3) (v,1) (j,0) := by
    induction s generalizing i j with
    | zero =>
      simp only [Nat.cast_zero,zero_add]
      apply Rail.rail_win_two (by omega) (Or.inl live.2) (k:=j) (by omega)
        (by simp [abs_le] at close ⊢;omega) (alive hv live)
      intro f hf; have := hf.2.2.1; simp [abs_le];omega
    | succ s ih =>
      let y : ℤ := (s:ℤ)+3
      have legal : WMove n (i,(s.succ:ℤ)+3) (v,1) (j,0) (j,y) (v,1) := by
        left; refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [y,OnBoard,KAdj,Prod.ext_iff,abs_le] at close ⊢ <;> omega
      have spec := fun x z => Rail.rail_replies n j v j x z (r:=y) (Or.inl live.2) (by omega) (by dsimp [y];omega)
      obtain ⟨g,hg⟩ := alive hv live
      refine ⟨_,_,legal,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
      rintro ⟨f,z⟩ m
      obtain ⟨rfl,hf⟩ := (spec _ _).1 m
      exact ⟨by simp,ih j f (by omega) (by omega) (in_left live.2 hf)
        (by have := hf.2.2.1; simp [abs_le];omega)⟩
  induction t generalizing a b with
  | zero =>
    by_cases close : |(a:ℤ)-b|≤1
    · exact raiseTo (shadow 0 a b (by omega) high hb close) (by omega)
    · simpa using chase hv a ha b hb (by simp [abs_le] at close;omega)
  | succ t ih =>
    by_cases close : |(a:ℤ)-b|≤1
    · exact raiseTo (shadow (t+1) a b (by omega) high hb close) (by omega)
    · cases a with
      | zero => simp [abs_le] at close;omega
      | succ a =>
        let y : ℤ := (t:ℤ)+3
        have legal : WMove n ((a.succ:ℤ),(t.succ:ℤ)+3) (v,1) (b,0) ((a:ℤ),y) (v,1) := by
          left; refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [y,OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
        have spec := fun x z => Rail.rail_replies n (a:ℤ) v b x z (r:=y) (Or.inl hb.2) (by omega) (by dsimp [y];omega)
        obtain ⟨g,hg⟩ := alive hv hb
        rw [show max (t+1) (a+1)+2=(max t a+2)+1 by omega]
        refine ⟨_,_,legal,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
        rintro ⟨f,z⟩ m
        obtain ⟨rfl,hf⟩ := (spec _ _).1 m
        exact ⟨by simp,ih a (by omega) (by omega) f (in_left hb.2 hf)
          (by have := hf.2.2.1;simp [abs_le] at close;omega)⟩

/-- All outward leaves of a downward segment pay one diagonal queen move to
a live rail, then descend and pursue. The rank and file of the white king are
parameters. Even a corner reply has an escape on the nontrivial rail. -/
theorem edge_finish {n a t : ℕ} {u x : ℤ} (ha : a<n) (high : (t:ℤ)+3<n)
    (left : 1≤u) (room : u+2<n) (cover : u≤(a:ℤ))
    (side : x=u-1 ∨ x=u-2) (on : OnBoard n (x,0)) :
    Win n (max t a+2+1) ((a:ℤ),(t:ℤ)+3) (u,3) (x,0) := by
  let w : Sq := ((a:ℤ),(t:ℤ)+3)
  have legal : WMove n w (u,3) (x,0) w (u+2,1) := by
    right; refine ⟨rfl,by simp [OnBoard];omega,by simp [w,Prod.ext_iff];omega,by simp,?_⟩
    refine ⟨(1,-1),by decide,2,by decide,by simp,?_⟩
    intro j hj hj'; have : j=1 := by omega
    subst j; simp [w,Prod.ext_iff];omega
  have hv : 3≤u+2 ∧ u+2<n := by omega
  have hx : 0≤x ∧ x+2≤u+2 := by simp [OnBoard] at on;omega
  have spec := fun i j => Rail.rail_replies n (a:ℤ) (u+2) x i j (r:=(t:ℤ)+3)
    (Or.inl hx.2) (by omega) (by omega)
  obtain ⟨g,hg⟩ := alive hv hx
  refine ⟨w,_,legal,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
  rintro ⟨f,y⟩ m
  obtain ⟨rfl,hf⟩ := (spec _ _).1 m
  exact ⟨by simp,follow hv t a ha high f (in_left hx.2 hf) (by have := in_left hx.2 hf;omega)⟩

private theorem swapAdj (p q : Sq) : KAdj p.swap q.swap ↔ KAdj p q := by
  simp [KAdj, Prod.ext_iff]; tauto

private theorem swapRay {f : Sq → Prop} {q b : Sq} (h : Slide f q b) :
    Slide (fun z => f z.swap) q.swap b.swap := by
  obtain ⟨v,hv,k,hk,he,free⟩ := h
  have dir : v.swap ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨v.swap,dir,k,hk,congrArg Prod.swap he,?_⟩
  exact free

private theorem swapWhite {n : ℕ} {w q b w' q' : Sq} (h : WMove n w q b w' q') :
    WMove n w.swap q.swap b.swap w'.swap q'.swap := by
  rcases h with ⟨rfl,on,st,x,y,z⟩|⟨rfl,on,x,y,slide⟩
  · left; exact ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(swapAdj ..).2 st,
      fun e => x (congrArg Prod.swap e),fun e => y (congrArg Prod.swap e),fun e => z ((swapAdj ..).1 e)⟩
  · right; refine ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,fun e => x (congrArg Prod.swap e),
      fun e => y (congrArg Prod.swap e),?_⟩
    change Slide _ _ _ at slide ⊢
    simpa [Prod.ext_iff,and_comm] using swapRay slide

private theorem swapAttack {w q b : Sq} (h : Attacked w q b) : Attacked w.swap q.swap b.swap := by
  unfold Attacked Reach at h ⊢
  simpa [Prod.ext_iff,and_comm] using swapRay h

private theorem swapBlack {n : ℕ} {w q b z : Sq} (h : BMove n w q b z) :
    BMove n w.swap q.swap b.swap z.swap := by
  obtain ⟨on,adj,x,y,esc⟩ := h
  refine ⟨⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(swapAdj ..).2 adj,
    fun e => x (congrArg Prod.swap e),fun e => y ((swapAdj ..).1 e),?_⟩
  exact esc.imp (congrArg Prod.swap) (fun h e => h (swapAttack e))

theorem swapWin {n k : ℕ} {w q b : Sq} (h : Win n k w q b) : Win n k w.swap q.swap b.swap := by
  induction k generalizing w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨u,v,legal,live,all⟩ := h
    refine ⟨u.swap,v.swap,swapWhite legal,?_,?_⟩
    · exact live.imp swapAttack (fun ⟨z,hz⟩ => ⟨z.swap,swapBlack hz⟩)
    · intro z hm
      obtain ⟨nc,hw⟩ := all z.swap (swapBlack hm)
      exact ⟨fun e => nc (congrArg Prod.swap e),ih hw⟩

private theorem edge_turn {n a : ℕ} {u : ℤ} (ha : 3≤a ∧ a<n)
    (left : 2≤u) (room : u+1<n) (cover : u≤(a:ℤ)) :
    Win n (a+3) ((a:ℤ),(a:ℤ)) (u,2) (u-1,0) := by
  let t := a-3
  have ht : (a:ℤ)=(t:ℤ)+3 := by dsimp [t];omega
  have legal : WMove n ((a:ℤ),(a:ℤ)) (u,2) (u-1,0) ((a:ℤ),(a:ℤ)) (u+1,1) := by
    right; refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,?_⟩
    exact ⟨(1,-1),by decide,1,by decide,by simp,by intro j hj hj';omega⟩
  have hv : 3≤u+1 ∧ u+1<n := by omega
  have hb : 0≤u-1 ∧ (u-1)+2≤u+1 := by omega
  have spec := fun i j => Rail.rail_replies n (a:ℤ) (u+1) (u-1) i j (r:=(a:ℤ))
    (Or.inl hb.2) (by omega) (by omega)
  obtain ⟨g,hg⟩ := alive hv hb
  refine ⟨_,_,legal,Or.inr ⟨(g,0),(spec _ _).2 ⟨rfl,hg⟩⟩,?_⟩
  rintro ⟨f,y⟩ m
  obtain ⟨rfl,hf⟩ := (spec _ _).1 m
  refine ⟨by simp,?_⟩
  have H := follow hv t a ha.2 (by omega) f (in_left hb.2 hf) (by have := in_left hb.2 hf;omega)
  rw [← ht] at H
  exact raiseTo H (by dsimp [t];omega)

/-- The only unproved exits have the king one file or rank past the queen and the black king still
interior, a knight offset from the queen. All edge exits are discharged. -/
def Contact (n M extra : ℕ) : Prop :=
  ∀ c r : ℕ, 3≤c → 3≤r → c<M → r<M →
    let a := max c r + 1
    Win n (a+c+r+extra) ((a:ℤ),(a:ℤ)) ((c:ℤ),(r:ℤ)) ((c:ℤ)-2,(r:ℤ)-1)

theorem reduction {n M extra : ℕ} (hm : 3≤M ∧ M+1<n) (endgame : Contact n M extra)
    (k a c r : ℕ) (w₀ q₀ : Sq) (low : max c r < a) (on : a<n)
    (col : 1≤c ∧ c<M) (row : 3≤r ∧ r<M) (fund : a+c+r+extra+1≤k)
    (first : WMove n w₀ q₀ ((c:ℤ)-1,(r:ℤ)-2) ((a:ℤ),(a:ℤ)) ((c:ℤ),(r:ℤ))) :
    Win n k w₀ q₀ ((c:ℤ)-1,(r:ℤ)-2) := by
  induction k generalizing a c r w₀ q₀ with
  | zero => omega
  | succ k ih =>
    let w : Sq := ((a:ℤ),(a:ℤ))
    have back : rear w (c:ℤ) (r:ℤ) := Or.inl (by dsimp [w];omega)
    have spec := fun x y => @replies n w c r x y back
    have alive0 : OnBoard n ((c:ℤ)-1,(r:ℤ)-3) := by simp [OnBoard];omega
    refine ⟨w,_,first,Or.inr ⟨_,(spec _ _).2 ⟨alive0,Or.inr ⟨Or.inl rfl,rfl⟩⟩⟩,?_⟩
    rintro ⟨x,y⟩ m
    obtain ⟨board,h|h⟩ := (spec _ _).1 m
    · obtain ⟨rfl,rfl⟩ := h
      refine ⟨by simp,?_⟩
      by_cases rim : c≤2
      · have two : c=2 := by simp [OnBoard] at board;omega
        subst c
        have H := swapWin (edge_turn (n:=n) (a:=a) (u:=(r:ℤ)) (by omega) (by omega) (by omega) (by omega))
        exact raiseTo H (by omega)
      · by_cases spent : a=max c r+1
        · subst a; exact raiseTo (endgame c r (by omega) row.1 col.2 row.2) (by omega)
        · let p := a-1
          have ready : rear ((p:ℤ),(p:ℤ)) (c:ℤ) (r:ℤ) := Or.inl (by dsimp [p];omega)
          have step := @switch_step n w ((p:ℤ),(p:ℤ)) c r
            (by simp [OnBoard,p];omega) (by simp [KAdj,w,p,Prod.ext_iff,abs_le];omega) ready
          have H := ih p r c w.swap (((c:ℤ),(r:ℤ)) : Sq).swap
            (by dsimp [p];omega) (by dsimp [p];omega) (by omega) (by omega)
            (by dsimp [p];omega) (swapWhite step)
          exact swapWin H
    · obtain ⟨side,rfl⟩ := h
      refine ⟨by simp,?_⟩
      by_cases done : r=3
      · subst r
        let t := a-3
        have ht : (t:ℤ)+3=(a:ℤ) := by dsimp [t];omega
        have H := edge_finish (n:=n) (a:=a) (t:=t) (u:=c) (x:=x) on
          (by omega) (by omega) (by omega) (by omega) side board
        rw [ht] at H
        exact raiseTo H (by dsimp [t];omega)
      · let u := (x+1).toNat
        let v := r-1
        have xu : (u:ℤ)=x+1 := by dsimp [u]; simp [OnBoard] at board; omega
        have yr : (v:ℤ)=(r:ℤ)-1 := by dsimp [v];omega
        have land : OnBoard n (x+1,(r:ℤ)-1) := by simp [OnBoard] at board ⊢;omega
        have move := restore back land side
        have H := ih a u v w ((c:ℤ),(r:ℤ)) (by omega) on
          (by simp [OnBoard] at board;omega) (by omega) (by omega)
          (by convert move using 1 <;> simp [xu,yr]; omega)
        convert H using 1; simp [xu,yr]; omega

/-- The conjectured clock for an explicit unbounded-depth family. h=0 keeps
the black king four diagonals from the board center. h=m gives an unbounded
number (at least 3m+4) of paid king advances if the contact is reached. -/
theorem family (m h : ℕ) (mh : h ≤ m) (deep : 1 ≤ m) :
    let n := 2*m+2*h+9
    let a := m+7+3*h
    let w : Sq := ((a:ℤ)+1,(a:ℤ)+1)
    let q : Sq := ((m:ℤ)+1,(m:ℤ)+2)
    let b : Sq := ((m:ℤ),(m:ℤ))
    Start n w q b ∧ (Contact n (m+3) 0 → Win n (2*n-3-n/2) w q b) := by
  dsimp only
  let n := 2*m+2*h+9
  let a := m+7+3*h
  have an : a+1<n := by dsimp [n,a];omega
  have mlt : m+2<a := by dsimp [a];omega
  have safe : ¬Attacked ((a:ℤ)+1,(a:ℤ)+1) ((m:ℤ)+1,(m:ℤ)+2) ((m:ℤ),(m:ℤ)) := by
    intro hit;have := hitShape hit;omega
  constructor
  · change Start n ((a:ℤ)+1,(a:ℤ)+1) ((m:ℤ)+1,(m:ℤ)+2) ((m:ℤ),(m:ℤ))
    refine ⟨?_,?_,?_,?_,?_,?_,?_,safe⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
  · intro endgame
    have legal : WMove n ((a:ℤ)+1,(a:ℤ)+1) ((m:ℤ)+1,(m:ℤ)+2) ((m:ℤ),(m:ℤ))
        ((a:ℤ),(a:ℤ)) ((m:ℤ)+1,(m:ℤ)+2) := by
      left; refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have H := reduction (n:=n) (M:=m+3) (extra:=0) (by dsimp [n];omega) endgame
      (2*n-3-n/2) a (m+1) (m+2) (((a:ℤ)+1,(a:ℤ)+1)) (((m:ℤ)+1,(m:ℤ)+2))
      (by omega) (by omega) (by omega) (by omega) (by dsimp [n,a];omega)
      (by simpa using legal)
    simpa [n,a] using H

/-- On the square contact a king on the queen's western ray can remove the
turn. The rank it has blocked is outside this particular black neighborhood. -/
theorem opposed {n : ℕ} {s x y : ℤ} :
    BMove n (s-1,s) (s,s) (s-1,s-2) (x,y) ↔
    OnBoard n (x,y) ∧ (x=s-1 ∨ x=s-2) ∧ y=s-3 := by
  constructor
  · rintro ⟨board,st,_,guard,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st guard
    have nc : (x,y)≠(s,s) := by simp [Prod.ext_iff];omega
    have miss := safe.resolve_left nc
    have xf : x≠s := by
      rintro rfl; apply miss
      refine ⟨(0,-1),by decide,(x-y).toNat,by omega,?_,?_⟩
      · simp [Prod.ext_iff];omega
      · intro j hj _;simp [Prod.ext_iff];omega
    have xd : x≠y := by
      rintro rfl; apply miss
      refine ⟨(-1,-1),by decide,(s-x).toNat,by omega,?_,?_⟩
      · simp [Prod.ext_iff];omega
      · intro j hj _;simp [Prod.ext_iff];omega
    exact ⟨board,by omega,by omega⟩
  · rintro ⟨board,h,rfl⟩
    refine ⟨board,by simp [KAdj,Prod.ext_iff,abs_le];omega,by simp,by simp [KAdj],Or.inr ?_⟩
    intro hit; have := hitShape hit;omega

/-- If the contact queen is on the diagonal, the same first king move covers
all three replies. An immediate return admits a different second king move.
There is outward progress on every branch, using one or two actual ticks. -/
theorem square_gate {n k : ℕ} {s : ℤ} (low : 3 ≤ s) (high : s+1<n)
    (leftExit : ∀ y, y=s-1 ∨ y=s-2 → Win n (k+1) (s,s+1) (s,s) (s-3,y))
    (downExit : ∀ x, x=s-1 ∨ x=s-2 → Win n k (s-1,s) (s,s) (x,s-3)) :
    Win n (k+2) (s+1,s+1) (s,s) (s-2,s-1) := by
  have one := @switch_step n (s+1,s+1) (s,s+1) s s
    (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff]) (Or.inr (by simp))
  have spec (x y : ℤ) := @replies n (s+1,s) s s y x (Or.inl (by simp))
  have live : BMove n (s,s+1) (s,s) (s-2,s-1) (s-1,s-2) :=
    swapBlack ((spec (s-1) (s-2)).2 ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩)
  refine ⟨_,_,one,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨_,ret|out⟩ := (spec x y).1 (swapBlack m)
  · obtain ⟨rfl,rfl⟩ := ret
    have two : WMove n (s,s+1) (s,s) (s-1,s-2) (s-1,s) (s,s) := by
      left; refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [OnBoard,KAdj,Prod.ext_iff] <;> omega
    have live2 := (@opposed n s (s-1) (s-3)).2 ⟨by simp [OnBoard];omega,Or.inl rfl,rfl⟩
    refine ⟨by simp,_,_,two,Or.inr ⟨_,live2⟩,?_⟩
    rintro ⟨f,z⟩ hm
    obtain ⟨_,side,rfl⟩ := opposed.1 hm
    exact ⟨by simp,downExit f side⟩
  · obtain ⟨side,rfl⟩ := out
    exact ⟨by simp,leftExit y side⟩

#print axioms opposed
#print axioms square_gate

#print axioms family

#print axioms swapWin
#print axioms reduction

#print axioms chase
#print axioms edge_finish

#print axioms replies
#print axioms segment
#print axioms switch_step
end OMA.S_oeis_a225551.KnightRun

namespace OMA.S_oeis_a225551.KnightRun
alias liftBudget := raiseTo
alias rayShape := hitShape
alias southFile := file
alias southDiag := diag
end OMA.S_oeis_a225551.KnightRun