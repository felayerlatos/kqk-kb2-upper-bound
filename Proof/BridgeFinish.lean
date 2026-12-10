import FinishRules

namespace OMA.S_oeis_a225551.EdgeBridge
abbrev Sq := ℤ × ℤ
def tr (a : ℤ) (p : Sq) : Sq := (a+p.1,p.2)
def along (q d : Sq) (k : ℕ) : Sq := (q.1 + (k:ℤ)*d.1, q.2 + (k:ℤ)*d.2)
@[simp] theorem tr_eq {a : ℤ} {p q : Sq} : tr a p = tr a q ↔ p=q := by
  simp [tr, Prod.ext_iff]
theorem tr_ray (a : ℤ) (q d : Sq) (k : ℕ) :
    along (tr a q) d k = tr a (along q d k) := by simp [along,tr,add_assoc]

def bound (q s : Sq) : ℕ := (s.1-q.1).toNat+(q.1-s.1).toNat+(s.2-q.2).toNat+(q.2-s.2).toNat
theorem bound_ok {d q s : Sq} {k : ℕ} (hd : d ∈ dirs) (h : s = along q d k) : k ≤ bound q s := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  subst s
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bound,along]

def ray (blk : Sq → Bool) (q s : Sq) : Bool :=
  dirs.any fun d => (List.range (bound q s + 1)).any fun k =>
    decide (1 ≤ k ∧ s = along q d k) &&
    (List.range k).all fun j => decide (j=0) || !(blk (along q d j))
theorem ray_iff {a : ℤ} {f : Sq → Prop} {blk : Sq → Bool} {q s : Sq}
    (hf : ∀ p, f (tr a p) ↔ blk p = true) :
    ray blk q s = true ↔ Slide f (tr a q) (tr a s) := by
  simp only [ray,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨d,hd,k,_,⟨hk,he⟩,hh⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change tr a s = along (tr a q) d k
      rw [tr_ray,he]
    · intro j hj hjk
      change ¬f (along (tr a q) d j)
      rw [tr_ray,hf]
      rcases hh j hjk with h|h <;> simp_all
  · rintro ⟨d,hd,k,hk,he,hh⟩
    change tr a s = along (tr a q) d k at he
    rw [tr_ray,tr_eq] at he
    refine ⟨d,hd,k,by have := bound_ok hd he; omega,⟨hk,he⟩,?_⟩
    intro j hjk
    by_cases hj : j=0
    · exact Or.inl hj
    · have h := hh j (by omega) hjk
      change ¬f (along (tr a q) d j) at h
      rw [tr_ray,hf] at h
      exact Or.inr (by simpa using h)

def atk (w q s : Sq) := ray (fun t => decide (t=w)) q s
theorem atk_ok {a : ℤ} {w q s : Sq} : atk w q s = true ↔ Attacked (tr a w) (tr a q) (tr a s) :=
  by unfold atk Attacked Reach; apply ray_iff; intro p; simp
def travel (w b q s : Sq) := ray (fun t => decide (t=w ∨ t=b)) q s
theorem travel_ok {a : ℤ} {w b q s : Sq} :
    travel w b q s = true ↔ Reach (fun t => t=tr a w ∨ t=tr a b) (tr a q) (tr a s) :=
  ray_iff (fun p => by simp)

-- The diagram extends at most four files either side. Clipping records actual
-- physical side distances only; every legal Black neighbor is accounted for below.
def L (a : ℤ) := min 4 a.toNat
def R (n : ℕ) (a : ℤ) := min 4 ((n:ℤ)-1-a).toNat
def inside (l r : ℕ) (p : Sq) : Bool :=
  decide (-(l:ℤ) ≤ p.1 ∧ p.1 ≤ (r:ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ 4)
theorem inside_sound {n : ℕ} {a : ℤ} {p : Sq} (hn : 5 ≤ n) (ha : 0 ≤ a) (hb : a < n)
    (h : inside (L a) (R n a) p = true) : OnBoard n (tr a p) := by
  simp [inside,L,R,OnBoard,tr] at *; omega
theorem inside_complete {n : ℕ} {a : ℤ} {p : Sq} (hp : OnBoard n (tr a p))
    (hx : -4 ≤ p.1 ∧ p.1 ≤ 4) (hy : p.2 ≤ 4) :
    inside (L a) (R n a) p = true := by
  simp [inside,L,R,OnBoard,tr] at *; omega

def near (p q : Sq) := decide (p≠q ∧ |p.1-q.1|≤1 ∧ |p.2-q.2|≤1)
theorem near_ok {a : ℤ} {p q : Sq} : near p q = true ↔ KAdj (tr a p) (tr a q) := by
  simp [near,KAdj,tr,Prod.ext_iff]; tauto
def white (l r : ℕ) (w q b w' q' : Sq) : Bool :=
  (decide (q'=q) && inside l r w' && near w w' && decide (w'≠q ∧ w'≠b) && !near w' b) ||
  (decide (w'=w) && inside l r q' && decide (q'≠w ∧ q'≠b) && travel w b q q')
theorem white_ok {n : ℕ} {a : ℤ} {w q b w' q' : Sq}
    (hn : 5 ≤ n) (ha : 0 ≤ a) (hb : a < n)
    (hw : white (L a) (R n a) w q b w' q'=true) :
    WMove n (tr a w) (tr a q) (tr a b) (tr a w') (tr a q') := by
  simp only [white,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hw
  simp only [WMove,ne_eq,tr_eq,← near_ok,← travel_ok]
  rcases hw with ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩,h₆⟩|⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅⟩
  · exact Or.inl ⟨h₁,inside_sound hn ha hb h₂,h₃,h₄,h₅,by simp [h₆]⟩
  · exact Or.inr ⟨h₁,inside_sound hn ha hb h₂,h₃,h₄,h₅⟩




def neighbors (p : Sq) : List Sq := dirs.map (fun d => (p.1+d.1,p.2+d.2))
theorem neighbor_ok {p u : Sq} : u ∈ neighbors p ↔ near p u = true := by
  simp [neighbors,dirs,near,Prod.ext_iff,abs_le]; omega

def replies (l r : ℕ) (w q b : Sq) : List Sq :=
  (neighbors b).filter fun u => inside l r u && decide (u≠w) && !near u w &&
    (decide (u=q) || !atk w q u)
def bounded (b : Sq) := decide (-3 ≤ b.1 ∧ b.1 ≤ 3 ∧ b.2 ≤ 3)
theorem reply_ok {n : ℕ} {a : ℤ} {w q b u : Sq}
    (hn : 5 ≤ n) (ha : 0 ≤ a) (hb : a < n) (hlim : bounded b=true) :
    u ∈ replies (L a) (R n a) w q b ↔ BMove n (tr a w) (tr a q) (tr a b) (tr a u) := by
  simp only [replies,List.mem_filter,neighbor_ok,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',BMove,ne_eq,tr_eq,← near_ok,← atk_ok]
  constructor
  · rintro ⟨hj,⟨⟨hi,hnw⟩,hna⟩,hq⟩
    exact ⟨inside_sound hn ha hb hi,hj,hnw,by simpa using hna,by simpa using hq⟩
  · rintro ⟨hi,hj,hnw,hna,hq⟩
    refine ⟨hj,⟨⟨inside_complete hi ?_ ?_,hnw⟩,by simpa using hna⟩,by simpa using hq⟩ <;>
      simp [near,bounded,abs_le] at hj hlim <;> omega

-- k counts White moves still available after the last White move.
def pick (l r k : ℕ) (w q b : Sq) : Sq × Sq :=
  if k=4 then ((b.1,3),q) else
  if k=3 then (if inside l r (2*w.1,2) then (2*w.1,2) else (0,2),q) else
  if k=2 then
    if w.1=0 then (w,(if l=1 then 3 else -3,0))
    else if b.1=w.1 then (w,(0,0)) else (w,(0,4))
  else (w,(0,0))

def ok (l r : ℕ) : ℕ → Sq → Sq → Sq → Bool
  | 0,w,q,b => bounded b && atk w q b && (replies l r w q b).isEmpty
  | k+1,w,q,b =>
    let rs := replies l r w q b
    bounded b && (atk w q b || !rs.isEmpty) &&
      rs.all (fun s =>
        let m := pick l r (k+1) w q s
        decide (s≠q) && white l r w q s m.1 m.2 && ok l r k m.1 m.2 s)

def After (n k : ℕ) (w q b : Sq) : Prop :=
  (Attacked w q b ∨ ∃ t, BMove n w q b t) ∧ ∀ t, BMove n w q b t → t≠q ∧ Win n k w q t

theorem unshift (a : ℤ) (t : Sq) : ∃ u, t=tr a u :=
  ⟨(t.1-a,t.2),by simp [tr]⟩

theorem sound {n : ℕ} {a : ℤ} (hn : 5 ≤ n) (ha : 0 ≤ a) (hb : a < n) (k : ℕ) :
    ∀ w q b, ok (L a) (R n a) k w q b = true → After n k (tr a w) (tr a q) (tr a b) := by
  induction k with
  | zero =>
    intro w q b h
    simp only [ok,Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨hlim,hc⟩,hem⟩ := h
    refine ⟨Or.inl (atk_ok.mp hc),?_⟩
    intro t ht
    obtain ⟨u,rfl⟩ := unshift a t
    have hm := (reply_ok hn ha hb hlim).mpr ht
    simp [hem] at hm
  | succ k ih =>
    intro w q b h
    simp only [ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hlim,hlive⟩,hall⟩ := h
    constructor
    · rcases hlive with hc|hle
      · exact Or.inl (atk_ok.mp hc)
      · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (by simpa using hle :
            replies (L a) (R n a) w q b ≠ [])
        exact Or.inr ⟨tr a u,(reply_ok hn ha hb hlim).mp hu⟩
    · intro t ht
      obtain ⟨u,rfl⟩ := unshift a t
      obtain ⟨⟨hnq,hw⟩,hok⟩ := hall u ((reply_ok hn ha hb hlim).mpr ht)
      let m := pick (L a) (R n a) (k+1) w q u
      refine ⟨by simpa using hnq,tr a m.1,tr a m.2,white_ok hn ha hb hw,?_⟩
      exact ih m.1 m.2 u hok

-- Each cell is a side-boundary signature, not a sampled board size.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem signatures (l r : ℕ) (hl : l≤4) (hr : r≤4) (hw : 4≤l+r) :
    ok l r 4 (0,4) (0,3) (0,2) = true := by
  interval_cases l <;> interval_cases r <;> first | omega | decide

theorem bridge_after {n : ℕ} {a : ℤ} (hn : 5≤n) (ha : 0≤a) (hb : a<n) :
    After n 4 (tr a (0,4)) (tr a (0,3)) (tr a (0,2)) := by
  apply sound hn ha hb
  apply signatures <;> simp [L,R]; omega

/-- In any legal entry from which the queen can interpose between the aligned kings,
    the two-move compression and three-move finish use at most five White moves. -/
theorem bridge_win_five {n : ℕ} {a : ℤ} {q : Sq} (hn : 5≤n) (ha : 0≤a) (hb : a<n)
    (entry : WMove n (a,4) q (a,2) (a,4) (a,3)) : Win n 5 (a,4) q (a,2) := by
  refine ⟨(a,4),(a,3),entry,?_⟩
  simpa only [After,tr,add_zero] using bridge_after hn ha hb

-- Independent three-move contract at the handoff: no reference to how the
-- random/opponent choices were ordered in a search, and no reachability assumption.
def handoffOK (l r : ℕ) (s f : ℤ) : Bool :=
  let m := pick l r 3 (s,3) (0,3) (f,0)
  white l r (s,3) (0,3) (f,0) m.1 m.2 && ok l r 2 m.1 m.2 (f,0)
def handoffBank (l r : ℕ) : Bool :=
  [(-1:ℤ),1].all fun s => [s,2*s].all fun f =>
    !(inside l r (s,3) && inside l r (f,0)) || handoffOK l r s f
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem handoffSignatures (l r : ℕ) (hl : l≤4) (hr : r≤4) (hw : 4≤l+r) :
    handoffBank l r = true := by
  interval_cases l <;> interval_cases r <;> first | omega | decide

theorem handoff_win_three {n : ℕ} {a s f : ℤ} (hn : 5≤n) (ha : 0≤a) (hb : a<n)
    (hs : s = -1 ∨ s=1) (hf : f=s ∨ f=2*s)
    (hw : OnBoard n (tr a (s,3))) (hbk : OnBoard n (tr a (f,0))) :
    Win n 3 (tr a (s,3)) (tr a (0,3)) (tr a (f,0)) := by
  have h := handoffSignatures (L a) (R n a) (Nat.min_le_left ..) (Nat.min_le_left ..)
      (by simp [L,R]; omega)
  simp only [handoffBank,List.all_eq_true] at h
  have hs' : s ∈ [(-1:ℤ),1] := by simpa using hs
  have hf' : f ∈ [s,2*s] := by simpa using hf
  have hw' := inside_complete hw (by dsimp; omega) (by change (3:ℤ)≤4; decide)
  have hb' := inside_complete hbk (by dsimp; omega) (by change (0:ℤ)≤4; decide)
  have h' := h s hs' f hf'
  simp only [hw',hb', Bool.and_self,Bool.not_true,Bool.false_or,
    handoffOK,Bool.and_eq_true] at h'
  let m := pick (L a) (R n a) 3 (s,3) (0,3) (f,0)
  exact ⟨tr a m.1,tr a m.2,white_ok hn ha hb h'.1,sound hn ha hb 2 _ _ _ h'.2⟩

/-- A whole rank of usable pre-compression queen squares is available, not
    just one exhibited start. For relevance as an OEIS start additionally impose Start. -/
theorem rank_four_win {n : ℕ} {a v : ℤ} (hn : 5≤n) (ha : 0≤a) (hb : a<n)
    (hne : v≠a) : Win n 5 (a,4) (v,3) (a,2) := by
  apply bridge_win_five hn ha hb
  refine Or.inr ⟨rfl,by simp [OnBoard]; omega,by simp,by simp,?_⟩
  by_cases h : v<a
  · refine ⟨(1,0),by decide,(a-v).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simp
  · refine ⟨(-1,0),by decide,(v-a).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simp

#print axioms bridge_win_five
#print axioms handoff_win_three
#print axioms rank_four_win





-- Exact black replies to the two compression moves, at ANY height.
def up (z : ℤ) (p : Sq) : Sq := (p.1,z+p.2)
@[simp] theorem up_eq {z : ℤ} {p q : Sq} : up z p = up z q ↔ p=q := by simp [up,Prod.ext_iff]
theorem up_ray (z : ℤ) (q d : Sq) (k : ℕ) :
    along (up z q) d k = up z (along q d k) := by simp [up,along,add_assoc]
theorem atk_up {z : ℤ} {w q b : Sq} :
    Attacked (up z w) (up z q) (up z b) ↔ Attacked w q b := by
  constructor
  · rintro ⟨d,hd,k,hk,he,hh⟩
    change up z b = along (up z q) d k at he
    rw [up_ray,up_eq] at he
    refine ⟨d,hd,k,hk,he,?_⟩
    intro j h₁ h₂
    have h := hh j h₁ h₂
    change along (up z q) d j ≠ up z w at h
    rw [up_ray,ne_eq,up_eq] at h; exact h
  · rintro ⟨d,hd,k,hk,he,hh⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change up z b = along (up z q) d k
      rw [up_ray,up_eq]; exact he
    · intro j h₁ h₂
      change along (up z q) d j ≠ up z w
      rw [up_ray,ne_eq,up_eq]; exact hh j h₁ h₂
theorem near_up {z : ℤ} {p q : Sq} : KAdj (up z p) (up z q) ↔ KAdj p q := by
  simp [KAdj,Prod.ext_iff,up]
def offset (a z : ℤ) (p : Sq) := up z (tr a p)
def raw (w q b : Sq) := (neighbors b).filter (fun u =>
  decide (u≠w) && !near u w && (decide (u=q) || !atk w q u))
theorem raw_ok {n : ℕ} {a z : ℤ} {w q b u : Sq} :
    BMove n (offset a z w) (offset a z q) (offset a z b) (offset a z u) ↔
      OnBoard n (offset a z u) ∧ u ∈ raw w q b := by
  simp only [BMove,offset,near_up,ne_eq,up_eq,tr_eq,atk_up,← near_ok,← atk_ok,
    raw,List.mem_filter,neighbor_ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Bool.eq_false_iff,and_assoc]

theorem first_raw : raw (0,4) (0,3) (0,2) = [(1,1),(-1,1)] := by decide
theorem second_raw {s : ℤ} (hs : s=1 ∨ s= -1) :
    raw (s,3) (0,3) (s,1) = [(s,0),(2*s,0)] := by rcases hs with rfl|rfl <;> decide

/-- Set h=z+2: the first interposing check forces the black king from h to h-1. -/
theorem compression_first (n : ℕ) (a z : ℤ) (t : Sq) :
    BMove n (a,z+4) (a,z+3) (a,z+2) t ↔
      OnBoard n t ∧ (t=(a+1,z+1) ∨ t=(a-1,z+1)) := by
  let u : Sq := (t.1-a,t.2-z)

  have eq := raw_ok (n:=n) (a:=a) (z:=z) (w:=(0,4)) (q:=(0,3)) (b:=(0,2)) (u:=u)
  rw [first_raw] at eq
  simp [offset,tr,up,u,Prod.ext_iff] at eq ⊢
  rw [eq]; apply and_congr_right; intro _; omega

/-- The following king step then forces the black king from h-1 to h-2. -/
theorem compression_second (n : ℕ) (a z s : ℤ) (hs : s=1 ∨ s= -1) (t : Sq) :
    BMove n (a+s,z+3) (a,z+3) (a+s,z+1) t ↔
      OnBoard n t ∧ (t=(a+s,z) ∨ t=(a+2*s,z)) := by
  let u : Sq := (t.1-a,t.2-z)
  have eq := raw_ok (n:=n) (a:=a) (z:=z) (w:=(s,3)) (q:=(0,3)) (b:=(s,1)) (u:=u)
  rw [second_raw hs] at eq
  simp [offset,tr,up,u,Prod.ext_iff] at eq ⊢
  rw [eq]; apply and_congr_right; intro _; omega

#print axioms compression_first
#print axioms compression_second




/-- True OEIS starting positions, including black not originally in check. -/
theorem rank_four_start_win {n : ℕ} {a v : ℤ} (hn : 5≤n)
    (ha : 0≤a ∧ a<n) (hv : 0≤v ∧ v<n) (gap : v+2≤a ∨ a+2≤v) :
    Start n (a,4) (v,3) (a,2) ∧ Win n 5 (a,4) (v,3) (a,2) := by
  refine ⟨?_,rank_four_win hn ha.1 ha.2 (by omega)⟩
  refine ⟨?_,?_,?_,by simp,by simp,by simp,by simp [KAdj],?_⟩
  · simp [OnBoard]; omega
  · simp [OnBoard]; omega
  · simp [OnBoard]; omega
  · rintro ⟨d,hd,k,hk,he,_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prod.ext_iff] at he <;> omega

#print axioms rank_four_start_win
end OMA.S_oeis_a225551.EdgeBridge
