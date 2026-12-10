import L70Endpoint
import L69Cert

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
open private legalOff57 from L57Vane
open private keepStatic68 from L68Moves
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false

def pt71 (l : ℕ) (x y : ℤ) : P45 := ((l:ℤ)+x,(l:ℤ)+y)
def uf71 (m : ℤ) : R45 := fun _ => m

local macro "geo71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))

theorem kMove71 {l : ℕ} {x y u v a b c d : ℤ}
    (on : OnBoard (2*l+1) (pt71 l u v))
    (adj : KAdj (x,y) (u,v)) (queen : (u,v)≠(a,b)) (black : ¬close57 (u,v) (c,d)) :
    WMove (2*l+1) (pt71 l x y) (pt71 l a b) (pt71 l c d) (pt71 l u v) (pt71 l a b) := by
  refine Or.inl ⟨rfl,on,?_,?_,?_,?_⟩ <;> geo71

theorem reply71 {l : ℕ} {x y a b c d e f : ℤ}
    (on : OnBoard (2*l+1) (pt71 l e f))
    (adj : KAdj (c,d) (e,f)) (sep : ¬close57 (e,f) (x,y)) (ray : ¬DefenseLine (a,b) (e,f)) :
    BMove (2*l+1) (pt71 l x y) (pt71 l a b) (pt71 l c d) (pt71 l e f) ∧
    pt71 l e f≠pt71 l a b := by
  exact legalOff57 on (by geo71) (by geo71) (by geo71)

theorem oneRay71 {l : ℕ} {w b q d : P45} {t : ℕ}
    (dir : d∈dirs) (pos : 1≤t)
    (on : OnBoard (2*l+1) (add45 (pt71 l q.1 q.2) ((t:ℤ)*d.1,(t:ℤ)*d.2)))
    (wq : add45 q ((t:ℤ)*d.1,(t:ℤ)*d.2)≠w)
    (bq : add45 q ((t:ℤ)*d.1,(t:ℤ)*d.2)≠b)
    (clear : ∀ i : ℕ, 1≤i → i<t →
       add45 q ((i:ℤ)*d.1,(i:ℤ)*d.2)≠w ∧ add45 q ((i:ℤ)*d.1,(i:ℤ)*d.2)≠b) :
    WMove (2*l+1) (pt71 l w.1 w.2) (pt71 l q.1 q.2) (pt71 l b.1 b.2)
      (pt71 l w.1 w.2) (add45 (pt71 l q.1 q.2) ((t:ℤ)*d.1,(t:ℤ)*d.2)) := by
  refine Or.inr ⟨rfl,on,?_,?_,d,dir,t,pos,rfl,?_⟩
  · simpa [add45,pt71,Prod.ext_iff,add_assoc] using wq
  · simpa [add45,pt71,Prod.ext_iff,add_assoc] using bq
  · intro i lo hi hit
    have h := clear i lo hi
    rcases hit with W|B
    · exact h.1 (by simpa [add45,pt71,Prod.ext_iff,add_assoc] using W)
    · exact h.2 (by simpa [add45,pt71,Prod.ext_iff,add_assoc] using B)

/-- A general local aid: the on-board obligation follows from the
same nonnegative floor bounds used by the finite pane. -/
theorem keepTranslated71 {n k : ℕ} {F : R45} {O Q w b : P45} {R : List P45}
    (nn : ∀ s, 0≤F s) (shape : Static61 Q R)
    (fits : ∀ f∈R, floors45 n F (add45 O f)) (mem : b∈R) :
    Keep45 n (floors45 n F) (add45 O Q) k w (add45 O b) := by
  have shape' : Static61 (add45 O Q) (R.map (add45 O)) := by
    apply staticShift61
    rwa [subAdd61]
  have hold (f : P45) (hf : f∈R.map (add45 O)) : floors45 n F f := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact fits p hp
  exact keepStatic68 shape' (fun f hf => boardFrom45 nn (hold f hf)) hold
    (List.mem_map.mpr ⟨b,mem,rfl⟩)

def boxIn71 : List P45 := [(-2,0),(-2,1),(-1,0),(-1,1)]

/-- All Queen destinations in this ray category (not just the slide
of length two) share one Black reply towards the interior. For an
eastern zero layer, no east fee is needed, and all faces have at
least two layers after the normal debit. -/
theorem inwardFlat71 {l k : ℕ} {x a : ℤ}
    (hx : 3≤x) (hL : x+2≤(l:ℤ)) (lead : 2≤a) :
    let G := dec68 (uf71 ((l:ℤ)-x)) none
    let q := pt71 l (x+a) 2
    let w := pt71 l (x-2) (-1)
    let f := pt71 l (x-1) 1
    BMove (2*l+1) w q (pt71 l x 0) f ∧ f≠q ∧
    (∀ s, G s+2≤sideDist42 (2*l+1) s f) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) G) q k w f := by
  dsimp only
  have fits (p : P45) (mem : p∈boxIn71) :
      floors45 (2*l+1) (dec68 (uf71 ((l:ℤ)-x)) none) (add45 (pt71 l x 0) p) := by
    simp [boxIn71] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> geo71
  have geom : Static61 (a,2) boxIn71 := by
    have base := (reserveCertified69 (by decide : reserveCheck69 (2,2) boxIn71=true)).2
    refine ⟨?_,base⟩
    intro p hp
    simp [boxIn71] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> geo71
  have k0 := keepTranslated71 (k:=k) (O:=pt71 l x 0) (w:=pt71 l (x-2) (-1))
    (fun _ => by geo71) geom fits (by decide : ((-1,1):P45)∈boxIn71)
  have r := reply71 (l:=l) (x:=x-2) (y:=(-1)) (a:=x+a) (b:=2) (c:=x) (d:=0)
    (e:=x-1) (f:=1) (by geo71) (by geo71) (by geo71) (by geo71)
  exact ⟨r.1,r.2,(by intro s; cases s <;> geo71),by simpa [pt71,add45,sub_eq_add_neg,add_assoc] using k0⟩

/-- The inward seat uses the existing ledger without resetting R or P.
From its two-layer reserve any next legal King reply still has Stock. -/
theorem inwardBilled71 {l k z p : ℕ} {M R : R45} {x a : ℤ}
    (hx : 3≤x) (hL : x+2≤(l:ℤ)) (lead : 2≤a)
    (old : Bill68 M (uf71 ((l:ℤ)-x)) R z p) :
    let G := dec68 (uf71 ((l:ℤ)-x)) none
    let q := pt71 l (x+a) 2
    let w := pt71 l (x-2) (-1)
    let f := pt71 l (x-1) 1
    BMove (2*l+1) w q (pt71 l x 0) f ∧ f≠q ∧
    Warm70 (2*l+1) k G w q f ∧ Bill68 M G R (z+1) p ∧
    ∀ g, KAdj f g → Stock68 (2*l+1) G g := by
  dsimp only
  obtain ⟨rep,nq,extra,keep⟩ := inwardFlat71 (k:=k) hx hL lead
  refine ⟨rep,nq,⟨fun s => ?_,keep⟩,billFree68 old,?_⟩
  · have h := extra s
    omega
  · intro g hop s
    have h := extra s
    have j := (abs_le.mp (kingSide42 (n:=2*l+1) s hop)).2
    omega

#print axioms keepTranslated71
#print axioms inwardFlat71
#print axioms inwardBilled71
end OMA.S_oeis_a225551.SolLower71