import NearWestCorner

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unnecessarySeqFocus false

def cornerBytesNW : ByteArray := (include_str "corner-book.txt").toUTF8
def cornerEntryBytesNW : ByteArray := (include_str "corner-entry.txt").toUTF8
def cornerCountNW : ℕ := 332507

def fourDigitsNW (bs : ByteArray) (p : ℕ) : ℕ :=
  digit110 bs p+64*digit110 bs (p+1)+4096*digit110 bs (p+2)+262144*digit110 bs (p+3)

def cornerRowsNW : Read110 := fun i =>
  let base := 47*i
  let get := fun p => digit110 cornerBytesNW (base+p)
  let point := fun p => ((get p:ℤ)-8,((get (p+1)):ℤ)-8)
  ⟨get 0,get 1,get 2,point 3,point 5,point 7,point 9,
    (fun s=>fourDigitsNW cornerBytesNW (base+11+4*s)),cornerCountNW,cornerCountNW⟩

def cornerIdNW (x y a b c d : ℕ) : ℕ :=
  let i := ((((y*11+x)*9+a)*4+b)*11+c)*3+d
  fourDigitsNW cornerEntryBytesNW (4*i)

def cornerHeadNW (x y a b c d : ℕ) : Prop :=
  let r := cornerRowsNW (cornerIdNW x y a b c d)
  let wr := deepRowsNW (deepIdNW x a b c d)
  let w : P := ((a:ℤ)-4,(b:ℤ)+4)
  let q : P := ((c:ℤ)+1,(d:ℤ)-3)
  deepGateNW x w q → 0≤(y:ℤ)+q.2 →
    wr.north≤y ∨ (cornerIdNW x y a b c d<cornerCountNW ∧ r.x=x ∧ r.y=y ∧ r.w=w ∧ r.q=q ∧ r.rank≤24)

instance (x y a b c d : ℕ) : Decidable (cornerHeadNW x y a b c d) :=
  by unfold cornerHeadNW; infer_instance

def cornerChunkNW (c : ℕ) : Bool :=
  (List.range (min 4096 (cornerCountNW-4096*c))).all
    (fun d=>cornerCheckNW cornerRowsNW cornerCountNW (4096*c+d))

def cornerPackNW : Bool :=
  decide (cornerBytesNW.size=47*cornerCountNW ∧ cornerEntryBytesNW.size=4*15*11*9*4*11*3) &&
  (List.range 82).all cornerChunkNW &&
  (List.range 11).all (fun x => (List.range 15).all (fun y =>
    (List.range 9).all (fun a => (List.range 4).all (fun b =>
     (List.range 11).all (fun c => (List.range 3).all (fun d => decide (cornerHeadNW x y a b c d)))))))

theorem cornerPackedNW : cornerPackNW=true := by native_decide

theorem cornerTailOKNW : ∀ j<cornerCountNW, cornerCheckNW cornerRowsNW cornerCountNW j=true := by
  intro j jj
  have h := cornerPackedNW
  simp only [cornerPackNW,Bool.and_eq_true] at h
  let c := j/4096
  let d := j%4096
  have eq : 4096*c+d=j := by dsimp [c,d];omega
  have cb : c<82 := by dsimp [c,cornerCountNW] at *;omega
  have db : d<min 4096 (cornerCountNW-4096*c) := by simp [d];omega
  have atC := List.all_eq_true.mp h.1.2 c (List.mem_range.mpr cb)
  have atD := List.all_eq_true.mp atC d (List.mem_range.mpr db)
  rwa [eq] at atD

theorem cornerHeadOKNW {x y a b c d : ℕ}
    (hx : x<11) (hy : y<15) (ha : a<9) (hb : b<4) (hc : c<11) (hd : d<3) :
    cornerHeadNW x y a b c d := by
  have h := cornerPackedNW
  simp only [cornerPackNW,Bool.and_eq_true] at h
  have atX := List.all_eq_true.mp h.2 x (List.mem_range.mpr hx)
  have atY := List.all_eq_true.mp atX y (List.mem_range.mpr hy)
  have atA := List.all_eq_true.mp atY a (List.mem_range.mpr ha)
  have atB := List.all_eq_true.mp atA b (List.mem_range.mpr hb)
  have atC := List.all_eq_true.mp atB c (List.mem_range.mpr hc)
  exact of_decide_eq_true (List.all_eq_true.mp atC d (List.mem_range.mpr hd))

attribute [irreducible] cornerRowsNW

/-- The actual board's northwest floor is allowed to cut off replies.
For states far enough from it, keep the already-checked west-only proof. -/
theorem cornerReceiveNW {n : ℕ} (large : 42≤n) {x y : ℕ} {w q : P}
    (hx : x<11) (ww : -4≤w.1 ∧ w.1≤4 ∧ 4≤w.2 ∧ w.2≤7)
    (qq : 1≤q.1 ∧ q.1≤11 ∧ -3≤q.2 ∧ q.2≤-1)
    (gate : deepGateNW x w q) (low : 0≤(y:ℤ)+q.2) (high : y+17<n) :
    Win n 24 (shift110 x y w) (shift110 x y q) ((x:ℤ),(y:ℤ)) := by
  by_cases wide : 15≤y
  · exact deepReceiveNW (by omega) hx ww qq gate (by omega) (by omega)
  let a := (w.1+4).toNat
  let b := (w.2-4).toNat
  let c := (q.1-1).toNat
  let d := (q.2+3).toNat
  have W : ((a:ℤ)-4,(b:ℤ)+4)=w := by simp [a,b,Prod.ext_iff];omega
  have Q : ((c:ℤ)+1,(d:ℤ)-3)=q := by simp [c,d,Prod.ext_iff];omega
  have ha : a<9 := by dsimp [a];omega
  have hb : b<4 := by dsimp [b];omega
  have hc : c<11 := by dsimp [c];omega
  have hd : d<3 := by dsimp [d];omega
  have proto := cornerHeadOKNW hx (by omega : y<15) ha hb hc hd
  simp only [cornerHeadNW,W,Q] at proto
  have low' : 0≤(y:ℤ)+((d:ℤ)-3) := by
    have e := congrArg Prod.snd Q
    dsimp at e
    omega
  rcases proto gate low' with west|⟨idx,xx,yy,w0,q0,rank⟩
  · have hp := deepHeadOKNW hx ha hb hc hd
    simp only [deepHeadNW,W,Q] at hp
    obtain ⟨ind,xx,w0,q0,rank,_,sp⟩ := hp gate
    let j := deepIdNW x a b c d
    change j<deepCountNW at ind
    change (deepRowsNW j).rank≤24 at rank
    change (deepRowsNW j).x=x at xx
    change (deepRowsNW j).w=w at w0
    change (deepRowsNW j).q=q at q0
    change (deepRowsNW j).north≤y at west
    change (deepRowsNW j).west≤17 at sp
    have mn : ((deepRowsNW j).north:ℤ)≤y := by omega
    have ms : (y:ℤ)+((deepRowsNW j).west:ℤ)<n := by omega
    have v := padSoundNW deepRowsNW deepCountNW deepTailOKNW n (by omega)
      (deepRowsNW j).rank (j:=j) (y:=y) ind rfl mn ms
    rw [xx,w0,q0] at v
    exact liftBudget v rank
  · let j := cornerIdNW x y a b c d
    change j<cornerCountNW at idx
    change (cornerRowsNW j).rank≤24 at rank
    change (cornerRowsNW j).x=x at xx
    change (cornerRowsNW j).y=y at yy
    change (cornerRowsNW j).w=w at w0
    change (cornerRowsNW j).q=q at q0
    have v := cornerSoundNW cornerRowsNW cornerCountNW cornerTailOKNW n large
      (cornerRowsNW j).rank (j:=j) idx rfl
    rw [xx,yy,w0,q0] at v
    exact liftBudget v rank

#print axioms cornerPackedNW
#print axioms cornerReceiveNW
end OMA.S_oeis_a225551.NearWestTrial
