import U92Bay
import U92Geometry

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun SolLower45 SolLower90 SolUpper91
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

local macro "pivot92" : tactic =>
  `(tactic| (simp [stage92,stageLeft92,stageTime92,Arm90.w,Arm90.q,Arm90.b,Arm90.fit,
    Arm90.cross,Arm90.copy,Back90,Belt92.w,Belt92.q,Belt92.b,Belt92.D,Belt92.cost,
    Belt92.fit,Bank92,BayRoom92,OnBoard,Prod.ext_iff] at * <;> omega))

theorem stageMenu92 {r V m : ℕ} (size : 9≤V ∧ V≤2*r+6) (width : m≤2*r+8) (f : P45) :
    let a := stage92 r V m
    BMove (4*r+15) a.w a.q a.b f ↔ f=(a.u-3,a.v-1) ∨ f=(a.u-3,a.v-2) ∨ f=(a.u-1,a.v-2) := by
  dsimp only
  have fits : (stage92 r V m).fit (4*r+15) := by pivot92
  rw [armedReplies90 fits]
  rcases f with ⟨x,y⟩
  constructor
  · rintro (a|⟨d,e,c,b⟩) <;> pivot92
  · intro e
    rcases e with eq|eq|eq
    · exact Or.inr ⟨1,0,by pivot92,by pivot92⟩
    · exact Or.inr ⟨1,1,by pivot92,by pivot92⟩
    · exact Or.inl (by pivot92)

/-- On a known Black move, commit the long horizontal Queen slide.
The continuation thereafter is an After proof for every Black reply. -/
private theorem flipBranch92 {r V m : ℕ} {d : ℤ} {s : Bool}
    (large : 14≤r) (roof : 9≤V ∧ V≤10) (where_ : 11≤m ∧ m≤r-3)
    (files : d=2 ∨ d=4 ∨ d=5) :
    let a := stage92 r V m
    let c : Belt92 := ⟨a.i,a.u-d,a.v,s⟩
    Win (4*r+15) (stageLeft92 r V m) a.w a.q c.b := by
  dsimp only
  let a := stage92 r V m
  let c : Belt92 := ⟨a.i,a.u-d,a.v,s⟩
  change Win (4*r+15) (stageLeft92 r V m) a.w a.q c.b
  let j := stageLeft92 r V m-1
  have time : j+1=stageLeft92 r V m := by dsimp [j];pivot92
  have keep : Bank92 (4*r+15) j c := by dsimp [c,a,j];pivot92
  have room : BayRoom92 (4*r+15) 15 13 c := by dsimp [c,a];pivot92
  have under : c.v≤11 := by dsimp [c,a];pivot92
  have mv : WMove (4*r+15) a.w a.q c.b c.w c.q := by
    right
    refine ⟨rfl,?_,?_,?_,?_⟩
    · dsimp [c,a];pivot92
    · dsimp [c,a];pivot92
    · cases s <;> dsimp [c,a] <;> pivot92
    · refine ⟨(-1,0),by decide,d.toNat,by omega,?_,?_⟩
      · dsimp [c,a];pivot92
      · intro l _ _ blocks
        cases s <;> dsimp [c,a] at * <;> pivot92
  have post := through1192 (by omega : 12<4*r+15) keep room under
  rw [←time]
  exact ⟨c.w,c.q,mv,post.1,post.2⟩

/-- The scale-free pre-failure band. On the old horizontal leg the
three Black moves permit slides of 5, 4 and 2 files respectively.
No clock is borrowed between branches. -/
theorem flipBand92 {r V m : ℕ} (large : 14≤r) (roof : 9≤V ∧ V≤10)
    (where_ : 11≤m ∧ m≤r-3) :
    let a := stage92 r V m
    After (4*r+15) (stageLeft92 r V m) a.w a.q a.b := by
  dsimp only
  have fit : (stage92 r V m).fit (4*r+15) := by pivot92
  refine ⟨Or.inr (armedLive90 fit),?_⟩
  intro f rep
  refine ⟨armedKeepsQueen90 fit rep,?_⟩
  have menu := (stageMenu92 (r:=r) (V:=V) (m:=m) (by omega) (by omega) f).1 rep
  rcases menu with eq|eq|eq <;> rw [eq]
  · have loc : (stage92 r V m).u-5+2=(stage92 r V m).u-3 := by omega
    simpa [Belt92.b,loc] using
      flipBranch92 (r:=r) (V:=V) (m:=m) (d:=5) (s:=true) large roof where_ (by omega)
  · have loc : (stage92 r V m).u-4+1=(stage92 r V m).u-3 := by omega
    simpa [Belt92.b,loc] using
      flipBranch92 (r:=r) (V:=V) (m:=m) (d:=4) (s:=false) large roof where_ (by omega)
  · have loc : (stage92 r V m).u-2+1=(stage92 r V m).u-1 := by omega
    simpa [Belt92.b,loc] using
      flipBranch92 (r:=r) (V:=V) (m:=m) (d:=2) (s:=false) large roof where_ (by omega)

/-- The original late-line witness is now covered at its last
affordable square, including alternative Black responses there. -/
theorem repairLast92 {r V : ℕ} (size : 14≤r) (roof : 9≤V ∧ V≤10) :
    let a := stage92 r V (r-3)
    let k := stageLeft92 r V (r-3)
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (stageTime92 r V (r-3))
      (earlyArm90 (2*r+8)) a ∧
    upperT90 (4*r+15)-5=stageTime92 r V (r-3)+k ∧ After (4*r+15) k a.w a.q a.b := by
  dsimp only
  exact ⟨stageTrace92 (by omega) (by omega), (stageClock92 (by omega) (by omega)).1,
    flipBand92 size roof (by omega)⟩

/-- At the White position one actual move earlier, commit the copy
before the opponent's reply. This witnesses the correct quantifier. -/
theorem commitBefore92 {r V m : ℕ} (size : 14≤r) (roof : 9≤V ∧ V≤10)
    (where_ : 11≤m ∧ m≤r-3) :
    let a := stage92 r V (m-1)
    let c := stage92 r V m
    BMove (4*r+15) a.w a.q a.b c.b ∧
    Win (4*r+15) (stageLeft92 r V m+1) a.w a.q c.b := by
  dsimp only
  let a := stage92 r V (m-1)
  let c := stage92 r V m
  change BMove (4*r+15) a.w a.q a.b c.b ∧ Win (4*r+15) (stageLeft92 r V m+1) a.w a.q c.b
  have ac : a.copy 1 0=c := by dsimp [a,c];pivot92
  have geo : a.fit (4*r+15) := by dsimp [a];pivot92
  have choice : Back90 a 1 0 := Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  have rep := (armedReplies90 geo).2 (Or.inr ⟨1,0,choice,by rw [ac]⟩)
  have wm := (queenOnBack90 geo choice (by dsimp [a];pivot92) (by dsimp [a];pivot92)).1
  have after : After (4*r+15) (stageLeft92 r V m) c.w c.q c.b := flipBand92 size roof where_
  exact ⟨rep,c.w,c.q,by simpa only [ac] using wm,after.1,after.2⟩

theorem repaired34392 : After 343 100 (169,4) (96,11) (94,10) := by
  exact (repairLast92 (r:=82) (V:=10) (by decide) (by decide)).2.2

theorem repaired65592 : After 655 178 (325,4) (174,11) (172,10) := by
  exact (repairLast92 (r:=160) (V:=10) (by decide) (by decide)).2.2

theorem white34392 : Win 343 101 (169,4) (97,11) (94,10) := by
  exact (commitBefore92 (r:=82) (V:=10) (m:=79) (by decide) (by decide) (by decide)).2

theorem white65592 : Win 655 179 (325,4) (175,11) (172,10) := by
  exact (commitBefore92 (r:=160) (V:=10) (m:=157) (by decide) (by decide) (by decide)).2

#print axioms stageMenu92
#print axioms flipBand92
#print axioms repairLast92
#print axioms commitBefore92
#print axioms repaired34392
#print axioms repaired65592
#print axioms white34392
#print axioms white65592
end OMA.S_oeis_a225551.SolUpper92
