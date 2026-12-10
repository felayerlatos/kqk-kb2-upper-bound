import L69NWCases

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private keepStatic68 from L68Moves
open private legalOff57 from L57Vane
open private boardFrom45 from L45Rect
set_option linter.unnecessarySeqFocus false

/-- After the twelfth step of a ray from (-2,-3), all nonconstant
ray strips are outside the support pane. This is a proof for arbitrary
slide length, not a bound on the allowed White move. -/
theorem nwLongRay69 {d p : P45} {len : ℕ} (hd : d∈dirs) (long : 12≤len)
    (cell : nwPane69 p) :
    DefenseLine (walkRay69 (-2,-3) d len) p ↔ DefenseLine (walkRay69 (-2,-3) d 12) p := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [DefenseLine,walkRay69,nwPane69] at * <;> omega

theorem nwRayReady69 {d : P45} {len : ℕ} (hd : d∈dirs) (pos : 0<len) :
    close57 (0,0) (walkRay69 (-2,-3) d len) ∨
      ∃ a, NWGood69 (walkRay69 (-2,-3) d len) a := by
  by_cases short : len≤11
  · let i : Fin 11 := ⟨len-1,by omega⟩
    have h : i.val+1=len := by dsimp [i]; omega
    exact nwCheckSound69 (by simpa only [h] using nwShortAll69 hd i)
  · rcases nwCheckSound69 (nwFarAll69 hd) with close|⟨a,ha,mem,pane,ready⟩
    · exfalso
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [walkRay69,close57] at close
    · refine Or.inr ⟨a,ha,mem,pane,?_,ready.2⟩
      intro p hp bad
      exact ready.1 p hp ((nwLongRay69 hd (by omega) (pane p hp)).mp bad)

def nwSeat69 (O : P45) : P45 := add45 O (-1,1)

/-- Choose NW in the original two-face fork. If White's next move
is a Queen move (arbitrary slide length), take a hanging Queen or
recover the one spared layer with normal cost and a true Keep reserve.
This is not an assertion about Queen moves after intervening King turns. -/
theorem nwImmediateQueen69 {n k : ℕ} {O Q : P45} (room : Room69 n O)
    (m : WMove n (add45 O wNew69) (add45 O qTwo69) (nwSeat69 O) (add45 O wNew69) Q) :
    ∃ f, BMove n (add45 O wNew69) Q (nwSeat69 O) f ∧
      (f=Q ∨ Stock68 n (dec68 (frame69 n O twoMargin69) none) f ∧
        Keep45 n (floors45 n (dec68 (frame69 n O twoMargin69) none)) Q k (add45 O wNew69) f) := by
  rcases m with K|M
  · exact (K.2.2.1.1 rfl).elim
  let B := nwSeat69 O
  let W := add45 O wNew69
  let G := dec68 (frame69 n O twoMargin69) none
  let u := sub45 B Q
  have diff : Q≠B := M.2.2.2.1
  obtain ⟨d,hd,len,pos,reach,_⟩ := M.2.2.2.2
  have shift : u=walkRay69 (-2,-3) d len := by
    simp [qTwo69,add45,Prod.ext_iff] at reach
    simp [u,B,nwSeat69,sub45,add45,walkRay69,Prod.ext_iff]
    omega
  have opt : close57 (0,0) u ∨ ∃ a, NWGood69 u a := by rw [shift]; exact nwRayReady69 hd pos
  rcases opt with cap|⟨a,v⟩
  · have adj : KAdj B Q := by
      simp [u,sub45,close57,abs_le] at cap
      simp [KAdj,abs_le]
      exact ⟨Ne.symm diff,by omega⟩
    have safe : ¬close57 Q W := by
      simp [u,B,nwSeat69,sub45,add45,close57,abs_le] at cap
      simp [W,wNew69,add45,close57,abs_le]
      omega
    have away : Q≠W := by intro same; apply safe; simp [same,close57]
    exact ⟨Q,⟨M.2.1,adj,away,fun h => safe h.2,Or.inl rfl⟩,Or.inl rfl⟩
  · let f := add45 B a.first
    let R := a.cells.map (add45 B)
    have ready : Static61 Q R := staticShift61 v.2.2.2
    have mem : f∈R := List.mem_map.mpr ⟨a.first,v.2.1,rfl⟩
    have pos (s : Side42) : 0≤G s := by
      have w := room s
      cases s <;> simp [G,dec68,frame69,twoMargin69] <;> omega
    have cover (p : P45) (hp : p∈R) : floors45 n G p := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      have box := v.2.2.1 z hz
      intro s
      cases s <;> simp [nwPane69] at box <;>
        simp [G,B,nwSeat69,dec68,frame69,twoMargin69,sideDist42,add45] <;> omega
    have on (z : P45) (hz : z∈R) : OnBoard n z := boardFrom45 pos (cover z hz)
    have adj : KAdj B f := by
      have h := v.1.1
      simp [f,add45,abs_le,KAdj,Prod.ext_iff] at h ⊢
      omega
    have away : ¬close57 f W := by
      have h := v.1.1
      simp [KAdj,abs_le] at h
      simp [f,B,nwSeat69,W,wNew69,close57,abs_le,add45]
      omega
    obtain ⟨move,_⟩ := legalOff57 (on f mem) adj away (ready.1 f mem)
    refine ⟨f,move,Or.inr ⟨?_,keepStatic68 ready on cover mem⟩⟩
    intro s
    have h := v.1.1
    have west := v.1.2
    simp [KAdj,abs_le] at h
    cases s <;> simp [f,B,nwSeat69,dec68,frame69,twoMargin69,sideDist42,add45] <;> omega

#print axioms nwLongRay69
#print axioms nwRayReady69
#print axioms nwImmediateQueen69
end OMA.S_oeis_a225551.SolLower69