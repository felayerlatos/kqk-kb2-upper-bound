import SouthTurn
import EastHistory
import SouthSupport
namespace OMA.S_oeis_a225551.SouthTurn
open KnightRun Shared EastSwitch Delayed
set_option linter.unnecessarySeqFocus false

private theorem copies {n : ℕ} (k s d : ℕ) (u v : ℤ) (w q z : Sq)
    (len : k=s+d) (room : 7≤u-k ∧ u<n ∧ 2≤v-d ∧ v<n)
    (mount : WMove n w q (u-2,v-1) (2,2) (u,v)) (last : Replies (u-k) (v-d) z) :
    Line n (k+1) w q (u-2,v-1) (2,2) (u-k,v-d) z := by
  induction k generalizing s d u v w q with
  | zero =>
    obtain ⟨rfl,rfl⟩ : s=0 ∧ d=0 := by omega
    simpa using Line.step mount ((replies (n:=n) (u:=u) (v:=v) (by omega) z).2 (by simpa using last)) (.nil _ _ _)
  | succ k ih =>
    by_cases pure : 0<s
    · have one : Replies u v (u-3,v-1) := Or.inr (Or.inr rfl)
      have m:=remount (n:=n) (by omega) one (by omega)
      have mv : WMove n (2,2) (u,v) ((u-1)-2,v-1) (2,2) (u-1,v) := by
        convert m using 1 <;> simp [Prod.ext_iff] <;> omega
      have nxt:=ih (s-1) d (u-1) v _ _ (by omega) (by omega) mv
        (by rwa [show u-1-k=u-(k+1:ℕ) by omega])
      rw [show u-1-2=u-3 by omega] at nxt
      have h:=Line.step mount ((replies (by omega) _).2 one) nxt
      convert h using 1 <;> simp [Prod.ext_iff] <;> omega
    · have one : Replies u v (u-3,v-2) := Or.inl rfl
      have m:=remount (n:=n) (by omega) one (by omega)
      have mv : WMove n (2,2) (u,v) ((u-1)-2,(v-1)-1) (2,2) (u-1,v-1) := by
        convert m using 1 <;> simp [Prod.ext_iff] <;> omega
      have nxt:=ih 0 (d-1) (u-1) (v-1) _ _ (by omega) (by omega) mv
        (by rwa [show u-1-k=u-(k+1:ℕ) by omega,show v-1-(↑(d-1):ℤ)=v-d by omega])
      rw [show u-1-2=u-3 by omega,show v-1-1=v-2 by omega] at nxt
      have h:=Line.step mount ((replies (by omega) _).2 one) nxt
      convert h using 1 <;> simp [Prod.ext_iff] <;> omega

/-- From the actual third-move exit of both roots. Any number of initial west
copies fitting the displayed board margin is allowed. All replies after the
prefix win, with exactly the charged opening and copies deducted. -/
theorem reachablePaid {n : ℕ} (t eps : ℤ) (s d : ℕ) (big : 11<n) (face : Face n t eps)
    (room : 7≤t+3-(s+d:ℕ) ∧ t+3<n ∧ 2≤t-d) (enough : 5≤2*(d:ℤ)+eps)
    (z : Sq) (last : Replies (t+3-(s+d:ℕ)) (t-d) z) :
    Line n (s+d+1) (2,2) (t+2,t+1) (t+1,t-1) (2,2) (t+3-(s+d:ℕ),t-d) z ∧
    Win n (2*n-3-n/2-(4+d+s)) (2,2) (t+3-(s+d:ℕ),t-d) z := by
  have leg : WMove n (2,2) (t+2,t+1) ((t+3)-2,t-1) (2,2) (t+3,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
      (1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  have line:=copies (n:=n) (s+d) s d (t+3) t _ _ z rfl (by omega) leg last
  have won:=fundedTree (n:=n) (t:=t) (eps:=eps) (u:=t+3-(s+d:ℕ)) (v:=t-d)
    (j:=d) (d:=d) (s:=s) big face (by unfold Face at face;omega) (by omega) rfl (by omega) enough
  have bm:=(replies (n:=n) (u:=t+3-(s+d:ℕ)) (v:=t-d) (by omega) z).2 last
  rw [show t+3-2=t+1 by omega] at line
  exact ⟨line,(won.2 z bm).2⟩

private theorem diagonal {n : ℕ} (k : ℕ) (u v : ℤ) (w q : Sq)
    (room : 7≤u ∧ u+k<n ∧ 2≤v-k ∧ v<n)
    (mount : WMove n w q (u-2,v-1) (2,2) (u,v)) :
    Line n (k+1) w q (u-2,v-1) (2,2) (u+k,v-k) (u+k-1,v-k-2) := by
  have ray : Replies u v (u-1,v-2) := Or.inr (Or.inl rfl)
  have resp:=(replies (n:=n) (u:=u) (v:=v) (by omega) _).2 ray
  induction k generalizing u v w q with
  | zero => simpa using Line.step mount resp (.nil _ _ _)
  | succ k ih =>
    have m:=remount (n:=n) (by omega) ray (by omega)
    have mv : WMove n (2,2) (u,v) ((u+1)-2,(v-1)-1) (2,2) (u+1,v-1) := by
      convert m using 1 <;> simp [Prod.ext_iff] <;> omega
    have nxt:=ih (u+1) (v-1) _ _ (by omega) mv (Or.inr (Or.inl rfl)) ((replies (n:=n) (u:=u+1) (v:=v-1) (by omega) _).2 (Or.inr (Or.inl rfl)))
    rw [show u+1-2=u-1 by omega,show v-1-1=v-2 by omega] at nxt
    have h:=Line.step mount resp nxt
    convert h using 1 <;> simp [Prod.ext_iff] <;> omega

theorem rimHistory {n : ℕ} (t eps : ℤ) (face : Face n t eps) (size : 5≤t) :
    let k:=((n:ℤ)-t-4).toNat
    Line n (k+1) (2,2) (t+2,t+1) (t+1,t-1) (2,2) ((n:ℤ)-1,5-eps) ((n:ℤ)-2,3-eps) ∧
      (2*n-3-n/2-(4+k):ℕ)=(2*t-3).toNat := by
  dsimp only;unfold Face at face
  have leg : WMove n (2,2) (t+2,t+1) ((t+3)-2,t-1) (2,2) (t+3,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
      (1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  have line:=diagonal ((n:ℤ)-t-4).toNat (t+3) t _ _ (by omega) leg
  constructor
  · convert line using 1 <;> simp [Prod.ext_iff] <;> omega
  · omega

/-- The all-southeast rim on odd boards reuses the 2 by 5 corner certificate.
The new queen placement is paid from the same global clock. -/
theorem oddRim {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t-1) (big : 12<n) :
    Win n (2*t-3).toNat (2,2) ((n:ℤ)-1,5) ((n:ℤ)-2,3) := by
  have mv : WMove n (2,2) ((n:ℤ)-1,5) ((n:ℤ)-2,3) (2,2) ((n:ℤ)-3,5) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff],by simp [Prod.ext_iff],
      (-1,0),by decide,2,by decide,by simp [Prod.ext_iff];omega,?_⟩
    intro j _ _;simp [Prod.ext_iff]
  have room : 0≤(2:ℤ) ∧ 2+1≤(n:ℤ)-3 ∧ (n:ℤ)-3+2<n ∧ 3≤(5:ℤ) ∧ (5:ℤ)<n := by omega
  have spec:=EastSwitch.rays (n:=n) (a:=2) (x:=(n:ℤ)-3) (r:=5) room
  have cov : SouthSupport.Covered n 2 ((n:ℤ)-3) 5 := by
    refine ⟨big,Or.inl ⟨by omega,rfl⟩,by omega,by omega,by norm_num;omega⟩
  rw [show (2*t-3).toNat=((n:ℤ)-3).toNat+1 by omega]
  rw [show (n:ℤ)-2=(n:ℤ)-3+1 by omega] at mv ⊢
  refine ⟨_,_,by simpa using mv,Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have hz:=(spec _).1 bm
  have won:=SouthSupport.allRays cov hz
  exact ⟨by rcases hz with rfl|rfl|rfl <;> simp [Prod.ext_iff],by convert won using 1 <;> omega⟩

#print axioms rimHistory
#print axioms oddRim
#print axioms reachablePaid
end OMA.S_oeis_a225551.SouthTurn