/- Transport across a single wall. Push the other labels upright,
   then move horizontal coordinates to a universal triangle. -/
import OrderChambers

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

def height (i j : Fin n) (h : Bool) (k : Fin n) : ℝ :=
  if k=i then (if h then 1 else 0)
  else if k=j then (if h then 0 else 1) else 3+k.val
def setY (p : Frame n) (i j : Fin n) (h : Bool) : Frame n :=
  fun k => ⟨(p k).re,height i j h k⟩

theorem heightOrder (i j a b : Fin n) (l : i<j) (k : a<b) (z : (a,b)≠(i,j)) :
    (∀ h g, height i j h a < height i j g b) ∨
    (∀ h g, height i j g b < height i j h a) := by
  have lo (a : Fin n) : 1 < 3+(a.val:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) a.val]
  by_cases a' : a=i ∨ a=j
  · have b₁ : b≠i := by rcases a' with e|e <;> omega
    have b₂ : b≠j := by
      intro h
      rcases a' with e|e
      · exact z (Prod.ext e h)
      · omega
    left;intro h g
    have le : height i j h a ≤ 1 := by
      rcases a' with rfl|rfl <;> cases h <;> simp [height,l.ne']
    exact le.trans_lt (by simpa [height,b₁,b₂] using lo b)
  · obtain ⟨ai,aj⟩ := not_or.mp a'
    by_cases b' : b=i ∨ b=j
    · right;intro h g
      have le : height i j g b ≤ 1 := by
        rcases b' with rfl|rfl <;> cases g <;> simp [height,l.ne']
      exact le.trans_lt (by simpa [height,ai,aj] using lo a)
    · obtain ⟨bi,bj⟩ := not_or.mp b'
      left;intro h g
      simp [height,ai,aj,bi,bj,k]

theorem fixedWall {c d : Frame n} {f g u v : Bool} (l : i<j) (e : Dir)
    (a : ok e (setY p i j f) i j) (b : ok e (setY q i j g) i j)
    (x : ok e (setY c i j u) i j) (y : ok e (setY d i j v) i j) :
    Wall (setY p i j f) (setY q i j g) (setY c i j u) (setY d i j v) := by
  apply wall_of_all
  intro s t lt'
  by_cases z : (s,t)=(i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact ⟨e,a,b,x,y⟩
  · rcases heightOrder i j s t l lt' z with w|w
    · exact ⟨north,w f f,w g g,w u u,w v v⟩
    · exact ⟨south,w f f,w g g,w u u,w v v⟩

def shift (i : Fin n) : Frame n := fun k => if k=i then 1 else 0

/-- One generator for an unordered pair, with the labels in increasing order. -/
def meridian (i j : Fin n) : Group n :=
  turn (setY (base n) i j false) (setY (shift j) i j true) (setY (shift i) i j true)

theorem lowTie (l : i<j) (a : (p i).re=(p j).re) :
    ok east (setY p i j false) i j ∧ ok west (setY p i j false) i j := by
  have e : height i j false i < height i j false j := by simp [height,l.ne']
  exact ⟨Or.inr ⟨a,e⟩,Or.inr ⟨a.symm,e⟩⟩

theorem high (l : i<j) : height i j true j < height i j true i := by
  simp [height,l.ne']

theorem transport (l : i<j) (a : (r i).re=(r j).re)
    (b : (p i).re<(p j).re) (c : (q j).re<(q i).re) :
    turn (setY r i j false) (setY p i j true) (setY q i j true) = meridian i j := by
  have e := lowTie l a
  have g := lowTie (p:=base n) l rfl
  have b' : (shift j i).re<(shift j j).re := by simp [shift,l.ne]
  have c' : (shift i j).re<(shift i i).re := by simp [shift,l.ne']
  apply prism
  · exact fixedWall l east e.1 (.inl b) g.1 (.inl b')
  · exact fixedWall l south (high l) (high l) (high l) (high l)
  · exact fixedWall l west e.2 (.inl c) g.2 (.inl c')

theorem retag (l : i<j) (h : off p q i j) (hp : Reg p) (hq : Reg q)
    (a : (p j).im<(p i).im) (b : (q j).im<(q i).im) :
    excess p q=excess (setY p i j true) (setY q i j true) := by
  let u := setY p i j true
  let v := setY q i j true
  have h' : off p v i j := h
  have e : triangleOK p u v := southCase h' a (high l) (.inl fun _ => rfl) (high l)
  have g : triangleOK p q v := southCase h' a (high l) (.inr fun _ => rfl) b
  have z := (split g).symm.trans (split e)
  rw [same_re (q:=v) hq (fun _ => rfl),same_re (q:=u) hp (fun _ => rfl),add_zero,zero_add] at z
  exact z

#print axioms transport
#print axioms retag

end LabelledSquare.Crossing
