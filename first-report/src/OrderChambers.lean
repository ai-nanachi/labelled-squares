/- Directions on an overlap. Only one diagonal is exceptional
   when the horizontal order changes by an adjacent interchange. -/
import PlaneFan

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

def Reg (p : Frame n) := Function.Injective (fun i => (p i).re)
def XS (p q : Frame n) (i j : Fin n) :=
  (p i).re < (p j).re ∧ (q i).re < (q j).re ∨
  (p j).re < (p i).re ∧ (q j).re < (q i).re
def YS (p q : Frame n) (i j : Fin n) :=
  (p i).im < (p j).im ∧ (q i).im < (q j).im ∨
  (p j).im < (p i).im ∧ (q j).im < (q i).im

def near (p q : Frame n) := ∀ i j, i<j → XS p q i j ∨ YS p q i j
def off (p q : Frame n) (i j : Fin n) :=
  ∀ a b, a<b → (a,b)≠(i,j) → XS p q a b

theorem Reg.inj (h : Reg p) : Function.Injective p :=
  fun _ _ eq => h (congrArg Complex.re eq)

theorem XS.flip (h : XS p q i j) : XS q p i j := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨b,a⟩
  · exact .inr ⟨b,a⟩

theorem off.flip (h : off p q i j) : off q p i j := fun a b l u => (h a b l u).flip

theorem base_y (h : i<j) : (base n i).im < (base n j).im := by
  change (i.val:ℝ)<(j.val:ℝ)
  exact Nat.cast_lt.mpr h

theorem base_e (h : i<j) : ok east (base n) i j := Or.inr ⟨rfl,base_y h⟩
theorem base_w (h : i<j) : ok west (base n) i j := Or.inr ⟨rfl,base_y h⟩

theorem XS.cone (h : XS p q i j) (l : i<j) : inside (base n) p q i j := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨east,base_e l,Or.inl a,Or.inl b⟩
  · exact ⟨west,base_w l,Or.inl a,Or.inl b⟩

theorem on_face (h : off p q i j) (v : inside (base n) p q i j) :
    triangleOK (base n) p q := by
  intro a b l
  by_cases g : (a,b)=(i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact v
  · exact (h a b l g).cone l

theorem same_re (hp : Reg p) (h : ∀ i, (p i).re=(q i).re) : excess p q=0 := by
  apply vanishes
  intro a b l
  apply XS.cone _ l
  unfold XS
  rw [← h,← h]
  rcases lt_or_gt_of_ne (hp.ne l.ne) with k|k
  · exact .inl ⟨k,k⟩
  · exact .inr ⟨k,k⟩

theorem near.ret (h : near p q) : triangleOK p q p := by
  intro i j l
  rcases h i j l with (⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)
  · exact ⟨east,.inl a,.inl b,.inl a⟩
  · exact ⟨west,.inl a,.inl b,.inl a⟩
  · exact ⟨north,a,b,a⟩
  · exact ⟨south,a,b,a⟩

theorem reverse (hp : Reg p) (h : near p q) : excess p q= -excess q p :=
  eq_neg_of_add_eq_zero_left ((split h.ret).symm.trans (same_re hp (fun _ => rfl)))

theorem southCase (h : off p q i j) (hp : (p j).im<(p i).im) (hq : (q j).im<(q i).im)
    (g : (∀ k, (r k).re=(p k).re) ∨ (∀ k, (r k).re=(q k).re))
    (hr : (r j).im < (r i).im) : triangleOK p r q := by
  intro a b l
  by_cases z : (a,b)=(i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact ⟨south,hp,hr,hq⟩
  · rcases h a b l z with ⟨x,y⟩|⟨x,y⟩
    · refine ⟨east,.inl x,.inl ?_,.inl y⟩
      rcases g with k|k
      · rw [k,k];exact x
      · rw [k,k];exact y
    · refine ⟨west,.inl x,.inl ?_,.inl y⟩
      rcases g with k|k
      · rw [k,k];exact x
      · rw [k,k];exact y

theorem wall_of_all {a b c d : Frame n}
    (h : ∀ i j, i<j → ∃ e, ok e a i j ∧ ok e b i j ∧ ok e c i j ∧ ok e d i j) :
    Wall a b c d := by
  constructor <;> intro i j l
  · obtain ⟨e,v,w,_,z⟩ := h i j l
    exact ⟨e,v,w,z⟩
  · obtain ⟨e,v,_,w,z⟩ := h i j l
    exact ⟨e,v,w,z⟩

#print axioms reverse

end LabelledSquare.Crossing
