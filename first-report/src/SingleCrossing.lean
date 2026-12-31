/- A bad crossing contributes its meridian. A good crossing
   contracts through the common vertical configuration. -/
import Meridian

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

theorem tie (b : (p i).re<(p j).re) (c : (q j).re<(q i).re) :
    ∃ t, (line p q t i).re=(line p q t j).re := by
  have v (k : Fin n) : Continuous fun t => (line p q t k).re := by
    change Continuous (fun t => mix (p k).re (q k).re t)
    unfold mix;fun_prop
  exact intermediate_value_univ₂ (a:=(0:I)) (b:=(1:I)) (v i) (v j)
    (by simpa using b.le) (by simpa using c.le)

theorem transport_base (l : i<j) (g : off p q i j)
    (b : (p i).re<(p j).re) (c : (q j).re<(q i).re) :
    excess (setY p i j true) (setY q i j true)=meridian i j := by
  obtain ⟨t,a⟩ := tie b c
  let r := setY (line p q t) i j false
  have f : off r (setY p i j true) i j ∧ off r (setY q i j true) i j := by
    constructor <;> intro u v lt' z <;>
      rcases g u v lt' z with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨mix_lt h k t,h⟩
    · exact Or.inr ⟨mix_lt h k t,h⟩
    · exact Or.inl ⟨mix_lt h k t,k⟩
    · exact Or.inr ⟨mix_lt h k t,k⟩
  have x := on_face f.1 ⟨east,base_e l,(lowTie l a).1,Or.inl b⟩
  have y := on_face f.2 ⟨west,base_w l,(lowTie l a).2,Or.inl c⟩
  exact (rotateBase x y).trans (transport l a b c)

theorem single (l : i<j) (g : off p q i j)
    (b : (p i).re<(p j).re) (c : (q j).re<(q i).re)
    (hp : Reg p) (hq : Reg q) (h : near p q) :
    excess p q=0 ∨ excess p q=meridian i j := by
  rcases h i j l with (⟨_,bad⟩|⟨bad,_⟩)|(⟨a,d⟩|⟨a,d⟩)
  · exact (c.not_ge bad.le).elim
  · exact (b.not_ge bad.le).elim
  · exact .inl (vanishes (on_face g ⟨north,base_y l,a,d⟩))
  · exact .inr ((retag l g hp hq a d).trans (transport_base l g b c))

theorem near.flip (h : near p q) : near q p := by
  intro a b x
  rcases h a b x with f|(⟨v,w⟩|⟨v,w⟩)
  · exact .inl f.flip
  · exact .inr (.inl ⟨w,v⟩)
  · exact .inr (.inr ⟨w,v⟩)

variable {A : Type} [AddCommGroup A]
def annihilates (F : Group n →+ A) := ∀ i j, i<j → F (meridian i j)=0

theorem single_zero {F : Group n →+ A} (hf : annihilates F)
    (l : i<j) (g : off p q i j)
    (b : (p i).re<(p j).re) (c : (q j).re<(q i).re)
    (hp : Reg p) (hq : Reg q) (h : near p q) :
    F (excess p q)=0 := by
  rcases single l g b c hp hq h with z|z
  · rw [z,map_zero]
  · rw [z,hf _ _ l]

#print axioms single_zero

end LabelledSquare.Crossing
