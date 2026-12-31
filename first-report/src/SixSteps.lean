/- A chord divides a hexagon into two squares. A valid missing corner
   fills a chordless hexagon with three squares. This proof works
   for every additive edge reading satisfying the two local laws. -/
import MissingCorner

noncomputable section
namespace LabelledSquare.Hex
open Corners Box Hull
variable {n : ℕ} {a b c d e f x : V n}
variable {A : Type} [AddCommGroup A] {t : V n → V n → A}

structure Flat (t : V n → V n → A) : Prop where
  cancel : ∀ {a b}, Valid a → Valid b → Next a b → t a b + t b a = 0
  square : ∀ {a b c d}, Valid a → Valid b → Valid c → Valid d →
    Next a b → Next b c → Next a d → Next d c → t a b+t b c=t a d+t d c

def six (t : V n → V n → A) (a b c d e f : V n) :=
  t a b + t b c + t c d + t d e + t e f + t f a

theorem rotate : six t a b c d e f = six t b c d e f a := by
  unfold six;abel

theorem through (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a)
    (ad : Next a d) : six t a b c d e f=0 := by
  have u := h.square ha hb hc hd ab bc ad cd.symm
  have v := h.square hd he hf ha de ef ad.symm fa.symm
  unfold six
  rw [u,add_assoc (t a d + t d c + t c d),v]
  calc
    _ = (t d c+t c d) + (t a f+t f a) + (t a d+t d a) := by abel
    _ = 0 := by rw [h.cancel hd hc cd.symm,h.cancel ha hf fa.symm,
                    h.cancel ha hd ad,zero_add,zero_add]

theorem hub (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a)
    (hx : Valid x) (xa : Next x a) (xc : Next x c) (xe : Next x e) :
    six t a b c d e f=0 := by
  have u := h.square ha hb hc hx ab bc xa.symm xc
  have v := h.square hc hd he hx cd de xc.symm xe
  have k := h.square he hf ha hx ef fa xe.symm xa
  calc
    six t a b c d e f = (t a b+t b c) + (t c d+t d e) + (t e f+t f a) := by
      unfold six;abel
    _ = (t a x+t x a) + (t c x+t x c) + (t e x+t x e) := by rw [u,v,k];abel
    _ = 0 := by rw [h.cancel ha hx xa.symm,h.cancel hc hx xc.symm,
                    h.cancel he hx xe.symm,zero_add,zero_add]

theorem hexagon (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a) :
    six t a b c d e f=0 := by
  by_cases ad : Next a d
  · exact through h ha hb hc hd he hf ab bc cd de ef fa ad
  by_cases be : Next b e
  · rw [rotate];exact through h hb hc hd he hf ha bc cd de ef fa ab be
  by_cases cf : Next c f
  · rw [rotate,rotate];exact through h hc hd he hf ha hb cd de ef fa ab bc cf
  have k : Chordless a b c d e f := ⟨ab,bc,cd,de,ef,fa,ad,be,cf⟩
  rcases fill ha hb hc hd he hf k with ⟨_,z,u,v,w⟩|⟨_,z,u,v,w⟩
  · exact hub h ha hb hc hd he hf ab bc cd de ef fa z u v w
  · rw [rotate,rotate,rotate];exact hub h hd he hf ha hb hc de ef fa ab bc cd z u v w

def shade (a : V n) : ℕ := ∑ i, a i

theorem inc_shade {i : D n} (h : Off i a b) (e : a i+1=b i) :
    shade a + 1=shade b := by
  have t (j : D n) : b j=a j+(if j=i then 1 else 0) := by
    by_cases r : j=i
    · subst j;simpa using e.symm
    · rw [h j r,ite_eq_right r,add_zero]
  simp only [shade,t,Finset.sum_add_distrib]
  simp

theorem next_shade (h : Next a b) : shade a+1=shade b ∨ shade b+1=shade a := by
  obtain ⟨i,u,e|e⟩ := h
  · exact .inl (inc_shade u e)
  · exact .inr (inc_shade u.symm e)

inductive Walk (t : V n → V n → A) : V n → V n → ℕ → A → Prop
  | stay {x : V n} : Valid x → Walk t x x 0 0
  | cons {x y z : V n} {d : ℕ} {r : A} : Valid x → Next x y → Walk t y z d r → Walk t x z (d+1) (t x y+r)

variable {k : ℕ} {r : A}

theorem Walk.parity (h : Walk t a b k r) : (shade a+k)%2=shade b%2 := by
  induction h with
  | stay _ => simp
  | cons _ e _ ih => have := next_shade e;omega

theorem short (h : Flat t) (p : Walk t a a k r) (hk : k<8) : r=0 := by
  have := p.parity
  rcases (show k=0 ∨ k=2 ∨ k=4 ∨ k=6 by omega) with rfl|rfl|rfl|rfl
  · cases p;rfl
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb ba t₂ =>
        cases t₂
        rw [add_zero,h.cancel ha hb ab]
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb bc t₂ =>
        cases t₂ with
        | cons hc cd t₃ =>
          cases t₃ with
          | cons hd da t₄ =>
            cases t₄
            rw [add_zero,←add_assoc,h.square ha hb hc hd ab bc da.symm cd.symm,
              add_assoc,←add_assoc _ _ (t _ _),h.cancel hd hc cd.symm,zero_add,h.cancel ha hd da.symm]
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb bc t₂ =>
        cases t₂ with
        | cons hc cd t₃ =>
          cases t₃ with
          | cons hd de t₄ =>
            cases t₄ with
            | cons he ef t₅ =>
              cases t₅ with
              | cons hf fa t₆ =>
                cases t₆
                rw [add_zero]
                simp only [←add_assoc]
                exact hexagon h ha hb hc hd he hf ab bc cd de ef fa

#print axioms hexagon
#print axioms short
end LabelledSquare.Hex
