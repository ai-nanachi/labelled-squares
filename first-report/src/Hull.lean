/- The closed carrier of a point of DF. Every integer half-space that
   contains a coordinate also contains the coordinate of any point of
   that carrier. This description is convenient for convex combinations. -/
import ChainValue
import LocalFlat

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners

variable {n : ℕ}

def Inside (c : DF n) (x : Board n) : Prop :=
  ∀ i d (k : ℕ), (c.val i d ≤ k → x i d ≤ k) ∧ ((k:ℝ) ≤ c.val i d → (k:ℝ) ≤ x i d)

theorem centre_point (c : DF n) : Inside c c.val := fun _ _ _ => ⟨id,id⟩

variable {c : DF n} {x y : Board n} {u v : V n}

theorem Inside.fits (h : Inside c x) : Fits x := by
  intro i d
  obtain ⟨l,r⟩ := c.property.1 i d
  have s := (h i d 0).2 (by simpa using l)
  have t := (h i d 3).1 (by simpa using r)
  simpa using And.intro s t

theorem transport {a b x y : ℝ} (g : Gap a b)
    (hx : ∀ j : ℕ, a ≤ j → x ≤ j) (hy : ∀ j : ℕ, (j:ℝ) ≤ b → (j:ℝ) ≤ y) : Gap x y := by
  obtain ⟨k,hk,v,w⟩ := g
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (m:ℝ)=k := by
    rcases hk with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
  subst k
  refine ⟨m,hk,hx m v,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using hy (m+1) (by simpa using w)

theorem Inside.grid (h : Inside c x) : Grid x := by
  refine ⟨h.fits,?_⟩
  intro i j ne
  obtain ⟨d,g⟩ := (disjoint_iff _ _).mp (c.property.2 i j ne)
  apply (disjoint_iff _ _).mpr
  exact ⟨d,g.imp (fun l => transport l (fun k => (h i d k).1) (fun k => (h j d k).2))
    (fun l => transport l (fun k => (h j d k).1) (fun k => (h i d k).2))⟩

def asBoard (u : V n) : Board n := fun i j => u (i,j)

theorem corner (h : At c u) : Inside c (asBoard u) := by
  intro i d k
  have g := abs_lt.mp (h (i,d))
  change (c.val i d ≤ (k:ℝ) → ((u (i,d)):ℝ) ≤ k) ∧
    ((k:ℝ) ≤ c.val i d → (k:ℝ) ≤ ((u (i,d)):ℝ))
  constructor
  · intro l
    have m : (u (i,d):ℝ) < k + (1:ℝ) := by dsimp only at g;linarith
    have b : u (i,d) < k+1 := by exact_mod_cast m
    exact_mod_cast (show u (i,d)≤k by omega)
  · intro l
    have m : (k:ℝ) < (u (i,d):ℝ)+1 := by dsimp only at g;linarith
    have b : k < u (i,d)+1 := by exact_mod_cast m
    exact_mod_cast (show k≤u (i,d) by omega)

def mix (x y : Board n) (r : I) : Board n :=
  fun i d => (1-(r:ℝ))*x i d + (r:ℝ)*y i d

@[simp] theorem mix_left (x y : Board n) : mix x y 0=x := by funext i d;simp [mix]
@[simp] theorem mix_right (x y : Board n) : mix x y 1=y := by funext i d;simp [mix]
@[simp] theorem mix_id (x : Board n) (r : I) : mix x x r=x := by funext i d;unfold mix;ring

theorem Inside.mix (h : Inside c x) (g : Inside c y) (r : I) :
    Inside c (Hull.mix x y r) := by
  intro i d k
  have e : (1-(r:ℝ))*k+(r:ℝ)*k = (k:ℝ) := by ring
  constructor
  · intro a
    exact (add_le_add
      (mul_le_mul_of_nonneg_left ((h i d k).1 a) (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left ((g i d k).1 a) r.property.1)).trans_eq e
  · intro a
    exact e.ge.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((h i d k).2 a) (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left ((g i d k).2 a) r.property.1))

theorem mix_cont {Y : Type} [TopologicalSpace Y] {a b : Y → Board n} {r : Y → I}
    (ha : Continuous a) (hb : Continuous b) (hr : Continuous r) :
    Continuous (fun t => mix (a t) (b t) (r t)) := by
  apply continuous_pi;intro i
  apply continuous_pi;intro d
  have u : Continuous (fun t => (r t:ℝ)) := continuous_subtypeVal.comp hr
  exact ((continuous_const.sub u).mul (continuous_pi_iff.mp (continuous_pi_iff.mp ha i) d)).add
    (u.mul (continuous_pi_iff.mp (continuous_pi_iff.mp hb i) d))

def chord (h : Inside c x) (g : Inside c y) : C(I, DF n) where
  toFun t := ⟨mix x y t,(h.mix g t).grid⟩
  continuous_toFun := (mix_cont continuous_const continuous_const continuous_id).subtype_mk _

theorem same_chord {d : DF n} (h : Inside c x) (g : Inside c y)
    (h' : Inside d x) (g' : Inside d y) : chord h g = chord h' g' := rfl

def part (h : Inside c x) (g : Inside c y) := Chain.val (chord h g)

theorem chord_zero (h : Inside c x) : part h h=0 := by
  have e : chord h h = ContinuousMap.const _ (⟨x,h.grid⟩ : DF n) := by
    apply ContinuousMap.ext
    intro t
    exact Subtype.ext (mix_id x t)
  rw [part,e,Chain.constant]

end LabelledSquare.Hull
