import SquareMoves
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/- SquareGrid.lean -/
section FileSquareGrid
/- Direct comparison with the discrete hard-square complex.
   Grid model for the comparison in Comparison.lean.
   Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

   The final theorem is about the map induced by taking the centres.
   Comparison.lean connects the grid relations to singular boundaries.
   Disclosure. OpenAI GPT-6.3 Astra was the main AI contributor. Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) assisted with review and auditing. -/

/- A direct homotopy equivalence for the four by four box.
   Positions are coordinates of the centres minus (1/2,1/2).
   The time-one map preserves every closed unit grid interval.
   It is not the identity on the entire discrete subcomplex. -/

noncomputable section
namespace LabelledSquare
open ContinuousMap unitInterval

def clip (t : ℝ) := min 1 (max 0 t)
def shift (x : ℝ) := clip (5*x-3) + clip (5*x-7) + clip (5*x-11)

theorem limits (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem atLow {x : ℝ} (e : x≤0) : clip x=0 := by
  rw [clip,max_eq_left e,min_eq_right zero_le_one]

theorem atHigh {x : ℝ} (e : 1≤x) : clip x=1 := by
  exact min_eq_left (e.trans (le_max_right ..))

theorem shift_bounds (x : ℝ) : 0 ≤ shift x ∧ shift x ≤ 3 := by
  unfold shift
  obtain ⟨a,b⟩ := limits (5*x-3)
  obtain ⟨c,d⟩ := limits (5*x-7)
  obtain ⟨e,f⟩ := limits (5*x-11)
  constructor <;> linarith

theorem shift_mono : Monotone shift := by
  intro x y h
  have m : Monotone clip := fun _ _ e => min_le_min le_rfl (max_le_max le_rfl e)
  exact add_le_add (add_le_add (m (by linarith)) (m (by linarith))) (m (by linarith))

theorem integer_sites : shift 0=0 ∧ shift 1=1 ∧ shift 2=2 ∧ shift 3=3 := by
  norm_num [shift,clip,min_def,max_def]

theorem shift_cont : Continuous shift := by unfold shift clip;fun_prop

end LabelledSquare
end

/- The final map separates closed coordinate carriers.
   Straight interpolation preserves all directed unit gaps and
   keeps a point in every grid interval that initially contained it. -/
noncomputable section
namespace LabelledSquare
open unitInterval
variable {x y : ℝ}

def Gap (x y : ℝ) : Prop :=
  ∃ k : ℝ, (k=0 ∨ k=1 ∨ k=2) ∧ x≤k ∧ k+1≤y

theorem Gap.separate (h : Gap x y) : x+1≤y := by
  obtain ⟨k,_,a,b⟩ := h
  linarith

theorem shift_gap (l : 0≤x) (u : y≤3) (d : x+1≤y) : Gap (shift x) (shift y) := by
  obtain ⟨a,b⟩ := limits (5*x-3)
  obtain ⟨c,e⟩ := limits (5*x-7)
  obtain ⟨f,g⟩ := limits (5*y-7)
  obtain ⟨i,j⟩ := limits (5*y-11)
  have hu : clip (5*x-11)=0 := atLow (by linarith)
  have hl : clip (5*y-3)=1 := atHigh (by linarith)
  unfold Gap shift
  rw [hu,hl]
  by_cases h : 5*x≤3
  · refine ⟨0,Or.inl rfl,?_,by linarith⟩
    rw [atLow (show 5*x-3≤0 by linarith),atLow (show 5*x-7≤0 by linarith)]
    linarith
  have hy : clip (5*y-7)=1 := atHigh (by linarith)
  rw [hy]
  by_cases k : 5*x≤7
  · refine ⟨1,Or.inr (Or.inl rfl),?_,by linarith⟩
    rw [atLow (show 5*x-7≤0 by linarith)];linarith
  refine ⟨2,Or.inr (Or.inr rfl),by linarith,?_⟩
  rw [atHigh (show 1≤5*y-11 by linarith)]
  linarith

def bend (t : I) (x : ℝ) := (1-t.val)*x+t.val*shift x

theorem at_zero (x : ℝ) : bend 0 x=x := by simp [bend]
theorem at_one (x : ℝ) : bend 1 x=shift x := by simp [bend]

theorem blend (t : I) {a b c d : ℝ} (h : a≤b) (k : c≤d) :
    (1-t.val)*a+t.val*c≤(1-t.val)*b+t.val*d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left k t.property.1)

theorem bend_mono (t : I) : Monotone (bend t) :=
  fun _ _ h => blend t h (shift_mono h)

theorem fixed (t : I) (e : shift x=x) : bend t x=x := by
  rw [bend,e,sub_mul,one_mul,sub_add_cancel]

theorem bend_box (t : I) (l : 0≤x) (u : x≤3) : 0≤bend t x ∧ bend t x≤3 := by
  obtain ⟨a,_,_,d⟩ := integer_sites
  exact ⟨(fixed t a).ge.trans (bend_mono t l),(bend_mono t u).trans (fixed t d).le⟩

theorem bend_dist (t : I) (l : 0≤x) (u : y≤3) (d : x+1≤y) : bend t x+1≤bend t y := by
  have z := blend t d (shift_gap l u d).separate
  rw [mul_add,mul_add,mul_one,mul_one] at z
  unfold bend;linarith

theorem bend_gap (t : I) (h : Gap x y) : Gap (bend t x) (bend t y) := by
  obtain ⟨k,e,a,b⟩ := h
  obtain ⟨f,g,u,v⟩ := integer_sites
  have q : shift k=k ∧ shift (k+1)=k+1 := by
    rcases e with rfl|rfl|rfl
    · simpa using And.intro f g
    · rw [show (1:ℝ)+1=2 by norm_num];exact ⟨g,u⟩
    · rw [show (2:ℝ)+1=3 by norm_num];exact ⟨u,v⟩
  exact ⟨k,e,(bend_mono t a).trans (fixed t q.1).le,(fixed t q.2).ge.trans (bend_mono t b)⟩

theorem bend_cont : Continuous (fun p : I × ℝ => bend p.1 p.2) := by
  unfold bend shift clip;fun_prop

#print axioms shift_gap
end LabelledSquare
end

/- A real point in a unit grid cell determines its smallest closed
   grid interval. An integer coordinate gives a singleton. -/
noncomputable section
namespace LabelledSquare

abbrev Point := Fin 2 → ℝ
abbrev Board (n : ℕ) := Fin n → Point
def lower (x : ℝ) : ℝ := if x<1 then 0 else if x<2 then 1 else if x<3 then 2 else 3
def upper (x : ℝ) : ℝ := if x≤0 then 0 else if x≤1 then 1 else if x≤2 then 2 else 3

def carrier (p : Point) : Set Point := {q | ∀ j, lower (p j)≤q j ∧ q j≤upper (p j)}
def Apart (R : ℝ → ℝ → Prop) (p q : Point) := ∃ j, R (p j) (q j) ∨ R (q j) (p j)

variable {x y : ℝ} {n : ℕ}
theorem endpoints (l : 0≤x) (u : x≤3) : lower x≤x ∧ x≤upper x := by
  unfold lower upper
  split_ifs <;> constructor <;> linarith

theorem order (x : ℝ) : lower x≤upper x := by
  unfold lower upper
  by_cases u : x≤0
  · rw [ite_eq_left u,ite_eq_left (show x<1 by linarith)]
  by_cases v : x<1
  · rw [ite_eq_left v,ite_eq_right u,ite_eq_left (show x≤1 by linarith)];norm_num
  rw [ite_eq_right v,ite_eq_right u]
  split_ifs <;> linarith

theorem gap_iff : Gap x y ↔ upper x<lower y := by
  constructor
  · rintro ⟨k,h,l,u⟩
    rcases h with rfl|rfl|rfl
    · have t : upper x=0 := ite_eq_left l
      rw [t,lower,ite_eq_right (show ¬y<1 by linarith)];split_ifs <;> norm_num
    · have t : upper x≤1 := by unfold upper;rw [ite_eq_left l];split <;> norm_num
      unfold lower;rw [ite_eq_right (show ¬y<1 by linarith),ite_eq_right (show ¬y<2 by linarith)]
      split <;> linarith
    · have t : upper x≤2 := by unfold upper;rw [ite_eq_left l];split_ifs <;> norm_num
      unfold lower
      rw [ite_eq_right (show ¬y<1 by linarith),ite_eq_right (show ¬y<2 by linarith),
        ite_eq_right (show ¬y<3 by linarith)]
      linarith
  · intro h
    unfold upper at h
    split at h
    · rename_i a
      refine ⟨0,Or.inl rfl,a,?_⟩
      unfold lower at h;split at h <;> linarith
    split at h
    · rename_i a
      refine ⟨1,Or.inr (Or.inl rfl),a,?_⟩
      unfold lower at h;split_ifs at h <;> linarith
    split at h
    · rename_i a
      refine ⟨2,Or.inr (Or.inr rfl),a,?_⟩
      unfold lower at h;split_ifs at h <;> linarith
    · unfold lower at h;split_ifs at h <;> linarith

theorem disjoint_iff (p q : Point) :
    Disjoint (carrier p) (carrier q) ↔ Apart Gap p q := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra e
    have u (j : Fin 2) : lower (p j) ≤ upper (q j) :=
      le_of_not_gt (fun z => e ⟨j,Or.inr (gap_iff.mpr z)⟩)
    have v (j : Fin 2) : lower (q j) ≤ upper (p j) :=
      le_of_not_gt (fun z => e ⟨j,Or.inl (gap_iff.mpr z)⟩)
    exact h (a:=fun j => max (lower (p j)) (lower (q j)))
      (fun j => ⟨le_max_left ..,max_le (order _) (v j)⟩)
      (fun j => ⟨le_max_right ..,max_le (u j) (order _)⟩)
  · rintro ⟨j,h⟩ x hx hy
    rcases h with a|b
    · exact (not_lt_of_ge ((hy j).1.trans (hx j).2)) (gap_iff.mp a)
    · exact (not_lt_of_ge ((hx j).1.trans (hy j).2)) (gap_iff.mp b)

def Fits (p : Board n) := ∀ i j, 0≤p i j ∧ p i j≤3
def Space (p : Board n) :=
  Fits p ∧ ∀ i k, i≠k → Apart (fun a b => a+1≤b) (p i) (p k)
def Grid (p : Board n) :=
  Fits p ∧ ∀ i k, i≠k → Disjoint (carrier (p i)) (carrier (p k))

theorem Grid.space {p : Board n} (h : Grid p) : Space p := by
  refine ⟨h.1,?_⟩
  intro i k ne
  obtain ⟨j,r⟩ := (disjoint_iff _ _).mp (h.2 i k ne)
  exact ⟨j,r.imp Gap.separate Gap.separate⟩

#print axioms disjoint_iff
end LabelledSquare
end

/- A coordinatewise homotopy for the closed four-by-four box.
   Restricting it to the grid complex gives the second homotopy.
   The forward map of the equivalence is the literal inclusion. -/
noncomputable section
namespace LabelledSquare
open ContinuousMap unitInterval

variable {n : ℕ}
def move (t : I) (p : Board n) : Board n := fun i j => bend t (p i j)

theorem inside {p : Board n} (h : Fits p) (t : I) : Fits (move t p) :=
  fun i j => bend_box t (h i j).1 (h i j).2

theorem safe {p : Board n} (h : Space p) (t : I) : Space (move t p) := by
  refine ⟨inside h.1 t,?_⟩
  intro i k ne
  obtain ⟨j,d⟩ := h.2 i k ne
  exact ⟨j,d.imp (bend_dist t (h.1 i j).1 (h.1 k j).2)
    (bend_dist t (h.1 k j).1 (h.1 i j).2)⟩

theorem safeGrid {p : Board n} (h : Grid p) (t : I) : Grid (move t p) := by
  refine ⟨inside h.1 t,?_⟩
  intro i k ne
  obtain ⟨j,d⟩ := (disjoint_iff _ _).mp (h.2 i k ne)
  exact (disjoint_iff _ _).mpr ⟨j,d.imp (bend_gap t) (bend_gap t)⟩

theorem enters {p : Board n} (h : Space p) : Grid (move 1 p) := by
  refine ⟨inside h.1 1,?_⟩
  intro i k ne
  obtain ⟨j,d⟩ := h.2 i k ne
  apply (disjoint_iff _ _).mpr
  refine ⟨j,?_⟩
  simp only [move,at_one]
  exact d.imp (shift_gap (h.1 i j).1 (h.1 k j).2)
    (shift_gap (h.1 k j).1 (h.1 i j).2)

theorem joint : Continuous (fun z : I × Board n => move z.1 z.2) := by
  apply continuous_pi;intro i
  apply continuous_pi;intro j
  exact bend_cont.comp (f:=fun z : I × Board n => (z.1,z.2 i j)) (by fun_prop)

abbrev SF (n : ℕ) := {p : Board n // Space p}
abbrev DF (n : ℕ) := {p : Board n // Grid p}
def includeGrid (n : ℕ) : C(DF n,SF n) where
  toFun p := ⟨p.val,p.property.space⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

def snap (n : ℕ) : C(SF n,DF n) where
  toFun p := ⟨move 1 p.val,enters p.property⟩
  continuous_toFun := (joint.comp (f:=fun p : SF n => ((1:I),p.val))
    (by fun_prop)).subtype_mk _

def onSpace (n : ℕ) : Homotopy (ContinuousMap.id (SF n)) ((includeGrid n).comp (snap n)) where
  toFun z := ⟨move z.1 z.2.val,safe z.2.property z.1⟩
  continuous_toFun := (joint.comp (f:=fun z : I × SF n => (z.1,z.2.val))
    (by fun_prop)).subtype_mk _
  map_zero_left p := Subtype.ext (funext (fun i => funext (fun j => at_zero (p.val i j))))
  map_one_left _ := rfl

def onGrid (n : ℕ) : Homotopy (ContinuousMap.id (DF n)) ((snap n).comp (includeGrid n)) where
  toFun z := ⟨move z.1 z.2.val,safeGrid z.2.property z.1⟩
  continuous_toFun := (joint.comp (f:=fun z : I × DF n => (z.1,z.2.val))
    (by fun_prop)).subtype_mk _
  map_zero_left p := Subtype.ext (funext (fun i => funext (fun j => at_zero (p.val i j))))
  map_one_left _ := rfl

def equivalence (n : ℕ) : DF n ≃ₕ SF n where
  toFun := includeGrid n
  invFun := snap n
  left_inv := ⟨(onGrid n).symm⟩
  right_inv := ⟨(onSpace n).symm⟩

theorem inclusion_equivalence (n : ℕ) : ∃ e : DF n ≃ₕ SF n, e.toFun=includeGrid n :=
  ⟨equivalence n,rfl⟩

theorem relabel (t : I) (p : Board n) (f : Fin n → Fin n) :
    move t (p ∘ f)=move t p ∘ f := rfl

#print axioms inclusion_equivalence
#print axioms relabel
end LabelledSquare
end

/- The parameter p is the lower endpoint in each coordinate.
   Coordinates of the centre are p plus (1/2,1/2). Tiles are open,
   so a common boundary point does not violate disjointness. -/
noncomputable section
namespace LabelledSquare
open ContinuousMap unitInterval

def box : Set Point := {x | ∀ j, 0 ≤ x j ∧ x j ≤ 4}
def tile (p : Point) : Set Point := {x | ∀ j, p j < x j ∧ x j < p j+1}

variable {n : ℕ}
theorem containment (p : Point) :
    tile p ⊆ box ↔ ∀ j, 0≤p j ∧ p j≤3 := by
  constructor
  · intro h j
    constructor
    · by_contra e
      let z := min (0:ℝ) (p j+1)
      have u : p j<z := lt_min (lt_of_not_ge e) (by linarith)
      have a : ∀ i, p i < p i+(z-p j)/2 ∧ p i+(z-p j)/2<p i+1 := by
        intro i
        have r : z≤p j+1 := min_le_right ..
        constructor <;> linarith
      have b := (h (a:=fun i => p i+(z-p j)/2) a j).1
      have r : z≤0 := min_le_left ..
      linarith
    · by_contra e
      let z := max (4:ℝ) (p j)
      have u : z<p j+1 := max_lt (by linarith) (by linarith)
      have a : ∀ i, p i < p i+1-(p j+1-z)/2 ∧ p i+1-(p j+1-z)/2<p i+1 := by
        intro i
        have r : p j≤z := le_max_right ..
        constructor <;> linarith
      have b := (h (a:=fun i => p i+1-(p j+1-z)/2) a j).2
      have r : 4≤z := le_max_left ..
      linarith
  · intro h x a j
    obtain ⟨l,u⟩ := h j
    obtain ⟨r,s⟩ := a j
    constructor <;> linarith

theorem tile_gap (p q : Point) :
    Disjoint (tile p) (tile q) ↔ Apart (fun a b => a+1≤b) p q := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra e
    have a (j : Fin 2) : p j < q j+1 := lt_of_not_ge (fun z => e ⟨j,Or.inr z⟩)
    have b (j : Fin 2) : q j < p j+1 := lt_of_not_ge (fun z => e ⟨j,Or.inl z⟩)
    let lo (j : Fin 2) := max (p j) (q j)
    let hi (j : Fin 2) := min (p j+1) (q j+1)
    have d (j : Fin 2) : lo j < hi j := max_lt (lt_min (by linarith) (a j))
      (lt_min (b j) (by linarith))
    apply h (a:=fun j => (lo j+hi j)/2)
    · intro j
      have l : p j≤lo j := le_max_left ..
      have u : hi j≤p j+1 := min_le_left ..
      constructor <;> linarith [d j]
    · intro j
      have l : q j≤lo j := le_max_right ..
      have u : hi j≤q j+1 := min_le_right ..
      constructor <;> linarith [d j]
  · rintro ⟨j,h⟩ x a b
    obtain ⟨u,v⟩ := a j
    obtain ⟨r,s⟩ := b j
    rcases h with l|l <;> linarith

def Tiles (p : Board n) :=
  (∀ i, tile (p i) ⊆ box) ∧ ∀ i k, i≠k → Disjoint (tile (p i)) (tile (p k))

theorem actual (p : Board n) : Tiles p ↔ Space p := by
  simp only [Tiles,Space,Fits,containment,tile_gap]

theorem move_legal {p : Board n} (h : Tiles p) (t : I) : Tiles (move t p) :=
  (actual _).mpr (safe ((actual _).mp h) t)

theorem grid_equivalence (n : ℕ) :
    ∃ e : DF n ≃ₕ {p : Board n // Tiles p}, ∀ p : DF n, (e p).val=p.val := by
  have h : (Tiles (n:=n))=Space := funext (fun p => propext (actual p))
  rw [h]
  exact ⟨equivalence n,fun _ => rfl⟩

#print axioms actual
#print axioms move_legal
#print axioms grid_equivalence
end LabelledSquare
end

/- Singular homology consequence of the actual grid inclusion.
   This is independent of the cellular computation. -/

noncomputable section
namespace LabelledSquare
open CategoryTheory AlgebraicTopology

def integral (k : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)

theorem same_map {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g)
    (k : ℕ) : (integral k).map f=(integral k).map g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h (AddCommGrpCat.of ℤ) k

def inc (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (SF n) := TopCat.ofHom (includeGrid n)
def back (n : ℕ) : TopCat.of (SF n) ⟶ TopCat.of (DF n) := TopCat.ofHom (snap n)

def homologyIso (n k : ℕ) :
    (integral k).obj (TopCat.of (DF n)) ≅ (integral k).obj (TopCat.of (SF n)) where
  hom := (integral k).map (inc n)
  inv := (integral k).map (back n)
  hom_inv_id := by
    rw [← Functor.map_comp,← (integral k).map_id]
    exact same_map (f:=inc n ≫ back n) (g:=𝟙 _) (onGrid n).symm k
  inv_hom_id := by
    rw [← Functor.map_comp,← (integral k).map_id]
    exact same_map (f:=back n ≫ inc n) (g:=𝟙 _) (onSpace n).symm k

theorem inclusion_H1 (n : ℕ) : IsIso ((integral 1).map (inc n)) := by
  change IsIso (homologyIso n 1).hom
  infer_instance

#print axioms homologyIso
#print axioms inclusion_H1
end LabelledSquare
end

/- Compare the two maps to ordered configurations of points.
   The isomorphism on the source is induced by the literal inclusion.
   Coordinates in the target are centres in the original box. -/
noncomputable section
namespace LabelledSquare
open CategoryTheory

def centre (p : Point) : Point := fun j => p j + 1/2
abbrev Plane (n : ℕ) := {p : Board n // Function.Injective p}

theorem distinct_centres {n : ℕ} {p : Board n} (h : Space p) :
    Function.Injective (centre ∘ p) := by
  intro i k e
  by_contra ne
  obtain ⟨j,d⟩ := h.2 i k ne
  have v : p i j+1/2=p k j+1/2 := congrFun e j
  rcases d with a|a <;> linarith

def centres (n : ℕ) : TopCat.of (SF n) ⟶ TopCat.of (Plane n) := TopCat.ofHom
  ⟨fun p => ⟨centre ∘ p.val,distinct_centres p.property⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi;intro i
    apply continuous_pi;intro j
    change Continuous (fun p : SF n => p.val i j + 1/2)
    have t : Continuous (fun p : SF n => p.val) := continuous_subtypeVal
    have u : Continuous (fun p : SF n => p.val i) := continuous_pi_iff.mp t i
    have v : Continuous (fun p : SF n => p.val i j) := continuous_pi_iff.mp u j
    exact v.add continuous_const⟩

def gridCentres (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (Plane n) := inc n ≫ centres n

theorem source_comparison (n : ℕ) :
    (homologyIso n 1).hom ≫ (integral 1).map (centres n) =
    (integral 1).map (gridCentres n) := by
  exact ((integral 1).map_comp (inc n) (centres n)).symm

theorem reduce_to_grid (n : ℕ) :
    IsIso ((integral 1).map (centres n)) ↔ IsIso ((integral 1).map (gridCentres n)) := by
  rw [← source_comparison]
  constructor
  · intro h;infer_instance
  · intro h
    have q := (homologyIso n 1).inv_hom_id_assoc ((integral 1).map (centres n))
    exact q ▸ (show IsIso ((homologyIso n 1).inv ≫ (homologyIso n 1).hom ≫
      (integral 1).map (centres n)) by infer_instance)

#print axioms source_comparison
#print axioms reduce_to_grid
end LabelledSquare
end
end FileSquareGrid

/- AngleLift.lean -/
section FileAngleLift
/- Angle lifts for polygonal walks on the four-by-four board.
   The angle convention uses column + i * row. The complex plane here
   is a copy of the plane with increasing row as its second coordinate.
   In particular reflecting the vertical coordinate changes the sign. -/

noncomputable section
open scoped Real unitInterval
namespace LabelledSquare.Winding

/-- The chart cut along the positive real ray. Its value on that ray
    agrees with the limiting value from the lower half-plane. -/
def phase (z : ℂ) : ℝ := (-z).arg - π

def period (k : ℤ) : ℝ := k • (2 * π)

theorem period_mod (k : ℤ) : (period k : Real.Angle) = 0 := by
  rw [period,Real.Angle.coe_zsmul,Real.Angle.coe_two_pi,smul_zero]

theorem period_add (k l : ℤ) : period (k+l)=period k + period l := by
  exact add_smul k l (2 * π)

theorem period_inj {k l : ℤ} (h : period k=period l) : k=l := by
  unfold period at h
  rw [zsmul_eq_mul,zsmul_eq_mul] at h
  have pos : 0 < 2 * π := Real.two_pi_pos
  exact_mod_cast mul_right_cancel₀ pos.ne' h

theorem phase_mod {z : ℂ} (hz : z≠0) : (phase z : Real.Angle) = (z.arg : Real.Angle) := by
  rw [phase,Real.Angle.coe_sub,Complex.arg_neg_coe_angle hz,add_sub_cancel_right]

/-- Relative argument lift, with both endpoints specified even for an open walk. -/
def Lift {z w : ℂ} (p : Path z w) (k : ℤ) : Prop :=
  ∃ a : Path (phase z) (phase w + period k),
    ∀ t, p t ≠ 0 ∧ (a t : Real.Angle) = ((p t).arg : Real.Angle)

variable {x y z : ℂ} {p : Path x y} {q : Path y z} {k l : ℤ}

theorem Lift.refl (hx : x ≠ 0) : Lift (Path.refl x) 0 := by
  have e : phase x + period 0=phase x := by simp [period]
  exact ⟨(Path.refl (phase x)).cast rfl e,fun _ => ⟨hx, phase_mod hx⟩⟩

theorem Lift.trans (h : Lift p k) (g : Lift q l) : Lift (p.trans q) (k+l) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have e : phase z + period (k+l)= phase z + period l + period k := by
    rw [period_add,add_comm (period k) (period l),add_assoc]
  let b' : Path (phase y+period k) (phase z+period (k+l)) :=
    (b.map (continuous_id.add (continuous_const (y:=period k)))).cast rfl e
  refine ⟨a.trans b',fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact ha _
  · rename_i gt
    let u : I := ⟨2 * (t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 gt).le,t.property.2⟩⟩
    refine ⟨(hb u).1,?_⟩
    change ((b u + period k : ℝ) : Real.Angle) = ((q u).arg : Real.Angle)
    rw [Real.Angle.coe_add,period_mod,add_zero,(hb u).2]

/-- A straight segment with the actual affine parameter. -/
def line (x y : ℂ) : Path x y where
  toFun u := (1 - (u:ℝ)) • x + (u:ℝ) • y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem line_re (x y : ℂ) (t : I) :
    (line x y t).re = (1-(t:ℝ))*x.re+(t:ℝ)*y.re := by
  change ((1 - (t:ℝ)) • x + (t:ℝ) • y).re = _
  simp

theorem line_im (x y : ℂ) (t : I) :
    (line x y t).im = (1-(t:ℝ))*x.im+(t:ℝ)*y.im := by
  change ((1 - (t:ℝ)) • x + (t:ℝ) • y).im = _
  simp

def side (z : ℂ) : ℤ := if 0 < z.im then 1 else 0

theorem right_phase {z : ℂ} (h : 0 < z.re) :
    phase z = z.arg - period (side z) := by
  unfold phase side
  split
  · rename_i s
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos s,period,one_smul]
    ring
  · rename_i s
    rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr
      (or_iff_not_imp_left.mpr (fun i => ⟨le_antisymm (not_lt.mp s) (not_lt.mp i),h⟩)),
      period,zero_smul]
    ring

theorem right_lift (hr : ∀ t, 0 < (p t).re) : Lift p (side y - side x) := by
  have h : Continuous (fun t => (p t).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (Or.inl (hr t))).comp p.continuous.continuousAt
  let a : Path (phase x) (phase y + period (side y-side x)) :=
    { toFun := fun t => (p t).arg - period (side x)
      continuous_toFun := h.sub continuous_const
      source' := by rw [p.source,right_phase (by simpa using hr 0)]
      target' := by
        rw [p.target,right_phase (by simpa using hr 1)]
        unfold period
        rw [sub_smul]
        abel }
  refine ⟨a,fun t => ⟨?_,?_⟩⟩
  · intro h0
    have := hr t
    simp [h0] at this
  · change (((p t).arg - period (side x) : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_sub,period_mod,sub_zero]

theorem cut_lift (hc : ∀ t, -(p t) ∈ Complex.slitPlane) : Lift p 0 := by
  have h : Continuous (fun t => (-(p t)).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (hc t)).comp (f:=fun u => -p u) (x:=t) p.continuous.neg.continuousAt
  let a : Path (phase x) (phase y + period 0) :=
    { toFun := fun t => phase (p t)
      continuous_toFun := h.sub continuous_const
      source' := by rw [p.source]
      target' := by simp [period] }
  refine ⟨a,fun t => ?_⟩
  have nz : p t ≠ 0 := by
    intro he
    have h' := hc t
    simp [he,Complex.slitPlane] at h'
  exact ⟨nz,phase_mod nz⟩

/-- Along each axis-parallel unit step avoiding zero, both endpoints
    belong to one common open half-plane. -/
def Apart (x y : ℂ) :=
  (0 < x.re ∧ 0 < y.re) ∨
  (x.re < 0 ∧ y.re < 0) ∨
  (0 < x.im ∧ 0 < y.im) ∨
  (x.im < 0 ∧ y.im < 0)

theorem convex_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : I) :
    0 < (1-(t:ℝ))*a+(t:ℝ)*b := by
  rcases t.property.2.eq_or_lt with h|h
  · rw [h];simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
      (mul_nonneg t.property.1 hb.le)

theorem convex_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) (t : I) :
    (1-(t:ℝ))*a+(t:ℝ)*b < 0 := by
  have e := convex_pos (neg_pos.mpr ha) (neg_pos.mpr hb) t
  rw [mul_neg,mul_neg,← neg_add,neg_pos] at e
  exact e

theorem line_lift (a : Apart x y) :
    Lift (line x y) (if 0 < x.re then side y - side x else 0) := by
  rcases a with r|r|r|r
  · rw [ite_eq_left r.1]
    apply right_lift
    intro t
    rw [line_re]
    exact convex_pos r.1 r.2 t
  · rw [ite_eq_right (not_lt.mpr r.1.le)]
    apply cut_lift
    intro t
    left
    rw [Complex.neg_re,line_re]
    exact neg_pos.mpr (convex_neg r.1 r.2 t)
  · simp only [side,ite_eq_left r.1,ite_eq_left r.2,sub_self,ite_self]
    apply cut_lift
    intro t
    right
    rw [Complex.neg_im,line_im]
    exact neg_ne_zero.mpr (convex_pos r.1 r.2 t).ne'
  · simp only [side,ite_eq_right (not_lt.mpr r.1.le),ite_eq_right (not_lt.mpr r.2.le),sub_self,ite_self]
    apply cut_lift
    intro t
    right
    rw [Complex.neg_im,line_im]
    exact neg_ne_zero.mpr (convex_neg r.1 r.2 t).ne


/-- The ordinary covering of directions by the real line. -/
theorem cover : IsCoveringMap ((↑) : ℝ → Real.Angle) := by
  change IsCoveringMap ((↑) : ℝ → AddCircle (2 * π))
  exact AddCircle.isCoveringMap_coe _

/-- The direction map is continuous on any path for which a lift exists. -/
def direction (h : Lift p k) : C(I,Real.Angle) where
  toFun := fun t => ((p t).arg : Real.Angle)
  continuous_toFun := by
    obtain ⟨a,ha⟩ := h
    have e : (fun t => ((p t).arg : Real.Angle)) =
        (fun t => (a t : Real.Angle)) := funext fun t => (ha t).2.symm
    rw [e]
    exact Real.Angle.continuous_coe.comp a.continuous

theorem direction_zero (h : Lift p k) :
    direction h 0 = ((phase x : ℝ) : Real.Angle) := by
  change ((p 0).arg : Real.Angle) = _
  obtain ⟨a,ha⟩ := h
  rw [← (ha 0).2,a.source]

theorem lifted_endpoint (h : Lift p k) :
    cover.liftPath (direction h) (phase x) (direction_zero h) 1 =
      phase y + period k := by
  obtain ⟨a,ha⟩ := h
  have e : (fun t => a t) = cover.liftPath
      (direction (p:=p) (k:=k) ⟨a,ha⟩) (phase x) (direction_zero ⟨a,ha⟩) :=
    (cover.eq_liftPath_iff _).mpr ⟨a.continuous,funext fun t => (ha t).2,a.source⟩
  rw [← e]
  exact a.target

/-- Homotopic directions with endpoints fixed give the same relative count. -/
theorem invariant {r : Path x y} (h : Lift p k) (g : Lift r l)
    (e : (direction h).HomotopicRel (direction g) {0,1}) : k = l := by
  have u := cover.liftPath_apply_one_eq_of_homotopicRel e (phase x)
    (direction_zero h) (direction_zero g)
  rw [lifted_endpoint h,lifted_endpoint g] at u
  exact period_inj (add_left_cancel u)

theorem unique (h : Lift p k) (g : Lift p l) : k = l := by
  apply invariant h g
  exact ContinuousMap.HomotopicRel.refl _

#print axioms invariant

end LabelledSquare.Winding
end
end FileAngleLift

/- DirectAngle.lean -/
section FileDirectAngle
/- A light dependency path for all legal slide words. The original
   Witness file supplies the data and rules of play unchanged.
   The first four local lemmas agree with WalkAngle. We will not need
   the group presentation or a hypothesis that the number of tiles is 12/13. -/

noncomputable section
open scoped Real unitInterval
namespace LabelledSquare.Winding
open FourByFour

def delta (x y : ℕ) : ℂ :=
  ⟨((x%4:ℕ):ℝ) - ((y%4:ℕ):ℝ), ((x/4:ℕ):ℝ) - ((y/4:ℕ):ℝ)⟩

theorem delta_ne {x y : ℕ} (ne : x≠y) : delta x y ≠ 0 := by
  intro h
  have u := congrArg Complex.re h
  have v := congrArg Complex.im h
  simp only [delta,Complex.zero_re,Complex.zero_im,sub_eq_zero,Nat.cast_inj] at u v
  omega

theorem cross_eq (x y u v : ℕ) :
    cross x y u v =
      if 0 < (delta x y).re then side (delta u v) - side (delta x y) else 0 := by
  simp only [FourByFour.cross,side,delta,sub_pos,Nat.cast_lt,gt_iff_lt]
  split_ifs <;> omega

def axis (x y u v : ℕ) : Prop :=
  (y%4 < x%4 ∧ v%4 < u%4) ∨ (x%4 < y%4 ∧ u%4 < v%4) ∨
  (y/4 < x/4 ∧ v/4 < u/4) ∨ (x/4 < y/4 ∧ u/4 < v/4)

theorem common_side {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) :
    axis x y (jump (a,b) x) (jump (a,b) y) := by
  simp only [adjacent, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  simp only [axis,jump,beq_iff_eq]
  split_ifs <;> omega

theorem move_lift {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) :
    Lift (line (delta x y) (delta (jump (a,b) x) (jump (a,b) y)))
      (cross x y (jump (a,b) x) (jump (a,b) y)) := by
  rw [cross_eq]
  apply line_lift
  simpa only [Apart,delta,sub_pos,sub_neg,Nat.cast_lt,axis] using common_side adj ne bx by'

/-- Recursive concatenation, with a constant final tail. -/
def polygon (x y : ℕ) : (w : List Move) →
    Path (delta x y) (delta (trace x w) (trace y w))
  | [] => Path.refl _
  | m::w => (line _ (delta (jump m x) (jump m y))).trans
                (polygon (jump m x) (jump m y) w)

variable {s t : FourByFour.Board} {x y : ℕ} {w : List Move}

theorem legal_cons {a b : ℕ} (leg : play s ((a,b)::w) = some t) :
    adjacent a b = true ∧ a ∈ s ∧ b ∉ s ∧ play (s.map (jump (a,b))) w = some t := by
  rw [play] at leg
  split at leg
  · rename_i h
    simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h
    exact ⟨h.1.1,h.1.2,
      fun u => Bool.false_ne_true (h.2.symm.trans (List.contains_iff_mem.mpr u)),leg⟩
  · contradiction

theorem jump_inj {a b : ℕ} (ne : x≠y) (bx : x≠b) (by' : y≠b) :
    jump (a,b) x ≠ jump (a,b) y := by
  simp only [jump,beq_iff_eq]
  split_ifs <;> omega

theorem play_traces (leg : play s w = some t) : s.map (fun i => trace i w) = t := by
  induction w generalizing s with
  | nil => simp [play] at leg; simpa [trace] using leg
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    have h := ih (legal_cons leg).2.2.2
    rw [List.map_map] at h
    exact h

theorem baseFixed (leg : play s w=some s) (hx : x∈s) : trace x w=x := by
  have e := play_traces leg
  clear leg
  induction s with
  | nil => contradiction
  | cons a s ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    rcases List.mem_cons.mp hx with rfl|h
    · exact e.1
    · exact ih h e.2

theorem turns_lift (leg : play s w = some t) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    Lift (polygon x y w) (turns x y w) := by
  induction w generalizing s x y with
  | nil => exact Lift.refl (delta_ne ne)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,_,hb,hw⟩ := legal_cons leg
    have bx : x≠b := fun e => hb (e ▸ hx)
    have by' : y≠b := fun e => hb (e ▸ hy)
    have sk := ih hw (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) (jump_inj ne bx by')
    rw [polygon,turns]
    exact (move_lift adj ne bx by').trans sk

def loop (leg : play s w=some s) (hx : x∈s) (hy : y∈s) :
    Path (delta x y) (delta x y) :=
  (polygon x y w).cast rfl (by rw [baseFixed leg hx,baseFixed leg hy])

theorem closed_lift (leg : play s w=some s) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    Lift (loop leg hx hy) (turns x y w) := by
  obtain ⟨a,ha⟩ := turns_lift leg hx hy ne
  exact ⟨a.cast rfl (by rw [baseFixed leg hx,baseFixed leg hy]),ha⟩

theorem winding_iff (leg : play s w=some s) (hx : x∈s) (hy : y∈s) (ne : x≠y)
    (k : ℤ) : Lift (loop leg hx hy) k ↔ k = turns x y w := by
  have h := closed_lift leg hx hy ne
  exact ⟨fun g => unique g h,fun e => e.symm ▸ h⟩

#print axioms winding_iff
end LabelledSquare.Winding
end
end FileDirectAngle

/- TrackCell.lean -/
section FileTrackCell
/- Every parameter in the cell swept out by a legal move is safe.
   The stronger envelope criterion permits different times per
   coordinate and tile. This is also used for two-dimensional cells. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

abbrev Sites (n : ℕ) := Fin n → ℕ
variable {n : ℕ}

def digit (x : ℕ) (j : Fin 2) := if j=0 then x%4 else x/4

def layout (p : Sites n) : LabelledSquare.Board n := fun i j => digit (p i) j

def between (a b : ℕ) (t : I) : ℝ := (1-(t:ℝ))*a + (t:ℝ)*b

def boxMap (p q : Sites n) (t : Fin n → Fin 2 → I) : LabelledSquare.Board n :=
  fun i j => between (digit (p i) j) (digit (q i) j) (t i j)

/-- All four endpoint comparisons in one coordinate. The two labels
    can move independently and still be separated by the same slice. -/
def Earlier (a b c d : ℕ) := a < c ∧ a < d ∧ b < c ∧ b < d

def Slices (x u y v : ℕ) := ∃ j : Fin 2,
  Earlier (digit x j) (digit u j) (digit y j) (digit v j) ∨
  Earlier (digit y j) (digit v j) (digit x j) (digit u j)

structure Envelope (p q : Sites n) : Prop where
  lo : ∀ i, p i < 16
  hi : ∀ i, q i < 16
  sep : ∀ i k, i ≠ k → Slices (p i) (q i) (p k) (q k)

theorem digit_le {x : ℕ} (h : x<16) (j : Fin 2) : digit x j≤3 := by
  unfold digit;split <;> omega

theorem between_le {a b k : ℕ} (ha : a ≤ k) (hb : b ≤ k) (t : I) :
    between a b t ≤ (k:ℝ) := by
  have a' : (a:ℝ) ≤ k := by exact_mod_cast ha
  have b' : (b:ℝ) ≤ k := by exact_mod_cast hb
  calc
    between a b t ≤ (1-(t:ℝ))*k + (t:ℝ)*k :=
      add_le_add (mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left b' t.property.1)
    _ = _ := by ring

theorem le_between {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) (t : I) :
    (k:ℝ) ≤ between a b t := by
  have a' : (k:ℝ) ≤ a := by exact_mod_cast ha
  have b' : (k:ℝ) ≤ b := by exact_mod_cast hb
  calc
    (k:ℝ) = (1-(t:ℝ))*k + (t:ℝ)*k := by ring
    _ ≤ between a b t :=
      add_le_add (mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left b' t.property.1)

theorem Earlier.gap {a b c d : ℕ} (e : Earlier a b c d) (hc : c≤3) (s t : I) :
    Gap (between a b s) (between c d t) := by
  let k := max a b
  have h : k+1≤c ∧ k+1≤d ∧ k≤2 := by unfold Earlier at e; unfold k; omega
  refine ⟨k,?_,between_le (le_max_left a b) (le_max_right a b) s,?_⟩
  · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with f|f|f <;> simp [f]
  · simpa only [Nat.cast_add,Nat.cast_one] using le_between h.1 h.2.1 t

theorem Envelope.grid {p q : Sites n} (h : Envelope p q) (t : Fin n → Fin 2 → I) :
    Grid (boxMap p q t) := by
  constructor
  · intro i j
    have lo := le_between (Nat.zero_le (digit (p i) j)) (Nat.zero_le (digit (q i) j)) (t i j)
    have hi := between_le (digit_le (h.lo i) j) (digit_le (h.hi i) j) (t i j)
    exact ⟨by simpa [boxMap] using lo, by simpa [boxMap] using hi⟩
  · intro i k ne
    apply (disjoint_iff _ _).mpr
    obtain ⟨j,g⟩ := h.sep i k ne
    refine ⟨j,?_⟩
    rcases g with a|a
    · exact Or.inl (a.gap (digit_le (h.lo k) j) _ _)
    · exact Or.inr (a.gap (digit_le (h.lo i) j) _ _)

theorem single_slices {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) : Slices x (jump (a,b) x) y (jump (a,b) y) := by
  have f := common_side adj ne bx by'
  have g : jump (a,b) x=x ∨ jump (a,b) y=y := by
    simp only [jump,beq_iff_eq]; split_ifs <;> omega
  rcases f with f|f|f|f
  · refine ⟨0,Or.inr ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨0,Or.inl ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨1,Or.inr ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨1,Or.inl ?_⟩
    simp [digit,Earlier]; omega

/-- Relations to a labelled list, without assuming its internal order is
    sorted by sites. The endpoint proof uses the original list order. -/
structure OnBoard (p : Sites n) (s : FourByFour.Board) : Prop where
  bound : ∀ i, p i < 16
  mem : ∀ i, p i ∈ s
  inj : Function.Injective p

def after (p : Sites n) (m : Move) : Sites n := fun i => jump m (p i)
variable {s t : FourByFour.Board} {p q : Sites n} {a b : ℕ}

theorem OnBoard.next (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) :
    OnBoard (after p (a,b)) (s.map (jump (a,b))) := by
  constructor
  · intro i
    have l := h.bound i
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at adj
    change (if p i == a then b else p i)<16
    split <;> omega
  · exact fun i => List.mem_map_of_mem (h.mem i)
  · intro i j e
    by_contra ne
    exact jump_inj (a:=a) (b:=b) (h.inj.ne ne) (fun f => hb (f ▸ h.mem i)) (fun f => hb (f ▸ h.mem j)) e

theorem OnBoard.edge (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) :
    Envelope p (after p (a,b)) :=
  ⟨h.bound,(h.next adj hb).bound,
    fun i j ne => single_slices adj (h.inj.ne ne)
      (fun f => hb (f ▸ h.mem i)) (fun f => hb (f ▸ h.mem j))⟩

theorem OnBoard.grid (h : OnBoard p s) : Grid (layout p) := by
  have e : Envelope p p := by
    refine ⟨h.bound,h.bound,fun i j ne => ?_⟩
    have u := h.inj.ne ne
    by_cases c : p i%4=p j%4
    · refine ⟨1,?_⟩
      simp [digit,Earlier];omega
    · refine ⟨0,?_⟩
      simp [digit,Earlier];omega
  have eq : boxMap p p (fun _ _ => 0) = layout p := by
    funext i j; simp [boxMap,between,layout]
  exact eq ▸ e.grid (fun _ _ => 0)

#print axioms Envelope.grid
#print axioms OnBoard.edge
end LabelledSquare.Motion
end
end FileTrackCell

/- RealMotion.lean -/
section FileRealMotion
/- Realization of legal labelled slide words inside the SAME grid and
   square spaces as SquareGrid. The plane path is the difference of two
   actual centres, not an arbitrary representative of its winding class. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

variable {n : ℕ}

def over (p : Sites n) (w : List Move) : Sites n := fun i => trace (p i) w

def straight (p q : Sites n) : Path (layout p) (layout q) where
  toFun := fun r => boxMap p q (fun _ _ => r)
  continuous_toFun := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    unfold boxMap between; fun_prop
  source' := by funext i j; simp [boxMap,between,layout]
  target' := by funext i j; simp [boxMap,between,layout]

/-- Each step is linear in time. All labels share the same clock. -/
def motion (p : Sites n) : (w : List Move) → Path (layout p) (layout (over p w))
  | [] => Path.refl _
  | m::w => (straight p (after p m)).trans (motion (after p m) w)

variable {s t : FourByFour.Board} {p : Sites n} {w : List Move}

theorem stays (h : OnBoard p s) (leg : play s w = some t) (r : I) :
    Grid (motion p w r) := by
  induction w generalizing s p r with
  | nil => exact h.grid
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,_,hb,rest⟩ := legal_cons leg
    change Grid (((straight p (after p (a,b))).trans (motion (after p (a,b)) w)) r)
    rw [Path.trans_apply]
    split
    · have d (u : I) : Grid (straight p (after p (a,b)) u) := (h.edge adj hb).grid (fun _ _ => u)
      exact d _
    · exact ih (h.next adj hb) rest _

theorem physical (h : OnBoard p s) (leg : play s w = some t) (r : I) :
    Tiles (motion p w r) :=
  (actual _).mpr (stays h leg r).space

theorem returns (h : OnBoard p s) (leg : play s w = some s) : over p w=p :=
  funext fun i => baseFixed leg (h.mem i)

def home (h : OnBoard p s) : DF n := ⟨layout p,h.grid⟩

def gridLoop (h : OnBoard p s) (leg : play s w = some s) : Path (home h) (home h) where
  toFun r := ⟨motion p w r,stays h leg r⟩
  continuous_toFun := (motion p w).continuous.subtype_mk _
  source' := Subtype.ext (motion p w).source
  target' := Subtype.ext ((motion p w).target.trans (congrArg layout (returns h leg)))

def sep (i j : Fin n) (b : LabelledSquare.Board n) : ℂ :=
  ⟨centre (b i) 0 - centre (b j) 0,centre (b i) 1 - centre (b j) 1⟩

def planarSep (i j : Fin n) (b : Plane n) : ℂ :=
  ⟨b.val i 0 - b.val j 0, b.val i 1 - b.val j 1⟩

theorem tracks_centres (i j : Fin n) (b : DF n) :
    planarSep i j (gridCentres n b) = sep i j b.val := rfl

theorem relative_site (p : Sites n) (i j : Fin n) :
    sep i j (layout p) = delta (p i) (p j) := by
  apply Complex.ext <;> simp [sep,centre,layout,digit,delta]

theorem relative_edge (p q : Sites n) (i j : Fin n) (r : I) :
    sep i j (straight p q r) =
      line (delta (p i) (p j)) (delta (q i) (q j)) r := by
  change sep i j (boxMap p q (fun _ _ => r)) = _
  apply Complex.ext
  · rw [line_re]; simp [sep,centre,boxMap,between,digit,delta];ring
  · rw [line_im]; simp [sep,centre,boxMap,between,digit,delta];ring

theorem relative_walk (p : Sites n) (i j : Fin n) (w : List Move) (r : I) :
    sep i j (motion p w r) = polygon (p i) (p j) w r := by
  induction w generalizing p r with
  | nil => exact relative_site p i j
  | cons m w ih =>
    change sep i j (((straight p (after p m)).trans (motion (after p m) w)) r) =
      ((line (delta (p i) (p j)) (delta (jump m (p i)) (jump m (p j)))).trans
        (polygon (jump m (p i)) (jump m (p j)) w)) r
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact relative_edge _ _ _ _ _
    · exact ih (after p m) _

theorem relative_loop (h : OnBoard p s) (leg : play s w=some s) (i j : Fin n) (r : I) :
    planarSep i j (gridCentres n (gridLoop h leg r)) =
      loop leg (h.mem i) (h.mem j) r :=
  relative_walk p i j w r

/-- Pairwise winding defined only by a continuous argument lift of the
    actual ordered centres. No mention of a move or discrete count. -/
def Count {b : DF n} (γ : Path b b) (i j : Fin n) (k : ℤ) :=
  let f := fun r => planarSep i j (gridCentres n (γ r))
  let θ := phase (planarSep i j (gridCentres n b))
  ∃ a : Path θ (θ + period k), ∀ r, f r ≠ 0 ∧ (a r : Real.Angle) = ((f r).arg : Real.Angle)

theorem real_count (h : OnBoard p s) (leg : play s w=some s)
    (i j : Fin n) (ne : i≠j) (k : ℤ) :
    Count (gridLoop h leg) i j k ↔ k=turns (p i) (p j) w := by
  rw [← winding_iff leg (h.mem i) (h.mem j) (h.inj.ne ne) k]
  have e : planarSep i j (gridCentres n (home h)) = delta (p i) (p j) :=
    relative_site p i j
  dsimp only [Count]
  rw [e]
  unfold Lift
  apply exists_congr; intro a
  apply forall_congr'; intro r
  rw [relative_loop h leg i j r]

#print axioms physical
#print axioms real_count
end LabelledSquare.Motion
end
end FileRealMotion

/- Chamber.lean -/
section FileChamber
/- A contraction criterion in the plane of ordered points.

For each pair of labels choose one coordinate and an orientation in
which their weak order holds throughout the loop. Require one common
array taking all chosen inequalities strictly. A bump that vanishes on
the four sides of the parameter square separates all labels in its
interior. This gives a based nullhomotopy, not merely a statement
about pairwise winding. The intermediate points need not be centres
of disjoint unit squares. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Chamber

variable {n : ℕ} {b : Plane n}

def Before (a : Board n) (γ : Path b b) (i j : Fin n) : Prop :=
  ∃ d, a i d < a j d ∧ ∀ t, (γ t).val i d ≤ (γ t).val j d

def Compatible (a : Board n) (γ : Path b b) : Prop :=
  ∀ i j, i ≠ j → Before a γ i j ∨ Before a γ j i

def bump (s t : I) : ℝ := (s:ℝ) * (1-s) * t * (1-t)

def deform (a : Board n) (γ : Path b b) (s t : I) : Board n :=
  fun i d => (1-(s:ℝ)) * (γ t).val i d + (s:ℝ) * b.val i d + bump s t * a i d

theorem deform_initial (a : Board n) (γ : Path b b) (t : I) :
    deform a γ 0 t = (γ t).val := by
  funext i d; simp [deform,bump]

theorem deform_final (a : Board n) (γ : Path b b) (t : I) :
    deform a γ 1 t = b.val := by
  funext i d; simp [deform,bump]

theorem deform_fixed (a : Board n) (γ : Path b b) (s t : I) (ht : t=0 ∨ t=1) :
    deform a γ s t = (γ t).val := by
  funext i d
  rcases ht with rfl|rfl <;> simp [deform,bump] <;> ring

theorem positive {s t : I} (s0 : s≠0) (s1 : s≠1) (t0 : t≠0) (t1 : t≠1) :
    0 < bump s t := by
  have l {u : I} (h : u≠0) : 0 < (u:ℝ) :=
    lt_of_le_of_ne u.property.1 (fun e => h (Subtype.ext e.symm))
  have r {u : I} (h : u≠1) : 0 < 1-(u:ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne u.property.2 (fun e => h (Subtype.ext e)))
  exact mul_pos (mul_pos (mul_pos (l s0) (r s1)) (l t0)) (r t1)

variable {a : Board n} {γ : Path b b} {s t : I} {i j : Fin n}

theorem Before.separate (h : Before a γ i j) (p : 0 < bump s t) :
    deform a γ s t i ≠ deform a γ s t j := by
  obtain ⟨d,lt,w⟩ := h
  have v : b.val i d ≤ b.val j d := by simpa using w 0
  have r : deform a γ s t i d < deform a γ s t j d :=
    add_lt_add_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (w t) (sub_nonneg.mpr s.property.2))
      (mul_le_mul_of_nonneg_left v s.property.1))
      (mul_lt_mul_of_pos_left lt p)
  exact fun e => r.ne (congrFun e d)

theorem safe (h : Compatible a γ) (s t : I) :
    Function.Injective (deform a γ s t) := by
  by_cases s0 : s=0
  · rw [s0,deform_initial];exact (γ t).property
  by_cases s1 : s=1
  · rw [s1,deform_final];exact b.property
  by_cases edge : t=0 ∨ t=1
  · rw [deform_fixed a γ s t edge];exact (γ t).property
  rw [not_or] at edge
  have p := positive s0 s1 edge.1 edge.2
  intro i j e
  by_contra ne
  exact (h i j ne).elim (fun g => g.separate p e) (fun g => g.separate p e.symm)

theorem joint (a : Board n) (γ : Path b b) :
    Continuous (fun z : I × I => deform a γ z.1 z.2) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro d
  have c : Continuous (fun z : I × I => (γ z.2).val) :=
    continuous_subtypeVal.comp (γ.continuous.comp continuous_snd)
  have v := continuous_pi_iff.mp (continuous_pi_iff.mp c i) d
  change Continuous (fun z : I × I =>
    (1-(z.1:ℝ)) * (γ z.2).val i d + (z.1:ℝ) * b.val i d + bump z.1 z.2 * a i d)
  have u : Continuous (fun z : I × I => (z.1:ℝ)) := continuous_subtypeVal.comp continuous_fst
  have w : Continuous (fun z : I × I => (z.2:ℝ)) := continuous_subtypeVal.comp continuous_snd
  have u' := (continuous_const (y:=(1:ℝ))).sub u
  have w' := (continuous_const (y:=(1:ℝ))).sub w
  exact ((u'.mul v).add (u.mul continuous_const)).add
    ((((u.mul u').mul w).mul w').mul continuous_const)

def filling (h : Compatible a γ) : γ.Homotopy (Path.refl b) where
  toFun z := ⟨deform a γ z.1 z.2, safe h z.1 z.2⟩
  continuous_toFun := (joint a γ).subtype_mk _
  map_zero_left t := Subtype.ext (deform_initial a γ t)
  map_one_left t := Subtype.ext (deform_final a γ t)
  prop' s t ht := Subtype.ext (deform_fixed a γ s t ht)

theorem contract (h : Compatible a γ) : γ.Homotopic (Path.refl b) := ⟨filling h⟩

#print axioms contract
end LabelledSquare.Chamber
end
end FileChamber

/- PlaneCheck.lean -/
section FilePlaneCheck
/- A direct test for nullhomotopy of a labelled slide loop after taking
   centres. A certified strict comparison is shared by all time intervals
   of a pair. The single anchor array works for all pairs simultaneously. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

variable {n : ℕ} {s : FourByFour.Board} {p : Sites n} {w : List Move}

/-- A list of legal slides gives exactly the centre path induced by
    the continuous map in the singular-homology comparison. -/
def pointLoop (h : OnBoard p s) (leg : play s w=some s) :
    Path (gridCentres n (home h)) (gridCentres n (home h)) :=
  (gridLoop h leg).map (gridCentres n).hom.continuous

def weak (d : Fin 2) (x y : ℕ) : List Move → Bool
  | [] => decide (digit x d ≤ digit y d)
  | m::w => decide (digit x d ≤ digit y d) && weak d (jump m x) (jump m y) w

theorem linear_le {a b c e : ℕ} (h : a ≤ c) (g : b ≤ e) (t : I) :
    between a b t ≤ between c e t := by
  unfold between
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast g) t.property.1)

theorem first_le {d : Fin 2} {x y : ℕ} (h : weak d x y w=true) :
    digit x d ≤ digit y d := by
  cases w <;> simp only [weak,Bool.and_eq_true,decide_eq_true_eq] at h
  · exact h
  · exact h.1

theorem weak_le {d : Fin 2} {i j : Fin n} (h : weak d (p i) (p j) w=true) (r : I) :
    motion p w r i d ≤ motion p w r j d := by
  induction w generalizing p r with
  | nil =>
    change ((digit (p i) d:ℕ):ℝ) ≤ ((digit (p j) d:ℕ):ℝ)
    exact_mod_cast first_le h
  | cons m w ih =>
    simp only [weak,Bool.and_eq_true,decide_eq_true_eq] at h
    have l (u : I) : straight p (after p m) u i d ≤ straight p (after p m) u j d :=
      linear_le h.1 (first_le h.2) u
    change ((straight p (after p m)).trans (motion (after p m) w)) r i d ≤
      ((straight p (after p m)).trans (motion (after p m) w)) r j d
    rw [Path.trans_apply]
    split
    · exact l _
    · exact ih (p:=after p m) h.2 _

abbrev ACode := ℕ → Fin 2 → ℕ

def certified (a : ACode) (w : List Move) (x y : ℕ) (d : Fin 2) :=
  decide (a x d < a y d) && weak d x y w

def pass (a : ACode) (w : List Move) (x y : ℕ) :=
  (certified a w x y 0 || certified a w x y 1) ||
  (certified a w y x 0 || certified a w y x 1)

def anchor (a : ACode) (p : Sites n) : LabelledSquare.Board n := fun i d => a (p i) d

theorem before {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    {i j : Fin n} {d : Fin 2} (e : certified a w (p i) (p j) d=true) :
    Chamber.Before (anchor a p) (pointLoop h leg) i j := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at e
  refine ⟨d,?_,fun r => ?_⟩
  · unfold anchor;exact_mod_cast e.1
  · change motion p w r i d + 1/2 ≤ motion p w r j d + 1/2
    exact add_le_add (weak_le (p:=p) (i:=i) (j:=j) e.2 r) le_rfl

theorem chamber {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    (ok : ∀ i j, i≠j → pass a w (p i) (p j)=true) :
    Chamber.Compatible (anchor a p) (pointLoop h leg) := by
  intro i j ne
  have e := ok i j ne
  simp only [pass,Bool.or_eq_true] at e
  rcases e with (g|g)|(g|g)
  · exact Or.inl (before h leg g)
  · exact Or.inl (before h leg g)
  · exact Or.inr (before h leg g)
  · exact Or.inr (before h leg g)

theorem contract_pairs {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    (sorted : s.Pairwise (· < ·))
    (ok : (pairs s).all (fun e => pass a w e.1 e.2)=true) :
    (pointLoop h leg).Homotopic (Path.refl _) := by
  apply Chamber.contract (a:=anchor a p)
  apply chamber
  intro i j ne
  rcases lt_or_gt_of_ne (h.inj.ne ne) with g|g
  · exact List.all_eq_true.mp ok _ (includesPair sorted (h.mem i) (h.mem j) g)
  · have e : pass a w (p j) (p i)=true :=
      List.all_eq_true.mp ok _ (includesPair sorted (h.mem j) (h.mem i) g)
    simpa only [pass,Bool.or_comm] using e

#print axioms contract_pairs
end LabelledSquare.Motion
end
end FilePlaneCheck

/- ThirteenPath.lean -/
section FileThirteenPath
/- The 16-move thirteen-square witness, using the exact word and labelling
   of Witness.lean. We prove triviality of its based LOOP of centres.
   The square motion itself is not contracted here. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Thirteen
open FourByFour LabelledSquare.Motion

def labels : Sites 13 := fun i => if i.val<4 then i.val else i.val+3

theorem list_labels : List.ofFn labels = start := by decide +kernel

theorem increasing : StrictMono labels := by
  intro i j h
  simp only [labels];split_ifs <;> omega

theorem board : OnBoard labels start := by
  constructor
  · intro i; unfold labels; split <;> omega
  · intro i; rw [← list_labels]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · exact increasing.injective

/-- Use the initial column and twice the initial row, moving the
    second label of each exchanging pair halfway towards the central
    row in the row ordering. Only strict orders matter. -/
def marker : ACode := fun x d =>
  if d = 0 then x%4 else if x=1 then 1 else if x=10 then 3 else 2*(x/4)

set_option maxHeartbeats 1800000 in
theorem all_orders : (pairs start).all (fun e => pass marker path e.1 e.2)=true := by
  decide +kernel

def tilesLoop := gridLoop board legal_closed
def projected := pointLoop board legal_closed

theorem all_times (r : I) :
    Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
    gridCentres 13 (tilesLoop r) = projected r :=
  ⟨(tilesLoop r).property, physical board legal_closed r, rfl⟩

theorem actual_winding (i j : Fin 13) (lt : i < j) (k : ℤ) :
    Count tilesLoop i j k ↔ k=0 := by
  rw [tilesLoop, real_count board legal_closed i j lt.ne k]
  rw [winding_zero (board.mem i) (board.mem j) (increasing lt)]

theorem points_contract :
    projected.Homotopic (Path.refl (gridCentres 13 (home board))) :=
  contract_pairs board legal_closed (by decide +kernel) all_orders

/-- All conclusions concern the same original 16-step labelled loop. -/
theorem witness :
    List.ofFn labels = start ∧ path.length = 16 ∧ (pairs start).length = 78 ∧
    play start path = some start ∧
    (∀ r, Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
      gridCentres 13 (tilesLoop r) = projected r) ∧
    (∀ i j : Fin 13, i<j → ∀ k, Count tilesLoop i j k ↔ k=0) ∧
    projected.Homotopic (Path.refl (gridCentres 13 (home board))) :=
  ⟨list_labels, size_witness.2.1, size_witness.2.2, legal_closed, all_times,
    actual_winding, points_contract⟩

#print axioms points_contract
#print axioms witness
end LabelledSquare.Thirteen
end
end FileThirteenPath

/- CircleMap.lean -/
section FileCircleMap
/- Pass a closed path and a based contraction through the quotient
   identifying the endpoints. This proves a zero statement for the
   integral singular homology functor used in SquareGrid. -/

noncomputable section
open scoped unitInterval
open CategoryTheory AlgebraicTopology
namespace LabelledSquare.Seam

def glue (u v : I) := u=0 ∧ v=1
abbrev RingTime := Quot glue

def time : C(I,RingTime) := ⟨Quot.mk glue,isQuotientMap_quot_mk.continuous⟩

theorem time_eq : time 0=time 1 := Quot.sound (show glue 0 1 from ⟨rfl,rfl⟩)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def descend (f : C(I,X)) (h : f 0=f 1) : C(RingTime,X) :=
  let e : ∀ u v : I, glue u v → f u=f v := by
    rintro _ _ ⟨rfl,rfl⟩
    exact h
  ⟨Quot.lift f e,continuous_quot_lift e f.continuous⟩

def ofLoop {x : X} (p : Path x x) : C(RingTime,X) :=
  descend p.toContinuousMap (p.source.trans p.target.symm)

theorem ofLoop_apply {x : X} (p : Path x x) (r : I) :
    ofLoop p (time r) = p r := rfl

def asMap {x : X} (p : Path x x) : TopCat.of RingTime ⟶ TopCat.of X :=
  TopCat.ofHom (ofLoop p)

theorem natural {x : X} (p : Path x x) (f : TopCat.of X ⟶ TopCat.of Y) :
    asMap (p.map f.hom.continuous) = asMap p ≫ f := by
  apply TopCat.ext
  intro t
  induction t using Quot.inductionOn
  rfl

variable {x : X} {p q : Path x x}

def swapped (h : p.Homotopy q) : C(I,C(I,X)) :=
  ContinuousMap.curry ⟨fun z : I × I => h (z.2,z.1),h.continuous.comp continuous_swap⟩

theorem agrees (h : p.Homotopy q) : swapped h 0=swapped h 1 := by
  apply ContinuousMap.ext
  intro s
  change h (s,0)=h (s,1)
  exact (h.prop' s 0 (Or.inl rfl)).trans
    ((p.source.trans p.target.symm).trans (h.prop' s 1 (Or.inr rfl)).symm)

def descended (h : p.Homotopy q) : TopCat.Homotopy (asMap p) (asMap q) where
  toFun r := descend (swapped h) (agrees h) r.2 r.1
  continuous_toFun :=
    ((descend (swapped h) (agrees h)).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left t := by
    induction t using Quot.inductionOn with
    | _ r => exact h.map_zero_left r
  map_one_left t := by
    induction t using Quot.inductionOn with
    | _ r => exact h.map_one_left r

theorem constant_zero (x : X) (k : ℕ) (nk : k≠0) :
    (integral k).map (asMap (Path.refl x)) = 0 := by
  let u : TopCat.of RingTime ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const _ ())
  let v : TopCat.of Unit ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const _ x)
  have h : asMap (Path.refl x) = u ≫ v := by
    apply TopCat.ext
    intro t
    induction t using Quot.inductionOn
    rfl
  have z : Limits.IsZero ((integral k).obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat k (AddCommGrpCat.of ℤ) (TopCat.of Unit) nk
  rw [h,(integral k).map_comp,z.eq_of_tgt ((integral k).map u) 0,Limits.zero_comp]

theorem homology_zero (hp : p.Homotopic (Path.refl x)) (k : ℕ) (nk : k≠0) :
    (integral k).map (asMap p) = 0 := by
  obtain ⟨h⟩ := hp
  exact (same_map (descended h) k).trans (constant_zero x k nk)

end LabelledSquare.Seam

namespace LabelledSquare.Thirteen
open Seam

def circuit : TopCat.of RingTime ⟶ TopCat.of (DF 13) := asMap tilesLoop

theorem killed (k : ℕ) (nk : k≠0) :
    (integral k).map circuit ≫ (integral k).map (gridCentres 13) = 0 := by
  rw [← Functor.map_comp]
  have h : asMap projected = circuit ≫ gridCentres 13 := natural tilesLoop (gridCentres 13)
  rw [← h]
  exact homology_zero points_contract k nk

theorem killed_square :
    (integral 1).map (circuit ≫ inc 13) ≫ (integral 1).map (centres 13) = 0 := by
  rw [Functor.map_comp,Category.assoc,← Functor.map_comp]
  exact killed 1 one_ne_zero

#print axioms killed_square
end LabelledSquare.Thirteen
end
end FileCircleMap

/- SingularEdge.lean -/
section FileSingularEdge
/- The singular 1-simplex of a path, over the integers. Its class
   is represented as a morphism from the coefficient group, evaluated
   before and after maps using the canonical homology inclusion. -/

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular

abbrev R := AddCommGrpCat.of ℤ
abbrev ss (X : TopCat.{0}) := TopCat.toSSet.obj X
abbrev K (X : TopCat.{0}) := (ss X).chainComplex R
abbrev H (X : TopCat.{0}) := (K X).homology 1

variable {X Y : TopCat.{0}}

/-- The convention is vertex 0 at time 0 and vertex 1 at time 1. -/
def simplex (f : C(I,X)) : ss X _⦋1⦌ :=
  (X.toSSetObjEquiv _).symm (f.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

def segment (f : C(I,X)) : R ⟶ (K X).X 1 := (ss X).ιChainComplex (simplex f)

def vertex (x : X) : R ⟶ (K X).X 0 :=
  (ss X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

theorem end_face (f : C(I,X)) (i : Fin 2) :
    (ss X).δ i (simplex f) = TopCat.toSSetObj₀Equiv.symm (f (if i=0 then 1 else 0)) := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro u
  have e : u = StdSimplex.single 0 := Subsingleton.elim _ _
  rw [e,TopCat.toSSetObjEquiv_δ_apply,StdSimplex.map_single]
  rw [simplex,Equiv.apply_symm_apply]
  change f (StdSimplex.homeomorphI (StdSimplex.single (i.succAbove 0))) = _
  have e0 : StdSimplex.homeomorphI (StdSimplex.single 0) = 0 :=
    StdSimplex.homeomorphI.toEquiv.eq_symm_apply.mp StdSimplex.homeomorphI_symm_zero.symm
  have e1 : StdSimplex.homeomorphI (StdSimplex.single 1) = 1 :=
    StdSimplex.homeomorphI.toEquiv.eq_symm_apply.mp StdSimplex.homeomorphI_symm_one.symm
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show (0:Fin 2).succAbove 0 = 1 by rfl,e1];rfl
  · rw [show (1:Fin 2).succAbove 0 = 0 by rfl,e0];rfl

theorem boundary (f : C(I,X)) :
    segment f ≫ (K X).d 1 0 = vertex (X:=X) (f 1) - vertex (X:=X) (f 0) := by
  unfold segment K
  rw [SSet.ιChainComplex_d (n:=0),Fin.sum_univ_two]
  simp [end_face,vertex,sub_eq_add_neg]

theorem cycle (f : C(I,X)) (e : f 0=f 1) : segment f ≫ (K X).d 1 0=0 := by
  rw [boundary,e,sub_self]

def loopClass (f : C(I,X)) (e : f 0=f 1) : R ⟶ H X :=
  (K X).liftCycles (segment f) 0 (by simp) (cycle f e) ≫ (K X).homologyπ 1

@[reassoc]
theorem loop_rep (f : C(I,X)) (e : f 0=f 1) :
    loopClass f e ≫ (K X).homologyι 1 = segment f ≫ (K X).pOpcycles 1 := by
  rw [loopClass,Category.assoc,HomologicalComplex.homology_π_ι,
    HomologicalComplex.liftCycles_i_assoc]

@[reassoc]
theorem push_segment (f : C(I,X)) (g : X ⟶ Y) :
    segment f ≫ (SSet.chainComplexMap (TopCat.toSSet.map g) R).f 1 =
    segment (g.hom.comp f) := by
  unfold segment
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem push_loop (f : C(I,X)) (e : f 0=f 1) (g : X ⟶ Y) :
    loopClass f e ≫ (integral 1).map g =
      loopClass (g.hom.comp f) (congrArg g e) := by
  apply (cancel_mono ((K Y).homologyι 1)).mp
  change (loopClass f e ≫ HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map g) R) 1) ≫ _ = _
  rw [Category.assoc,HomologicalComplex.homologyι_naturality,loop_rep_assoc,
    HomologicalComplex.p_opcyclesMap,loop_rep,push_segment_assoc]

#print axioms loop_rep
#print axioms push_loop
end LabelledSquare.Singular


namespace LabelledSquare.Thirteen
open Seam Singular

def parameterClass : R ⟶ (integral 1).obj (TopCat.of RingTime) :=
  loopClass (X:=TopCat.of RingTime) time time_eq

/-- The actual one-simplex traversing the original labelled grid loop. -/
def inGrid : R ⟶ (integral 1).obj (TopCat.of (DF 13)) :=
  loopClass (X:=TopCat.of (DF 13)) tilesLoop.toContinuousMap
    (tilesLoop.source.trans tilesLoop.target.symm)

def inSquares : R ⟶ (integral 1).obj (TopCat.of (SF 13)) := inGrid ≫ (integral 1).map (inc 13)

theorem parametrizes : parameterClass ≫ (integral 1).map circuit = inGrid := by
  exact push_loop (X:=TopCat.of RingTime) time time_eq circuit

theorem same_nonzero : inSquares ≠ 0 ↔ inGrid ≠ 0 := by
  have := inclusion_H1 13
  unfold inSquares
  constructor
  · intro h e; exact h (by rw [e,Limits.zero_comp])
  · intro h e
    apply h
    apply (cancel_mono ((integral 1).map (inc 13))).mp
    rw [e,Limits.zero_comp]

theorem project_cycle :
    inSquares ≫ (integral 1).map (centres 13) = 0 := by
  rw [inSquares,← parametrizes,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp]
  have h : (integral 1).map (circuit ≫ inc 13 ≫ centres 13) = 0 := by
    rw [← Category.assoc,Functor.map_comp]
    exact killed_square
  rw [h,Limits.comp_zero]

theorem obstruction_of_nonzero (h : inGrid ≠ 0) :
    ¬ Mono ((integral 1).map (centres 13)) := by
  intro m
  apply same_nonzero.mpr h
  apply (cancel_mono ((integral 1).map (centres 13))).mp
  rw [project_cycle,Limits.zero_comp]

#print axioms project_cycle
#print axioms obstruction_of_nonzero
end LabelledSquare.Thirteen
end
end FileSingularEdge

/- Signal.lean -/
section FileSignal
/- The target group and a based extension of the original Clifford
   invariant. A value is zero on unreachable components. No assumption
   of connectedness of the labelled graph is needed. -/

noncomputable section
namespace FourByFour.Signal
open Spin

/-- Image of the action of labelled loops based at start. -/
structure Value where
  act : V → V
  represented : ∃ w : List Move, Closed w ∧ act = spin w

namespace Value

theorem ext {x y : Value} (h : ∀ z, x.act z = y.act z) : x=y := by
  cases x;cases y;congr;exact funext h

def mul (x y : Value) : Value where
  act z := y.act (x.act z)
  represented := by
    obtain ⟨u,hu,a⟩ := x.represented
    obtain ⟨v,hv,b⟩ := y.represented
    exact ⟨_,hu.append hv,funext fun z => by rw [spin_app,← a,← b]⟩

def rev (x : Value) : Value :=
  let w := x.represented.choose
  ⟨spin (undo w),_,undo_play x.represented.choose_spec.1,rfl⟩

instance : Add Value := ⟨mul⟩
instance : Zero Value := ⟨⟨id,[],rfl,rfl⟩⟩
instance : Neg Value := ⟨rev⟩

instance : AddCommGroup Value where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel x := by
    apply ext
    intro z
    change x.act (spin (undo x.represented.choose) z) = z
    exact (congrFun x.represented.choose_spec.2 _).trans
      (forth (play_legal x.represented.choose_spec.1).proper _)
  add_comm x y := by
    obtain ⟨u,hu,a⟩ := x.represented
    obtain ⟨v,hv,b⟩ := y.represented
    apply ext
    intro z
    change y.act (x.act z) = x.act (y.act z)
    rw [a,b,pure_comm hv hu]
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem act_add (x y : Value) (z : V) : (x+y).act z = y.act (x.act z) := rfl
theorem act_zero (z : V) : (0:Value).act z = z := rfl

end Value

variable {s t r : Board} {u v : List Move}

def measure (h : Closed u) : Value :=
  ⟨cube u,_,(h.append h).append h,funext fun z => by simp only [spin_app,cube]⟩

theorem measure_add (h : Closed u) (g : Closed v) :
    measure (h.append g) = measure h + measure g :=
  Value.ext (cube_app h g)

theorem detected : measure (u:=path) legal_closed ≠ 0 := by
  intro h
  let z : V := fun _ => Tri.p
  have e := congrArg (fun x : Value => x.act z 0) h
  change cube path z 0=z 0 at e
  rw [detect] at e
  exact (by decide : -Tri.p ≠ Tri.p) e

def Reach (s : Board) : Prop := ∃ p, play start p=some s

theorem Reach.extend (h : Reach s) (l : play s u=some t) : Reach t :=
  ⟨h.choose ++ u,(play_append h.choose_spec _).trans l⟩

theorem Reach.along (l : play s u=some t) : Reach s ↔ Reach t :=
  ⟨fun h => h.extend l,fun g => g.extend (undo_play l)⟩

def access (h : Reach s) : List Move := if s=start then [] else h.choose

theorem access_ok (h : Reach s) : play start (access h) = some s := by
  unfold access
  split
  · rename_i e;subst s;rfl
  · exact h.choose_spec

theorem circuit (h : Reach s) (k : Reach t) (l : play s u=some t) :
    Closed (access h ++ u ++ undo (access k)) :=
  (play_append ((play_append (access_ok h) u).trans l) _).trans (undo_play (access_ok k))

open scoped Classical in
def fee (l : play s u=some t) : Value :=
  if h : Reach s then measure (circuit h (h.extend l) l) else 0

theorem fee_here (h : Reach s) (k : Reach t) (l : play s u=some t) :
    fee l = measure (circuit h k l) := by
  rw [fee,dite_eq_left h]

theorem home (h : Closed u) : fee (s:=start) (u:=u) (t:=start) h = measure h := by
  have r : Reach start := ⟨[],rfl⟩
  erw [fee_here r r]
  apply Value.ext
  intro z
  change cube (access r ++ u ++ undo (access r)) z = cube u z
  simp [access,undo]

theorem fee_zero (s : Board) : fee (s:=s) (u:=[]) (t:=s) rfl = 0 := by
  unfold fee
  split
  · rename_i h
    apply Value.ext; intro z
    have b := (play_legal (access_ok h)).proper
    change cube (access h ++ [] ++ undo (access h)) z=z
    simp only [List.append_nil,cube,spin_app,back b]
  · rfl

theorem fee_add (l : play s u=some t) (m : play t v=some r) :
    fee ((play_append l v).trans m) = fee l + fee m := by
  by_cases a : Reach s
  · have b := a.extend l
    have c := b.extend m
    rw [fee_here a c,fee_here a b l,fee_here b c m,← measure_add]
    apply Value.ext;intro z
    have p := (play_legal (access_ok b)).proper
    change cube (access a ++ (u++v) ++ undo (access c)) z =
      cube ((access a ++ u ++ undo (access b)) ++ (access b ++ v ++ undo (access c))) z
    simp only [cube,spin_app,forth p]
  · have b := mt (Reach.along l).mpr a
    simp only [fee,dite_eq_right a,dite_eq_right b,add_zero]

theorem fee_eq (l : play s u=some t) (m : play s v=some t)
    (e : ∀ z, spin u z=spin v z) : fee l=fee m := by
  by_cases h : Reach s
  · have k := h.extend l
    rw [fee_here h k l,fee_here h k m]
    exact Value.ext (same_action e (access h) (undo (access k)))
  · simp only [fee,dite_eq_right h]

theorem fee_inv (l : play s u=some t) :
    fee (undo_play l) = -fee l := by
  have e := fee_eq ((play_append l (undo u)).trans (undo_play l))
    (s:=s) (t:=s) (v:=[]) rfl (fun z => by rw [spin_app]; exact back (play_legal l).proper z)
  rw [fee_add,fee_zero] at e
  exact neg_eq_of_add_eq_zero_right e |>.symm

theorem fee_face {a b c d : ℕ} (g : Face a b c d) (l : play s (lap a b c d)=some s) :
    fee l = 0 := by
  by_cases h : Reach s
  · erw [fee_here h h l,← fee_zero s,fee_here (u:=[]) h h]
    apply Value.ext
    intro z
    have m := circuit (u:=[]) h h rfl
    rw [List.append_nil] at m
    change cube (access h ++ lap a b c d ++ undo (access h)) z =
      cube (access h ++ [] ++ undo (access h)) z
    rw [List.append_nil]
    exact insert_trivial m (circuit h h l) (face_cube g) z
  · simp only [fee,dite_eq_right h]

#print axioms detected
#print axioms fee_add
#print axioms fee_face
end FourByFour.Signal
end
end FileSignal

/- BoxCost.lean -/
section FileBoxCost
/- A local square test implies the triangle law on the vertices of a box.
   The actual integration order is fixed once, independently of the box.
   Only the box containing an individual triangle is needed in the proof. -/

namespace LabelledSquare.Box
variable {D : Type} [DecidableEq D] {A : Type} [AddCommGroup A]
abbrev Vtx (D : Type) := D → ℕ
abbrev Fee (D A : Type) := D → Vtx D → Vtx D → A

def Off (d : D) (x y : Vtx D) := ∀ k, k≠d → x k=y k

def put (x : Vtx D) (d : D) (u : ℕ) : Vtx D := fun i => if i=d then u else x i

theorem put_off (x : Vtx D) (d : D) (u : ℕ) : Off d x (put x d u) :=
  fun i h => by simp [put,h]

@[simp] theorem at_put (x : Vtx D) (d : D) (u : ℕ) : put x d u d=u := by simp [put]

variable {x y z : Vtx D} {a b : D}

theorem Off.eq (h : Off a x y) (f : x a=y a) : x=y := by
  funext k
  by_cases g : k=a
  · exact g.symm ▸ f
  · exact h k g

theorem Off.put_same (h : Off a x y) (u : ℕ) : put x a u=put y a u := by
  funext k
  by_cases g : k=a
  · subst k; simp
  · simp [put,g,h k g]

theorem Off.other (h : Off a x y) (b : D) (v : ℕ) : Off a (put x b v) (put y b v) := by
  intro k g
  simp only [put,h k g]

omit [DecidableEq D] in
theorem Off.symm (h : Off a x y) : Off a y x := fun k g => (h k g).symm

omit [DecidableEq D] in
theorem Off.trans (h : Off a x y) (g : Off a y z) : Off a x z :=
  fun k n => (h k n).trans (g k n)

/-- A coordinate box, and flatness on its axes and squares. -/
structure Flat (B : Vtx D → Prop) (f : Fee D A) : Prop where
  replace : ∀ {x y}, B x → B y → ∀ a, B (put x a (y a))
  line : ∀ {x y z a}, B x → B y → B z → Off a x y → Off a y z →
    f a x z = f a x y + f a y z
  face : ∀ {x y r z a b}, B x → B y → B r → B z → a≠b →
    Off a x y → Off b y z → Off b x r → Off a r z →
    f a x y + f b y z = f b x r + f a r z

def cost (f : Fee D A) (x y : Vtx D) : List D → A
  | [] => 0
  | a::l => f a x (put x a (y a)) + cost f (put x a (y a)) y l

def atEnd (x y : Vtx D) : List D → Vtx D
  | [] => x
  | a::l => atEnd (put x a (y a)) y l

theorem end_apply (x y : Vtx D) (l : List D) (k : D) :
    atEnd x y l k = if k∈l then y k else x k := by
  induction l generalizing x with
  | nil => simp [atEnd]
  | cons a l ih =>
    rw [atEnd,ih]
    unfold put
    by_cases e : k=a <;> simp [e]

variable {B : Vtx D → Prop} {f : Fee D A}

theorem Flat.step (h : Flat B f) (hx : B x) (hy : B y) (hz : B z)
    (df : Off a x y) {l : List D} (inL : a∈l) :
    cost f x z l=f a x y + cost f y z l := by
  induction l generalizing x y with
  | nil => contradiction
  | cons b l ih =>
    by_cases ab : a=b
    · subst b
      rw [cost,cost,← df.put_same,h.line hx hy (h.replace hx hz a) df
        (df.symm.trans (put_off _ _ _)),add_assoc]
    · have g := ih (h.replace hx hz b) (h.replace hy hz b)
        (df.other b (z b)) ((List.mem_cons.mp inL).resolve_left ab)
      have d := h.face hx hy (h.replace hx hz b) (h.replace hy hz b) ab df
         (put_off _ _ _) (put_off _ _ _) (df.other b (z b))
      rw [cost,cost,g,← add_assoc,← d,add_assoc]

theorem Flat.along (h : Flat B f) (hx : B x) (hy : B y) (hz : B z)
    (all : List D) (ha : ∀ d, d∈all) (l : List D) :
    cost f x z all=cost f x y l+cost f (atEnd x y l) z all := by
  induction l generalizing x with
  | nil => simp [atEnd,cost]
  | cons d l ih =>
    have hd := h.replace hx hy d
    rw [cost,atEnd,h.step hx hd hz (put_off _ _ _) (ha d),ih hd,add_assoc]

noncomputable def connect [Fintype D] (f : Fee D A) (x y : Vtx D) : A :=
  cost f x y Finset.univ.toList

variable [Fintype D]
theorem Flat.triangle (h : Flat B f) (hx : B x) (hy : B y) (hz : B z) :
    connect f x z = connect f x y + connect f y z := by
  let l : List D := Finset.univ.toList
  have hm (d : D) : d∈l := by simp [l]
  have e : atEnd x y l = y := funext fun d => by rw [end_apply,ite_eq_left (hm d)]
  have z' := h.along hx hy hz l hm l
  rw [e] at z'
  exact z'

theorem Flat.zero (h : Flat B f) (hx : B x) : connect f x x=0 := by
  have e := h.triangle hx hx hx
  exact add_left_cancel (show connect f x x+connect f x x=connect f x x+0 by
    rw [add_zero];exact e.symm)

theorem Flat.edge (h : Flat B f) (hx : B x) (hy : B y) (d : Off a x y) :
    connect f x y = f a x y := by
  have e : connect f x y = f a x y + connect f y y :=
    h.step hx hy hy d (by simp)
  rw [e,h.zero hy,add_zero]

#print axioms Flat.triangle
end LabelledSquare.Box
end FileBoxCost

/- Corners.lean -/
section FileCorners
/- Corners in the labelled grid. Closeness to a fixed point means
   strict distance less than one in each coordinate. Rounding any
   nearby point gives a corner in the same box. -/

noncomputable section
namespace LabelledSquare.Corners
open Box
abbrev D (n : ℕ) := Fin n × Fin 2
abbrev V (n : ℕ) := Vtx (D n)
variable {n : ℕ}

def At (p : DF n) (x : V n) :=
  ∀ a, |((x a : ℕ):ℝ) - p.val a.1 a.2| < 1

def num (x : V n) (i : Fin n) := x (i,0)+4*x (i,1)
def list (x : V n) := List.ofFn (num x)
def encoded (b : Motion.Sites n) : V n := fun a => Motion.digit (b a.1) a.2

variable {p : DF n} {x y z : V n} {a b : D n} {i j : Fin n}

theorem At.bound (h : At p x) (d : D n) : x d ≤ 3 := by
  have e := (abs_lt.mp (h d)).2
  have q := (p.property.1 d.1 d.2).2
  have w : (x d:ℝ) < 4 := by linarith
  have k : x d < 4 := by exact_mod_cast w
  omega

theorem At.replace (h : At p x) (g : At p y) (d : D n) :
    At p (put x d (y d)) := by
  intro b
  by_cases e : b=d
  · subst b;rw [at_put];exact g _
  · rw [put,ite_eq_right e];exact h _

theorem At.close (h : At p x) (g : At p y) (d : D n) : x d≤y d+1 := by
  have k := (abs_lt.mp (h d)).2
  have j' := (abs_lt.mp (g d)).1
  have w : (x d : ℝ)<y d + (2:ℝ) := by linarith
  have e : x d<y d+2 := by exact_mod_cast w
  omega

theorem At.two (h : At p x) (g : At p y) (l : At p z) (d : D n) :
    x d=y d ∨ y d=z d ∨ x d=z d := by
  have := h.close g d
  have := h.close l d
  have := g.close l d
  have := g.close h d
  have := l.close h d
  have := l.close g d
  omega

theorem At.num_lt (h : At p x) (i : Fin n) : num x i<16 := by
  unfold num;have := h.bound (i,0);have := h.bound (i,1);omega

theorem At.digits (h : At p x) (g : At p y) (e : num x i=num y j) :
    x (i,0)=y (j,0) ∧ x (i,1)=y (j,1) := by
  have := h.bound (i,0);have := g.bound (j,0)
  unfold num at e;omega

theorem gap_strict {u v : ℝ} {c d : ℕ} (g : Gap u v)
    (hu : |(c:ℝ)-u| < 1) (hv : |(d:ℝ)-v| < 1) : c<d := by
  obtain ⟨k,h,a,b⟩ := g
  have c' := (abs_lt.mp hu).2
  have d' := (abs_lt.mp hv).1
  rcases h with e|e|e
  · have z : (c:ℝ)<1 := by linarith
    have w : (0:ℝ)<d := by linarith
    norm_cast at z w;omega
  · have z : (c:ℝ)<2 := by linarith
    have w : (1:ℝ)<d := by linarith
    norm_cast at z w;omega
  · have z : (c:ℝ)<3 := by linarith
    have w : (2:ℝ)<d := by linarith
    norm_cast at z w;omega

/-- Even two different corners cannot assign the same site to
    different labels. This property is used to commute disjoint edges. -/
theorem At.different (h : At p x) (g : At p y) (ne : i≠j) : num x i≠num y j := by
  intro e
  obtain ⟨a,b⟩ := h.digits g e
  obtain ⟨d,k⟩ := (disjoint_iff _ _).mp (p.property.2 i j ne)
  have v : x (i,d)=y (j,d) := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> assumption
  rcases k with l|l
  · exact (gap_strict l (h (i,d)) (g (j,d))).ne v
  · exact (gap_strict l (g (j,d)) (h (i,d))).ne v.symm

theorem off_num (h : Off a x y) (ne : i≠a.1) : num x i=num y i := by
  unfold num
  rw [h (i,0) (fun e => ne (congrArg Prod.fst e)),h (i,1) (fun e => ne (congrArg Prod.fst e))]

theorem num_encoded (v : Motion.Sites n) : num (encoded v)=v := by
  funext k
  simp [num,encoded,Motion.digit]
  omega

theorem At.axis_step (h : At p x) (g : At p y) (d : Off a x y) (ne : x≠y) :
    FourByFour.adjacent (num x a.1) (num y a.1) = true := by
  have k := h.close g a; have l := g.close h a
  have q : x a≠y a := fun e => ne (d.eq e)
  obtain ⟨i,b⟩ := a
  have := h.bound (i,0);have := g.bound (i,0)
  simp only [FourByFour.adjacent, h.num_lt, g.num_lt, decide_true,Bool.true_and,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  change x (i,b) ≠ y (i,b) at q
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have e := d (i,1) (by simp)
    simp only [num];omega
  · have e := d (i,0) (by simp)
    simp only [num];omega

def snapDigit (u : ℝ) : ℕ :=
  if u<1/2 then 0 else if u<3/2 then 1 else if u<5/2 then 2 else 3

def nearest (p : DF n) : V n := fun d => snapDigit (p.val d.1 d.2)

theorem snap_error {u : ℝ} (h : 0 ≤ u ∧ u≤3) : |(snapDigit u:ℝ)-u|≤1/2 := by
  rw [abs_le]; unfold snapDigit
  split_ifs <;> norm_num <;> constructor <;> linarith

theorem near {q : DF n} (e : dist p q < 1/2) : At p (nearest q) := by
  intro a
  have k : dist (p.val a.1 a.2) (q.val a.1 a.2) ≤ dist p q :=
    (dist_le_pi_dist _ _ _).trans (dist_le_pi_dist _ _ _)
  rw [Real.dist_eq] at k
  have g := abs_lt.mp (k.trans_lt e)
  have h := abs_le.mp (snap_error (q.property.1 a.1 a.2))
  change |(snapDigit (q.val a.1 a.2):ℝ) - p.val a.1 a.2| < 1
  rw [abs_lt]; constructor <;> linarith

theorem self (p : DF n) : At p (nearest p) := near (by rw [dist_self];norm_num)

theorem nearest_layout {s : FourByFour.Board} {v : Motion.Sites n} (h : Motion.OnBoard v s) :
    nearest (Motion.home h) = encoded v := by
  funext a
  change snapDigit (Motion.digit (v a.1) a.2:ℝ) = Motion.digit (v a.1) a.2
  have e := Motion.digit_le (h.bound a.1) a.2
  generalize Motion.digit (v a.1) a.2 = k at *
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [snapDigit]

#print axioms At.different
#print axioms near
end LabelledSquare.Corners
end
end FileCorners

/- LocalEdge.lean -/
section FileLocalEdge
/- Elementary legal edges and the two kinds of squares in a carrier.
   Labels are enumerated in fixed order, never sorted by current sites. -/

noncomputable section
namespace LabelledSquare.Corners
open FourByFour FourByFour.Signal Box
variable {n : ℕ} {p : DF n} {x y z r : V n} {a b : D n}

def one (a : D n) (x y : V n) : List Move := [(num x a.1,num y a.1)]

theorem jump_list (h : At p x) (g : At p y) (d : Off a x y) :
    (list x).map (jump (num x a.1,num y a.1)) = list y := by
  unfold list
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases e : i = a.1
  · subst i; simp [jump]
  · simp [jump,g.different h e,off_num d e]

theorem step_play (h : At p x) (g : At p y) (d : Off a x y) (ne : x≠y) :
    play (list x) (one a x y) = some (list y) := by
  have l : num x a.1 ∈ list x := List.mem_ofFn.mpr ⟨a.1,rfl⟩
  have j := h.axis_step g d ne
  have k : num y a.1 ∉ list x := by
    intro f
    obtain ⟨i,e⟩ := List.mem_ofFn.mp f
    by_cases s : i=a.1
    · subst i; exact (Spin.adj_data j).2.2.1 e
    · exact h.different g s e
  have u : (list x).contains (num y a.1) = false := by
    simpa using k
  unfold one
  rw [play]
  simp only [j,List.contains_iff_mem.mpr l,u,Bool.not_false,Bool.and_self,ite_true]
  rw [play,jump_list h g d]

open scoped Classical in
def edge (a : D n) (x y : V n) : Value :=
  if h : play (list x) (one a x y) = some (list y) then fee h else 0

theorem edge_ok (h : play (list x) (one a x y) = some (list y)) : edge a x y=fee h :=
  dite_eq_left h

theorem edge_self (a : D n) (x : V n) : edge a x x = 0 := by
  apply dite_eq_right
  intro h
  have g := (Spin.play_cons h).1
  exact (Spin.adj_data g).2.2.1 rfl

theorem edge_rev (hx : At p x) (hy : At p y) (d : Off a x y) :
    edge a y x = -edge a x y := by
  by_cases e : x=y
  · subst y; simp [edge_self]
  have l := step_play hx hy d e
  have k := step_play hy hx d.symm (Ne.symm e)
  rw [edge_ok l,edge_ok k]
  exact Signal.fee_inv l

theorem edge_line (hx : At p x) (hy : At p y) (hz : At p z)
    (d : Off a x y) (g : Off a y z) :
    edge a x z=edge a x y + edge a y z := by
  rcases hx.two hy hz a with k|k|k
  · rw [d.eq k,edge_self,zero_add]
  · rw [g.eq k,edge_self,add_zero]
  · have e := (d.trans g).eq k
    subst z; rw [edge_self,edge_rev hx hy d,add_neg_cancel]

theorem rectangle {c d u v : ℕ} (hc : c≤3) (hd : d≤3) (hu : u≤3) (hv : v≤3)
    (a : c+1=d ∨ d+1=c) (b : u+1=v ∨ v+1=u) :
    Spin.Face (c+4*u) (d+4*u) (d+4*v) (c+4*v) := by
  rcases a with a|a <;> rcases b with b|b
  · convert! Spin.unit_face (c+4*u) (by omega) (by omega) using 1 <;> omega
  · convert! (Spin.unit_face (c+4*v) (by omega) (by omega)).reverse.cycle using 1 <;> omega
  · convert! (Spin.unit_face (d+4*u) (by omega) (by omega)).cycle.reverse using 1 <;> omega
  · convert! (Spin.unit_face (d+4*v) (by omega) (by omega)).cycle.cycle using 1 <;> omega

theorem cell_face {i : Fin n} (hx : At p x) (hy : At p y) (hr : At p r)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z) (l : x≠y) (w : x≠r) :
    Spin.Face (num x i) (num y i) (num z i) (num r i) := by
  have f : x (i,0) ≠ y (i,0) := fun t => l (g.eq t)
  have e : x (i,1) ≠ r (i,1) := fun t => w (j.eq t)
  have a := hx.close hy (i,0);have b := hy.close hx (i,0)
  have c := hx.close hr (i,1);have d := hr.close hx (i,1)
  unfold num
  rw [← g (i,1) (by simp),← h (i,0) (by simp),
    ← k (i,1) (by simp),← j (i,0) (by simp)]
  exact rectangle (hx.bound _) (hy.bound _) (hx.bound _) (hr.bound _) (by omega) (by omega)

theorem outer_face (hx : At p x) (hy : At p y) (hr : At p r)
    (ab : a≠b) (eq : a.1=b.1) (g : Off a x y) (h : Off b y z)
    (j : Off b x r) (k : Off a r z) (l : x≠y) (w : x≠r) :
    Spin.Face (num x a.1) (num y a.1) (num z a.1) (num r a.1) := by
  obtain ⟨i,a⟩ := a; obtain ⟨i',b⟩ := b
  change i=i' at eq; subst i'
  have d : a≠b := fun f => ab (f ▸ rfl)
  rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cell_face hx hy hr g h j k l w
  · exact (cell_face hx hr hy j k g h w l).reverse

end LabelledSquare.Corners
end
end FileLocalEdge

/- LocalFlat.lean -/
section FileLocalFlat
/- Integrability of the original three-vacancy invariant on every
   carrier. No enumeration of the n! labellings occurs here. -/

noncomputable section
namespace LabelledSquare.Corners
open FourByFour FourByFour.Signal Box
variable {n : ℕ} {p : DF n} {x y z r : V n} {a b : D n}

theorem face_sum {s t u v : FourByFour.Board} {j k l m : List Move}
    {a b c d : ℕ}
    (f : play s j=some t) (g : play t k=some u)
    (h : play s l=some v) (i : play v m=some u)
    (face : Spin.Face a b c d)
    (word : j ++ k ++ undo m ++ undo l = Spin.lap a b c d) :
    fee f + fee g=fee h+fee i := by
  have fg := (Spin.play_append f k).trans g
  have fgi := (Spin.play_append fg (undo m)).trans (undo_play i)
  have c' := (Spin.play_append fgi (undo l)).trans (undo_play h)
  have zero : fee c'=0 := by
    have aux (w : List Move) (l' : play s w=some s) (e : w=Spin.lap a b c d) :
        fee l'=0 := by subst w;exact fee_face face l'
    exact aux _ c' word
  have e₃ : fee c'=fee fgi+fee (undo_play h) := fee_add fgi (undo_play h)
  have e₂ : fee fgi=fee fg+fee (undo_play i) := fee_add fg (undo_play i)
  have e₁ : fee fg=fee f+fee g := fee_add f g
  rw [e₃,e₂,e₁,fee_inv i,fee_inv h] at zero
  rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero] at zero
  exact sub_eq_iff_eq_add.mp zero

theorem commute (hx : At p x) (hy : At p y) (hr : At p r)
    (ne : a.1≠b.1)
    (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) (v : Spin.V) :
    Spin.spin (one a x y ++ one b y z) v =
      Spin.spin (one b x r ++ one a r z) v := by
  unfold one
  rw [← off_num g ne.symm,← off_num k ne.symm,← off_num j ne,← off_num h ne]
  exact (Spin.slide_comm (hx.different hx ne) (hy.different hx ne)
    (hx.different hr ne) (hy.different hr ne) v).symm

theorem face_step (hx : At p x) (hy : At p y) (hr : At p r) (hz : At p z)
    (ab : a≠b) (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) :
    edge a x y + edge b y z = edge b x r + edge a r z := by
  have opposite : x=y ↔ r=z := by
    constructor
    · intro e;subst y
      exact k.eq ((j a ab).symm.trans (h a ab))
    · intro e;subst z
      exact g.eq ((j a ab).trans (h a ab).symm)
  have parallel : x=r ↔ y=z := by
    constructor
    · intro e;subst r
      exact h.eq ((g b ab.symm).symm.trans (k b ab.symm))
    · intro e;subst z
      exact j.eq ((g b ab.symm).trans (k b ab.symm).symm)
  by_cases l : x=y
  · have u := opposite.mp l
    rw [l,u,edge_self,edge_self,add_zero,zero_add]
  by_cases w : x=r
  · have u := parallel.mp w
    rw [w,u,edge_self,edge_self,add_zero,zero_add]
  have p₁ := step_play hx hy g l
  have p₂ := step_play hy hz h (mt parallel.mpr w)
  have p₃ := step_play hx hr j w
  have p₄ := step_play hr hz k (mt opposite.mpr l)
  rw [edge_ok p₁,edge_ok p₂,edge_ok p₃,edge_ok p₄]
  by_cases eq : a.1=b.1
  · apply face_sum p₁ p₂ p₃ p₄ (outer_face hx hy hr ab eq g h j k l w)
    simp only [one,← eq];rfl
  · rw [← fee_add p₁ p₂,← fee_add p₃ p₄]
    exact fee_eq _ _ (commute hx hy hr eq g h j k)

theorem flat (p : DF n) : Flat (At p) edge :=
  ⟨fun hx hy a => hx.replace hy a,edge_line,face_step⟩

def link (x y : V n) := connect edge x y

theorem triangle (hx : At p x) (hy : At p y) (hz : At p z) :
    link x z = link x y + link y z :=
  (flat p).triangle hx hy hz

theorem single (hx : At p x) (hy : At p y) (g : Off a x y)
    (l : play (list x) (one a x y) = some (list y)) :
    link x y = fee l :=
  ((flat p).edge hx hy g).trans (edge_ok l)

#print axioms triangle
#print axioms single
end LabelledSquare.Corners
end
end FileLocalFlat

/- Dyadic.lean -/
section FileDyadic
/- Dyadic integration for a locally additive two-point function.
   The function need not itself be continuous. Its sum is exactly
   stable once successive samples lie in a common small set. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Dyadic

def l (t : I) : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def r (t : I) : I := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
@[simp] theorem left : l 0=0 := Subtype.ext (by change (0:ℝ)/2=0;norm_num)
@[simp] theorem right : r 1=1 := Subtype.ext (by change ((1:ℝ)+1)/2=1;norm_num)
theorem middle : l 1=r 0 := Subtype.ext (by change (1:ℝ)/2=(0+1)/2;norm_num)

theorem dist_l (x y : I) : dist (l x) (l y) = dist x y * (1/2) := by
  rw [Subtype.dist_eq,Subtype.dist_eq x y,Real.dist_eq,Real.dist_eq]
  change |(x:ℝ)/2-(y:ℝ)/2|=_
  rw [← sub_div,abs_div]
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem dist_r (x y : I) : dist (r x) (r y) = dist x y * (1/2) := by
  rw [Subtype.dist_eq,Subtype.dist_eq x y,Real.dist_eq,Real.dist_eq]
  change |((x:ℝ)+1)/2-((y:ℝ)+1)/2|=_
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div]
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem diameter (x y : I) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {A : Type} [AddCommGroup A]

def Local (f : X → X → A) :=
  ∀ c x y z, dist c x < 1/2 → dist c y < 1/2 → dist c z < 1/2 →
    f x z=f x y + f y z

def Fine (p : Y → X) (n : ℕ) :=
  ∀ x y, dist x y ≤ (1/2:ℝ)^n → dist (p x) (p y)<1/2

theorem can_sample [CompactSpace Y] {p : Y → X} (h : Continuous p) :
    ∃ n, Fine p n := by
  obtain ⟨δ,hd,g⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ)<1)
  exact ⟨n,fun _ _ e => g (lt_of_le_of_lt e hn)⟩

theorem Fine.succ {p : Y → X} {n : ℕ} (h : Fine p n) : Fine p (n+1) := by
  intro x y a
  apply h
  rw [pow_succ] at a
  have : 0 ≤ (1/2:ℝ)^n := pow_nonneg (by norm_num) _
  linarith

theorem Fine.half {p : I → X} {n : ℕ} (h : Fine p (n+1)) {j : I → I}
    (m : ∀ x y, dist (j x) (j y) = dist x y * (1/2)) : Fine (p ∘ j) n := by
  intro x y e
  apply h
  rw [m,pow_succ]; exact mul_le_mul_of_nonneg_right e (by norm_num)

def sample (f : X → X → A) (p : I → X) : ℕ → A
  | 0 => f (p 0) (p 1)
  | n+1 => sample f (p ∘ l) n + sample f (p ∘ r) n

variable {f : X → X → A} {p : I → X} {n : ℕ}

theorem agrees (h : Local f) (g : Fine p n) : sample f p (n+1)=sample f p n := by
  induction n generalizing p with
  | zero =>
    simp only [sample,Function.comp_apply,left,right,middle]
    have u (t : I) := g 0 t (by simpa only [pow_zero] using diameter 0 t)
    exact (h (p 0) _ _ _ (u 0) (u (r 0)) (u 1)).symm
  | succ n ih =>
    exact congrArg₂ (· + ·) (ih (g.half dist_l)) (ih (g.half dist_r))

theorem stabilizes (h : Local f) (g : Fine p n) {m : ℕ} (a : n≤m) :
    sample f p m=sample f p n := by
  induction m,a using Nat.le_induction with
  | base => rfl
  | succ m e ih =>
    have k : Fine p m := by
      clear ih
      induction m,e using Nat.le_induction with
      | base => exact g
      | succ _ _ hyp => exact hyp.succ
    exact (agrees h k).trans ih

open scoped Classical in
def total (f : X → X → A) (p : I → X) : A :=
  if t : ∃ n, Fine p n then sample f p t.choose else 0

theorem compute (h : Local f) (g : Fine p n) : total f p=sample f p n := by
  have e : ∃ n, Fine p n := ⟨n,g⟩
  rw [total,dite_eq_left e]
  rcases le_total n e.choose with a|a
  · exact stabilizes h g a
  · exact (stabilizes h e.choose_spec a).symm

theorem split (h : Local f) (c : Continuous p) :
    total f p=total f (p ∘ l)+total f (p ∘ r) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h g.succ,sample,compute h (g.succ.half dist_l),compute h (g.succ.half dist_r)]

theorem endpoints (h : Local f) (c : Continuous p)
    (e : ∀ s t u, f (p s) (p u)=f (p s) (p t)+f (p t) (p u)) :
    total f p=f (p 0) (p 1) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h g]
  clear c g
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [sample,ih (p:=p ∘ l) (fun s t u => e _ _ _),
       ih (p:=p ∘ r) (fun s t u => e _ _ _)]
    simp only [Function.comp_apply,left,right,middle]
    exact (e 0 (r 0) 1).symm

theorem const (h : Local f) (x : X) : total f (fun _ => x)=0 := by
  have d : dist x x < 1/2 := by simp
  have e := h x x x x d d d
  rw [endpoints h continuous_const (fun _ _ _ => e)]
  exact add_left_cancel (show f x x + f x x = f x x + 0 by rw [add_zero];exact e.symm)

#print axioms endpoints
end LabelledSquare.Dyadic
end
end FileDyadic

/- Perimeter.lean -/
section FilePerimeter
/- The square identity for an arbitrary continuous square.
   Sum simultaneously at one sufficiently fine depth on the four sides,
   then use exact cancellation in the four smaller squares. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Dyadic
variable {X : Type} [PseudoMetricSpace X] {A : Type} [AddCommGroup A]

def patch (F : I × I → X) (i j : I → I) := fun z : I × I => F (i z.1,j z.2)
def row (F : I × I → X) (t : I) := fun u => F (u,t)
def col (F : I × I → X) (t : I) := fun u => F (t,u)

variable {F : I × I → X} {n : ℕ} {f : X → X → A}

theorem Fine.patch (h : Fine F (n+1)) {i j : I → I}
    (hi : ∀ x y, dist (i x) (i y) = dist x y * (1/2))
    (hj : ∀ x y, dist (j x) (j y) = dist x y * (1/2)) :
    Fine (Dyadic.patch F i j) n := by
  intro x y d
  apply h
  rw [Prod.dist_eq] at d
  rw [Prod.dist_eq,hi,hj,pow_succ]
  exact max_le (mul_le_mul_of_nonneg_right (le_trans (le_max_left ..) d) (by norm_num))
    (mul_le_mul_of_nonneg_right (le_trans (le_max_right ..) d) (by norm_num))

theorem Fine.row (h : Fine F n) (t : I) : Fine (Dyadic.row F t) n := by
  intro x y d
  apply h
  simpa [Prod.dist_eq] using d

theorem Fine.col (h : Fine F n) (t : I) : Fine (Dyadic.col F t) n := by
  intro x y d
  apply h
  simpa [Prod.dist_eq] using d

theorem four {u v w x a b c d e k l m : A}
    (ll : a+u=e+v) (rl : b+c=u+w) (lu : v+x=k+l) (ru : w+d=x+m) :
    (a+b)+(c+d)=(e+k)+(l+m) := by
  calc
    _ = a+(b+c)+d := by abel
    _ = (a+u)+(w+d) := by rw [rl];abel
    _ = e+(v+x)+m := by rw [ll,ru];abel
    _ = _ := by rw [lu];abel

theorem perimeter (h : Local f) (g : Fine F n) :
    sample f (row F 0) n + sample f (col F 1) n =
      sample f (col F 0) n + sample f (row F 1) n := by
  induction n generalizing F with
  | zero =>
    have near (x y : I × I) : dist (F x) (F y)<1/2 :=
      g _ _ (by rw [pow_zero,Prod.dist_eq];exact max_le (diameter ..) (diameter ..))
    have e (x y z : I × I) := h (F (0,0)) (F x) (F y) (F z) (near _ _) (near _ _) (near _ _)
    exact (e (0,0) (1,0) (1,1)).symm.trans (e (0,0) (0,1) (1,1))
  | succ n ih =>
    have ll := ih (g.patch dist_l dist_l)
    have rl := ih (g.patch dist_r dist_l)
    have lu := ih (g.patch dist_l dist_r)
    have ru := ih (g.patch dist_r dist_r)
    have rp (i j : I → I) (t : I) : row (patch F i j) t = row F (j t) ∘ i := rfl
    have cp (i j : I → I) (t : I) : col (patch F i j) t = col F (i t) ∘ j := rfl
    simp only [rp,cp,left,right,middle] at ll rl lu ru
    exact four ll rl lu ru

theorem square (h : Local f) (c : Continuous F) :
    total f (row F 0) + total f (col F 1) =
    total f (col F 0) + total f (row F 1) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h (g.row 0),compute h (g.col 1),compute h (g.col 0),compute h (g.row 1)]
  exact perimeter h g

theorem join {x y z : X} (h : Local f) (p : Path x y) (q : Path y z) :
    total f (p.trans q) = total f p + total f q := by
  have a : (p.trans q) ∘ l=p := by
    funext t
    rw [Function.comp_apply,Path.trans_apply]
    split
    · apply congrArg p; apply Subtype.ext
      change 2*((t:ℝ)/2)=t;ring
    · rename_i g;exfalso;apply g
      change (t:ℝ)/2≤1/2;linarith [t.property.2]
  have b : (p.trans q) ∘ r=q := by
    funext t
    rw [Function.comp_apply,Path.trans_apply]
    split
    · rename_i g
      change ((t:ℝ)+1)/2 ≤ 1/2 at g
      have e : t=0 := Subtype.ext (show (t:ℝ)=0 by linarith [t.property.1])
      refine Eq.trans ?_ (show q t=y by rw [e,q.source]).symm
      refine Eq.trans ?_ p.target
      apply congrArg p; apply Subtype.ext
      change 2*(((t:ℝ)+1)/2)=1
      linarith [t.property.1]
    · apply congrArg q;apply Subtype.ext
      change 2*(((t:ℝ)+1)/2)-1=t;ring
  rw [split h (p.trans q).continuous,a,b]

#print axioms square
#print axioms join
end LabelledSquare.Dyadic
end
end FilePerimeter

/- SimplexTest.lean -/
section FileSimplexTest
/- A continuous singular 2-simplex has zero total around its
   boundary. We exhibit the parametrizing square in barycentric
   coordinates so the three orientations are explicit. -/

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular
open LabelledSquare.Dyadic

abbrev Δ₂ := StdSimplex ℝ (Fin 3)

def along (x y : Δ₂) (t : I) : Δ₂ :=
  convexCombPair (R:=ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

@[simp] theorem along_zero (x y : Δ₂) : along x y 0 = x := by simp [along]
@[simp] theorem along_one (x y : Δ₂) : along x y 1 = y := by simp [along]

theorem along_points (a b : Fin 3) (t : I) :
    along (.single a) (.single b) t = StdSimplex.duple a b
      (unitInterval.nonneg (unitInterval.symm t)) (unitInterval.nonneg t) (by simp) := by
  apply StdSimplex.ext
  simp [along]

def cone (z : I × I) : Δ₂ :=
  along (.single 0) (along (.single 1) (.single 2) z.2) z.1

theorem cone_continuous : Continuous cone := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,cone,along,unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

def edge (i : Fin 3) (t : I) : Δ₂ := StdSimplex.map i.succAbove (StdSimplex.homeomorphI.symm t)

theorem edge_eq (i : Fin 3) (t : I) :
    edge i t=along (StdSimplex.single (i.succAbove 0)) (StdSimplex.single (i.succAbove 1)) t := by
  rw [edge,along_points]
  exact StdSimplex.map_duple (unitInterval.nonneg (unitInterval.symm t))
    (unitInterval.nonneg t) (by simp) (0:Fin 2) 1 i.succAbove

theorem bottom (t : I) : cone (t,0) = edge 2 t := by
  rw [cone,along_zero,edge_eq];rfl

theorem top (t : I) : cone (t,1) = edge 1 t := by
  rw [cone,along_one,edge_eq];rfl

theorem side (t : I) : cone (1,t) = edge 0 t := by
  rw [cone,along_one,edge_eq];rfl

theorem point (t : I) : cone (0,t)=StdSimplex.single 0 := along_zero ..

variable {X A : Type} [PseudoMetricSpace X] [AddCommGroup A] {f : X → X → A}

theorem face_identity (h : Local f) (cell : C(Δ₂,X)) :
    total f (cell ∘ edge 2) + total f (cell ∘ edge 0) = total f (cell ∘ edge 1) := by
  have e := square h (cell.continuous.comp cone_continuous)
  have b : row (cell ∘ cone) 0 = cell ∘ edge 2 := funext fun t => congrArg cell (bottom t)
  have t : row (cell ∘ cone) 1 = cell ∘ edge 1 := funext fun t => congrArg cell (top t)
  have l : col (cell ∘ cone) 0 = fun _ => cell (StdSimplex.single 0) := funext fun t => congrArg cell (point t)
  have r : col (cell ∘ cone) 1 = cell ∘ edge 0 := funext fun t => congrArg cell (side t)
  rw [b,t,l,r,Dyadic.const h,zero_add] at e
  exact e

abbrev sx (X : Type) [TopologicalSpace X] := ss (TopCat.of X)

def curve (cell : sx X _⦋1⦌) : I → X :=
  fun t => (TopCat.of X).toSSetObjEquiv _ cell (StdSimplex.homeomorphI.symm t)

theorem curve_segment (p : C(I,X)) : curve (X:=X) (simplex (X:=TopCat.of X) p) = p := by
  funext t
  rw [curve,simplex,Equiv.apply_symm_apply]
  change p (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t))=p t
  rw [Homeomorph.apply_symm_apply]

theorem triangle_total (h : Local f) (cell : sx X _⦋2⦌) :
    total f (curve ((sx X).δ 2 cell)) + total f (curve ((sx X).δ 0 cell)) =
      total f (curve ((sx X).δ 1 cell)) :=
  face_identity h ((TopCat.of X).toSSetObjEquiv _ cell)

#print axioms triangle_total
end LabelledSquare.Singular
end
end FileSimplexTest

/- SingularValue.lean -/
section FileSingularValue
/- A homological pairing for the local rule. The target can be any
   abelian group. Establishing the singular boundary identity only
   requires the three edges of a genuine continuous 2-simplex. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular
open LabelledSquare.Dyadic
variable {X A : Type} [PseudoMetricSpace X] [AddCommGroup A] {f : X → X → A}

def evalOne (a : A) : R ⟶ AddCommGrpCat.of A := AddCommGrpCat.ofHom (zmultiplesHom A a)

theorem eval_one (a : A) : evalOne a (1:ℤ) = a := by
  change (zmultiplesHom A a) 1 = a
  rw [zmultiplesHom_apply,one_zsmul]

theorem eval_add (x y : A) : evalOne (x+y) = evalOne x + evalOne y := by
  apply AddCommGrpCat.ext
  intro k
  change (k:ℤ) • (x+y) = (k:ℤ) • x + (k:ℤ) • y
  rw [smul_add]

def cochain (f : X → X → A) : (K (TopCat.of X)).X 1 ⟶ AddCommGrpCat.of A :=
  Limits.Sigma.desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun c => evalOne (total f (curve c)))

theorem on_cell (f : X → X → A) (c : sx X _⦋1⦌) :
    (sx X).ιChainComplex c ≫ cochain f = evalOne (total f (curve c)) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun u => evalOne (total f (curve u))) c

theorem cocycle (h : Local f) : (K (TopCat.of X)).d 2 1 ≫ cochain f = 0 := by
  apply SSet.chainComplex_hom_ext
  intro c
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three]
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,on_cell,Limits.comp_zero]
  norm_num
  rw [← triangle_total h c,eval_add]
  abel

def pairing (h : Local f) :
    (integral 1).obj (TopCat.of X) ⟶ AddCommGrpCat.of A :=
  let L := K (TopCat.of X)
  L.homologyι 1 ≫ L.descOpcycles (cochain f) 2 (by simp) (cocycle h)

theorem evaluates (h : Local f) (p : C(I,X)) (e : p 0=p 1) :
    loopClass (X:=TopCat.of X) p e ≫ pairing h = evalOne (total f p) := by
  change loopClass (X:=TopCat.of X) p e ≫ ((K (TopCat.of X)).homologyι 1 ≫ _) = _
  rw [loop_rep_assoc,HomologicalComplex.p_descOpcycles]
  unfold segment
  exact (on_cell f (simplex (X:=TopCat.of X) p)).trans
    (congrArg (fun v => evalOne (total f v)) (curve_segment p))

theorem nontrivial (h : Local f) (p : C(I,X)) (e : p 0=p 1) (v : total f p ≠ 0) :
    loopClass (X:=TopCat.of X) p e ≠ 0 := by
  intro z
  apply v
  have g := evaluates h p e
  erw [z,Limits.zero_comp] at g
  exact (eval_one _).symm.trans (congrArg (fun u : R ⟶ AddCommGrpCat.of A => u (1:ℤ)) g.symm)

#print axioms nontrivial
end LabelledSquare.Singular
end
end FileSingularValue

/- OneStep.lean -/
section FileOneStep
/- Comparison on one actual slide. Every rounded sample on the
   segment is a corner of the carrier at the midpoint. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Measurement
open FourByFour FourByFour.Signal LabelledSquare.Motion LabelledSquare.Corners
open LabelledSquare.Dyadic

variable {n : ℕ} {p q : Sites n} {s t : FourByFour.Board} {a b : ℕ}

def increment (x y : DF n) : Value := Corners.link (nearest x) (nearest y)

theorem local_rule : Local (increment (n:=n)) :=
  fun _ _ _ _ x y z => triangle (near x) (near y) (near z)

theorem snap_mono : Monotone snapDigit := by
  intro x y e
  unfold snapDigit
  split_ifs <;> first | decide | linarith

theorem fixed_digit {k : ℕ} (e : k≤3) : snapDigit k = k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num [snapDigit]

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

theorem half_box {i j : ℕ} (hi : i≤3) (hj : j≤3) (l : i ≤ j + 1) (u : j ≤ i + 1) (r : I) :
    |(snapDigit (between i j r):ℝ) - between i j mid|<1 := by
  have le := snap_mono (le_between (min_le_left i j) (min_le_right i j) r)
  have ge := snap_mono (between_le (le_max_left i j) (le_max_right i j) r)
  rw [fixed_digit (min_le_of_left_le hi)] at le
  rw [fixed_digit (max_le hi hj)] at ge
  let m := snapDigit (between i j r)
  have l' : 2*m < i+j+2 := by unfold m;omega
  have u' : i+j < 2*m+2 := by unfold m;omega
  have e : 2*(m:ℝ) < (i:ℝ)+j+2 := by exact_mod_cast l'
  have g : (i:ℝ)+j < 2*(m:ℝ)+2 := by exact_mod_cast u'
  change |(m:ℝ) - ((1-1/2)*(i:ℝ)+(1/2)*(j:ℝ))|<1
  rw [abs_lt];constructor <;> linarith

def drift (e : Envelope p q) (r : I) : DF n :=
  ⟨straight p q r,e.grid (fun _ _ => r)⟩

theorem drift_cont (e : Envelope p q) : Continuous (drift e) :=
  (straight p q).continuous.subtype_mk _

theorem drift_start {e : Envelope p q} (h : OnBoard p s) : drift e 0=home h :=
  Subtype.ext (straight p q).source

theorem drift_end {e : Envelope p q} (h : OnBoard q t) : drift e 1=home h :=
  Subtype.ext (straight p q).target

theorem unit_change (adj : adjacent a b=true) (x : ℕ) (j : Fin 2) :
    digit x j ≤ digit (jump (a,b) x) j + 1 ∧ digit (jump (a,b) x) j ≤ digit x j + 1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  simp only [digit,jump,beq_iff_eq];split_ifs <;> omega

theorem in_cell (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) (r : I) :
    let e := h.edge adj hb
    At (drift e mid) (nearest (drift e r)) := by
  intro e d
  obtain ⟨i,j⟩ := d
  have c := unit_change adj (p i) j
  exact half_box (digit_le (e.lo i) j) (digit_le (e.hi i) j) c.1 c.2 r

theorem direction (adj : adjacent a b=true) : ∃ j : Fin 2,
    ∀ d : Fin 2, d≠j → digit a d=digit b d := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  by_cases e : a/4=b/4
  · exact ⟨0,fun d hd => by simp [digit,hd,e]⟩
  · refine ⟨1,fun d hd => ?_⟩
    rw [show d=0 by omega];simp [digit];omega

theorem one_axis (h : OnBoard p s) (adj : adjacent a b=true) {i : Fin n} (u : p i=a) :
    ∃ d : D n, Box.Off d (encoded p) (encoded (after p (a,b))) ∧
        one d (encoded p) (encoded (after p (a,b)))=[(a,b)] := by
  obtain ⟨j,eq⟩ := direction adj
  refine ⟨(i,j),?_,?_⟩
  · rintro ⟨k,d⟩ ne
    by_cases v : k=i
    · subst k
      have ds : d≠j := fun e => ne (by rw [e])
      simpa [encoded,after,jump,u] using eq d ds
    · have ns : p k ≠ a := u ▸ h.inj.ne v
      simp [encoded,after,jump,ns]
  · simp [one,num_encoded,after,jump,u]

theorem congr_fee {s' t' : FourByFour.Board} {u v : List Move}
    (e : s=s') (f : t=t') (g : u=v) (m : play s u=some t) (l : play s' v=some t') :
    fee m=fee l := by subst s';subst t';subst v;rfl

theorem step_total (h : OnBoard p s) (full : List.ofFn p=s)
    (adj : adjacent a b=true) (ha : a∈s) (hb : b∉s)
    (l' : play s [(a,b)]=some t) :
    total increment (drift (h.edge adj hb)) = fee l' := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show a∈List.ofFn p by rwa [full])
  obtain ⟨d,off,move⟩ := one_axis h adj hi
  let e := h.edge adj hb
  have sn : Corners.list (encoded p)=s := by rw [Corners.list,num_encoded,full]
  have en : Corners.list (encoded (after p (a,b)))=t := by
    rw [Corners.list,num_encoded,← Winding.play_traces l',← full,List.map_ofFn]
    rfl
  have b₀ : nearest (drift e 0)=encoded p := by rw [drift_start h,nearest_layout h]
  have b₁ : nearest (drift e 1)=encoded (after p (a,b)) := by
    rw [drift_end (h.next adj hb),nearest_layout (h.next adj hb)]
  have all := in_cell h adj hb
  have v₀ : At (drift e mid) (encoded p) := b₀ ▸ all 0
  have v₁ : At (drift e mid) (encoded (after p (a,b))) := b₁ ▸ all 1
  rw [Dyadic.endpoints local_rule (drift_cont e)
    (fun x y z => triangle (all x) (all y) (all z)),increment,b₀,b₁]
  have legal : play (Corners.list (encoded p)) (one d (encoded p) (encoded (after p (a,b)))) =
      some (Corners.list (encoded (after p (a,b)))) := by rw [sn,en,move];exact l'
  rw [single v₀ v₁ off legal]
  exact congr_fee sn en move legal l'

#print axioms step_total
end LabelledSquare.Measurement
end
end FileOneStep

/- Detected.lean -/
section FileDetected
/- Evaluate the singular cocycle on an arbitrary grid slide loop.
   In particular the 16-step witness has nonzero integral class
   in the actual space of labelled open unit squares. -/

noncomputable section
open scoped unitInterval
open CategoryTheory
namespace LabelledSquare.Measurement
open LabelledSquare.Motion LabelledSquare.Winding LabelledSquare.Dyadic
open FourByFour FourByFour.Signal
variable {n : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

def run (h : OnBoard p s) (e : play s w=some t) (u : I) : DF n :=
  ⟨motion p w u,stays h e u⟩

theorem cont_run (h : OnBoard p s) (e : play s w=some t) : Continuous (run h e) :=
  (motion p w).continuous.subtype_mk _

theorem trans_l {X : Type} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z)
    (u : I) : (a.trans b) (l u)=a u := by
  rw [Path.trans_apply]
  split
  · apply congrArg a; apply Subtype.ext
    change 2*((u:ℝ)/2)=u;ring
  · rename_i g;exfalso;apply g
    change (u:ℝ)/2≤1/2;linarith [u.property.2]

theorem trans_r {X : Type} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z)
    (u : I) : (a.trans b) (r u)=b u := by
  rw [Path.trans_apply]
  split
  · rename_i g
    change ((u:ℝ)+1)/2 ≤ 1/2 at g
    have e : u=0 := Subtype.ext (show (u:ℝ)=0 by linarith [u.property.1])
    refine Eq.trans ?_ (show b u=y by rw [e,b.source]).symm
    refine Eq.trans ?_ a.target
    apply congrArg a; apply Subtype.ext
    change 2*(((u:ℝ)+1)/2)=1
    linarith [u.property.1]
  · apply congrArg b;apply Subtype.ext
    change 2*(((u:ℝ)+1)/2)-1=u;ring

theorem walk_total (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some t) :
    total increment (run h e) = fee e := by
  induction w generalizing s p with
  | nil =>
    have eq : s=t := Option.some.inj e
    subst t
    exact (Dyadic.const local_rule (home h)).trans (fee_zero s).symm
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,ha,hb,k⟩ := legal_cons e
    have step : play s [(a,b)] = some (s.map (jump (a,b))) := by
      rw [play]
      simp [adj,ha,hb,play]
    have f : List.ofFn (after p (a,b))=s.map (jump (a,b)) := by
      rw [← full,List.map_ofFn];rfl
    have f₁ : run h e ∘ l = drift (h.edge adj hb) := by
      funext u
      apply Subtype.ext
      exact trans_l (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    have f₂ : run h e ∘ r = run (h.next adj hb) k := by
      funext u
      apply Subtype.ext
      exact trans_r (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    rw [Dyadic.split local_rule (cont_run h e),f₁,f₂,
      step_total h full adj ha hb step,ih (h.next adj hb) f k]
    exact (fee_add step k).symm

end LabelledSquare.Measurement

namespace LabelledSquare.Thirteen
open LabelledSquare.Measurement LabelledSquare.Singular LabelledSquare.Dyadic
open FourByFour FourByFour.Signal

theorem value_witness :
    total (increment (n:=13)) tilesLoop = measure (u:=path) legal_closed :=
  (walk_total board list_labels legal_closed).trans (home (u:=path) legal_closed)

theorem grid_nonzero : inGrid ≠ 0 := by
  apply Singular.nontrivial (X:=DF 13) local_rule
  exact fun e => Signal.detected (value_witness.symm.trans e)

theorem singular_nonzero : inSquares ≠ 0 := same_nonzero.mpr grid_nonzero

theorem not_mono : ¬ Mono ((integral 1).map (centres 13)) :=
  obstruction_of_nonzero grid_nonzero

theorem not_iso : ¬ IsIso ((integral 1).map (centres 13)) := by
  intro h
  exact not_mono (by infer_instance)

#print axioms walk_total
#print axioms value_witness
#print axioms singular_nonzero
#print axioms not_iso
end LabelledSquare.Thirteen
end
end FileDetected

/- Thirteen.lean -/
section FileThirteen
/- Public statement using the literal disjoint open squares and ordered
   complex centres. The coefficient group of the singular functor is ℤ. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Statement

/-- Configurations are indexed by labels. The lower corner is recorded
    for each open unit square in the fixed closed box [0,4]². -/
abbrev Squares (n : ℕ) := {p : Board n // Tiles p}
abbrev Points (n : ℕ) := {v : Fin n → ℂ // Function.Injective v}

def encode (p : Point) : ℂ := ⟨p 0,p 1⟩

theorem enc_injective : Function.Injective encode := by
  intro p q h
  funext d
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem encode_continuous : Continuous encode := by
  have e : encode = fun p : Point => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I ..
  rw [e]
  fun_prop

def toPoints (n : ℕ) : TopCat.of (Plane n) ⟶ TopCat.of (Points n) :=
  TopCat.ofHom
    ⟨fun p => ⟨encode ∘ p.val,enc_injective.comp p.property⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact encode_continuous.comp
        (continuous_pi_iff.mp (continuous_subtypeVal (p:=fun v : Board n => Function.Injective v)) i)⟩

def toSpace (n : ℕ) : TopCat.of (Squares n) ⟶ TopCat.of (SF n) :=
  TopCat.ofHom ⟨fun p => ⟨p.val,(actual _).mp p.property⟩, continuous_subtypeVal.subtype_mk _⟩
def toSquares (n : ℕ) : TopCat.of (SF n) ⟶ TopCat.of (Squares n) :=
  TopCat.ofHom ⟨fun p => ⟨p.val,(actual _).mpr p.property⟩, continuous_subtypeVal.subtype_mk _⟩

@[simp] theorem roundtrip (n : ℕ) : toSquares n ≫ toSpace n = 𝟙 _ := rfl

def takeCentres (n : ℕ) : TopCat.of (Squares n) ⟶ TopCat.of (Points n) :=
  toSpace n ≫ centres n ≫ toPoints n

theorem formula (n : ℕ) (p : Squares n) (i : Fin n) :
    (takeCentres n p).val i = Complex.mk (p.val i 0 + 1/2) (p.val i 1 + 1/2) :=
  rfl

/-- The generator sent once around the explicit sixteen-slide loop. -/
def obstruction : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) :=
  Thirteen.inSquares ≫ (integral 1).map (toSquares 13)

theorem nonzero : obstruction ≠ 0 := by
  intro e
  apply Thirteen.singular_nonzero
  have g := congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) e
  change obstruction ≫ _ = 0 ≫ _ at g
  rw [obstruction,Category.assoc,← Functor.map_comp,roundtrip,(integral 1).map_id,
    Category.comp_id,Limits.zero_comp] at g
  exact g

theorem vanishes : obstruction ≫ (integral 1).map (takeCentres 13) = 0 := by
  rw [obstruction,Category.assoc,← Functor.map_comp,takeCentres,
    ← Category.assoc,roundtrip,Category.id_comp,Functor.map_comp,← Category.assoc,
    Thirteen.project_cycle,Limits.zero_comp]

theorem genuine_kernel :
    ∃ c : (integral 1).obj (TopCat.of (Squares 13)), c≠0 ∧
      (integral 1).map (takeCentres 13) c=0 := by
  refine ⟨obstruction (1:ℤ),?_,?_⟩
  · intro e
    apply nonzero
    apply AddCommGrpCat.ext
    intro z
    change ℤ at z
    change obstruction.hom (z:ℤ)=0
    change obstruction.hom (1:ℤ)=0 at e
    calc
      _ = obstruction.hom ((z:ℤ) • (1:ℤ)) := by simp
      _ = 0 := by rw [map_zsmul,e,smul_zero]
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Points 13)) =>
      u (1:ℤ)) vanishes

theorem negative_thirteen :
    ¬ Function.Injective ((integral 1).map (takeCentres 13)) ∧
    ¬ IsIso ((integral 1).map (takeCentres 13)) := by
  obtain ⟨c,ne,e⟩ := genuine_kernel
  constructor
  · intro h
    exact ne (h (e.trans (map_zero ((integral 1).map (takeCentres 13)).hom).symm))
  · intro h
    apply nonzero
    apply (cancel_mono ((integral 1).map (takeCentres 13))).mp
    rw [vanishes,Limits.zero_comp]

#print axioms genuine_kernel
#print axioms negative_thirteen
end LabelledSquare.Statement
end
end FileThirteen
