/- Direct comparison with the discrete hard-square complex.
   Grid model for the comparison in Comparison.lean.
   Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

   The final theorem is about the map induced by taking the centres.
   Comparison.lean connects the grid relations to singular boundaries.
   Disclosure. OpenAI GPT-6.3 Astra was the main AI contributor. Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) assisted with review and auditing. -/
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Abelian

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
