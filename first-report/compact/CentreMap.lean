import IntegralClassification
import Mathlib.RingTheory.Noetherian.Orzech

/- Characters.lean -/
section FileCharacters
/- A scalar with zero triangle defect descends to actual first
   singular homology. No regularity of the scalar on path space
   is required. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Character
open Singular Chain
variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

def cocycle (F : C(I,X) → A) : Prop :=
  ∀ c : C(Δ₂,X), F (edgeMap c 2)+F (edgeMap c 0)=F (edgeMap c 1)

def interval (c : sx X _⦋1⦌) : C(I,X) :=
  ((TopCat.of X).toSSetObjEquiv _ c).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩

def edgeValue (F : C(I,X) → A) : (K (TopCat.of X)).X 1 ⟶ AddCommGrpCat.of A :=
  Limits.Sigma.desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun c => evalOne (F (interval c)))

theorem onCell (F : C(I,X) → A) (c : sx X _⦋1⦌) :
    (sx X).ιChainComplex c ≫ edgeValue F = evalOne (F (interval c)) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun u => evalOne (F (interval u))) c

variable {F : C(I,X) → A}

theorem boundary_zero (h : cocycle F) : (K (TopCat.of X)).d 2 1 ≫ edgeValue F = 0 := by
  apply SSet.chainComplex_hom_ext
  intro c
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three]
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,onCell,Limits.comp_zero]
  norm_num
  have e : F (interval ((sx X).δ 2 c)) + F (interval ((sx X).δ 0 c)) =
      F (interval ((sx X).δ 1 c)) :=
    h ((TopCat.of X).toSSetObjEquiv _ c)
  rw [← e,eval_add];abel

def onQuotient (h : cocycle F) : (K (TopCat.of X)).opcycles 1 ⟶ AddCommGrpCat.of A :=
  (K (TopCat.of X)).descOpcycles (edgeValue F) 2 (by simp) (boundary_zero h)

def onH (h : cocycle F) : (integral 1).obj (TopCat.of X) ⟶ AddCommGrpCat.of A :=
  (K (TopCat.of X)).homologyι 1 ≫ onQuotient h

theorem projects (h : cocycle F) (p : C(I,X)) :
    Chain.val p ≫ onQuotient h = evalOne (F p) := by
  rw [Chain.val,onQuotient,Category.assoc,HomologicalComplex.p_descOpcycles]
  have e : interval (X:=X) (simplex (X:=TopCat.of X) p)=p := by
    apply ContinuousMap.ext;intro t
    rw [interval,simplex,Equiv.apply_symm_apply]
    change p (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t))=p t
    rw [Homeomorph.apply_symm_apply]
  unfold Singular.segment
  rw [onCell,e]

theorem evaluates (h : cocycle F) (p : C(I,X)) (e : p 0=p 1) :
    loopClass (X:=TopCat.of X) p e ≫ onH h = evalOne (F p) := by
  change loopClass (X:=TopCat.of X) p e ≫ ((K (TopCat.of X)).homologyι 1 ≫ _) = _
  rw [loop_rep_assoc]
  exact (Category.assoc _ _ _).symm.trans (projects h p)

#print axioms evaluates
end LabelledSquare.Character
end
end FileCharacters

/- PlaneAngles.lean -/
section FilePlaneAngles
/- Winding integrals as singular one-cocycles. A chart value is
   subtracted at the endpoints of each path, so the value is an
   integer on every path, not only on a closed one. -/

noncomputable section
open scoped unitInterval Real
open Convexity
namespace LabelledSquare.Angles
open LabelledSquare.Winding LabelledSquare.Singular LabelledSquare.Chain

theorem agree {a b c d : ℂ} {p : Path a b} {q : Path c d} (h : ∀ t, p t=q t) (k : ℤ) :
    Lift p k ↔ Lift q k := by
  have a' : a=c := p.source.symm.trans ((h 0).trans q.source)
  have b' : b=d := p.target.symm.trans ((h 1).trans q.target)
  subst c; subst d
  have e : p=q := Path.ext (funext h)
  rw [e]

def focus {a b : ℂ} (p : Path a b) (h : ∀ t, p t≠0) : C(I,Real.Angle) where
  toFun t := ((p t).arg : Real.Angle)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg_coe_angle (h t)).comp p.continuous.continuousAt

theorem exists_lift {a b : ℂ} (p : Path a b) (h : ∀ t, p t≠0) :
    ∃ k : ℤ, Lift p k := by
  have l : focus p h 0 = (phase a : Real.Angle) := by
    change ((p 0).arg : Real.Angle)=_
    simpa only [p.source] using (phase_mod (h 0)).symm
  let z := cover.liftPath (focus p h) (phase a) l
  have start : z 0 = phase a := cover.liftPath_zero ..
  have proj (t : I) : (z t : Real.Angle) = ((p t).arg : Real.Angle) :=
    congrFun (cover.liftPath_lifts (focus p h) (phase a) l) t
  have e : ((z 1 - phase b : ℝ) : Real.Angle)=0 := by
    rw [Real.Angle.coe_sub,proj 1,← phase_mod (h 1),p.target,sub_self]
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp e
  have fin : z 1=phase b + period k := by unfold period;rw [hk];abel
  exact ⟨k,⟨z,start,fin⟩,fun t => ⟨h t,proj t⟩⟩

def sidePath (i j : Fin 3) : Path (StdSimplex.single i : Δ₂) (StdSimplex.single j) where
  toFun := along _ _
  continuous_toFun := StdSimplex.continuous_convexCombPair _ _
  source' := along_zero _ _
  target' := along_one _ _

theorem ident (x : Δ₂) (s : I) : along x x s=x := by
  unfold along
  simp

theorem interpolate {a b : Δ₂} (p q : Path a b) :
    Continuous (fun z : I × I => along (p z.2) (q z.2) z.1) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,along,unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have wp := (StdSimplex.continuous_weights_apply ℝ i).comp (p.continuous.comp
    (continuous_snd (X:=I)))
  have wq := (StdSimplex.continuous_weights_apply ℝ i).comp (q.continuous.comp
    (continuous_snd (X:=I)))
  have f : Continuous (fun z : I × I => (z.1:ℝ)) := continuous_subtypeVal.comp continuous_fst
  exact ((continuous_const.sub f).mul wp).add (f.mul wq)

theorem same_ends {a b : Δ₂} (p q : Path a b) (F : C(Δ₂,ℂ)) (nz : ∀ t, F t≠0)
    {k m : ℤ} (hp : Lift (p.map F.continuous) k) (hq : Lift (q.map F.continuous) m) :
    k=m := by
  apply invariant hp hq
  refine ⟨{
    toFun := fun z => ((F (along (p z.2) (q z.2) z.1)).arg : Real.Angle)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (Complex.continuousAt_arg_coe_angle (nz (along (p z.2) (q z.2) z.1))).comp
      (x:=z) (f:=fun v : I × I => F (along (p v.2) (q v.2) v.1))
      (F.continuous.comp (interpolate p q)).continuousAt
  · intro t;dsimp only; rw [along_zero];rfl
  · intro t;dsimp only; rw [along_one];rfl
  · intro s t ht
    change ((F (along (p t) (q t) s)).arg : Real.Angle)=((F (p t)).arg : Real.Angle)
    rcases ht with h|h
    · have e : t=0 := h;rw [e,p.source,q.source,ident]
    · have e : t=1 := h;rw [e,p.target,q.target,ident]

variable {X : Type} [TopologicalSpace X]

structure Sensor (X : Type) [TopologicalSpace X] where
  f : C(X,ℂ)
  nz : ∀ x, f x≠0

namespace Sensor
variable (d : Sensor X)

def image (p : C(I,X)) : Path (d.f (p 0)) (d.f (p 1)) :=
  ⟨d.f.comp p,rfl,rfl⟩
def num (p : C(I,X)) := (exists_lift (d.image p) (fun t => d.nz (p t))).choose

theorem records (p : C(I,X)) : Lift (d.image p) (d.num p) :=
  (exists_lift (d.image p) (fun t => d.nz (p t))).choose_spec

theorem additive : Character.cocycle d.num := by
  intro c
  let F := d.f.comp c
  have h (k : Fin 3) : Lift
      ((sidePath (k.succAbove 0) (k.succAbove 1)).map F.continuous)
      (d.num (edgeMap c k)) := by
    refine (agree (p:=d.image (edgeMap c k)) (fun t => ?_) _).mp (d.records _)
    change d.f (c (edge k t)) = F (along _ _ t)
    rw [edge_eq];rfl
  have lo : Lift ((sidePath 0 1).map F.continuous) (d.num (edgeMap c 2)) := h 2
  have hi : Lift ((sidePath 1 2).map F.continuous) (d.num (edgeMap c 0)) := h 0
  have diag : Lift ((sidePath 0 2).map F.continuous) (d.num (edgeMap c 1)) := h 1
  have a := lo.trans hi
  rw [← Path.map_trans] at a
  exact same_ends _ _ F (fun t => d.nz (c t)) a diag

end Sensor

#print axioms Sensor.additive
end LabelledSquare.Angles
end
end FilePlaneAngles

/- ProjectLoop.lean -/
section FileProjectLoop
/- Pairwise direction characters on the full configuration space
   of ordered points in the complex plane. Their pullbacks to square
   motions are the original signed ray counts. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Singular Reading Realize
open LabelledSquare.Motion LabelledSquare.Angles

abbrev PointH (n : ℕ) := (integral 1).obj (TopCat.of (Points n))
def centreH (n : ℕ) : SquareH n →+ PointH n := ((integral 1).map (takeCentres n)).hom

variable {n : ℕ} {i j : Fin n}

def difference (e : i≠j) : Sensor (Points n) where
  f := ⟨fun p => p.val i - p.val j,by
    have h : Continuous (fun p : Points n => p.val) := continuous_subtypeVal
    exact (continuous_pi_iff.mp h i).sub (continuous_pi_iff.mp h j)⟩
  nz p := sub_ne_zero.mpr (p.property.ne e)

def winding (e : i≠j) : PointH n →+ ℤ :=
  (Character.onH (difference e).additive).hom

def intoSquares (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (Squares n) :=
  inc n ≫ toSquares n
def intoPoints (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (Points n) :=
  intoSquares n ≫ takeCentres n

variable (o : Origin n) (hn : Allowed n) {w : List Move}

def liftClass (e : play o.home w=some o.home) : R ⟶ SquareH n :=
  classOf o e ≫ (integral 1).map (intoSquares n)

theorem back (e : play o.home w=some o.home) :
    (toValues o hn).symm ⟨o.box e⟩ = liftClass o e (1:ℤ) := by
  rw [liftClass,intoSquares,(integral 1).map_comp]
  rfl

include hn in
theorem rep (x : SquareH n) :
    ∃ w : List Move, ∃ e : play o.home w=some o.home, x = liftClass o e (1:ℤ) := by
  have a (t : Values o) : ∃ w : List Move, ∃ e : play o.home w=some o.home, t=⟨o.box e⟩ := by
    obtain ⟨t⟩ := t
    refine Quotient.inductionOn t ?_
    intro p;exact ⟨p.val,p.property,rfl⟩
  obtain ⟨w,e,h⟩ := a (toValues o hn x)
  exact ⟨w,e,((toValues o hn).symm_apply_apply x).symm.trans
    ((congrArg (toValues o hn).symm h).trans (back o hn e))⟩

theorem code_of_loop (e : play o.home w=some o.home) :
    toValues o hn (liftClass o e (1:ℤ)) = (⟨o.box e⟩ : Values o) := by
  rw [← back o hn e,AddEquiv.apply_symm_apply]

def projected (e : play o.home w=some o.home) : C(I,Points n) :=
  (intoPoints n).hom.comp (gridLoop (onBoard o.good o.size) e).toContinuousMap

theorem projection_count (e : play o.home w=some o.home) (ne : i≠j) :
    (difference ne).num (projected o e) =
      turns (seats o.home o.size i) (seats o.home o.size j) w := by
  let h := onBoard o.good o.size
  have g (r : I) :
      (difference ne).image (projected o e) r = Winding.loop e (h.mem i) (h.mem j) r := by
    exact relative_loop h e i j r
  exact Winding.unique ((agree g _).mp ((difference ne).records _))
    (Winding.closed_lift e (h.mem i) (h.mem j) (h.inj.ne ne))

theorem winding_loop (e : play o.home w=some o.home) (ne : i≠j) :
    winding ne (centreH n (liftClass o e (1:ℤ))) =
      turns (seats o.home o.size i) (seats o.home o.size j) w := by
  let γ := gridLoop (onBoard o.good o.size) e
  have h := γ.source.trans γ.target.symm
  have eval : (liftClass o e ≫ (integral 1).map (takeCentres n)) ≫
      Character.onH (difference ne).additive =
      evalOne ((difference ne).num (projected o e)) := by
    rw [liftClass,Category.assoc (classOf o e),← Functor.map_comp]
    change (classOf o e ≫ (integral 1).map (intoPoints n)) ≫ _ = _
    have g := push_loop (X:=gr n) γ.toContinuousMap h (intoPoints n)
    change (classOf o e ≫ _) = loopClass (X:=TopCat.of (Points n)) (projected o e) _ at g
    exact (congrArg (fun u : R ⟶ PointH n =>
      u ≫ Character.onH (difference ne).additive) g).trans
        (Character.evaluates (difference ne).additive (projected o e) _)
  have t := congrArg (fun u : R ⟶ R => u (1:ℤ)) eval
  exact t.trans ((eval_one _).trans (projection_count o e ne))

#print axioms winding_loop
end LabelledSquare.Projection
end
end FileProjectLoop

/- Recover.lean -/
section FileRecover
/- Recover every free coordinate of the square-space groups by
   continuous winding of the actual projected centres. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Reading

variable {n : ℕ} (o : Origin n)

def label (r : ℕ) (l : 1≤r) (h : r≤n) : Fin n :=
  let v := FourByFour.Motion.covers o.good r l (h.trans_eq o.size.symm)
  let g : v.choose ∈ List.ofFn (seats o.home o.size) := by
    rw [seats_list]
    exact v.choose_spec.1
  (List.mem_ofFn.mp g).choose

theorem selected (r : ℕ) (l : 1≤r) (h : r≤n) :
    FourByFour.Motion.rank o.home (seats o.home o.size (label o r l h))=r := by
  let v := FourByFour.Motion.covers o.good r l (h.trans_eq o.size.symm)
  have g : v.choose ∈ List.ofFn (seats o.home o.size) := by
    rw [seats_list]
    exact v.choose_spec.1
  exact (congrArg (FourByFour.Motion.rank o.home) (List.mem_ofFn.mp g).choose_spec).trans
    v.choose_spec.2

theorem distinct {i j : ℕ} (l : 1 ≤ i) (h : i < j) (u : j≤n) :
    label o i l (h.le.trans u) ≠ label o j (l.trans h.le) u := by
  intro e
  have v := selected o i l (h.le.trans u)
  rw [e,selected] at v
  exact h.ne v.symm

def read12 (o : Origin 12) : PointH 12 →+ (Strip.Pair → ℤ) :=
  AddMonoidHom.mk' (fun a k => winding (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (winding (distinct o k.lo k.lt k.hi)) x y)

def read13 (o : Origin 13) : PointH 13 →+ (Pair13 → ℤ) :=
  AddMonoidHom.mk' (fun a k => winding (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (winding (distinct o k.lo k.lt k.hi)) x y)

theorem recover12 (o : Origin 12) (x : SquareH 12) :
    read12 o (centreH 12 x) = twelve o x := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.dozen x
  change read12 o _=coordinates12 o (toValues o Cells.dozen _)
  rw [code_of_loop]
  funext k
  have h := onBoard o.good o.size
  exact (winding_loop o e (distinct o k.lo k.lt k.hi)).trans
    (o.count12 e _ (h.mem _) _ (h.mem _) k (selected o _ _ _) (selected o _ _ _))

theorem recover13 (o : Origin 13) (x : SquareH 13) :
    read13 o (centreH 13 x) = (thirteen o x).1 := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.extra x
  change read13 o _=(coordinates13 o (toValues o Cells.extra _)).1
  rw [code_of_loop]
  funext k
  have h := onBoard o.good o.size
  exact (winding_loop o e (distinct o k.lo k.lt k.hi)).trans
    ((o.count13 e).2 _ (h.mem _) _ (h.mem _) k (selected o _ _ _) (selected o _ _ _))

theorem mono12 : Function.Injective (centreH 12) := by
  let o := Cells.vertex Cells.dozen
  intro x y h
  exact (twelve o).injective (by rw [← recover12,← recover12,h])

theorem onto12 (o : Origin 12) : Function.Surjective (read12 o) := by
  intro t
  exact ⟨centreH 12 ((twelve o).symm t),by rw [recover12,AddEquiv.apply_symm_apply]⟩

theorem onto13 (o : Origin 13) : Function.Surjective (read13 o) := by
  intro t
  exact ⟨centreH 13 ((thirteen o).symm (t,0)),by rw [recover13,AddEquiv.apply_symm_apply]⟩

/-- Even without a calculation of the target group, the actual kernel
    for thirteen labels has exactly two elements. -/
theorem kernel13 :
    ∃ τ : SquareH 13, τ≠0 ∧ τ+τ=0 ∧ ∀ x, centreH 13 x=0 ↔ x=0 ∨ x=τ := by
  obtain ⟨τ,ne,d,hτ⟩ := Statement.order_two_kernel
  let o := Cells.vertex Cells.extra
  let e := thirteen o
  have g (x : SquareH 13) (h : centreH 13 x=0) : (e x).1=0 :=
    (recover13 o x).symm.trans ((congrArg (read13 o) h).trans (map_zero _))
  have nz (x : SquareH 13) (h : centreH 13 x=0) (n : x≠0) : (e x).2=1 := by
    have p : ∀ t : ZMod 2, t=0 ∨ t=1 := by decide +kernel
    exact (p _).resolve_left (fun z => n (e.injective ((Prod.ext (g x h) z).trans (map_zero e).symm)))
  refine ⟨τ,ne,d,fun x => ⟨fun h => ?_,?_⟩⟩
  · by_cases n : x=0
    · exact Or.inl n
    right
    apply e.injective
    exact Prod.ext ((g x h).trans (g τ hτ).symm) ((nz x h n).trans (nz τ hτ ne).symm)
  · rintro (rfl|rfl)
    · exact map_zero _
    · exact hτ

#print axioms recover12
#print axioms recover13
#print axioms mono12
#print axioms kernel13
end LabelledSquare.Projection
end
end FileRecover

/- Sectors.lean -/
section FileSectors
/- Each collision diagonal has four convex sectors. On a vertical tie
   the two horizontal sectors both use increasing label height. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
abbrev Frame (n : ℕ) := Fin n → ℂ

def mix (u v : ℝ) (t : I) := (1-(t:ℝ))*u+(t:ℝ)*v
def line (p q : Frame n) (t : I) : Frame n := fun k =>
  ⟨mix (p k).re (q k).re t,mix (p k).im (q k).im t⟩

variable {p q r : Frame n} {i j : Fin n}

@[simp] theorem left (p q : Frame n) : line p q 0=p := by
  funext k; apply Complex.ext <;> simp [line,mix]
@[simp] theorem right (p q : Frame n) : line p q 1=q := by
  funext k; apply Complex.ext <;> simp [line,mix]
@[simp] theorem still (p : Frame n) (t : I) : line p p t=p := by
  funext k; apply Complex.ext <;> simp only [line,mix] <;> ring

theorem line_cont {X : Type} [TopologicalSpace X] {a b : X → Frame n} {t : X → I}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun u => line (a u) (b u) (t u)) := by
  apply continuous_pi
  intro i
  simp only [line,Complex.mk_eq_add_mul_I,mix]
  fun_prop

theorem mix_lt {a b c d : ℝ} (ha : a < b) (hc : c < d) (t : I) :
    mix a c t < mix b d t := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|e
  · simp [← e,ha]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le
      (sub_nonneg.mpr t.property.2)) (mul_lt_mul_of_pos_left hc e)

def prefer (a b u v : ℝ) := a < b ∨ a=b ∧ u<v

theorem prefer_mix {a b c d u v w z : ℝ} (h : prefer a b u v) (h' : prefer c d w z)
    (t : I) : prefer (mix a c t) (mix b d t) (mix u w t) (mix v z t) := by
  rcases t.property.1.eq_or_lt with e|e
  · simpa [mix,← e] using h
  rcases t.property.2.eq_or_lt with f|f
  · simpa [mix,f] using h'
  rcases h with h|⟨rfl,h⟩ <;> rcases h' with k|⟨rfl,k⟩
  · exact Or.inl (mix_lt h k t)
  · exact Or.inl (add_lt_add_left (mul_lt_mul_of_pos_left h (sub_pos.mpr f)) _)
  · exact Or.inl (add_lt_add_right (mul_lt_mul_of_pos_left k e) _)
  · exact Or.inr ⟨rfl,mix_lt h k t⟩

inductive Dir | east | west | north | south
open Dir

def ok (d : Dir) (p : Frame n) (i j : Fin n) : Prop :=
  match d with
  | east => prefer (p i).re (p j).re (p i).im (p j).im
  | west => prefer (p j).re (p i).re (p i).im (p j).im
  | north => (p i).im < (p j).im
  | south => (p j).im < (p i).im

theorem ok.mix {d : Dir} (x : ok d p i j) (y : ok d q i j) (t : I) :
    ok d (line p q t) i j := by
  cases d
  · exact prefer_mix x y t
  · exact prefer_mix x y t
  · exact mix_lt x y t
  · exact mix_lt x y t

theorem ok.different {d : Dir} (x : ok d p i j) : p i≠p j := by
  intro e
  cases d <;> simp [ok,prefer,e] at x

theorem no_collision (h : ∀ i j, i<j → ∃ d, ok d p i j) : Function.Injective p := by
  intro a b eq
  rcases lt_trichotomy a b with t|t|t
  · obtain ⟨d,g⟩ := h a b t
    exact (g.different eq).elim
  · exact t
  · obtain ⟨d,g⟩ := h b a t
    exact (g.different eq.symm).elim

def inside (p q r : Frame n) (i j : Fin n) :=
  ∃ d, ok d p i j ∧ ok d q i j ∧ ok d r i j

def triangleOK (p q r : Frame n) := ∀ i j, i<j → inside p q r i j

theorem across (h : triangleOK p q r) (s t : I) :
    Function.Injective (line p (line q r s) t) := by
  apply no_collision
  intro i j lo
  obtain ⟨d,a,b,c⟩ := h i j lo
  exact ⟨d,a.mix (b.mix c s) t⟩

#print axioms across

end LabelledSquare.Crossing
end
end FileSectors

/- PlaneFan.lean -/
section FilePlaneFan
/- Polygonal chains in the complement of all collision diagonals.
   The fallback in edge is never used on any geometric edge. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

abbrev Group (n : ℕ) := Chain.Target (Points n)
def Good (p q : Frame n) := ∀ t, Function.Injective (line p q t)
def straight (p q : Frame n) (h : Good p q) : C(I,Points n) :=
  ⟨fun t => ⟨line p q t,h t⟩,
    (line_cont continuous_const continuous_const continuous_id).subtype_mk _⟩

open scoped Classical in
def edge (p q : Frame n) : Group n :=
  if h : Good p q then Chain.val (straight p q h) else 0

theorem valid (h : Good p q) : edge p q=Chain.val (straight p q h) := by
  simp only [edge,dite_eq_left h]

theorem eq_edge (c : C(I,Points n)) (h : ∀ t, (c t).val=line p q t) :
    Chain.val c=edge p q := by
  have d : Good p q := fun t => by rw [← h];exact (c t).property
  rw [valid d]
  exact congrArg _ (ContinuousMap.ext fun t => Subtype.ext (h t) : c=straight p q d)

theorem fan (p : Frame n) (γ : C(I,Points n)) (g : ∀ s, Good p (γ s).val) :
    edge p (γ 1).val=edge p (γ 0).val+Chain.val γ := by
  let F : C(I × I,Points n) :=
    ⟨fun u => ⟨line p (γ u.1).val u.2,g _ _⟩,
      (line_cont continuous_const (continuous_subtypeVal.comp
        (γ.continuous.comp continuous_fst)) continuous_snd).subtype_mk _⟩
  let d : Points n := ⟨p,by simpa using g 0 0⟩
  have a := Chain.square F
  have b : (⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,Points n)) = ContinuousMap.const _ d :=
    ContinuousMap.ext fun t => Subtype.ext (left ..)
  have t : (⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,Points n)) = γ := ContinuousMap.ext fun t => Subtype.ext (right ..)
  have u : Chain.val ⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
      edge p (γ 0).val := eq_edge _ (fun _ => rfl)
  have v : Chain.val ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
      edge p (γ 1).val := eq_edge _ (fun _ => rfl)
  rw [b,t,u,v,Chain.constant,zero_add] at a
  exact a

theorem same (h : Function.Injective p) : edge p p=0 := by
  let x : Points n := ⟨p,h⟩
  rw [← eq_edge (ContinuousMap.const _ x) (p:=p) (q:=p) (fun t => (still p t).symm)]
  exact Chain.constant x

theorem flat (h : triangleOK p q r) : edge p r=edge p q+edge q r := by
  have ok' : Good q r := fun t => by simpa using across h t 1
  have e := fan p (straight q r ok') (across h)
  change edge p (line q r 1) = edge p (line q r 0) + _ at e
  rw [left,right,← valid ok'] at e
  exact e

def base (n : ℕ) : Frame n := fun i => ⟨0,i.val⟩
def turn (p q r : Frame n) : Group n := edge p q+edge q r-edge p r
def excess (p q : Frame n) : Group n := turn (base n) p q

theorem split (h : triangleOK p q r) : excess p r=excess p q+excess q r := by
  unfold excess turn
  rw [flat h]
  abel

theorem vanishes (h : triangleOK (base n) p q) : excess p q=0 :=
  sub_eq_zero.mpr (flat h).symm

theorem rotateBase {b : Frame n} (hp : triangleOK (base n) b p)
    (hq : triangleOK (base n) b q) : excess p q=turn b p q := by
  unfold excess turn
  rw [flat hp,flat hq];abel

def Wall (a b c d : Frame n) := triangleOK a b d ∧ triangleOK a c d

theorem prism {p' q' r' : Frame n}
    (h : Wall p q p' q') (k : Wall q r q' r') (l : Wall p r p' r') :
    turn p q r = turn p' q' r' := by
  have aux (a b c d : Frame n) (v : Wall a b c d) :
      edge a b = edge a c + edge c d - edge b d :=
    eq_sub_of_add_eq ((flat v.1).symm.trans (flat v.2))
  unfold turn
  rw [aux _ _ _ _ h,aux _ _ _ _ k,aux _ _ _ _ l]
  abel

#print axioms flat
#print axioms prism

end LabelledSquare.Crossing
end
end FilePlaneFan

/- OrderChambers.lean -/
section FileOrderChambers
/- Directions on an overlap. Only one diagonal is exceptional
   when the horizontal order changes by an adjacent interchange. -/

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
end
end FileOrderChambers

/- Meridian.lean -/
section FileMeridian
/- Transport across a single wall. Push the other labels upright,
   then move horizontal coordinates to a universal triangle. -/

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
end
end FileMeridian

/- SingleCrossing.lean -/
section FileSingleCrossing
/- A bad crossing contributes its meridian. A good crossing
   contracts through the common vertical configuration. -/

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
end
end FileSingleCrossing

/- Flip.lean -/
section FileFlip
/- Choose an inverted pair of least horizontal gap, and interchange
   its two abscissae. Ties in the choice of pair need no genericity. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}


def inv (p q : Frame n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => (p z.1).re < (p z.2).re ∧ (q z.2).re < (q z.1).re

theorem inversion : (i,j)∈inv p q ↔
    (p i).re < (p j).re ∧ (q j).re < (q i).re := by
  simp [inv]

structure Adj (p q : Frame n) (i j : Fin n) : Prop where
  before : (p i).re < (p j).re
  after : (q j).re < (q i).re
  gap : ∀ k, (p i).re < (p k).re → (p k).re < (p j).re → False

theorem pick (hq : Reg q) (h : (inv p q).Nonempty) : ∃ i j, Adj p q i j := by
  obtain ⟨⟨a,b⟩,e,d⟩ := Finset.exists_min_image (inv p q)
    (fun z => (p z.2).re - (p z.1).re) h
  obtain ⟨x,y⟩ := inversion.mp e
  refine ⟨a,b,x,y,?_⟩
  intro k f g
  have ak : a≠k := fun z => f.ne (by rw [z])
  rcases lt_or_gt_of_ne (hq.ne ak) with v|v
  · have u := d (k,b) (inversion.mpr ⟨g,y.trans v⟩)
    dsimp only at u
    linarith
  · have u := d (a,k) (inversion.mpr ⟨f,v⟩)
    dsimp only at u
    linarith

def move (p : Frame n) (i j : Fin n) : Frame n := fun a =>
  ⟨(p (Equiv.swap i j a)).re,(p a).im⟩

theorem Reg.moveReg (h : Reg p) (i j : Fin n) : Reg (move p i j) :=
  h.comp (Equiv.swap i j).injective

theorem Adj.neq (s : Adj p q i j) : i ≠ j :=
  fun e => s.before.ne (by rw [e])

theorem Adj.flipped (s : Adj p q i j) : (move p i j j).re < (move p i j i).re := by
  simpa [move] using s.before

theorem Adj.kept (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (h : (p a).re < (p b).re) (z : (a,b)≠(i,j)) :
    (move p i j a).re < (move p i j b).re := by
  change (p (Equiv.swap i j a)).re < (p (Equiv.swap i j b)).re
  have ab : a≠b := fun e => h.ne (by rw [e])
  by_cases ai : a=i
  · subst a
    have bj : b≠j := fun e => z (by rw [e])
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bj]
    exact (lt_or_gt_of_ne (hp.ne bj.symm)).resolve_right (s.gap b h)
  by_cases aj : a=j
  · subst a
    have bi : b≠i := fun e => s.before.not_ge (by rw [e] at h;exact h.le)
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne bi ab.symm]
    exact s.before.trans h
  rw [Equiv.swap_apply_of_ne_of_ne ai aj]
  by_cases bi : b=i
  · subst b;rw [Equiv.swap_apply_left];exact h.trans s.before
  by_cases bj : b=j
  · subst b;rw [Equiv.swap_apply_right]
    exact (lt_or_gt_of_ne (hp.ne ai)).resolve_right (fun e => s.gap a e h)
  · rw [Equiv.swap_apply_of_ne_of_ne bi bj];exact h

theorem Adj.fewer (s : Adj p q i j) (hp : Reg p) :
    (inv (move p i j) q).card < (inv p q).card := by
  apply Finset.card_lt_card
  have h : inv (move p i j) q ⊆ inv p q := by
    rintro ⟨a,b⟩ z
    obtain ⟨d,e⟩ := inversion.mp z
    have ab : a≠b := fun h => e.ne (by rw [h])
    refine inversion.mpr ⟨?_,e⟩
    rcases lt_or_gt_of_ne (hp.ne ab) with f|f
    · exact f
    · have t : (b,a) ≠ (i,j) := by
        intro v
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
        exact e.not_ge s.after.le
      exact (d.not_ge (s.kept hp f t).le).elim
  apply (Finset.ssubset_iff_of_subset h).mpr
  exact ⟨(i,j),inversion.mpr ⟨s.before,s.after⟩,fun u => s.flipped.not_ge (inversion.mp u).1.le⟩

#print axioms pick
#print axioms Adj.fewer

end LabelledSquare.Crossing
end
end FileFlip

/- Sweep.lean -/
section FileSweep
/- Local exactness after killing the pair meridians. In particular,
   many diagonals may change horizontal order at the same time. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

theorem Adj.hold (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (h : (p a).re < (p b).re) (u : (q a).re < (q b).re) :
    (move p i j a).re < (move p i j b).re := by
  apply s.kept hp h
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact u.not_ge s.after.le

theorem Adj.chain (s : Adj p q i j) (hp : Reg p) (h : near p q) :
    near p (move p i j) ∧ near (move p i j) q ∧ triangleOK p (move p i j) q := by
  suffices g : ∀ a b, a<b →
      (XS p (move p i j) a b ∨ YS p (move p i j) a b) ∧
      (XS (move p i j) q a b ∨ YS (move p i j) q a b) ∧ inside p (move p i j) q a b from
    ⟨fun a b l => (g a b l).1,fun a b l => (g a b l).2.1,fun a b l => (g a b l).2.2⟩
  intro a b l
  rcases h a b l with (⟨x,y⟩|⟨x,y⟩)|(⟨x,y⟩|⟨x,y⟩)
  · have z := s.hold hp x y
    exact ⟨.inl (.inl ⟨x,z⟩),.inl (.inl ⟨z,y⟩),east,.inl x,.inl z,.inl y⟩
  · have z := s.hold hp x y
    exact ⟨.inl (.inr ⟨x,z⟩),.inl (.inr ⟨z,y⟩),west,.inl x,.inl z,.inl y⟩
  · exact ⟨.inr (.inl ⟨x,x⟩),.inr (.inl ⟨x,y⟩),north,x,x,y⟩
  · exact ⟨.inr (.inr ⟨x,x⟩),.inr (.inr ⟨x,y⟩),south,x,x,y⟩

theorem Adj.only (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (l : a<b) (z : (a,b)≠(i,j)) (w : (b,a)≠(i,j)) : XS p (move p i j) a b := by
  rcases lt_or_gt_of_ne (hp.ne l.ne) with x|x
  · exact .inl ⟨x,s.kept hp x z⟩
  · exact .inr ⟨x,s.kept hp x w⟩

variable {A : Type} [AddCommGroup A] {F : Group n →+ A}

theorem Adj.zero (s : Adj p q i j) (hp : Reg p) (h : near p (move p i j))
    (hf : annihilates F) : F (excess p (move p i j))=0 := by
  rcases lt_or_gt_of_ne s.neq with l|l
  · have g : off p (move p i j) i j := by
      intro a b u z
      apply s.only hp u z
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact u.not_ge l.le
    exact single_zero hf l g s.before s.flipped hp (hp.moveReg _ _) h
  · have g : off p (move p i j) j i := by
      intro a b u z
      apply s.only hp u
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact u.not_ge l.le
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact z rfl
    rw [reverse hp h,map_neg,
        single_zero hf l g.flip s.flipped s.before (hp.moveReg _ _) hp h.flip,neg_zero]

theorem no_inv (hp : Reg p) (hq : Reg q) (z : ¬(inv p q).Nonempty) : excess p q=0 := by
  have g (a b : Fin n) (h : (p a).re < (p b).re) : (q a).re < (q b).re :=
    (lt_or_gt_of_ne (hq.ne (show a≠b from fun e => h.ne (by rw [e])))).resolve_right
      (fun k => z ⟨(a,b),inversion.mpr ⟨h,k⟩⟩)
  apply vanishes
  intro a b l
  apply XS.cone _ l
  rcases lt_or_gt_of_ne (hp.ne l.ne) with x|x
  · exact .inl ⟨x,g _ _ x⟩
  · exact .inr ⟨x,g _ _ x⟩

theorem sweep {p : Frame n} (hf : annihilates F) (hp : Reg p) (hq : Reg q) (h : near p q) :
    F (excess p q)=0 := by
  by_cases z : (inv p q).Nonempty
  · obtain ⟨a,b,s⟩ := pick hq z
    obtain ⟨m,u,v⟩ := s.chain hp h
    rw [split v,map_add,s.zero hp m hf,zero_add]
    exact sweep hf (hp.moveReg a b) hq u
  · rw [no_inv hp hq z,map_zero]
termination_by (inv p q).card
decreasing_by exact s.fewer hp

#print axioms sweep

end LabelledSquare.Crossing
end
end FileSweep

/- ResolveTies.lean -/
section FileResolveTies
/- No approximation constant is needed. Replace horizontal
   coordinates by the ranks of (abscissa, label), preserving every
   strict comparison in both coordinates. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

def earlier (p : Frame n) (i j : Fin n) :=
  (p i).re < (p j).re ∨ (p i).re = (p j).re ∧ i<j
theorem earlier.trans (h : earlier p i j) {k : Fin n} (g : earlier p j k) : earlier p i k := by
  rcases h with x|⟨x,a⟩ <;> rcases g with y|⟨y,b⟩
  · exact .inl (x.trans y)
  · exact .inl (x.trans_eq y)
  · exact .inl (x.symm ▸ y)
  · exact .inr ⟨x.trans y,a.trans b⟩

open scoped Classical in
def prev (p : Frame n) (i : Fin n) := Finset.univ.filter fun j => earlier p j i
theorem enters : i∈prev p j ↔ earlier p i j := by simp [prev]

def resolve (p : Frame n) : Frame n := fun i => ⟨(prev p i).card,(p i).im⟩
theorem earlier.lt (h : earlier p i j) : (resolve p i).re < (resolve p j).re := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (show prev p i ⊆ prev p j from
    fun _ g => enters.mpr ((enters.mp g).trans h))).mpr
  exact ⟨i,enters.mpr h,by simp [enters,earlier]⟩

theorem resolved (p : Frame n) : Reg (resolve p) := by
  intro a b e
  rcases lt_trichotomy (p a).re (p b).re with h|h|h
  · exact ((earlier.lt (.inl h : earlier p a b)).ne e).elim
  · rcases lt_trichotomy a b with g|g|g
    · exact ((earlier.lt (.inr ⟨h,g⟩ : earlier p a b)).ne e).elim
    · exact g
    · exact ((earlier.lt (.inr ⟨h.symm,g⟩ : earlier p b a)).ne e.symm).elim
  · exact ((earlier.lt (.inl h : earlier p b a)).ne e.symm).elim

structure Refines (p q : Frame n) : Prop where
  rx : ∀ i j, (p i).re < (p j).re → (q i).re < (q j).re
  ry : ∀ i j, (p i).im < (p j).im → (q i).im < (q j).im

theorem Refines.self (p : Frame n) : Refines p p := ⟨fun _ _ => id,fun _ _ => id⟩

theorem Refines.smooth (h : Refines p q) : Refines p (resolve q) :=
  ⟨fun a b x => earlier.lt (.inl (h.rx a b x) : earlier q a b),h.ry⟩

theorem alternatives (x : Points n) (l : i<j) :
    (x.val i).re < (x.val j).re ∨ (x.val j).re < (x.val i).re ∨
    (x.val i).im < (x.val j).im ∨ (x.val j).im < (x.val i).im := by
  rcases lt_trichotomy (x.val i).re (x.val j).re with a|a|a
  · exact .inl a
  · exact .inr (.inr (lt_or_gt_of_ne (fun b => l.ne (x.property (Complex.ext a b)))))
  · exact .inr (.inl a)

variable {x : Points n}

theorem closeBy (a : Refines x.val p) (b : Refines x.val q) : near p q := by
  intro u v l
  rcases alternatives x l with f|f|f|f
  · exact .inl (.inl ⟨a.rx u v f,b.rx u v f⟩)
  · exact .inl (.inr ⟨a.rx v u f,b.rx v u f⟩)
  · exact .inr (.inl ⟨a.ry u v f,b.ry u v f⟩)
  · exact .inr (.inr ⟨a.ry v u f,b.ry v u f⟩)

theorem cone (a : Refines x.val p) (b : Refines x.val q) (c : Refines x.val r) :
    triangleOK p q r := by
  intro u v l
  rcases alternatives x l with f|f|f|f
  · exact ⟨east,.inl (a.rx u v f),.inl (b.rx u v f),.inl (c.rx u v f)⟩
  · exact ⟨west,.inl (a.rx v u f),.inl (b.rx v u f),.inl (c.rx v u f)⟩
  · exact ⟨north,a.ry u v f,b.ry u v f,c.ry u v f⟩
  · exact ⟨south,a.ry v u f,b.ry v u f,c.ry v u f⟩

theorem regularSegment (a : Refines x.val p) (b : Refines x.val q) : Good p q :=
  fun t => by simpa using across (cone a b b) 0 t

#print axioms resolved
#print axioms regularSegment

end LabelledSquare.Crossing
end
end FileResolveTies

/- LocalPrimitive.lean -/
section FileLocalPrimitive
/- An endpoint formula for every singular arc of distinct points,
   valued in any abelian group killing the pair meridians. No
   regularity requirement on the character or the primitive. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Filter Topology

variable {A : Type} [AddCommGroup A] {F : Group n →+ A}

def lead (x : Points n) := edge (base n) (resolve x.val)+edge (resolve x.val) x.val

theorem nearby (hf : annihilates F) (γ : C(I,Points n)) (x : Points n)
    (h : ∀ s, Refines x.val (γ s).val) :
    F (Chain.val γ) = F (lead (γ 1))-F (lead (γ 0)) := by
  have g := sweep hf (resolved _) (resolved _) (closeBy (h 0).smooth (h 1).smooth)
  unfold excess turn at g
  rw [map_sub,map_add,sub_eq_zero] at g
  have a := congrArg F (fan _ γ (fun s => regularSegment (h 0).smooth (h s)))
  rw [flat (cone (h 0).smooth (h 1).smooth (h 1)),map_add,map_add] at a
  rw [← eq_sub_iff_add_eq' ] at a
  rw [lead,lead,map_add,map_add,← g,a];abel

def patch (γ : C(I,Points n)) (x : Points n) := {s | Refines x.val (γ s).val}

theorem open_patch (γ : C(I,Points n)) (x : Points n) :
    IsOpen (patch γ x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t h
  have u (a : Fin n) : Continuous (fun s => (γ s).val a) :=
    continuous_pi_iff.mp (continuous_subtypeVal.comp γ.continuous) _
  have v (a b : Fin n) : ∀ᶠ s in 𝓝 t,
      ((x.val a).re < (x.val b).re → ((γ s).val a).re < ((γ s).val b).re) ∧
      ((x.val a).im < (x.val b).im → ((γ s).val a).im < ((γ s).val b).im) := by
    refine Eventually.and ?_ ?_
    · by_cases g : (x.val a).re < (x.val b).re
      · exact (ContinuousAt.eventually_lt (Complex.continuous_re.comp (u a)).continuousAt (Complex.continuous_re.comp (u b)).continuousAt (Refines.rx h a b g)).mono (fun _ e _ => e)
      · exact Eventually.of_forall (fun _ d => (g d).elim)
    · by_cases g : (x.val a).im < (x.val b).im
      · exact (ContinuousAt.eventually_lt (Complex.continuous_im.comp (u a)).continuousAt (Complex.continuous_im.comp (u b)).continuousAt (Refines.ry h a b g)).mono (fun _ e _ => e)
      · exact Eventually.of_forall (fun _ d => (g d).elim)
  have w := eventually_all.mpr (fun a => eventually_all.mpr (v a))
  exact w.mono fun _ e => ⟨fun i j => (e i j).1,fun i j => (e i j).2⟩

theorem fine_patch (γ : C(I,Points n)) :
    ∃ m : ℕ, ∀ s : I, ∃ x : Points n, ∀ t : I,
      dist t s ≤ (1/2:ℝ)^m → Refines x.val (γ t).val := by
  obtain ⟨δ,hδ,g⟩ := lebesgue_number_lemma_of_metric isCompact_univ (open_patch γ)
    (fun s _ => Set.mem_iUnion.mpr ⟨γ s,Refines.self _⟩)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ)<1)
  refine ⟨m,fun s => ?_⟩
  obtain ⟨x,h⟩ := g s (Set.mem_univ _)
  exact ⟨x,fun _ d => h (Metric.mem_ball.mpr (lt_of_le_of_lt d hm))⟩

theorem primitive (hf : annihilates F) (γ : C(I,Points n)) :
    F (Chain.val γ) = F (lead (γ 1))-F (lead (γ 0)) := by
  obtain ⟨m,hm⟩ := fine_patch γ
  induction m generalizing γ with
  | zero =>
    obtain ⟨x,h⟩ := hm 0
    exact nearby hf γ x (fun t => h t (by simpa only [pow_zero] using Dyadic.diameter t 0))
  | succ m ih =>
    have a (j : C(I,I)) (d : ∀ t s, dist (j t) (j s)=dist t s * (1/2)) :
        F (Chain.val (γ.comp j))=F (lead (γ (j 1)))-F (lead (γ (j 0))) := by
      apply ih
      intro s
      obtain ⟨x,h⟩ := hm (j s)
      refine ⟨x,fun t e => h (j t) ?_⟩
      rw [d,pow_succ]
      exact mul_le_mul_of_nonneg_right e (by norm_num)
    rw [Chain.halves,map_add,a Chain.early Dyadic.dist_l,a Chain.late Dyadic.dist_r]
    change F (lead (γ (Dyadic.l 1))) - F (lead (γ (Dyadic.l 0))) +
      (F (lead (γ (Dyadic.r 1))) - F (lead (γ (Dyadic.r 0)))) = _
    rw [Dyadic.left,Dyadic.right,Dyadic.middle];abel

#print axioms primitive

end LabelledSquare.Crossing
end
end FileLocalPrimitive

/- MeridianSpan.lean -/
section FileMeridianSpan
/- Passing from arcs to all integral singular cycles. A quotient
   killing every meridian vanishes on the image of homology. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Crossing
open Statement Singular

abbrev space (n : ℕ) := TopCat.of (Points n)
abbrev ModBoundaries (n : ℕ) := (K (space n)).opcycles 1
abbrev Homology (n : ℕ) := (K (space n)).homology 1
abbrev embed (n : ℕ) : Homology n ⟶ ModBoundaries n := (K (space n)).homologyι 1

variable {n : ℕ} {A : AddCommGrpCat.{0}}

def post (χ : ModBoundaries n ⟶ A) : Group n →+ (R ⟶ A) :=
  AddMonoidHom.mk' (fun f => f ≫ χ) (fun _ _ => Preadditive.add_comp ..)

def origins (n : ℕ) : (K (space n)).X 0 ⟶ ModBoundaries n :=
  Limits.Sigma.desc (f:=fun _ : sx (Points n) _⦋0⦌ => R)
    (fun v => lead (TopCat.toSSetObj₀Equiv v))

theorem boundary_origin (x : Points n) :
    vertex (X:=space n) x ≫ origins n=lead x := by
  have f : ∀ v : sx (Points n) _⦋0⦌, (sx (Points n)).ιChainComplex v ≫ origins n =
      lead (TopCat.toSSetObj₀Equiv v) :=
    fun v => Limits.Sigma.ι_comp_desc (f:=fun _ : sx (Points n) _⦋0⦌ => R)
      (fun p => lead (TopCat.toSSetObj₀Equiv p)) v
  unfold vertex
  rw [f,Equiv.apply_symm_apply]

variable {χ : ModBoundaries n ⟶ A}
theorem factors (h : annihilates (post χ)) :
    (K (space n)).pOpcycles 1 ≫ χ = (K (space n)).d 1 0 ≫ origins n ≫ χ := by
  apply SSet.chainComplex_hom_ext
  intro c
  let p : C(I,Points n) :=
    ((space n).toSSetObjEquiv _ c).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩
  have e : simplex (X:=space n) p=c := by
    apply ((space n).toSSetObjEquiv _).injective
    apply ContinuousMap.ext;intro t
    rw [simplex,Equiv.apply_symm_apply]
    change ((space n).toSSetObjEquiv _ c)
      (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI t)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← e]
  change Singular.segment (X:=space n) p ≫ (K (space n)).pOpcycles 1 ≫ χ =
    Singular.segment (X:=space n) p ≫ (K (space n)).d 1 0 ≫ origins n ≫ χ
  rw [← Category.assoc,← Category.assoc,boundary,Preadditive.sub_comp,
    ← Category.assoc,← Category.assoc _ (origins n),boundary_origin,boundary_origin]
  exact primitive h p

theorem annihilate_H (h : annihilates (post χ)) : embed n ≫ χ=0 := by
  apply (cancel_epi ((K (space n)).homologyπ 1)).mp
  rw [embed,HomologicalComplex.homology_π_ι_assoc,factors h,
    ← Category.assoc,HomologicalComplex.iCycles_d,Limits.zero_comp,Limits.comp_zero]

theorem on_one {g : R ⟶ A} (h : g (1:ℤ)=0) : g=0 := by
  apply AddCommGrpCat.ext
  intro k
  change g.hom (k:ℤ)=0
  change g.hom (1:ℤ)=0 at h
  have w := map_zsmul g.hom (k:ℤ) (1:R)
  rw [h,smul_zero] at w
  have z : (k:ℤ) • (1:R) = k := by
    change (k:ℤ) • (1:ℤ) = (k:ℤ)
    simp
  rw [z] at w
  exact w

theorem span (W : AddSubgroup (ModBoundaries n))
    (h : ∀ i j : Fin n, i<j → meridian i j (1:ℤ) ∈ W) (x : Homology n) :
    embed n x ∈ W := by
  let χ : ModBoundaries n ⟶ AddCommGrpCat.of ((ModBoundaries n) ⧸ W) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' W)
  have z : annihilates (post χ) := by
    intro i j l
    apply on_one
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h i j l)
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact congrArg (fun f : Homology n ⟶ AddCommGrpCat.of ((ModBoundaries n) ⧸ W) => f x)
    (annihilate_H z)

#print axioms span

end LabelledSquare.Crossing
end
end FileMeridianSpan

/- MeridianBound.lean -/
section FileMeridianBound
/- A size bound is enough. We need no chain-level evaluation of
   the winding of a meridian and no presentation of the braid group. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Crossing
open Statement Singular

variable {n : ℕ} {T : Type} [Fintype T]

def expansion (m : T → ModBoundaries n) : (T → ℤ) →+ ModBoundaries n :=
  AddMonoidHom.mk' (fun a => ∑ k, a k • m k)
    (fun a b => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib])

theorem generator (m : T → ModBoundaries n) (k : T) :
    m k ∈ (expansion m).range := by
  classical
  refine AddMonoidHom.mem_range.mpr ⟨fun u => if u=k then 1 else 0,?_⟩
  change ∑ u, (if u=k then (1:ℤ) else 0) • m u = m k
  simp [ite_smul]

theorem upper (m : T → ModBoundaries n)
    (h : ∀ i j : Fin n, i<j → ∃ k, m k=meridian i j (1:ℤ))
    (x : Homology n) : ∃ a, expansion m a=embed n x := by
  apply AddMonoidHom.mem_range.mp
  apply span _ _ x
  intro i j l
  obtain ⟨k,r⟩ := h i j l
  rw [← r]
  exact generator m k

/-- The composite of the spanning map with any surjective
    family of this many readings is a surjective endomorphism of
    a finite free abelian group, hence bijective. -/
theorem complete (m : T → ModBoundaries n)
    (h : ∀ i j : Fin n, i<j → ∃ k, m k=meridian i j (1:ℤ))
    (g : Homology n →+ (T → ℤ))
    (v : ModBoundaries n →+ (T → ℤ))
    (factor : ∀ x, v (embed n x)=g x) (onto : Function.Surjective g) :
    Function.Injective g := by
  let f := v.comp (expansion m)
  have s : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := onto z
    obtain ⟨a,ha⟩ := upper m h x
    exact ⟨a,(congrArg v ha).trans (factor x)⟩
  have t : Function.Injective f :=
    IsNoetherian.injective_of_surjective_endomorphism f.toIntLinearMap s
  intro x y e
  obtain ⟨a,ha⟩ := upper m h x
  obtain ⟨b,hb⟩ := upper m h y
  have eq : a=b := t (((congrArg v ha).trans (factor x)).trans
    (e.trans ((congrArg v hb).trans (factor y)).symm))
  exact AddCommGrpCat.injective_of_mono (embed n) (ha.symm.trans
    ((congrArg (expansion m) eq).trans hb))

#print axioms upper
#print axioms complete

end LabelledSquare.Crossing
end
end FileMeridianBound

/- WindingBasis.lean -/
section FileWindingBasis
/- Completeness of the winding coordinates on the target. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Reading Crossing

variable {n : ℕ} {i j : Fin n}

def sense (e : i≠j) : ModBoundaries n →+ ℤ :=
  (Character.onQuotient (difference e).additive).hom

def total12 (o : Origin 12) : ModBoundaries 12 →+ (Strip.Pair → ℤ) :=
  AddMonoidHom.mk' (fun a k => sense (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (sense (distinct o k.lo k.lt k.hi)) x y)

def total13 (o : Origin 13) : ModBoundaries 13 →+ (Pair13 → ℤ) :=
  AddMonoidHom.mk' (fun a k => sense (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (sense (distinct o k.lo k.lt k.hi)) x y)

def m12 (k : Strip.Pair) : ModBoundaries 12 :=
  meridian (n:=12) ⟨k.i-1,by have := k.lt;have := k.hi;omega⟩
    ⟨k.j-1,by have := k.hi;omega⟩ (1:ℤ)
def m13 (k : Pair13) : ModBoundaries 13 :=
  meridian (n:=13) ⟨k.i-1,by have := k.lt;have := k.hi;omega⟩
    ⟨k.j-1,by have := k.hi;omega⟩ (1:ℤ)

theorem inject12 (o : Origin 12) : Function.Injective (read12 o) := by
  let := Fintype.ofEquiv (Fin 66) (enumerate discrete_result.1)
  refine Crossing.complete m12 ?_ (read12 o) (total12 o) (fun _ => rfl) (onto12 o)
  intro a b l
  exact ⟨⟨a.val+1,b.val+1,by omega,by omega,by omega⟩,rfl⟩

theorem inject13 (o : Origin 13) : Function.Injective (read13 o) := by
  let := Fintype.ofEquiv (Fin 78) (enumerate discrete_result.2.1)
  refine Crossing.complete m13 ?_ (read13 o) (total13 o) (fun _ => rfl) (onto13 o)
  intro a b l
  exact ⟨⟨a.val+1,b.val+1,by omega,by omega,by omega⟩,rfl⟩

def target12 (o : Origin 12) : PointH 12 ≃+ (Strip.Pair → ℤ) :=
  AddEquiv.ofBijective (read12 o) ⟨inject12 o,onto12 o⟩
def target13 (o : Origin 13) : PointH 13 ≃+ (Pair13 → ℤ) :=
  AddEquiv.ofBijective (read13 o) ⟨inject13 o,onto13 o⟩

theorem full12 : Function.Surjective (centreH 12) := by
  let o := Cells.vertex Cells.dozen
  intro y
  refine ⟨(twelve o).symm (read12 o y),inject12 o ?_⟩
  rw [recover12,AddEquiv.apply_symm_apply]

theorem full13 : Function.Surjective (centreH 13) := by
  let o := Cells.vertex Cells.extra
  intro y
  refine ⟨(thirteen o).symm (read13 o y,0),inject13 o ?_⟩
  rw [recover13,AddEquiv.apply_symm_apply]

#print axioms inject12
#print axioms inject13
#print axioms full12
#print axioms full13
end LabelledSquare.Projection
end
end FileWindingBasis

/- CentreTheorem.lean -/
section FileCentreTheorem
/- End-to-end statements for the literal centre map. All homology
   in this file is singular homology with integer coefficients. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Statement
open Projection Classification FourByFour FourByFour.Compression

def centres12 : SquareH 12 ≃+ PointH 12 :=
  AddEquiv.ofBijective (centreH 12) ⟨mono12,full12⟩

theorem positive_twelve :
    Function.Bijective ((integral 1).map (takeCentres 12)) ∧
    IsIso ((integral 1).map (takeCentres 12)) := by
  refine ⟨⟨mono12,full12⟩,?_⟩
  exact ⟨⟨AddCommGrpCat.ofHom centres12.symm.toAddMonoidHom,
    AddCommGrpCat.ext (fun x => centres12.symm_apply_apply x),
    AddCommGrpCat.ext (fun x => centres12.apply_symm_apply x)⟩⟩

def plane12 : PointH 12 ≃+ (Fin 66 → ℤ) :=
  (target12 (Cells.vertex Cells.dozen)).trans (reindex (enumerate discrete_result.1))
def plane13 : PointH 13 ≃+ (Fin 78 → ℤ) :=
  (target13 (Cells.vertex Cells.extra)).trans (reindex (enumerate discrete_result.2.1))

theorem normal12 (x : (integral 1).obj (TopCat.of (Squares 12))) :
    plane12 ((integral 1).map (takeCentres 12) x)=H12 x :=
  congrArg (reindex (enumerate discrete_result.1)) (recover12 (Cells.vertex Cells.dozen) x)
theorem normal13 (x : (integral 1).obj (TopCat.of (Squares 13))) :
    plane13 ((integral 1).map (takeCentres 13) x)=(H13 x).1 :=
  congrArg (reindex (enumerate discrete_result.2.1)) (recover13 (Cells.vertex Cells.extra) x)

/-- In these coordinates the centre map drops the single binary coordinate. -/
def split13 : SquareH 13 ≃+ (PointH 13 × ZMod 2) :=
  H13.trans (plane13.symm.prodCongr (AddEquiv.refl _))

theorem first13 (x : SquareH 13) :
    (split13 x).1=(integral 1).map (takeCentres 13) x := by
  change plane13.symm (H13 x).1=_
  rw [← normal13,AddEquiv.symm_apply_apply]

theorem id13 (y : PointH 13) (b : ZMod 2) :
    (integral 1).map (takeCentres 13) (split13.symm (y,b))=y := by
  rw [← first13,AddEquiv.apply_symm_apply]

/-- The nonzero element of the kernel is the specified sixteen-slide class. -/
theorem identifies :
    split13 (obstruction (1:ℤ))=(0,1) := by
  have h : (split13 (obstruction (1:ℤ))).1=0 := by
    rw [first13]
    exact congrArg (fun u : Singular.R ⟶ PointH 13 => u (1:ℤ)) vanishes
  have p : ∀ t : ZMod 2, t=0 ∨ t=1 := by decide +kernel
  refine Prod.ext h ((p _).resolve_left ?_)
  intro g
  exact nonzero (Crossing.on_one (split13.injective ((Prod.ext h g).trans (map_zero _).symm)))

theorem exact_thirteen :
    Function.Surjective ((integral 1).map (takeCentres 13)) ∧
    (obstruction (1:ℤ))≠0 ∧ obstruction (1:ℤ)+obstruction (1:ℤ)=0 ∧
    (∀ x, (integral 1).map (takeCentres 13) x=0 ↔ x=0 ∨ x=obstruction (1:ℤ)) := by
  have ne : obstruction (1:ℤ) ≠ 0 := fun e => nonzero (Crossing.on_one e)
  refine ⟨full13,ne,?_,?_⟩
  · exact congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) obstruction_double
  · obtain ⟨τ,_,_,all⟩ := kernel13
    have eq : obstruction (1:ℤ)=τ := ((all _).mp
      (congrArg (fun u : Singular.R ⟶ PointH 13 => u (1:ℤ)) vanishes)).resolve_left ne
    rw [eq]
    exact all

theorem centre_classification :
    IsIso ((integral 1).map (takeCentres 12)) ∧
    (∃ e : SquareH 13 ≃+ (PointH 13 × ZMod 2),
      (∀ x, (e x).1=(integral 1).map (takeCentres 13) x) ∧
      e (obstruction (1:ℤ))=(0,1)) ∧
    Nonempty (PointH 12 ≃+ (Fin 66 → ℤ)) ∧ Nonempty (PointH 13 ≃+ (Fin 78 → ℤ)) :=
  ⟨positive_twelve.2,⟨split13,first13,identifies⟩,⟨plane12⟩,⟨plane13⟩⟩

/-- Every homomorphism to point homology kills the same concrete element
    of order two. In particular, a different choice of coordinates cannot
    give an abstract integral isomorphism at thirteen labels. -/
theorem no_embedding_thirteen (f : SquareH 13 →+ PointH 13) :
    ¬Function.Injective f := by
  intro inj
  let a := obstruction (1:ℤ)
  have kill : f a=0 := by
    apply plane13.injective
    have d : a+a=0 := exact_thirteen.2.2.1
    have e := congrArg (fun z => plane13 (f z)) d
    simp only [map_add,map_zero] at e
    rw [map_zero]
    funext i
    have u := congrFun e i
    change plane13 (f a) i + plane13 (f a) i = 0 at u
    change plane13 (f a) i=0
    omega
  exact exact_thirteen.2.1 (inj (kill.trans (map_zero f).symm))

/-- The two abstract group questions with integral coefficients. -/
theorem ordered_answers :
    Nonempty (SquareH 12 ≃+ PointH 12) ∧ ¬Nonempty (SquareH 13 ≃+ PointH 13) := by
  refine ⟨⟨centres12⟩,?_⟩
  rintro ⟨e⟩
  exact no_embedding_thirteen e.toAddMonoidHom e.injective

#print axioms no_embedding_thirteen
#print axioms ordered_answers

#print axioms positive_twelve
#print axioms normal12
#print axioms normal13
#print axioms identifies
#print axioms exact_thirteen
#print axioms centre_classification
end LabelledSquare.Statement
end
end FileCentreTheorem
