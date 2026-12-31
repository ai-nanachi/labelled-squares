/- Relabelling means precomposition by a bijection of the labels,
   both on the ordered point space and on the actual square space. -/
import CentreTheorem

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}

variable (ρ : Equiv.Perm (Fin n))

theorem perm_cont {X : Type} [TopologicalSpace X] {P : (Fin n → X) → Prop} :
    Continuous (fun p : Subtype P => p.val ∘ ρ) := by
  apply continuous_pi
  intro i
  exact continuous_pi_iff.mp (continuous_subtypeVal (p:=P)) (ρ i)

def grid : gr n ⟶ gr n := TopCat.ofHom
  ⟨fun p : DF n => ⟨p.val ∘ ρ,(fun i a => p.property.1 (ρ i) a),fun _ _ e =>
    p.property.2 _ _ (ρ.injective.ne e)⟩,(perm_cont ρ).subtype_mk _⟩

def squares : TopCat.of (Squares n) ⟶ TopCat.of (Squares n) := TopCat.ofHom
  ⟨fun p : Squares n => ⟨p.val ∘ ρ,(fun i => p.property.1 (ρ i)),fun _ _ e =>
    p.property.2 _ _ (ρ.injective.ne e)⟩,(perm_cont ρ).subtype_mk _⟩

def points : TopCat.of (Points n) ⟶ TopCat.of (Points n) := TopCat.ofHom
  ⟨fun p : Points n => ⟨p.val ∘ ρ,p.property.comp ρ.injective⟩,(perm_cont ρ).subtype_mk _⟩

theorem natural : squares ρ ≫ takeCentres n=takeCentres n ≫ points ρ := rfl
theorem subcomplex : grid ρ ≫ intoSquares n=intoSquares n ≫ squares ρ := rfl

def onX : SquareH n →+ SquareH n := ((integral 1).map (squares ρ)).hom
def onY : PointH n →+ PointH n := ((integral 1).map (points ρ)).hom

theorem interchange (x : SquareH n) :
    centreH n (onX ρ x)=onY ρ (centreH n x) := by
  have a := congrArg (integral 1).map (natural ρ)
  rw [Functor.map_comp,Functor.map_comp] at a
  exact congrArg (fun g : SquareH n ⟶ PointH n => g x) a

theorem slides (p : Sites n) (w : List Move) (t : I) :
    motion (p ∘ ρ) w t=motion p w t ∘ ρ := by
  induction w generalizing p t with
  | nil => rfl
  | cons m w ih =>
    change (Path.trans (straight (p ∘ ρ) (after (p ∘ ρ) m)) (motion (after (p ∘ ρ) m) w)) t =
      (Path.trans (straight p (after p m)) (motion (after p m) w)) t ∘ ρ
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    · exact ih (after p m) _

variable (o : Origin n)

def sites := seats o.home o.size ∘ ρ
def row := List.ofFn (sites ρ o)

theorem roster : o.home.Perm (row ρ o) := by
  have h := onBoard o.good o.size
  apply (List.perm_ext_iff_of_nodup o.good.different
    (List.nodup_ofFn.mpr (h.inj.comp ρ.injective))).mpr
  intro a
  constructor
  · intro e
    have k : a∈List.ofFn (seats o.home o.size) := by rw [seats_list];exact e
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp k
    exact List.mem_ofFn.mpr ⟨ρ.symm i,by change seats o.home o.size (ρ (ρ.symm i))=a;rw [Equiv.apply_symm_apply,hi]⟩
  · intro e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    exact h.mem (ρ i)

theorem row_good : FourByFour.Motion.Good (row ρ o) :=
  ⟨(roster ρ o).nodup_iff.mp o.good.different,fun a g =>
    o.good.on a ((roster ρ o).mem_iff.mpr g)⟩
theorem row_size : (row ρ o).length=n := List.length_ofFn

def rotated : Origin n := ⟨row ρ o,row_good ρ o,row_size ρ o⟩

theorem row_seats : seats (rotated ρ o).home (rotated ρ o).size = sites ρ o :=
  seats_eq rfl _

theorem closes (e : play o.home w=some o.home) :
    play (rotated ρ o).home w=some (rotated ρ o).home := by
  obtain ⟨r,_,f⟩ := runPerm (roster ρ o) e
  have eq : r=row ρ o := by
    rw [← Winding.play_traces f]
    exact (List.map_congr_left (g:=id) (fun _ h =>
      Winding.baseFixed e ((roster ρ o).mem_iff.mpr h))).trans (List.map_id _)
  exact f.trans (congrArg some eq)

theorem with_grid (e : play o.home w=some o.home) :
    classOf o e ≫ (integral 1).map (grid ρ) = classOf (rotated ρ o) (closes ρ o e) := by
  let c := gridLoop (onBoard o.good o.size) e
  let r := rotated ρ o
  let d := gridLoop (onBoard r.good r.size) (closes ρ o e)
  have z : (grid ρ).hom.comp c.toContinuousMap = d.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change motion (seats o.home o.size) w t ∘ ρ = motion (seats r.home r.size) w t
    rw [show seats r.home r.size=sites ρ o from row_seats ρ o]
    exact (slides ρ _ _ _).symm
  have g := push_loop (X:=gr n) c.toContinuousMap (c.source.trans c.target.symm) (grid ρ)
  refine g.trans ?_
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  change loopClass _ _ ≫ _ = loopClass (X:=gr n) d.toContinuousMap (d.source.trans d.target.symm) ≫ _
  rw [loop_rep,loop_rep,z]

theorem with_squares (e : play o.home w=some o.home) :
    liftClass o e ≫ (integral 1).map (squares ρ)=liftClass (rotated ρ o) (closes ρ o e) := by
  rw [liftClass,liftClass,Category.assoc,← Functor.map_comp,← subcomplex,Functor.map_comp,
    ← Category.assoc,with_grid]

#print axioms interchange
#print axioms with_squares

end LabelledSquare.Rename
