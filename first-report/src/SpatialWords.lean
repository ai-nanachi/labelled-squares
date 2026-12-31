/- Transport of a particular slide representative under a reflection.
   The equality is proved for the two continuously parametrized loops. -/
import BoardAction

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Motion LabelledSquare.Reading LabelledSquare.Classification
open FourByFour.Compression
variable {n : Nat} {o : Origin 13} {s t : FourByFour.Board} {w : Script}
variable (g : Bool)

theorem iso_digit {x : Nat} (h : x<16) :
    (digit (isoSite true x) 0 : ℝ) = 3-digit x 0 ∧
    digit (isoSite true x) 1 = digit x 1 ∧
    digit (isoSite false x) 0 = digit x 1 ∧
    digit (isoSite false x) 1 = digit x 0 := by
  have u : (List.range 16).all (fun y =>
      digit (isoSite true y) 0 + digit y 0 == 3 &&
      digit (isoSite true y) 1 == digit y 1 &&
      digit (isoSite false y) 0 == digit y 1 &&
      digit (isoSite false y) 1 == digit y 0)=true := by decide +kernel
  have v := List.all_eq_true.mp u x (List.mem_range.mpr h)
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨?_,v.1.1.2,v.1.2,v.2⟩
  rw [eq_sub_iff_add_eq]
  exact_mod_cast v.1.1.1

theorem isoPoint {x : Nat} (h : x<16) (d : Fin 2) :
    onPoint g (fun j => digit x j) d = digit (isoSite g x) d := by
  have v := iso_digit h
  cases g <;> fin_cases d <;> simp only [onPoint] <;>
    first | exact v.1.symm | exact (congrArg Nat.cast v.2.1).symm |
      exact (congrArg Nat.cast v.2.2.1).symm | exact (congrArg Nat.cast v.2.2.2).symm

theorem isoSegment {x y : Nat} (h : x<16) (h' : y<16) (d : Fin 2) (r : I) :
    onPoint g (fun j => between (digit x j) (digit y j) r) d =
      between (digit (isoSite g x) d) (digit (isoSite g y) d) r := by
  unfold between
  rw [←isoPoint g h,←isoPoint g h']
  cases g <;> fin_cases d <;> simp [onPoint]
  ring

theorem isoStraight {p q : Sites n} (h : ∀ i, p i<16) (k : ∀ i, q i<16) (r : I) :
    onPoint g ∘ straight p q r = straight (isoSite g ∘ p) (isoSite g ∘ q) r := by
  funext i j
  exact isoSegment g (h i) (k i) j r

theorem isoPath {p : Sites n} (h : ∀ i, p i<16) (z : Spin.Legal w) (r : I) :
    onPoint g ∘ motion p w r = motion (isoSite g ∘ p) (ren (isoSite g) w) r := by
  induction w generalizing p r with
  | nil =>
    funext i j
    exact isoPoint g (h i) j
  | cons m w ih =>
    have f : after (isoSite g ∘ p) (remap (isoSite g) m) = isoSite g ∘ after p m :=
      funext (fun i => moving g (p i))
    have a : ∀ i, after p m i<16 := by
      intro i
      simp only [after,jump]
      split
      · exact (Spin.adj_data (z m (List.mem_cons_self ..))).2.1
      · exact h i
    unfold ren
    rw [List.map_cons]
    change onPoint g ∘ ((straight p (after p m)).trans (motion (after p m) w)) r =
      ((straight (isoSite g ∘ p) (after (isoSite g ∘ p) (remap (isoSite g) m))).trans
       (motion (after (isoSite g ∘ p) (remap (isoSite g) m)) (ren (isoSite g) w))) r
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rw [f];exact isoStraight g h a _
    · rw [f];exact ih a z.tail _

theorem image_closed (b : Origin n) (e : play b.home w=some b.home) :
    play (changeBoard g b).home (ren (isoSite g) w)=some (changeBoard g b).home :=
  transport_run g e

theorem mapped_class (b : Origin n) (e : play b.home w=some b.home) :
    liftClass b e ≫ (integral 1).map (onSquares g n) =
      liftClass (changeBoard g b) (image_closed g b e) := by
  let c := gridLoop (onBoard b.good b.size) e
  let k := changeBoard g b
  let d := gridLoop (onBoard k.good k.size) (image_closed g b e)
  have z : (intoSquares n ≫ onSquares g n).hom.comp c.toContinuousMap =
      (intoSquares n).hom.comp d.toContinuousMap := by
    apply ContinuousMap.ext
    intro r
    apply Subtype.ext
    change onPoint g ∘ motion (seats b.home b.size) w r =
      motion (seats k.home k.size) (ren (isoSite g) w) r
    rw [show seats k.home k.size=isoSite g ∘ seats b.home b.size from seats_image g b]
    exact isoPath g (onBoard b.good b.size).bound (Spin.play_legal e) _
  rw [liftClass,liftClass,Category.assoc,← Functor.map_comp]
  have u := Singular.push_loop (X:=TopCat.of (DF n)) c.toContinuousMap
    (c.source.trans c.target.symm) (intoSquares n ≫ onSquares g n)
  have v := Singular.push_loop (X:=TopCat.of (DF n)) d.toContinuousMap
    (d.source.trans d.target.symm) (intoSquares n)
  refine u.trans (Eq.trans ?_ v.symm)
  apply (cancel_mono ((Singular.K (TopCat.of (Squares n))).homologyι 1)).mp
  rw [Singular.loop_rep,Singular.loop_rep,z]

theorem isometric (x : Hits o n) : Hits (changeBoard g o) n := by
  obtain ⟨p,e,l,h⟩ := x
  refine ⟨_,image_closed g o e,by simpa [ren] using l,?_⟩
  rw [← mapped_class]
  change (integral 1).map (onSquares g 13) (liftClass o e (1:ℤ))=_
  rw [h];exact fixes g

theorem compositions (op : List Bool) (h : Hits o n) :
    ∃ b : Origin 13, gaps b.home=applyKeys op (gaps o.home) ∧ Hits b n := by
  induction op generalizing o with
  | nil => exact ⟨o,rfl,h⟩
  | cons x q ih =>
    obtain ⟨b,e,g₀⟩ := ih (isometric x h)
    rw [gaps_image] at e
    exact ⟨b,e,g₀⟩

#print axioms mapped_class
#print axioms isometric
end FourByFour.Schedule
