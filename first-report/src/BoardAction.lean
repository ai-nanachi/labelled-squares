/- A Euclidean symmetry of the four by four board acts on the
   square space. It fixes the integral element of order two because
   this is the only nonzero element annihilated by doubling. -/
import Isometry
import BoardProfile

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Motion LabelledSquare.Reading LabelledSquare.Classification
open FourByFour.Compression
variable {n : Nat} {o : Origin 13} {s t : FourByFour.Board} {w : Script}
variable (g : Bool)

theorem site_inj : Function.Injective (isoSite g) :=
  (show Function.LeftInverse (isoSite g) (isoSite g) from invSite g).injective

theorem edge_image {i j : Nat} (a : adjacent i j=true) :
    adjacent (isoSite g i) (isoSite g j)=true := by
  have u := Spin.adj_data a
  have t := List.all_eq_true.mp (List.all_eq_true.mp (gridAction g) i
    (List.mem_range.mpr u.1)) j (List.mem_range.mpr u.2.1)
  simpa [a] using t

theorem moving {m : Move} (i : Nat) :
    jump (remap (isoSite g) m) (isoSite g i)=isoSite g (jump m i) := by
  simp only [remap,jump,beq_iff_eq,(site_inj g).eq_iff]
  split <;> rfl

theorem transport_run (e : play s w=some t) :
    play (s.map (isoSite g)) (ren (isoSite g) w) = some (t.map (isoSite g)) := by
  induction w generalizing s with
  | nil =>
    have h : s=t := Option.some.inj e
    subst t;rfl
  | cons m w ih =>
    obtain ⟨ad,a,b,v⟩ := Spin.play_cons e
    have x : isoSite g m.1 ∈ s.map (isoSite g) := List.mem_map_of_mem a
    have y : isoSite g m.2 ∉ s.map (isoSite g) :=
      fun z => b ((List.mem_map_of_injective (site_inj g)).mp z)
    change play _ (remap (isoSite g) m::ren (isoSite g) w)=_
    rw [play,ite_eq_left]
    · have d : (s.map (isoSite g)).map (jump (remap (isoSite g) m))=
          (s.map (jump m)).map (isoSite g) := by
        rw [List.map_map,List.map_map];exact List.map_congr_left (fun i _ => moving g i)
      rw [d];exact ih v
    · simp [remap,edge_image g ad,x,y]

def changeBoard (b : Origin n) : Origin n :=
  ⟨b.home.map (isoSite g),
    ⟨b.good.different.map (site_inj g),by
      intro _ h;obtain ⟨i,j,rfl⟩ := List.mem_map.mp h
      exact site16 g (b.good.on _ j)⟩,by rw [List.length_map,b.size]⟩

theorem gaps_image (b : Origin n) :
    gaps (changeBoard g b).home=isoSet g (gaps b.home) := by
  apply List.filter_congr
  intro i hi
  have u : i∈b.home.map (isoSite g) ↔ isoSite g i∈b.home := by
    constructor
    · intro q;obtain ⟨x,j,rfl⟩ := List.mem_map.mp q
      rwa [invSite]
    · intro a;exact List.mem_map.mpr ⟨_,a,invSite g i⟩
  apply Bool.eq_iff_iff.mpr
  simp [changeBoard,gaps,u,site16 g (List.mem_range.mp hi)]

theorem seats_image (b : Origin n) : seats (changeBoard g b).home (changeBoard g b).size =
    isoSite g ∘ seats b.home b.size := by
  apply seats_eq
  rw [← List.map_ofFn,seats_list];rfl

def onPoint (p : Point) (d : Fin 2) : ℝ :=
  if g then if d=0 then 3-p 0 else p 1 else if d=0 then p 1 else p 0

theorem invol_p (p : Point) : onPoint g (onPoint g p)=p := by
  funext i
  fin_cases i <;> cases g <;> simp [onPoint]

theorem image_tiles {p : LabelledSquare.Board n} (a : Tiles p) :
    Tiles (onPoint g ∘ p) := by
  obtain ⟨fits,sep⟩ := (actual _).mp a
  apply (actual _).mpr
  constructor
  · intro i d
    have f := fits i 0;have f' := fits i 1
    cases g <;> fin_cases d <;> simp [onPoint] <;> constructor <;> linarith
  · intro i j ne
    obtain ⟨k,t⟩ := sep i j ne
    cases g
    · fin_cases k
      · exact ⟨1,by simpa [onPoint] using t⟩
      · exact ⟨0,by simpa [onPoint] using t⟩
    · refine ⟨k,?_⟩
      fin_cases k <;> simp [onPoint] at t ⊢
      · rcases t with t|t
        · right;linarith
        · left;linarith
      · exact t

def onSquares (n : Nat) : TopCat.of (Squares n) ⟶ TopCat.of (Squares n) :=
  TopCat.ofHom ⟨fun p => ⟨onPoint g ∘ p.val,image_tiles g p.property⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    apply continuous_pi; intro d
    have f : Continuous (fun p : Squares n => p.val) := continuous_subtypeVal
    have f0 := continuous_pi_iff.mp (continuous_pi_iff.mp f i) 0
    have f1 := continuous_pi_iff.mp (continuous_pi_iff.mp f i) 1
    cases g <;> fin_cases d <;> simp [onPoint] <;> first | exact f0 | exact f1 | exact continuous_const.sub f0⟩

theorem invol_s (n : Nat) : onSquares g n ≫ onSquares g n=𝟙 _ := by
  ext x i d
  exact congrFun (invol_p g (x.val i)) d

theorem unique_double (x : SquareH 13) (h : x+x=0) (k : x≠0) :
    x=obstruction (1:ℤ) := by
  apply ((exact_thirteen.2.2.2 x).mp ?_).resolve_left k
  change centreH 13 x=0
  let b := Shortest.start13
  have t := congrArg (read13 b) (congrArg (centreH 13) h)
  rw [map_add,map_zero,map_add,map_zero] at t
  apply inject13 b
  rw [map_zero]
  funext j
  have u := congrFun t j
  simp only [Pi.add_apply,Pi.zero_apply] at u ⊢
  omega

theorem fixes :
    (integral 1).map (onSquares g 13) (obstruction (1:ℤ))=obstruction (1:ℤ) := by
  let f := (integral 1).map (onSquares g 13)
  have hf : f ≫ f=𝟙 _ := by unfold f;rw [←Functor.map_comp,invol_s,(integral 1).map_id]
  apply unique_double
  · change f.hom _+f.hom _=0
    rw [←map_add,exact_thirteen.2.2.1,map_zero]
  · intro z
    apply exact_thirteen.2.1
    have j := congrArg (fun v : SquareH 13 ⟶ SquareH 13 => v (obstruction (1:ℤ))) hf.symm
    refine j.trans ?_
    change f.hom (f.hom (obstruction (1:ℤ)))=0
    change f.hom (obstruction (1:ℤ))=0 at z
    rw [z,map_zero]

#print axioms fixes
end FourByFour.Schedule
