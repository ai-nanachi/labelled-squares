/- Uniqueness of the initial occupancy and invariance under a
   reassignment of the labels. No reachability hypothesis remains. -/
import OptimalShapes
import Availability
import LabelAction

namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Classification
open CategoryTheory
variable {w : Script} {s t : FourByFour.Board} {i : Nat}

theorem unoccupied (e : play s w=some t) (v : vacant i w=true) : i∉s := by
  induction w generalizing s with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨_,_,hole,k⟩ := Spin.play_cons e
    rw [vacant,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at v
    rcases v with rfl|⟨j,u⟩
    · exact hole
    intro a
    exact ih k u (List.mem_map.mpr ⟨i,a,by simp [jump,j]⟩)

theorem occupancy (o : Origin 13) (e : play o.home w=some t) (k : KernelWord w) :
    o.home.Perm (allowed w) := by
  have len := List.all_eq_true.mp three _ ((kernel_iff _).mp k)
  simp only [Bool.and_eq_true,beq_iff_eq] at len
  have sub : o.home ⊆ allowed w := by
    intro a h
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (o.good.on a h),?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun z => unoccupied e z h)
  apply (List.perm_ext_iff_of_nodup o.good.different (List.nodup_range.filter _)).mpr
  intro a
  refine ⟨fun h => sub h,?_⟩
  intro ha
  by_contra j
  have m : a::o.home ⊆ allowed w := by
    intro b hb;rcases List.mem_cons.mp hb with rfl|h
    · exact ha
    · exact sub h
  have u := (List.nodup_cons.mpr ⟨j,o.good.different⟩).length_le_of_subset m
  rw [List.length_cons,o.size,len.2] at u
  contradiction

theorem missing (o : Origin 13) (e : play o.home w=some t) (k : KernelWord w) :
    gaps o.home=required w := by
  have d := occupancy o e k
  unfold gaps required
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp [d.mem_iff,allowed,ha]

theorem perm_gaps (o b : Origin 13) (h : gaps o.home=gaps b.home) :
    o.home.Perm b.home := by
  apply (List.perm_ext_iff_of_nodup o.good.different b.good.different).mpr
  intro a
  by_cases k : a<16
  · have z : a∈gaps o.home ↔ a∈gaps b.home := by rw [h]
    apply not_iff_not.mp
    simpa [gaps,k] using z
  · exact iff_of_false (fun l => k (o.good.on _ l)) (fun l => k (b.good.on _ l))

theorem same_seats (o b : Origin 13) (h : o.home.Perm b.home) :
    ∃ ρ : Equiv.Perm (Fin 13), Rename.rotated ρ o=b := by
  have d := onBoard b.good b.size
  have pos : ∀ j, ∃ i, seats o.home o.size i=seats b.home b.size j := by
    intro j
    apply List.mem_ofFn.mp
    rw [seats_list];exact h.mem_iff.mpr (d.mem j)
  choose f hf using pos
  have inj : Function.Injective f := by
    intro i j z
    apply d.inj
    rw [←hf,←hf,z]
  let ρ : Equiv.Perm (Fin 13) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp inj)
  have eq : Rename.sites ρ o=seats b.home b.size := funext hf
  have y : (Rename.rotated ρ o).home=b.home := by
    change List.ofFn (Rename.sites ρ o)=_
    rw [eq,seats_list]
  refine ⟨ρ,?_⟩
  revert y
  generalize Rename.rotated ρ o=p
  cases p;cases b
  simp

/-- The condition refers to the actual ordered starting list, not to
    a word realized on an unspecified, possibly different, board. -/
def AtBoard (o : Origin 13) (w : Script) : Prop :=
  w.length=8 ∧ ∃ e : play o.home w=some o.home,
    liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem reassigned (o b : Origin 13) (p : o.home.Perm b.home) (x : AtBoard o w) :
    AtBoard b w := by
  obtain ⟨ρ,rfl⟩ := same_seats o b p
  obtain ⟨l,e,z,t⟩ := x
  have m := ((exact_thirteen.2.2.2 _).mp t).resolve_left z
  have u : Rename.onX ρ (liftClass o e (1:ℤ))=
      liftClass (Rename.rotated ρ o) (Rename.closes ρ o e) (1:ℤ) :=
    congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) (Rename.with_squares ρ o e)
  refine ⟨l,Rename.closes ρ o e,?_⟩
  rw [←u,m,Rename.fixed_class]
  exact ⟨exact_thirteen.2.1,(exact_thirteen.2.2.2 _).mpr (.inr rfl)⟩

theorem at_board (o : Origin 13) :
    AtBoard o w ↔ BentCross w ∧ gaps o.home=required w := by
  constructor
  · rintro ⟨l,e,z,t⟩
    have k : KernelWord w := ⟨l,o,e,z,t⟩
    exact ⟨(cross_iff _).mp k,missing o e k⟩
  · rintro ⟨b,h⟩
    have k := (cross_iff _).mpr b
    obtain ⟨l,r,e,z,t⟩ := k
    exact reassigned r o (perm_gaps r o ((missing r e ⟨l,r,e,z,t⟩).trans h.symm)) ⟨l,e,z,t⟩

theorem any_labels (o : Origin 13) (e : play o.home w=some o.home) (l : w.length=8) :
    liftClass o e (1:ℤ)=obstruction (1:ℤ) ↔ BentCross w := by
  constructor
  · intro u
    apply (cross_iff _).mp
    refine ⟨l,o,e,?_,?_⟩
    · rw [u];exact exact_thirteen.2.1
    · exact (exact_thirteen.2.2.2 _).mpr (.inr u)
  · intro b
    obtain ⟨_,_,z,t⟩ := (at_board o).mpr ⟨b,missing o e ((cross_iff _).mpr b)⟩
    exact ((exact_thirteen.2.2.2 _).mp t).resolve_left z

#print axioms at_board
#print axioms any_labels
end FourByFour.Schedule
