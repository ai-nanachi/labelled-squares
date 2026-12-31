/- A size bound is enough. We need no chain-level evaluation of
   the winding of a meridian and no presentation of the braid group. -/
import MeridianSpan
import Mathlib.RingTheory.Noetherian.Orzech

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
