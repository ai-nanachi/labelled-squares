/- An endpoint formula for every singular arc of distinct points,
   valued in any abelian group killing the pair meridians. No
   regularity requirement on the character or the primitive. -/
import ResolveTies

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
