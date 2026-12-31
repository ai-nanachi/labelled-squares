/- Executable shortest words and a based contraction in the plane
   for every ordered board. The same program is used for every
   permutation of the labels. -/
import SolverTable

noncomputable section
namespace FourByFour.Schedule
open Compression
open LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open LabelledSquare.Projection LabelledSquare.Statement LabelledSquare.Classification
open CategoryTheory

variable {o r : Origin 13} {w : Script} {x y : Plan}

def Represents (o : Origin 13) (w : Script) : Prop :=
  ∃ e : play o.home w=some o.home, liftClass o e (1:ℤ)=obstruction (1:ℤ)

theorem identity_transfer (b : gaps o.home=gaps r.home) (h : Represents o w) :
    Represents r w := by
  obtain ⟨ρ,rfl⟩ := same_seats o r (perm_gaps o r b)
  obtain ⟨e,m⟩ := h
  have u : Rename.onX ρ (liftClass o e (1:ℤ))=
      liftClass (Rename.rotated ρ o) (Rename.closes ρ o e) (1:ℤ) :=
    congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) (Rename.with_squares ρ o e)
  exact ⟨Rename.closes ρ o e,by rw [←u,m,Rename.fixed_class]⟩

theorem realizes_end (m : y ∈ endings) (h : y.1=gaps o.home) :
    Represents o y.2 := by
  rcases List.mem_append.mp m with a|a
  · obtain ⟨e,w⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp every_turn _ a)
    obtain ⟨_,c,d,k⟩ := (match_board o y.2).mp
      (List.mem_filter.mpr ⟨List.contains_iff_mem.mp w, beq_iff_eq.mpr ((eq_of_beq e).trans h)⟩)
    exact ⟨c,((exact_thirteen.2.2.2 _).mp k).resolve_left d⟩
  · obtain ⟨⟨v,p,q⟩,a₁,rfl⟩ := List.mem_map.mp a
    have j := List.all_eq_true.mp check12 _ a₁
    cases e : play start p with
    | none => simp [verify12,e] at j
    | some s =>
      simp only [verify12,e,Bool.and_eq_true,beq_iff_eq] at j
      obtain ⟨⟨⟨⟨g,_⟩,c⟩,f⟩,k⟩ := j
      obtain ⟨b,z⟩ := runEnd Shortest.start13.good Shortest.start13.size e
      let r : Origin 13 := ⟨s,b,z⟩
      have t : Signal.Reach s := ⟨p,e⟩
      have u : Represents r q := ⟨c,((exact_thirteen.2.2.2 _).mp
        (silent_zero r c f)).resolve_left (records_nonzero r c (records_fee t c k))⟩
      exact identity_transfer (g.trans h) u

theorem realizes_plan (m : x.1=gaps o.home) (e : output x=some w) : Represents o w := by
  obtain ⟨v,p⟩ := x
  change v=gaps o.home at m
  subst v
  cases g : play (gaps o.home) (p.map Prod.swap) with
  | none => simp [output,g] at e
  | some u =>
    cases k : chosen (vacancyList u) with
    | none => simp [output,g,k] at e
    | some y =>
      simp only [output,g,k,Option.bind_some,Option.map_some,Option.some.injEq] at e
      obtain ⟨b,i,j⟩ := travel (dual_start o) g
      unfold chosen at k
      have c₀ := List.find?_some k
      have h : y.1=gaps b.home := (eq_of_beq c₀).trans j.symm
      obtain ⟨s,l⟩ := realizes_end (List.mem_of_find?_eq_some k) h
      subst w
      unfold through
      exact ⟨outward i s,by rw [transport_class i s];exact l⟩

theorem solver_domain (v : FourByFour.Board) : (solve v).isSome=true ↔ v∈triples := by
  unfold solve
  rw [← plan_census]
  cases m : menus.find? (fun x => x.1==v) with
  | none =>
    simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro h
    obtain ⟨x,a,q⟩ := List.mem_map.mp h
    exact (List.find?_eq_none.mp m) _ a (beq_iff_eq.mpr q)
  | some x =>
    have a := List.mem_of_find?_eq_some m
    have c₀ := List.find?_some m
    have q := eq_of_beq c₀
    have g := List.all_eq_true.mp aligned_all _ a
    cases k : output x with
    | none => simp [aligned,k] at g
    | some w => exact iff_of_true (by simp [k]) (List.mem_map.mpr ⟨x,a,q⟩)

theorem solver_spec (o : Origin 13) (s : solve (gaps o.home)=some w) :
    Represents o w ∧ w.length=slideNumber (gaps o.home) ∧ together (gaps o.home) w=true := by
  unfold solve at s
  cases m : menus.find? (fun x => x.1==gaps o.home) with
  | none => simp [m] at s
  | some x =>
    rw [m] at s
    change output x=some w at s
    have c₀ := List.find?_some m
    have t := eq_of_beq c₀
    have k := List.all_eq_true.mp aligned_all _ (List.mem_of_find?_eq_some m)
    simp only [aligned,s,Bool.and_eq_true,beq_iff_eq] at k
    exact ⟨realizes_plan t s, by rw [←t];exact k⟩

theorem within_one {v : FourByFour.Board} {x : Nat} (k : together v w=true)
    (j : x∈gaps v) (d : Fin 2) : limited d x x w=true := by
  by_cases p : x∈w.map Prod.fst
  · have l : x∈touched v w := List.mem_filter.mpr ⟨j,List.contains_iff_mem.mpr p⟩
    have b := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).1 _ l)
    fin_cases d
    · exact b.1
    · exact b.2
  · exact still p

theorem by_axis {x y : Nat} {d : Fin 2} (h : digit x d < digit y d)
    (b : weak d x y w=true) : pass digit w x y=true := by
  have c : certified digit w x y d=true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,b⟩
  apply Bool.or_eq_true_iff.mpr
  left
  fin_cases d
  · exact Bool.or_eq_true_iff.mpr (.inl c)
  · exact Bool.or_eq_true_iff.mpr (.inr c)

theorem pass_swap {x y : Nat} (b : pass digit w y x=true) :
    pass digit w x y=true := by simpa only [pass,Bool.or_comm] using b

theorem fixed_side {v : FourByFour.Board} {x y : Nat} (k : together v w=true)
    (j : x∈gaps v) (n : y∉w.map Prod.fst) (ne : x≠y) :
    pass digit w x y=true := by
  obtain ⟨d,b⟩ : ∃ d, digit x d≠digit y d := by
    by_contra! e
    have f := e 0
    have g := e 1
    simp [digit] at f g
    omega
  rcases lt_or_gt_of_ne b with e|e
  · exact by_axis e (right_fixed n (within_one k j d) e)
  · exact pass_swap (by_axis e (left_fixed n (within_one k j d) e))

theorem all_pairs {v : FourByFour.Board} {x y : Nat} (k : together v w=true)
    (i : x∈gaps v) (j : y∈gaps v) (ne : x≠y) : pass digit w x y=true := by
  by_cases a : x∈w.map Prod.fst
  · by_cases b : y∈w.map Prod.fst
    · have u : x∈touched v w := List.mem_filter.mpr ⟨i,List.contains_iff_mem.mpr a⟩
      have t : y∈touched v w := List.mem_filter.mpr ⟨j,List.contains_iff_mem.mpr b⟩
      have s : (touched v w).Pairwise (· < ·) := (List.pairwise_lt_range.filter _).filter _
      have l := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2
      rcases lt_or_gt_of_ne ne with g|g
      · exact l _ (includesPair s u t g)
      · exact pass_swap (l _ (includesPair s t u g))
    · exact fixed_side k i b ne
  · exact pass_swap (fixed_side k j a ne.symm)

theorem preserves_pairs (o : Origin 13) (e : play o.home w=some o.home)
    (k : together (gaps o.home) w=true) :
    Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) := by
  let s := seats o.home o.size
  have a := onBoard o.good o.size
  have j (i : Fin 13) : s i ∈ gaps (gaps o.home) := by
    have l := a.mem i
    have d : s i<16 := a.bound i
    simp [gaps,d,show s i∈o.home from l]
  have ok (i h : Fin 13) (ne : i≠h) : pass digit w (s i) (s h)=true :=
    all_pairs k (j i) (j h) (a.inj.ne ne)
  have raise (i h : Fin 13) (z : Chamber.Before (anchor digit s) (pointLoop a e) i h) :
      Chamber.Before (gridCentres 13 (home a)).val (pointLoop a e) i h := by
    obtain ⟨d,u,q⟩ := z
    exact ⟨d,add_lt_add_left u (1/2),q⟩
  intro i h t
  exact ((chamber a e ok) i h t).imp (raise i h) (raise h i)

/-- At every labelled starting board the solver gives a shortest
    possible integral obstruction. Its point loop contracts by
    straight interpolation back to its original base point. -/
theorem optimal_linear (o : Origin 13) :
    ∃ (w : Script) (e : play o.home w=some o.home),
      solve (gaps o.home)=some w ∧
      liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0 ∧
      IsLeast {k | NonzeroKernel o k} w.length ∧
      Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
        (pointLoop (onBoard o.good o.size) e) ∧
      (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp ((solver_domain _).mpr (holes_count o))
  obtain ⟨⟨e,t⟩,u,b⟩ := solver_spec o h
  have z := preserves_pairs o e b
  exact ⟨w,e,h,by rw [t];exact exact_thirteen.2.1,(exact_thirteen.2.2.2 _).mpr (.inr t),
    u.symm ▸ closed_formula o,z,⟨Chamber.linear_filling z⟩⟩

#print axioms solver_domain
#print axioms optimal_linear
end FourByFour.Schedule
