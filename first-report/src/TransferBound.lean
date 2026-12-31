/- Moving the initial vacancies costs two slides per edge, one
   before and one after the loop. The entire motion lives in the
   original space of thirteen labelled squares. -/
import InitialCounts

namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Classification
open LabelledSquare.Realize
open CategoryTheory

variable {o b : Origin 13} {w p : Script} {n : Nat}

def Hits (o : Origin 13) (n : Nat) : Prop :=
  ∃ (w : Script) (e : play o.home w=some o.home),
    w.length=n ∧ liftClass o e (1:ℤ)=obstruction (1:ℤ)

def Every (v : List Nat) (n : Nat) : Prop :=
  ∀ o : Origin 13, gaps o.home=v → Hits o n

theorem hits_iff :
    Hits o n ↔ ∃ (w : Script) (e : play o.home w=some o.home),
    w.length=n ∧ liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0 := by
  constructor
  · rintro ⟨q,e,l,t⟩
    exact ⟨q,e,l,by rw [t];exact exact_thirteen.2.1,(exact_thirteen.2.2.2 _).mpr (.inr t)⟩
  · rintro ⟨q,e,l,y,z⟩
    exact ⟨q,e,l,((exact_thirteen.2.2.2 _).mp z).resolve_left y⟩

theorem hits_transfer (p : o.home.Perm b.home) (x : Hits o n) : Hits b n := by
  obtain ⟨ρ,rfl⟩ := same_seats o b p
  obtain ⟨w,e,l,m⟩ := x
  have u : Rename.onX ρ (liftClass o e (1:ℤ))=
      liftClass (Rename.rotated ρ o) (Rename.closes ρ o e) (1:ℤ) :=
    congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) (Rename.with_squares ρ o e)
  exact ⟨w,Rename.closes ρ o e,l,by rw [←u,m,Rename.fixed_class]⟩

theorem every_from_one (x : Hits o n) : Every (gaps o.home) n :=
  fun b e => hits_transfer (perm_gaps o b e.symm) x

theorem exists_eight : Hits o 8 ↔ gaps o.home∈keys := by
  constructor
  · intro x
    obtain ⟨v,e,l,z,c⟩ := hits_iff.mp x
    have h : KernelWord v := ⟨l,o,e,z,c⟩
    rw [missing o e h]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp no_missing _ ((kernel_iff v).mp h))
  · intro h
    have hn : matching (gaps o.home)≠[] := by
      rw [←List.length_pos_iff,frequency]
      rcases List.mem_append.mp h with a|a
      · simp [a]
      · simp [a];split <;> decide
    obtain ⟨w,j⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨l,e,z,t⟩ := (match_board o w).mp j
    exact hits_iff.mpr ⟨_,e,l,z,t⟩

theorem outward (u : play o.home p=some b.home) (e : play b.home w=some b.home) :
    play o.home (p++w++undo p)=some o.home :=
  (Spin.play_append ((Spin.play_append u w).trans e) _).trans (undo_play u)

theorem transport_class (u : play o.home p=some b.home) (e : play b.home w=some b.home) :
    liftClass o (outward u e) = liftClass b e := by
  have route : Route 13 o.home b.home p := ⟨o.good,o.size,_,List.Perm.refl _,u⟩
  have c : Realize.count 13 o.home (p++undo p)=0 :=
    (respects (Cells.defSame (Deform.roundTrip route))).trans (by simp [sum,Cells.traceLine])
  rw [Realize.count_add 13 u] at c
  have co : Reading.classOf o (outward u e)=Reading.classOf b e := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    refine (in_chains (onBoard o.good o.size) (seats_list _ _) (outward u e)).trans
      (Eq.trans ?_ (in_chains (onBoard b.good b.size) (seats_list _ _) e).symm)
    rw [Realize.count_add 13 ((Spin.play_append u w).trans e),Realize.count_add 13 u,
      add_right_comm,c,zero_add]
  rw [liftClass,liftClass,co]

theorem detour (u : play o.home p=some b.home) (x : Hits b n) :
    Hits o (n+2*p.length) := by
  obtain ⟨w,e,l,c⟩ := x
  refine ⟨_,outward u e,?_,?_⟩
  · simp only [List.length_append,undo,List.length_map,List.length_reverse];omega
  · rw [transport_class u e];exact c

theorem lower_even (h : Hits o n) : 8≤n ∧ n%2=0 := by
  obtain ⟨w,e,l,z,_⟩ := hits_iff.mp h
  have r := (Shortest.walk o.good o.size e).parity
  constructor
  · by_contra! bad
    apply z
    rw [Shortest.actual,Shortest.vanishes _ (seats_list _ _) e (by omega)]
    rfl
  · omega

theorem outside_ten (a : gaps o.home∉keys) (h : Hits o n) : 10≤n := by
  have d : n≠8 := by rintro rfl;exact a (exists_eight.mp h)
  have e := lower_even h
  omega

#print axioms transport_class
#print axioms outside_ten
end FourByFour.Schedule
