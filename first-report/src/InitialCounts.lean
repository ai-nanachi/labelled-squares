/- The distribution includes all triples of vacant sites. The equality
   for AtBoard uses singular homology with the actual initial labels. -/
import Atlas
import EveryStart
import Mathlib.Data.List.Sublists
import Mathlib.SetTheory.Cardinal.Finite

namespace FourByFour.Schedule
open FourByFour.Compression

def triples := List.sublistsLen 3 (List.range 16)

theorem total_triples : triples.Nodup ∧ triples.length=560 := by
  refine ⟨List.nodup_sublistsLen _ List.nodup_range,?_⟩
  rw [triples,List.length_sublistsLen,List.length_range];decide

theorem holes_count (o : Origin 13) : gaps o.home∈triples := by
  have d : ((List.range 16).filter o.home.contains).Perm o.home := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) o.good.different).mpr
    intro i
    rw [List.mem_filter,List.mem_range,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨o.good.on _ h,h⟩⟩
  have r := (List.filter_append_perm o.home.contains (List.range 16)).length_eq
  rw [List.length_append,d.length_eq,o.size,List.length_range] at r
  apply List.mem_sublistsLen.mpr
  exact ⟨List.filter_sublist,by unfold gaps;omega⟩

theorem triple_is_real {v : List Nat} (h : v∈triples) :
    ∃ o : Origin 13, gaps o.home=v := by
  obtain ⟨sub,size⟩ := List.mem_sublistsLen.mp h
  have d : ((List.range 16).filter v.contains)=v := by
    apply List.Sublist.eq_of_length (l₁:=v) (l₂:=(List.range 16).filter v.contains) _ _ |>.symm
    · have z := sub.filter v.contains
      rwa [List.filter_eq_self.mpr (fun _ m => List.contains_iff_mem.mpr m)] at z
    · exact ((List.perm_ext_iff_of_nodup (List.nodup_range.sublist sub)
        (List.nodup_range.filter _)).mpr (by
          intro i;rw [List.mem_filter,List.contains_iff_mem]
          exact ⟨fun m => ⟨sub.subset m,m⟩,And.right⟩)).length_eq
  have r := (List.filter_append_perm v.contains (List.range 16)).length_eq
  rw [List.length_append,d,size,List.length_range] at r
  let o : Origin 13 := ⟨gaps v,⟨List.nodup_range.filter _,fun _ j =>
    List.mem_range.mp (List.mem_filter.mp j).1⟩,by unfold gaps;omega⟩
  refine ⟨o,?_⟩
  change gaps (gaps v)=v
  refine Eq.trans ?_ d
  apply List.filter_congr
  intro a y
  apply Bool.eq_iff_iff.mpr
  simp [gaps,y]

theorem counter {α : Type} [DecidableEq α] {P : α → Prop} (l : List α)
    (d : l.Nodup) (u : ∀ x, x∈l ↔ P x) : Nat.card {x // P x} = l.length := by
  rw [Nat.subtype_card l.toFinset (by simpa using u),List.toFinset_card_of_nodup d]

theorem total_words : Nat.card {w // KernelWord w} = 128 :=
  (counter family unique (fun w => (kernel_iff w).symm)).trans number

theorem match_board (o : Origin 13) (w : Script) :
    w∈matching (gaps o.home) ↔ AtBoard o w := by
  rw [matching,List.mem_filter,beq_iff_eq,←kernel_iff,cross_iff,at_board,eq_comm]

theorem table (o : Origin 13) :
    Nat.card {w // AtBoard o w}=(matching (gaps o.home)).length :=
  counter _ (unique.filter _) (match_board o)

theorem key_exists {v : List Nat} (h : v∈keys) : v∈triples := by
  have n : (matching v).length≠0 := by
    rcases List.mem_append.mp h with a|a
    · rw [eq_of_beq (List.all_eq_true.mp two_test _ a)];decide
    · rw [eq_of_beq (List.all_eq_true.mp four_test _ a)];decide
  obtain ⟨w,j⟩ := List.exists_mem_of_ne_nil (l:=matching v) (fun y => n (by rw [y];rfl))
  obtain ⟨l,r⟩ := List.mem_filter.mp (show w∈matching v from j)
  rw [← eq_of_beq r]
  exact List.mem_sublistsLen.mpr ⟨List.filter_sublist,
    eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp three _ l)).1⟩

theorem no_others {v : List Nat} (h : v∉keys) : matching v=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w t
  obtain ⟨u,q⟩ := List.mem_filter.mp t
  have i := List.contains_iff_mem.mp (List.all_eq_true.mp no_missing _ u)
  exact h ((eq_of_beq q) ▸ i)

theorem frequency (v : List Nat) : (matching v).length =
    if v∈twoStarts then 2 else if v∈fourStarts then 4 else 0 := by
  split
  · rename_i h;exact eq_of_beq (List.all_eq_true.mp two_test _ h)
  split
  · rename_i h;exact eq_of_beq (List.all_eq_true.mp four_test _ h)
  · rename_i a b
    rw [no_others (show v∉keys by simp [keys,a,b])];rfl

theorem by_board (o : Origin 13) :
    Nat.card {w // AtBoard o w} =
      if gaps o.home∈twoStarts then 2 else if gaps o.home∈fourStarts then 4 else 0 :=
  (table o).trans (frequency _)

/-- Count the 560 unordered triples in their increasing representatives. -/
theorem histogram :
    Nat.card {v // v∈triples ∧ (matching v).length=0}=520 ∧
    Nat.card {v // v∈triples ∧ (matching v).length=2}=16 ∧
    Nat.card {v // v∈triples ∧ (matching v).length=4}=24 := by
  obtain ⟨h₂,h₄,_⟩ := List.nodup_append.mp disjoint_keys
  have r : keys.toFinset ⊆ triples.toFinset := by
    intro v h;exact List.mem_toFinset.mpr (key_exists (List.mem_toFinset.mp h))
  refine ⟨?_,?_,?_⟩
  · refine (Nat.subtype_card (triples.toFinset \ keys.toFinset) ?_).trans ?_
    · intro v
      rw [Finset.mem_sdiff,List.mem_toFinset,List.mem_toFinset,frequency,keys,List.mem_append]
      by_cases a : v∈twoStarts
      · simp [a]
      by_cases b : v∈fourStarts <;> simp [a,b]
    · rw [Finset.card_sdiff_of_subset r,List.toFinset_card_of_nodup disjoint_keys,
          List.toFinset_card_of_nodup total_triples.1,total_triples.2,
          keys,List.length_append,key_count.1,key_count.2]
  · refine (counter twoStarts h₂ ?_).trans key_count.1
    intro v
    refine ⟨fun h => ⟨key_exists (List.mem_append.mpr (.inl h)),eq_of_beq
      (List.all_eq_true.mp two_test _ h)⟩,fun h => ?_⟩
    have u := h.2;rw [frequency] at u
    split at u
    · assumption
    · split at u <;> exact absurd u (by decide)
  · refine (counter fourStarts h₄ ?_).trans key_count.2
    intro v
    refine ⟨fun h => ⟨key_exists (List.mem_append.mpr (.inr h)),eq_of_beq
      (List.all_eq_true.mp four_test _ h)⟩,fun h => ?_⟩
    have u := h.2;rw [frequency] at u
    split at u
    · exact absurd u (by decide)
    · split at u
      · assumption
      · exact absurd u (by decide)

#print axioms by_board
#print axioms histogram
#print axioms total_words
end FourByFour.Schedule
