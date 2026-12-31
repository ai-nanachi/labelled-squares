/- A common exposed last slide on the two halves would cancel.
   The intervening moves may come in different orders. -/
import Bisect
import Tickets

namespace FourByFour.Fence
open Compression Schedule
variable {s t : Board} {a m : Move} {p q r : Script} {o : Origin 13}

theorem extract (e : exposed m p=true) :
    ∃ u v, p=u++m::v ∧ ∀ z∈u, apart (opposite m) z=true := by
  induction p with
  | nil => contradiction
  | cons x q ih =>
    rw [exposed,back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at e
    rcases e with h|⟨a,b⟩
    · have t : x=m := h
      subst x
      exact ⟨[],q,rfl,by simp⟩
    obtain ⟨u,v,h,k⟩ := ih b
    refine ⟨x::u,v,by rw [h];rfl,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|j
    · exact a
    · exact k _ j

theorem across (d : ∀ z∈p, apart m z=true) (e : back m q=true) :
    back m (p++q)=true := by
  induction p with
  | nil => exact e
  | cons j p ih =>
    have h := ih (fun _ u => d _ (List.mem_cons_of_mem _ u))
    rw [List.cons_append,back,d _ (List.mem_cons_self ..),h]
    simp

theorem Tight.noShared (z : Tight o p q)
    (x : exposed m p.reverse=true) (y : exposed m q.reverse=true) : False := by
  obtain ⟨a,b,h,c⟩ := extract x
  obtain ⟨u,v,k,t⟩ := extract y
  have e : p++undo q = b.reverse ++ m::(a.reverse ++ (u.map Prod.swap ++
      opposite m :: v.map Prod.swap)) := by
    have f := congrArg List.reverse h
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at f
    rw [undo,k,f]
    simp only [List.append_assoc,List.singleton_append,List.map_append,List.map_cons]
    rfl
  refine z.noDeletion e (across ?_ (across ?_ ?_))
  · intro l d
    have r := c l (List.mem_reverse.mp d)
    obtain ⟨i,j⟩ := l
    exact flipApart r
  · intro i hi
    obtain ⟨j,jh,rfl⟩ := List.mem_map.mp hi
    have g := t j jh
    simp only [apart,opposite,Bool.and_eq_true] at g ⊢
    exact ⟨⟨⟨g.2,g.1.2⟩,g.1.1.2⟩,g.1.1.1⟩
  · simp [back]

theorem distinct_pair (z : Tight o p q) : p.reverse ≠ q.reverse := by
  intro h
  obtain rfl := List.reverse_injective h
  have b := z.bad
  obtain ⟨t,l,_⟩ := z.endpoint
  have flat : Bad o [] :=
    b.same rfl (by
      rw [LabelledSquare.Realize.count_add _ l,undo_sum o.good o.size l,add_neg_cancel]
      simp [LabelledSquare.Realize.count,LabelledSquare.Realize.sum,Cells.traceLine])
  have r := (lower_even flat.hits).1
  contradiction

#print axioms Tight.noShared
end FourByFour.Fence
