/- A kernel-checkable lower bound for a whole vacancy triple. -/
import TicketSound
namespace FourByFour.Fence
open Schedule Compression

theorem lower {v : Board} {limit seed h : Nat} {models : List Script} {pages : List Sheet}
    (outside : v∉keys) (valid : initOK v seed h=true)
    (good : models.all neutral=true)
    (ready : pages.all (readyPage v models)=true)
    (closed : search (gate limit pages) limit seed h allMask []=true) :
    Lower v (2*(limit+1)) := by
  intro o u n h₀
  by_contra! short
  obtain ⟨p,q,z,_,small⟩ := obstruction_pair h₀
  have le : p.length≤limit := by omega
  have qe := z.same_length
  have not8 := outside_ten (o:=o) (by rw [u];exact outside) z.bad.hits
  rw [List.length_append,undo_size] at not8
  have lim : 5+(limit-p.length)≤limit := by omega
  obtain ⟨t,a,b⟩ := z.endpoint
  have init := begin_at u valid
  have start : play o.home []=some o.home := rfl
  obtain ⟨x,X,l,c⟩ := complete start a init le (by simpa using z.left) all_open closed
  obtain ⟨y,Y,r,d⟩ := complete start b init (by omega) (by simpa using z.right) all_open closed
  rw [gate,ite_eq_left lim] at c
  rw [gate,←qe,ite_eq_left lim] at d
  cases eq : pages[limit-p.length]? with
  | none => rw [eq] at c;contradiction
  | some j =>
    rw [eq] at c d
    exact sheet_excludes u good (List.all_eq_true.mp ready _ (List.mem_of_getElem? eq))
      z (end_code l r a b) c d

#print axioms lower
end FourByFour.Fence
