/- Coupling the abstract decision tree to a nonzero integral class
   of eight real slides. All tests used for pruning are necessary. -/
import Shortening

namespace FourByFour.Schedule
variable {w p q : Script} {s : Board} {f : Nat → Nat}

theorem back_ren (hf : Function.Injective f) (m : Move) (q : Script) :
    back (remap f m) (ren f q)=back m q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have eq : (remap f a == opposite (remap f m))=(a==opposite m) := by
      obtain ⟨i,j⟩ := a
      apply Bool.eq_iff_iff.mpr
      simp [opposite,remap,hf.eq_iff]
    have g : apart (remap f m) (remap f a)=apart m a := by
      apply Bool.eq_iff_iff.mpr
      simp [apart,remap,hf.eq_iff]
    change back (remap f m) (remap f a::ren f q)=_
    rw [back,back,eq,g,ih]

theorem Clear.renamed (hf : Function.Injective f) (h : Clear w) :
    Clear (ren f w) := by
  intro l m r z
  obtain ⟨u,v,eu,rfl,g⟩ := List.map_eq_append_iff.mp z
  obtain ⟨a,t,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp g
  rw [←List.map_reverse]
  exact (back_ren hf a _).trans (h _ _ _ eu)

theorem circular (hf : Function.Injective f) (h : loopCut w=false) :
    loopCut (ren f w)=false := by
  have a (u : Script) : cut (ren f u)=cut u := by
    cases u with
    | nil => rfl
    | cons m u => exact back_ren hf m _
  rw [loopCut,List.any_eq_false] at h ⊢
  intro i k
  rw [ren,←List.map_drop,←List.map_take,←List.map_append]
  rw [show (List.map (remap f) (w.drop i ++ w.take i))=ren f (w.drop i ++ w.take i) from rfl,a]
  exact h i (by simpa [ren] using k)

def Templates (w : Script) : Prop :=
  ∃ f : Nat → Nat, Function.Injective f ∧ ren f w ∈ patterns

theorem cover (tree_ok : tree [] 8=true) (h : Essential s w) : Templates w := by
  obtain ⟨f,hf,u,t,r,eq⟩ := abstract_moves h.good h.size h.loop
  have k : u.length=8 := by rw [←size_sites,eq,ren,List.length_map,h.eight]
  have c : Clear (sites u) := eq.symm ▸ h.clear.renamed hf
  have e := leaves t r c (by rw [k,tree_ok])
  rw [eq,endCheck,circular hf h.cyclic,incarnate hf (Spin.play_legal h.loop),
    Bool.false_or,Bool.false_or] at e
  exact ⟨_,hf,List.contains_iff_mem.mp e⟩

#print axioms cover
end FourByFour.Schedule
