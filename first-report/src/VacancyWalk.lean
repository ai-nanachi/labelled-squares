/- Reading a path on the list of vacancies. The inverse slide
   at each step acts on the tiles in their existing label order. -/
import TransferBound
namespace FourByFour.Schedule

open FourByFour.Compression
variable {v u : Board} {p : Script} {n i a b : Nat} {o : Origin 13}

def vacancyList (v : Board) := (List.range 16).filter v.contains
def Dual (s v : Board) := ∀ i, i<16 → (i∈v ↔ i∉s)

theorem dual_start (o : Origin 13) : Dual o.home (gaps o.home) := by
  intro i hi;simp [gaps,hi]

theorem dual_finish (h : Dual o.home v) : gaps o.home=vacancyList v := by
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [h i (List.mem_range.mp hi)]

theorem after_iff (ha : a∈v) (i b : Nat) :
    i∈v.map (jump (a,b)) ↔ i=b ∨ (i≠a ∧ i∈v) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j,m,k⟩
    simp only [jump,beq_iff_eq] at k
    split at k
    · exact .inl k.symm
    · rename_i g;subst i;exact .inr ⟨g,m⟩
  · rintro (rfl|⟨n,h⟩)
    · exact ⟨a,ha,by simp [jump]⟩
    · exact ⟨i,h,by simp [jump,n]⟩

theorem next_dual (h : Dual o.home v) (l : b∈v) (k : a∈o.home)
    (ad : adjacent a b=true) : Dual (go o.home a b) (v.map (jump (b,a))) := by
  intro i hi
  rw [after_iff l]
  unfold go
  rw [after_iff k,h _ hi]
  have ne : a≠b := by
    intro eq
    exact (h b (Spin.adj_data ad).2.1).mp l (eq ▸ k)
  by_cases e : i=a
  · subst i;simp [ne]
  by_cases t : i=b
  · subst i;simp [ne.symm]
  simp [t,e]

theorem travel (h : Dual o.home v) (r : play v (p.map Prod.swap)=some u) :
    ∃ c : Origin 13, play o.home p=some c.home ∧ gaps c.home=vacancyList u := by
  induction p generalizing v o with
  | nil =>
    have t : v=u := Option.some.inj r
    subst u;exact ⟨o,rfl,dual_finish h⟩
  | cons m p ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨ab,j,k,z⟩ := Spin.play_cons r
    have ad : adjacent a b=true := adj_back ab
    have a0 := (Spin.adj_data ad).1
    have b0 := (Spin.adj_data ad).2.1
    have fromA : a∈o.home := by
      by_contra x;exact k ((h a a0).mpr x)
    have toB := (h b b0).mp j
    have l : Legal 13 o.home a b := ⟨o.good,o.size,ad,fromA,toB⟩
    let d : Origin 13 := ⟨go o.home a b,l.valid,l.size'⟩
    obtain ⟨c,w,e⟩ := ih (o:=d) (next_dual h j fromA ad) z
    exact ⟨c,(runStep l p).trans w,e⟩

theorem along_vacancies (h : gaps o.home=v) (r : play v (p.map Prod.swap)=some u)
    (g : Every (vacancyList u) n) : Hits o (n+2*p.length) := by
  subst v
  obtain ⟨b,s,t⟩ := travel (dual_start o) r
  exact detour s (g b t)

#print axioms along_vacancies
end FourByFour.Schedule
