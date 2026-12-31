/- A legal labelled walk determines a schedule of swaps of tiles and
   individually tracked vacancies. The original labels need not be in
   increasing site order. An event refers to permanent token names. -/
import Schedules
import UnitColumns

namespace FourByFour.Schedule

variable {p q : Script} {m : Move}
def ren (f : Nat → Nat) (u : Script) := u.map (remap f)

theorem rename_swap {f : Nat → Nat} (h : Function.Injective f)
    (m : Move) (i : Nat) : switch (remap f m) (f i)=f (switch m i) := by
  simp only [switch,remap,h.eq_iff]
  split_ifs <;> rfl

theorem seek {f : Nat → Nat} (h : Function.Injective f) (p : Script) (i : Nat) :
    locate (ren f p) (f i) = f (locate p i) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change switch (remap f a) (locate (ren f p) (f i))=_
    rw [ih,rename_swap h];rfl

theorem mapped {f : Nat → Nat} (h : Function.Injective f) (p : Script) :
    sites (ren f p)=ren f (sites p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change remap f a :: List.map (remap (switch (remap f a))) (sites (ren f p))=_
    rw [ih]
    simp only [sites,ren,List.map_cons,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact Prod.ext (rename_swap h a i.1) (rename_swap h a i.2)

theorem locate_app (p q : Script) (i : Nat) :
    locate (p++q) i=locate p (locate q i) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,locate,ih,locate]

theorem sites_app (p q : Script) :
    sites (p++q)=sites p ++ ren (locate p) (sites q) := by
  induction p with
  | nil => simp [sites,ren,show remap (locate [])=id from rfl]
  | cons a p ih =>
    rw [List.cons_append,sites,ih,List.map_append,sites,List.cons_append]
    simp only [ren,List.map_map]
    rfl

theorem size_sites (p : Script) : (sites p).length=p.length := by
  induction p <;> simp_all [sites]

def Inside (ρ : Equiv.Perm Nat) := ∀ i, ρ i<16 ↔ i<16
def Parts (s : Board) (p : Script) :=
  ∀ x ∈ p, x.1∈s ∧ x.2∉s ∧ x.2<16

theorem embed (s : Board) (u : Script) (ρ : Equiv.Perm Nat) (f : Inside ρ)
    (e : play (s.map ρ) u=some s) :
    ∃ p, Parts s p ∧ u=ren ρ (sites p) ∧ ∀ i∈s, ρ (locate p i)=i := by
  induction u generalizing ρ with
  | nil =>
    have t : s.map ρ=s.map id := (Option.some.inj e).trans (List.map_id s).symm
    exact ⟨[],by simp [Parts],rfl,List.map_eq_map_iff.mp t⟩
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨ad,h,k,rest⟩ := Spin.play_cons e
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let j := ρ.symm b
    have v : ρ j=b := ρ.apply_symm_apply _
    have hj : j∉s := fun ej => k (List.mem_map.mpr ⟨j,ej,v⟩)
    have h₁ := (f i).mp (Spin.adj_data ad).1
    have h₂ := (f j).mp (v.symm ▸ (Spin.adj_data ad).2.1)
    let τ := (Equiv.swap i j).trans ρ
    have t (l : Nat) : τ l = ρ (switch (i,j) l) := by
      simp [τ,Equiv.swap_apply_def,switch]
    have q : Inside τ := by
      intro l
      rw [t,f]
      simp only [switch];split_ifs <;> omega
    have align : (s.map ρ).map (jump (ρ i,b))=s.map τ := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l el
      have z : l≠j := fun a => hj (a ▸ el)
      rw [Function.comp_apply,t]
      simp only [jump,switch,beq_iff_eq,ρ.injective.eq_iff,ite_eq_right z]
      split_ifs <;> simp [v]
    rw [align] at rest
    obtain ⟨p,g,r,done⟩ := ih τ q rest
    refine ⟨(i,j)::p,?_,?_,?_⟩
    · intro m em
      rcases List.mem_cons.mp em with rfl|em
      · exact ⟨hi,hj,h₂⟩
      · exact g m em
    · rw [r,sites]
      simp only [ren,List.map_cons,List.map_map]
      congr 1
      · exact Prod.ext rfl v.symm
    · intro l el
      rw [locate,←t,done l el]

theorem label_parity (s : Board) (h : Parts s p) (g : Spin.Legal (sites p))
    {i : Nat} (t : i∈s) :
    ((locate p i%4+locate p i/4) + (p.map Prod.fst).count i)%2 = (i%4+i/4)%2 := by
  induction p using List.reverseRecOn with
  | nil => simp [locate]
  | append_singleton p m ih =>
    obtain ⟨k,j,_⟩ := h m (by simp)
    have v := ih (fun a y => h a (by simp [y])) (by
      intro a y
      exact g a (by rw [sites_app];simp [y]))
    have r := Spin.adj_data (g (remap (locate p) m) (by rw [sites_app];simp [sites,ren]))
    have q : i≠m.2 := fun e => j (e ▸ t)
    rw [locate_app,locate,locate,List.map_append,List.count_append,List.map_singleton]
    by_cases a : i=m.1
    · simp only [switch,a,↓reduceIte,List.count_singleton_self]
      unfold remap at r
      simp only at r
      rw [a] at v
      omega
    · simp [switch,a,q,Ne.symm a]
      exact v

theorem tokens {s : Board} (e : play s p=some s) :
    ∃ u, Parts s u ∧ p=sites u ∧
      ∀ i∈s, locate u i=i ∧ (u.map Prod.fst).count i%2=0 := by
  have z : play (s.map (Equiv.refl Nat)) p=some s := by simpa using e
  obtain ⟨u,h,r,v⟩ := embed s p (Equiv.refl Nat) (fun _ => Iff.rfl) z
  have a : p=sites u := by
    rw [r,ren,show remap (Equiv.refl Nat)=id from rfl,List.map_id]
  clear r
  subst p
  refine ⟨u,h,rfl,?_⟩
  intro i hi
  have w : locate u i=i := v i hi
  have g := label_parity s h (Spin.play_legal e) hi
  rw [w] at g
  exact ⟨w,by omega⟩

end FourByFour.Schedule
