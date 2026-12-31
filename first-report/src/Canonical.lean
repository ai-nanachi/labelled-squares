/- First occurrence naming. The token picked at a new site receives twice
   the current time, plus one in the vacancy case. No permutation table
   or choice of order of the physical labels is needed. -/
import EventCodes

namespace FourByFour.Schedule
variable {p q t : Script} {s : Board} {m : Move} {f : Nat → Nat}

def index (r : List Nat) (i : Nat) : Nat :=
  if i∈r then r.idxOf i else r.length + i

theorem index_inj (r : List Nat) : Function.Injective (index r) := by
  intro a b eq
  by_cases h : a∈r
  · rw [index,ite_eq_left h] at eq
    by_cases k : b∈r
    · rw [index,ite_eq_left k] at eq
      have v := List.getElem?_idxOf h
      rw [eq,List.getElem?_idxOf k] at v
      exact (Option.some.inj v).symm
    · rw [index,ite_eq_right k] at eq
      have := List.idxOf_lt_length_of_mem h
      omega
  · rw [index,ite_eq_right h] at eq
    by_cases k : b∈r
    · rw [index,ite_eq_left k] at eq
      have := List.idxOf_lt_length_of_mem k
      omega
    · rw [index,ite_eq_right k] at eq;omega

def name (s : Board) (p : Script) (i : Nat) :=
  if i∈s then 2*index (p.map Prod.fst) i else 2*index (p.map Prod.snd) i+1

theorem name_inj (s : Board) (p : Script) : Function.Injective (name s p) := by
  intro a b h
  unfold name at h
  split_ifs at h
  · exact index_inj (p.map Prod.fst) (by omega)
  · omega
  · omega
  · exact index_inj (p.map Prod.snd) (by omega)

theorem fst_map (p : Script) : (ren f p).map Prod.fst=(p.map Prod.fst).map f := by
  simp only [ren,List.map_map];rfl
theorem snd_map (p : Script) : (ren f p).map Prod.snd=(p.map Prod.snd).map f := by
  simp only [ren,List.map_map];rfl

theorem few (hp : Parts s p) (g : Motion.Good s) (size : s.length=13) :
    (blanks p).length ≤ 3 := by
  have outside (i : Nat) (h : i∈blanks p) : i∉s ∧ i<16 := by
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp ((distinct_mem _ _).mp h)
    exact (hp x k).2
  have d : (s++blanks p).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨g.different,distinct_nodup _,?_⟩
    intro i h j k v
    subst j
    exact (outside i k).1 h
  have l : s++blanks p ⊆ List.range 16 := by
    intro i h
    exact List.mem_range.mpr ((List.mem_append.mp h).elim (g.on i) (fun k => (outside i k).2))
  have := d.length_le_of_subset l
  rw [List.length_append,List.length_range,size] at this
  omega

theorem few_images (f : Nat → Nat) (k : (blanks p).length ≤ 3) :
    (blanks (ren f p)).length ≤ 3 := by
  have sub : blanks (ren f p) ⊆ (blanks p).map f := by
    intro i h
    rw [blanks,distinct_mem,snd_map] at h
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem ((distinct_mem _ _).mpr v)
  have t := (distinct_nodup _).length_le_of_subset sub
  rw [List.length_map] at t
  exact t.trans k

theorem old_or_fresh {r : Script} {a : Move} (e : p=q++a::r) (k : Move → Nat) :
    k a∈q.map k ∨ index (p.map k) (k a)=q.length := by
  by_cases h : k a ∈ q.map k
  · exact Or.inl h
  right
  rw [e,List.map_append,List.map_cons,index,ite_eq_left (by simp),
      List.idxOf_append,ite_eq_right h,List.idxOf_cons_self,List.length_map,Nat.zero_add]

theorem vacancy_slot {r : Script} {a : Move} (e : p=q++a::r)
    (small : (blanks p).length≤3) (u : a.2∉blanks q) :
    (blanks q).length<3 := by
  have h : (a.2::blanks q).Nodup := List.nodup_cons.mpr ⟨u,distinct_nodup _⟩
  have sub : a.2::blanks q ⊆ blanks p := by
    intro i hi
    simp only [e,blanks,distinct_mem,List.map_append,List.map_cons,List.mem_cons,List.mem_append] at hi ⊢
    exact hi.elim (fun v => .inr (.inl v)) .inl
  exact (h.length_le_of_subset sub).trans small

def Follows (p : Script) := ∀ u a v, p=u++a::v → a∈offers u

theorem follows (g : Motion.Good s) (sz : s.length=13) (hp : Parts s p) :
    Follows (ren (name s p) p) := by
  intro left m right h
  let f := name s p
  obtain ⟨q,u,eq,eq₁,eq₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨a,r,v,rfl,_⟩ := List.map_eq_cons_iff.mp eq₂
  subst u
  have k := hp a (by rw [eq];simp)
  rw [← eq₁]
  change remap f a ∈ offers (ren f q)
  have L : f a.1∈(2*(ren f q).length)::tiles (ren f q) := by
    rw [List.mem_cons,tiles,distinct_mem,fst_map]
    rcases old_or_fresh eq Prod.fst with d|d
    · exact Or.inr (List.mem_map_of_mem d)
    · left
      simp only [ren,List.length_map,f,name,ite_eq_left k.1,d]
  have B : f a.2∈blanks (ren f q) ∨
      (f a.2=2*(ren f q).length+1 ∧ (blanks (ren f q)).length < 3) := by
    by_cases b : f a.2∈blanks (ren f q)
    · exact Or.inl b
    right
    have u := vacancy_slot
      (p:=ren f p) (q:=ren f q) (a:=remap f a) (r:=ren f r)
      (by unfold ren; exact (congrArg (List.map (remap f)) eq).trans (by simp))
      (few_images f (few hp g sz)) b
    refine ⟨?_,u⟩
    rcases old_or_fresh eq Prod.snd with d|d
    · exact (b (by rw [blanks,distinct_mem,snd_map];exact List.mem_map_of_mem d)).elim
    · simp only [ren,List.length_map,f,name,ite_eq_right k.2.1,d]
  unfold offers
  apply List.mem_flatMap.mpr
  refine ⟨f a.1,L,List.mem_map.mpr ⟨f a.2,?_,rfl⟩⟩
  split
  · rw [List.mem_cons]
    exact B.elim .inr (fun t => .inl t.1)
  · rename_i j
    exact B.resolve_right fun v => j v.2

structure Returns (p : Script) : Prop where
  disjoint : ∀ i ∈ p.map Prod.fst, i ∉ p.map Prod.snd
  home : ∀ i ∈ p.map Prod.fst, locate p i=i
  even : ∀ i ∈ p.map Prod.fst, (p.map Prod.fst).count i%2=0

theorem reflect {f : Nat → Nat} (hf : Function.Injective f) (h : Returns p) : Returns (ren f p) := by
  constructor
  · intro a ha he
    rw [fst_map] at ha
    rw [snd_map] at he
    obtain ⟨i,k,rfl⟩ := List.mem_map.mp ha
    exact h.disjoint i k ((List.mem_map_of_injective hf).mp he)
  · intro i hi
    rw [fst_map] at hi
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp hi
    rw [seek hf,h.home j k]
  · intro i hi
    rw [fst_map] at hi ⊢
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp hi
    rw [List.count_map_of_injective _ _ hf,h.even _ k]

theorem abstract_moves {s : Board} (g : Motion.Good s) (sz : s.length=13) (e : play s p=some s) :
    ∃ f : Nat → Nat, Function.Injective f ∧ ∃ v, Follows v ∧ Returns v ∧ sites v=ren f p := by
  obtain ⟨u,r,rfl,k⟩ := tokens e
  have f (i) (hi : i∈u.map Prod.fst) : i∈s := by
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hi
    exact (r a h).1
  have m : Returns u := by
    constructor
    · intro i hi v
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp v
      exact (r a h).2.1 (f _ hi)
    · exact fun i h => (k _ (f i h)).1
    · exact fun i h => (k _ (f i h)).2
  exact ⟨name s u,name_inj s u,_,follows g sz r,reflect (name_inj s u) m,mapped (name_inj s u) _⟩

end FourByFour.Schedule
