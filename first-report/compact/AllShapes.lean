import SharpLength
import SchedulesData
import Mathlib.Data.List.Sublists
import Mathlib.SetTheory.Cardinal.Finite

/- EventCodes.lean -/
section FileEventCodes
/- A legal labelled walk determines a schedule of swaps of tiles and
   individually tracked vacancies. The original labels need not be in
   increasing site order. An event refers to permanent token names. -/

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
end FileEventCodes

/- Canonical.lean -/
section FileCanonical
/- First occurrence naming. The token picked at a new site receives twice
   the current time, plus one in the vacancy case. No permutation table
   or choice of order of the physical labels is needed. -/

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
end FileCanonical

/- Credits.lean -/
section FileCredits
/- An active token which has not yet returned needs at least one
   further swap. Even parity may require two. Summing those individual
   requirements gives an admissible pruning criterion. -/

namespace FourByFour.Schedule
variable {s : Board} {p q u : Script} {m : Move} {i : Nat}

theorem idle (a : i∉p.map Prod.fst) (b : i∉p.map Prod.snd) : locate p i=i := by
  induction p with
  | nil => rfl
  | cons m t ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at a b
    rw [locate,ih a.2 b.2,switch,ite_eq_right a.1,ite_eq_right b.1]

theorem individual (h : Returns (p++q)) (k : i∈p.map Prod.fst) :
    need p i ≤ (q.map Prod.fst).count i := by
  have in0 : i∈(p++q).map Prod.fst := by rw [List.map_append];exact List.mem_append.mpr (.inl k)
  have a := h.even _ in0
  rw [List.map_append,List.count_append] at a
  by_cases t : i∈q.map Prod.fst
  · have := List.count_pos_iff.mpr t
    unfold need;split_ifs <;> omega
  · have z : i∉q.map Prod.snd := fun v => h.disjoint _ in0
      (by rw [List.map_append];exact List.mem_append.mpr (.inr v))
    have g := h.home _ in0
    rw [locate_app,idle t z] at g
    have r : (q.map Prod.fst).count i=0 := List.count_eq_zero.mpr t
    unfold need;rw [g];split_ifs <;> omega

def mass (l w : List Nat) := (l.map fun i => w.count i).sum

theorem mass_step (w : List Nat) (b : Nat) {l : List Nat} (d : l.Nodup) :
    mass l (b::w) = mass l w + if b∈l then 1 else 0 := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have u := List.nodup_cons.mp d
    have z := ih u.2
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    rw [z,List.count_cons]
    by_cases e : b=a
    · subst a
      simp only [beq_self_eq_true,↓reduceIte,eq_self,true_or,ite_eq_right u.1];omega
    · simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,↓reduceIte,e,false_or,Nat.add_zero,Nat.add_assoc]

theorem mass_le (w : List Nat) {l : List Nat} (d : l.Nodup) : mass l w≤w.length := by
  induction w with
  | nil => simp [mass]
  | cons b w ih => rw [mass_step _ _ d,List.length_cons];split <;> omega

theorem need_sum (p w : Script) (l : List Nat)
    (h : ∀i∈l, need p i ≤ (w.map Prod.fst).count i) :
    (l.map (need p)).sum ≤ mass l (w.map Prod.fst) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [mass,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih fun a g => h _ (List.mem_cons_of_mem _ g))

theorem balance (h : Returns (p++q)) : debt p≤q.length := by
  have g := need_sum p q (tiles p) (fun _ t => individual h ((distinct_mem ..).mp t))
  have u := mass_le (q.map Prod.fst) (l:=tiles p) (distinct_nodup _)
  rw [List.length_map] at u
  exact g.trans u

theorem paid (h : Returns (p++m::q)) (k : q.length < debt p) :
    pay p m=true := by
  have strict : (q.map Prod.fst).count m.1 < need p m.1 := by
    by_contra! r
    apply k.not_ge
    have le (i : Nat) (a : i∈tiles p) : need p i ≤ (q.map Prod.fst).count i := by
      by_cases z : m.1=i
      · exact z ▸ r
      have x := individual h ((distinct_mem ..).mp a)
      simpa only [List.map_cons,List.count_cons,beq_eq_false_iff_ne.mpr z,
        Bool.false_eq_true,↓reduceIte,Nat.add_zero] using x
    have x := mass_le (q.map Prod.fst) (l:=tiles p) (distinct_nodup _)
    rw [List.length_map] at x
    exact (need_sum p q _ le).trans x
  rw [pay,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨by omega,or_iff_not_imp_left.mpr ?_⟩
  intro neg
  have z : m.1∉q.map Prod.fst := List.count_eq_zero.mp (by omega)
  have v : m.1∈(p++m::q).map Prod.fst := by simp
  have g := h.home _ v
  have u : m.1∉q.map Prod.snd := fun t => h.disjoint _ v (by simp [t])
  rw [locate_app,locate,idle z u,switch,ite_eq_left rfl] at g
  exact g

def Clear (w : Script) :=
  ∀ (l : Script) (m : Move) (r : Script), w=l++m::r → back m l.reverse=false

theorem finish (f : Follows (p++q)) (h : Returns (p++q))
    (clean : Clear (sites (p++q))) (ok : tree p q.length=true) :
    endCheck (sites (p++q))=true := by
  induction q generalizing p with
  | nil =>
    have b := balance h
    rw [List.length_nil,tree,ite_eq_left (show debt p=0 by simpa using b)] at ok
    simpa using ok
  | cons m q ih =>
    have g : m∈offers p := f p m q rfl
    have v := balance h
    rw [List.length_cons] at v
    rw [List.length_cons,tree] at ok
    dsimp only at ok
    rw [ite_eq_right (Nat.not_lt.mpr v)] at ok
    have w := List.all_eq_true.mp ok m g
    have no : (decide (q.length < debt p) && !pay p m)=false := by
      by_cases j : q.length < debt p
      · rw [paid h j];simp
      · simp [j]
    rw [no,Bool.false_or] at w
    have k : sites (p++m::q) = sites p ++ remap (locate p) m ::
        ren (locate p) ((sites q).map (remap (switch m))) := by
      rw [sites_app,sites];rfl
    rw [clean _ _ _ k,Bool.false_or] at w
    rw [show p++m::q=(p++[m])++q by simp] at f h clean ⊢
    exact ih f h clean w

theorem leaves (f : Follows p) (h : Returns p) (clean : Clear (sites p))
    (ok : tree [] p.length=true) : endCheck (sites p) = true :=
  finish (p:=[]) f h clean ok

#print axioms leaves
end FourByFour.Schedule
end FileCredits

/- Forbidden.lean -/
section FileForbidden
/- Geometric exclusion of odd triangles and of two distinct sites
   sharing three neighbours. These tests act on abstract labels only. -/

namespace FourByFour.Schedule
variable {s : Board} {p q w : Script} {m : Move} {f : Nat → Nat} {i j k : Nat}

theorem flip_adj {a b : Nat} (h : adjacent a b=true) : adjacent b a=true := by
  simp [adjacent] at h ⊢
  omega

def common (a b : Nat) := (List.range 16).filter fun i => adjacent a i && adjacent b i

def localCheck (a b : Nat) :=
  (a==b || (common a b).length≤2) &&
    (!adjacent a b || (common a b).isEmpty)

set_option maxHeartbeats 4000000 in
theorem geometry : (List.range 16).all
    (fun a => (List.range 16).all (localCheck a))=true := by decide +kernel

theorem neighbour (hf : Function.Injective f) (h : Spin.Legal w)
    (t : k∈neighbours (ren f w) (f i)) : ∃ j, f j=k ∧ adjacent i j=true := by
  rw [neighbours,distinct_mem,List.mem_filterMap] at t
  obtain ⟨m,u,z⟩ := t
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u
  simp only [remap,beq_iff_eq,hf.eq_iff] at z
  have ad := h a ha
  split at z
  · rename_i e
    subst i
    exact ⟨a.2,Option.some.inj z,ad⟩
  · split at z
    · rename_i e
      subst i;exact ⟨a.1,Option.some.inj z,flip_adj ad⟩
    · contradiction

theorem physical (hf : Function.Injective f) (h : Spin.Legal w)
    (hi : i<16) (hj : j<16) : clashes (ren f w) (f i) (f j)=false := by
  by_cases ij : i=j
  · subst j;simp [clashes]
  have t := List.all_eq_true.mp (List.all_eq_true.mp geometry _ (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [localCheck,beq_eq_false_iff_ne.mpr ij,Bool.false_or,Bool.and_eq_true,
     decide_eq_true_eq,Bool.or_eq_true] at t
  let v := (neighbours (ren f w) (f i)).filter
    (fun x => (neighbours (ren f w) (f j)).contains x)
  have u : v ⊆ (common i j).map f := by
    intro l hl
    obtain ⟨k,e,ad⟩ := neighbour hf h (List.mem_filter.mp hl).1
    obtain ⟨k',e',ad'⟩ := neighbour hf h
      (List.contains_iff_mem.mp (List.mem_filter.mp hl).2)
    have same := hf (e.trans e'.symm)
    subst k'
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr
      (Spin.adj_data ad).2.1,Bool.and_eq_true_iff.mpr ⟨ad,ad'⟩⟩,e⟩
  have d : v.Nodup := (distinct_nodup _).filter _
  have r := d.length_le_of_subset u
  rw [List.length_map] at r
  have small := r.trans t.1
  have eq : (neighbours (ren f w) (f i)).contains (f j)=false ∨ v.isEmpty=true := by
    by_cases e : f j∈neighbours (ren f w) (f i)
    · obtain ⟨l,g,ad⟩ := neighbour hf h e
      have k := hf g
      subst l
      have empty : (common i j).isEmpty = true := t.2.resolve_left (by simp [ad])
      have y : common i j=[] := List.isEmpty_iff.mp empty
      rw [y] at r
      right
      simp at r;exact List.isEmpty_iff.mpr r
    · exact .inl (by simpa using e)
  unfold clashes
  rw [ite_eq_right (hf.ne ij)]
  change (_ && !v.isEmpty || decide (2<v.length))=false
  have y : decide (2<v.length)=false := decide_eq_false (Nat.not_lt.mpr small)
  rw [y,Bool.or_false]
  rcases eq with eq|eq
  · rw [eq,Bool.false_and]
  · rw [eq];simp

theorem incarnate (hf : Function.Injective f) (h : Spin.Legal w) :
    inadmissible (ren f w)=false := by
  have r {j} (t : j∈distinct ((ren f w).map Prod.fst)) : ∃ i, i<16 ∧ f i=j := by
    rw [distinct_mem,fst_map] at t
    obtain ⟨i,k,e⟩ := List.mem_map.mp t
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp k
    exact ⟨_,(Spin.adj_data (h _ hx)).1,e⟩
  unfold inadmissible
  apply List.any_eq_false.mpr
  intro a ha bad
  obtain ⟨b,hb,v⟩ := List.any_eq_true.mp bad
  obtain ⟨i,u,rfl⟩ := r ha
  obtain ⟨j,t,rfl⟩ := r hb
  exact Bool.false_ne_true ((physical hf h u t).symm.trans v)

#print axioms incarnate
end FourByFour.Schedule
end FileForbidden

/- Shortening.lean -/
section FileShortening
/- A shortest nonzero homology class admits no cancellation, even
   across a run of independent moves or at a rotated cutting point. -/

namespace FourByFour.Schedule
open FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Realize LabelledSquare.Hull

variable {w p q : Script} {m : Move} {t s : Board} {a b c d : Nat}

theorem splitPlay (e : play s (p++q)=some t) :
    ∃ r, play s p=some r ∧ play r q=some t := by
  induction p generalizing s with
  | nil => exact ⟨s,rfl,e⟩
  | cons m p ih =>
    obtain ⟨u,v,z,j⟩ := Spin.play_cons e
    obtain ⟨r,h,k⟩ := ih j
    refine ⟨r,?_,k⟩
    rw [play,ite_eq_left];exact h
    simp [u,v,z]

theorem cost_cons (s : Board) (a b : Nat) (w : Script) :
    count 13 s ((a,b)::w) = price (code 13 s) (code 13 (go s a b)) +
      count 13 (go s a b) w := by
  simp only [count,sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]

theorem shorten (g : Motion.Good s) (sz : s.length=13)
    (e : play s (m::w)=some t) (k : back m w=true) :
    ∃ q, play s q=some t ∧ q.length+2=w.length+1 ∧ count 13 s (m::w)=count 13 s q := by
  obtain ⟨a,b⟩ := m
  induction w generalizing s with
  | nil => contradiction
  | cons u w ih =>
    obtain ⟨l,d⟩ := unstep g sz e
    obtain ⟨c,f⟩ := u
    obtain ⟨v,z⟩ := unstep l.valid l.size' d
    rw [back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at k
    rcases k with h|⟨indep,k⟩
    · simp only [opposite,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [l.undo] at z
      refine ⟨w,z,rfl,?_⟩
      rw [cost_cons,cost_cons,l.undo,←add_assoc,
        price_cancel (code_valid g sz) (code_valid l.valid l.size') (next_play l),zero_add]
    · simp only [apart,Bool.and_eq_true,bne_iff_ne] at indep
      obtain ⟨⟨⟨ac,af⟩,bc⟩,bf⟩ := indep
      have j := l.reverse.survives v bc af
      rw [l.undo] at j
      have h := j.survives l ac.symm bf.symm
      have align := l.twoWays j ac
      have u : play (go s c f) ((a,b)::w)=some t := by
        rw [runStep h,←align,z]
      obtain ⟨r,y,num,ok⟩ := ih j.valid j.size' u k
      refine ⟨(c,f)::r,by rw [runStep j,y],by simp;omega,?_⟩
      have eq := price_square (code_valid g sz) (code_valid l.valid l.size')
        (code_valid j.valid j.size') (code_valid v.valid v.size')
        (next_play l) (next_play v) (next_play j) (by rw [align];exact next_play h)
      rw [cost_cons,cost_cons,←add_assoc,eq,add_assoc,align,cost_cons,←ok,cost_cons]

structure Essential (s : Board) (w : Script) : Prop where
  good : Motion.Good s
  size : s.length=13
  eight : w.length=8
  loop : play s w=some s
  nz : count 13 s w ≠ 0

theorem Essential.rotate (h : Essential s (p++q)) : ∃ t, Essential t (q++p) := by
  obtain ⟨r,u,v⟩ := splitPlay h.loop
  obtain ⟨g,sz⟩ := runEnd h.good h.size u
  refine ⟨r,g,sz,?_,(Spin.play_append v p).trans u,?_⟩
  · simpa [List.length_append,Nat.add_comm] using h.eight
  · rw [count_add 13 v,add_comm,←count_add 13 u]
    exact h.nz

theorem Essential.front (h : Essential s (m::w)) : back m w=false := by
  by_contra! bad
  obtain ⟨r,q,v,e⟩ := shorten h.good h.size h.loop (by simpa using bad)
  have l := h.eight
  rw [List.length_cons] at l
  exact h.nz (e.trans (LabelledSquare.Shortest.short_sum h.good h.size q (by omega)))

theorem Essential.cyclic (h : Essential s w) : loopCut w=false := by
  rw [loopCut,List.any_eq_false]
  intro i _
  have u : Essential s (w.take i ++ w.drop i) := by rw [List.take_append_drop];exact h
  obtain ⟨r,g⟩ := Essential.rotate (p:=w.take i) (q:=w.drop i) u
  generalize w.drop i ++ w.take i=z at g ⊢
  cases z with
  | nil => simp [cut]
  | cons m w => simp [cut,g.front]

theorem flipApart (h : apart m (a,b)=true) : apart (opposite m) (a,b)=true := by
  simp only [apart,opposite,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.2,h.2⟩,h.1.1.1⟩,h.1.1.2⟩

theorem backwards (r : Script) (h : back m q=true) (e : back (opposite m) r=true) :
    ∃ u v, q.reverse++r=u++opposite m::v ∧ back (opposite m) v=true := by
  induction q generalizing r with
  | nil => contradiction
  | cons a q ih =>
    rw [back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
    rcases h with eq|⟨j,k⟩
    · subst a;exact ⟨q.reverse,r,by simp,e⟩
    have t : back (opposite m) (a::r)=true := by
      obtain ⟨i,d⟩ := a
      rw [back,Bool.or_eq_true]
      exact .inr (Bool.and_eq_true_iff.mpr ⟨flipApart j,e⟩)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::r) k t

theorem Essential.clear (h : Essential s w) : Clear w := by
  intro l m r z
  by_contra! bad
  have k : back (opposite m) (m::r)=true := by
    obtain ⟨a,b⟩ := m
    simp [back,opposite]
  obtain ⟨u,v,j,g⟩ := backwards (m::r) (by simpa using bad : back m l.reverse=true) k
  rw [List.reverse_reverse] at j
  rw [z,j] at h
  obtain ⟨_,t⟩ := h.rotate
  have q : back (opposite m) (v++u)=false := t.front
  have more (m : Move) (l : Script) (a : back m l=true) : back m (l++u)=true := by
    induction l with
    | nil => contradiction
    | cons b l ih =>
      rw [back,Bool.or_eq_true,Bool.and_eq_true] at a
      rw [List.cons_append,back,Bool.or_eq_true,Bool.and_eq_true]
      exact a.imp_right fun c => ⟨c.1,ih c.2⟩
  exact Bool.false_ne_true (q.symm.trans (more _ _ g))

end FourByFour.Schedule
end FileShortening

/- Selection.lean -/
section FileSelection
/- Coupling the abstract decision tree to a nonzero integral class
   of eight real slides. All tests used for pruning are necessary. -/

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
end FileSelection

/- Embedding.lean -/
section FileEmbedding
/- The 19 abstract patterns left by geometric pruning are one double
   lap, sixteen orderings on four cyclic sites, and two phases of a cross.
   Here we test only the possible embeddings of a face and of a cross. -/

namespace FourByFour.Schedule
variable {w p : Script} {s : Board} {a b c d e : Nat}

theorem near_iff : b∈near a ↔ adjacent a b=true := by
  rw [near,List.mem_filter]
  exact ⟨And.right,fun t => ⟨List.mem_range.mpr (Spin.adj_data t).2.1,t⟩⟩

def allFaces := (List.range 16).all testFaces
def allArms := (List.range 16).all testArms

theorem checkAround (h : allFaces=true)
    (ab : adjacent a b=true) (bc : adjacent b c=true)
    (cd : adjacent c d=true) (da : adjacent d a=true) (ac : a≠c) (bd : b≠d)
    (t : w∈around a b c d) : isTurn w=true := by
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (Spin.adj_data ab).1)
  have hb := List.all_eq_true.mp ha b (near_iff.mpr ab)
  have hc := List.all_eq_true.mp hb c (near_iff.mpr bc)
  have hd := List.all_eq_true.mp hc d (near_iff.mpr cd)
  simp only [quadOK,da,bne_iff_ne.mpr ac,bne_iff_ne.mpr bd,Bool.and_true,↓reduceIte] at hd
  exact List.all_eq_true.mp hd w t

theorem checkCross (h : allArms=true)
    (ba : adjacent b a=true) (bc : adjacent b c=true)
    (bd : adjacent b d=true) (be : adjacent b e=true)
    (ac : a≠c) (ad : a≠d) (ae : a≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) :
    accepted (fork a b c d e)=true ∧ accepted (startMid (fork a b c d e))=true := by
  have hb := List.all_eq_true.mp h b (List.mem_range.mpr (Spin.adj_data ba).1)
  have ha := List.all_eq_true.mp hb a (near_iff.mpr ba)
  have hc := List.all_eq_true.mp ha c (near_iff.mpr bc)
  have hd := List.all_eq_true.mp hc d (near_iff.mpr bd)
  have he := List.all_eq_true.mp hd e (near_iff.mpr be)
  simpa [crossOK,ac,ad,ae,cd,ce,de] using he

theorem faithful {f : Nat → Nat} (t : w=ren f p)
    (q : a ∈ w.map Prod.fst) : f (Function.invFun f a)=a := by
  rw [t,fst_map] at q
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp q
  exact Function.invFun_eq ⟨j,rfl⟩

theorem different {f : Nat → Nat} (t : w=ren f p)
    (ha : a ∈ w.map Prod.fst) (hb : b ∈ w.map Prod.fst) (ne : a≠b) :
    Function.invFun f a≠Function.invFun f b := by
  intro h
  exact ne ((faithful t ha).symm.trans ((congrArg f h).trans (faithful t hb)))

theorem unrename {f : Nat → Nat} (hf : Function.Injective f) (t : w=ren f p) :
    p=ren (Function.invFun f) w := by
  rw [t,ren,ren,List.map_map]
  have v : remap (Function.invFun f) ∘ remap f=id := by
    funext m
    exact Prod.ext (Function.leftInverse_invFun hf m.1) (Function.leftInverse_invFun hf m.2)
  rw [v,List.map_id]

theorem along {f : Nat → Nat} (l : Spin.Legal (ren f w)) (h : (a,b) ∈ w) :
    adjacent (f a) (f b)=true :=
  l (remap f (a,b)) (List.mem_map_of_mem h)

/-- Double lap is detected by the four sites of the first circuit. -/
def twice (a b c d : Nat) : Script := [(a,b),(b,c),(c,d),(d,a),(a,b),(b,c),(c,d),(d,a)]
def Double (p : Script) := ∃ a b c d, p=twice a b c d

theorem around_info (h : w ∈ around a b c d) :
    (a,b)∈w ∧ (b,c)∈w ∧ (c,d)∈w ∧ (d,a)∈w := by
  simp only [around,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem faceCase {f : Nat → Nat} (fcheck : allFaces=true)
    (t : w=ren f p) (hs : Spin.Legal (ren (Function.invFun f) w))
    (h : w∈around a b c d) (ac : a≠c) (bd : b≠d) :
    isTurn (ren (Function.invFun f) w)=true := by
  obtain ⟨ab,bc,cd,da⟩ := around_info h
  have hu := different t (a:=a) (b:=c)
    (List.mem_map_of_mem ab) (List.mem_map_of_mem cd) ac
  have hv := different t (a:=b) (b:=d)
    (List.mem_map_of_mem bc) (List.mem_map_of_mem da) bd
  exact checkAround fcheck (along hs ab) (along hs bc) (along hs cd) (along hs da) hu hv
    (List.mem_map_of_mem (f:=ren (Function.invFun f)) h)

theorem armCase {f : Nat → Nat} (fcheck : allArms=true)
    (t : w=ren f p) (hs : Spin.Legal (ren (Function.invFun f) w))
    (h : w=fork a b c d e ∨ w=startMid (fork a b c d e))
    (ac : a≠c) (ad : a≠d) (ae : a≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) :
    accepted (ren (Function.invFun f) w)=true := by
  have ha : (a,b)∈w ∧ (c,b)∈w ∧ (d,b)∈w ∧ (e,b)∈w := by
    rcases h with h|h <;> rw [h] <;> simp [fork,startMid]
  obtain ⟨a₁,c₁,d₁,e₁⟩ := ha
  have a₂ : a∈w.map Prod.fst := List.mem_map_of_mem a₁
  have c₂ : c∈w.map Prod.fst := List.mem_map_of_mem c₁
  have d₂ : d∈w.map Prod.fst := List.mem_map_of_mem d₁
  have e₂ : e∈w.map Prod.fst := List.mem_map_of_mem e₁
  have k := checkCross fcheck (flip_adj (along hs a₁)) (flip_adj (along hs c₁))
    (flip_adj (along hs d₁)) (flip_adj (along hs e₁))
    (different t a₂ c₂ ac) (different t a₂ d₂ ad) (different t a₂ e₂ ae)
    (different t c₂ d₂ cd) (different t c₂ e₂ ce) (different t d₂ e₂ de)
  rcases h with h|h
  · rw [h];exact k.1
  · rw [h];exact k.2

def patternTest (w : Script) : Bool :=
  w==twice 0 1 3 5 ||
  (around 0 1 3 4).contains w || (around 0 1 5 2).contains w ||
  (around 0 1 2 3).contains w || w==fork 0 1 3 4 7 || w==startMid (fork 9 0 1 2 5)

theorem pattern_test : patterns.all patternTest=true := by decide +kernel

theorem alternatives (fcheck : allFaces=true) (acheck : allArms=true)
    (t : Templates p) (l : Spin.Legal p) : Double p ∨ accepted p=true := by
  obtain ⟨f,hf,k⟩ := t
  have ep : p=ren (Function.invFun f) (ren f p) := unrename hf rfl
  have u : Spin.Legal (ren (Function.invFun f) (ren f p)) := by rw [←ep];exact l
  have e := List.all_eq_true.mp pattern_test _ k
  simp only [patternTest,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at e
  rcases e with ((((h|h)|h)|h)|h)|h
  · left
    rw [ep,h]
    exact ⟨Function.invFun f 0,Function.invFun f 1,Function.invFun f 3,Function.invFun f 5,rfl⟩
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep]
    exact armCase acheck rfl u (.inl h) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · right;rw [ep]
    exact armCase acheck rfl u (.inr h) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

#print axioms alternatives
end FourByFour.Schedule
end FileEmbedding

/- KernelWord.lean -/
section FileKernelWord
/- The finite test in Embedding is connected to the actual homology
   class, including the initial occupied labels of a nonzero winding. -/

namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Realize LabelledSquare.Reading LabelledSquare.Motion
open CategoryTheory
variable {w : Script} {s t : FourByFour.Board} {a b c d i : Nat}

theorem entered (e : play s w=some t) (h : atStart i w=true) : i∈s := by
  induction w generalizing s with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨_,u,_,k⟩ := Spin.play_cons e
    rw [atStart,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at h
    rcases h with rfl|⟨j,h⟩
    · exact u
    obtain ⟨x,k,r⟩ := List.mem_map.mp (ih k h)
    rw [jump] at r
    split at r
    · contradiction
    · exact r ▸ k

theorem lap_closed (e : play s [(a,b),(b,c),(c,d),(d,a)]=some t) :
    t=s := by
  obtain ⟨_,_,hb,g⟩ := Spin.play_cons e
  obtain ⟨_,_,hc,k⟩ := Spin.play_cons g
  obtain ⟨_,_,hd,_⟩ := Spin.play_cons k
  rw [←Spin.play_map e]
  refine Eq.trans ?_ (List.map_id s)
  apply List.map_congr_left
  intro i hi
  by_cases h : i=a
  · subst i;simp [trace,jump]
  have ib : i≠b := fun hi' => hb (hi' ▸ hi)
  have mem : i∈s.map (jump (a,b)) := List.mem_map.mpr ⟨i,hi,by simp [jump,h]⟩
  have ic : i≠c := fun u => hc (u ▸ mem)
  have mem' : i∈(s.map (jump (a,b))).map (jump (b,c)) :=
    List.mem_map.mpr ⟨i,mem,by simp [jump,ib]⟩
  have id' : i≠d := fun v => hd (v ▸ mem')
  simp [trace,jump,h,ib,ic,id']

theorem noLap (h : Essential s w) : ¬Double w := by
  rintro ⟨u,v,j,k,rfl⟩
  let p := [(u,v),(v,j),(j,k),(k,u)]
  have e : play s (p++p)=some s := h.loop
  obtain ⟨t,g,_⟩ := splitPlay e
  have t0 := lap_closed g
  subst t
  have a := Shortest.short_sum h.good h.size g (by change 4<8;decide)
  apply h.nz
  change Realize.count 13 s (p++p)=0
  rw [Realize.count_add 13 g,a,zero_add]

def KernelWord (w : Script) : Prop :=
  w.length=8 ∧ ∃ (o : Origin 13) (e : play o.home w=some o.home),
    liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem genuine (o : Origin 13) (e : play o.home w=some o.home) (len : w.length=8)
    (hx : liftClass o e (1:ℤ)≠0) : Essential o.home w := by
  refine ⟨o.good,o.size,len,e,?_⟩
  intro h
  have r : Shortest.grid (onBoard o.good o.size) e=0 := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Limits.zero_comp]
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) e).trans h
  apply hx
  rw [Shortest.actual,Shortest.classOf,r,Limits.zero_comp]
  rfl

theorem noTurn (o : Origin 13) (e : play o.home w=some o.home)
    (k : centreH 13 (liftClass o e (1:ℤ))=0)
    {i j : Nat} (hi : i∈o.home) (hj : j∈o.home) (ne : i≠j) :
    turns i j w=0 := by
  rw [←seats_list _ o.size] at hi hj
  obtain ⟨a,ha⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hj
  have t : a≠b := by rintro rfl; exact ne (ha.symm.trans hb)
  have u := winding_loop o e t
  rw [ha,hb,k,map_zero] at u
  exact u.symm

theorem vanish_turn (o : Origin 13) (e : play o.home w=some o.home)
    (k : centreH 13 (liftClass o e (1:ℤ))=0) : isTurn w=false := by
  cases w with
  | nil => rfl
  | cons m u =>
    cases u with
    | nil => rfl
    | cons b v =>
      cases v with
      | nil => rfl
      | cons c r =>
        by_contra! z
        simp only [isTurn,Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne] at z
        exact z.2 (noTurn o e k (entered e z.1.1.2) (entered e z.1.2) z.1.1.1)

theorem only_if (k : tree [] 8=true) (fc : allFaces=true) (ac : allArms=true)
    (h : KernelWord w) : w∈family := by
  obtain ⟨n,o,e,t,u⟩ := h
  have a := genuine o e n t
  have b := (alternatives fc ac (cover k a) (Spin.play_legal e)).resolve_left (noLap a)
  rw [accepted,vanish_turn o e u,Bool.false_or] at b
  exact List.contains_iff_mem.mp b

#print axioms only_if
end FourByFour.Schedule
end FileKernelWord

/- RealOrbit.lean -/
section FileRealOrbit
/- Each individual template admitted by the placement test is realized
   in singular homology. The certificate carries a path to its starting
   occupancy. Changing access paths only conjugates the Clifford word. -/

noncomputable section
namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Realize LabelledSquare.Reading LabelledSquare.Motion
open CategoryTheory
variable {w : Script} {s : FourByFour.Board}

theorem signs (g : Spin.pull (w++w++w) [(0,false)]=[(0,true)])
    (x : Spin.V) : Spin.cube w x 0= -x 0 := by
  have h := Spin.dot_pull (w++w++w) [(0,false)] x
  rw [g,Spin.spin_app,Spin.spin_app] at h
  change (-x 0) + Spin.Tri.z = (Spin.cube w x 0) + Spin.Tri.z at h
  have iz (a : Spin.Tri) : a + Spin.Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem records_fee (r : Signal.Reach s) (e : play s w=some s)
    (g : Spin.pull (w++w++w) [(0,false)]=[(0,true)]) : Signal.fee e ≠ 0 := by
  erw [Signal.fee_here r r e]
  intro zero
  let a := Signal.access r
  let y : Spin.V := fun _ => Spin.Tri.p
  have good := (Spin.play_legal (Signal.access_ok r)).proper
  have d := congrArg (fun t : Signal.Value => t.act (Spin.spin (undo a) y)) zero
  change Spin.cube (a++w++undo a) (Spin.spin (undo a) y)=Spin.spin (undo a) y at d
  have u := congrArg (Spin.spin a) d
  have gd : Spin.Proper a := good
  simp only [Spin.cube,Spin.spin_app,Spin.forth gd] at u
  have ev := signs g y
  rw [show Spin.cube w y=y from u] at ev
  exact (by decide : Spin.Tri.p ≠ -Spin.Tri.p) ev

theorem records_nonzero (o : Origin 13) (e : play o.home w=some o.home)
    (v : Signal.fee e ≠ 0) : liftClass o e (1:ℤ) ≠ 0 := by
  have lives : Reading.classOf o e ≠ 0 := by
    let p := gridLoop (onBoard o.good o.size) e
    refine Singular.nontrivial (X:=DF 13) Measurement.local_rule p.toContinuousMap
      (p.source.trans p.target.symm) ?_
    intro z
    exact v ((Measurement.walk_total (onBoard o.good o.size) (seats_list _ _) e).symm.trans z)
  have := inclusion_H1 13
  intro h
  apply lives
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) (Crossing.on_one h)
  change liftClass o e ≫ _ = 0 ≫ _ at g
  rw [liftClass,intoSquares,Functor.map_comp,Category.assoc,Category.assoc,
    ← Functor.map_comp,roundtrip,(integral 1).map_id,Category.comp_id,Limits.zero_comp] at g
  rw [g,Limits.zero_comp]

theorem silent_zero (o : Origin 13) (e : play o.home w=some o.home)
    (h : silent o.home w=true) : centreH 13 (liftClass o e (1:ℤ))=0 := by
  apply inject13 o
  rw [map_zero]
  funext k
  have p := onBoard o.good o.size
  have d := Projection.distinct o k.lo k.lt k.hi
  refine (winding_loop o e d).trans ?_
  have u := List.all_eq_true.mp (List.all_eq_true.mp h _
    (p.mem (label o k.i k.lo (k.lt.le.trans k.hi)))) _
    (p.mem (label o k.j (k.lo.trans k.lt.le) k.hi))
  exact eq_of_beq ((Bool.or_eq_true _ _).mp u |>.resolve_left
    (fun j => p.inj.ne d (eq_of_beq j)))

/-- Cyclic reparametrization preserves the actual homology class. -/
theorem KernelWord.rot {p q : Script} (h : KernelWord (p++q)) : KernelWord (q++p) := by
  obtain ⟨len,o,z,nz,hz⟩ := h
  obtain ⟨r,u,v⟩ := splitPlay z
  obtain ⟨g,k⟩ := runEnd o.good o.size u
  let b : Origin 13 := ⟨r,g,k⟩
  have y : play b.home (q++p)=some b.home := (Spin.play_append v p).trans u
  have co : Reading.classOf b y = Reading.classOf o z := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    refine (in_chains (onBoard b.good b.size) (seats_list _ _) y).trans
      (Eq.trans ?_ (in_chains (onBoard o.good o.size) (seats_list _ _) z).symm)
    change Realize.count 13 r (q++p)=Realize.count 13 o.home (p++q)
    rw [Realize.count_add 13 v,Realize.count_add 13 u,add_comm]
  have a : liftClass b y=liftClass o z := by rw [liftClass,liftClass,co]
  refine ⟨by simpa [List.length_append,Nat.add_comm] using len,b,y,?_⟩
  rw [a];exact ⟨nz,hz⟩

/-- The reverse word represents the negative cycle. -/
theorem KernelWord.rev (h : KernelWord w) : KernelWord (undo w) := by
  obtain ⟨len,o,z,nz,hz⟩ := h
  have y := undo_play z
  have route : Route 13 o.home o.home w := ⟨o.good,o.size,_,List.Perm.refl _,z⟩
  have c : Realize.count 13 o.home (w++undo w)=0 := by
    exact (respects (Cells.defSame (Deform.roundTrip route))).trans (by simp [sum,Cells.traceLine])
  rw [Realize.count_add 13 z] at c
  have co : Reading.classOf o y = -Reading.classOf o z := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Preadditive.neg_comp]
    refine (in_chains (onBoard o.good o.size) (seats_list _ _) y).trans ?_
    exact (neg_eq_of_add_eq_zero_right c).symm.trans
      (congrArg Neg.neg (in_chains (onBoard o.good o.size) (seats_list _ _) z).symm)
  have a : liftClass o y= -liftClass o z := by rw [liftClass,liftClass,co,Preadditive.neg_comp]
  have d : liftClass o y (1:ℤ)= -liftClass o z (1:ℤ) := by rw [a];rfl
  refine ⟨by simp [undo,len],o,y,?_⟩
  rw [d,neg_ne_zero,map_neg,hz,neg_zero];exact ⟨nz,rfl⟩

theorem orbit_sound {v : Script} (h : KernelWord v) (t : w∈times v) : KernelWord w := by
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp t
  have z : KernelWord (v.drop i ++ v.take i) :=
    KernelWord.rot (by rw [List.take_append_drop];exact h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl
  · exact z
  · exact z.rev

theorem enough (proof : records.all audit=true) (h : w∈family) : KernelWord w := by
  obtain ⟨⟨v,a⟩,e,tick⟩ := List.mem_flatMap.mp h
  refine orbit_sound (v:=v) ?_ tick
  have t := List.all_eq_true.mp proof _ e
  cases ok : play start a with
  | none => simp [audit,ok] at t
  | some s =>
    simp only [audit,ok,Bool.and_eq_true,beq_iff_eq] at t
    obtain ⟨⟨⟨n,l⟩,q⟩,g⟩ := t
    obtain ⟨u,z⟩ := runEnd Shortest.start13.good Shortest.start13.size ok
    let o : Origin 13 := ⟨s,u,z⟩
    have r : Signal.Reach s := ⟨a,ok⟩
    exact ⟨n,o,l,records_nonzero o l (records_fee r l g),silent_zero o l q⟩

#print axioms enough
end FourByFour.Schedule
end
end FileRealOrbit

/- OptimalShapes.lean -/
section FileOptimalShapes
/- Exact count at the level of chronological slide words.
   The labels may be chosen independently at the initial position.
   Neither time shift nor reversal is factored out. -/

namespace FourByFour.Schedule

/-- A logical, site-number description which makes no reference to
    stored records, access paths, or program execution. -/
def BentCross (w : Script) : Prop :=
  ∃ b ∈ ([5,6,9,10] : List Nat), ∃ a c d e : Nat,
    adjacent b a=true ∧ adjacent b c=true ∧ adjacent b d=true ∧ adjacent b e=true ∧
    a≠c ∧ a≠d ∧ a≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧
    bent a c=true ∧ bent d e=true ∧
    (w=fork a b c d e ∨ w=startMid (fork a b c d e))

theorem positions_iff (w : Script) : w∈starList ↔ BentCross w := by
  simp only [starList,List.mem_flatMap,near_iff]
  constructor
  · rintro ⟨b,hb,a,ha,c,hc,d,hd,e,he,k⟩
    split at k
    · rename_i j
      simp only [Bool.and_eq_true,bne_iff_ne] at j
      obtain ⟨⟨⟨⟨⟨⟨⟨ac,ad⟩,ae⟩,cd⟩,ce⟩,de⟩,l⟩,r⟩ := j
      exact ⟨b,hb,a,c,d,e,ha,hc,hd,he,ac,ad,ae,cd,ce,de,l,r,by simpa using k⟩
    · contradiction
  · rintro ⟨b,hb,a,c,d,e,ha,hc,hd,he,ac,ad,ae,cd,ce,de,l,r,t⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,e,he,by simpa [ac,ad,ae,cd,ce,de,l,r] using t⟩

theorem kernel_iff (w : Script) : KernelWord w ↔ w∈family :=
  ⟨only_if tree_all faces_test arms_test,enough audit_all⟩

theorem by_position (w : Script) : w∈family ↔ w∈starList :=
  ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp into_positions w h),
   fun h => List.contains_iff_mem.mp (List.all_eq_true.mp from_positions w h)⟩

theorem cross_iff (w : Script) : KernelWord w ↔ BentCross w := by
  rw [kernel_iff,by_position,positions_iff]

theorem exact_shape :
    starList.length=128 ∧ starList.Nodup ∧ ∀ w, KernelWord w ↔ w∈starList :=
  ⟨size_stars,unique_stars,fun w => (kernel_iff w).trans (by_position w)⟩

#print axioms cross_iff
#print axioms exact_shape
end FourByFour.Schedule
end FileOptimalShapes

/- EveryStart.lean -/
section FileEveryStart
/- Uniqueness of the initial occupancy and invariance under a
   reassignment of the labels. No reachability hypothesis remains. -/

namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Classification
open CategoryTheory
variable {w : Script} {s t : FourByFour.Board} {i : Nat}

theorem unoccupied (e : play s w=some t) (v : vacant i w=true) : i∉s := by
  induction w generalizing s with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨_,_,hole,k⟩ := Spin.play_cons e
    rw [vacant,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at v
    rcases v with rfl|⟨j,u⟩
    · exact hole
    intro a
    exact ih k u (List.mem_map.mpr ⟨i,a,by simp [jump,j]⟩)

theorem occupancy (o : Origin 13) (e : play o.home w=some t) (k : KernelWord w) :
    o.home.Perm (allowed w) := by
  have len := List.all_eq_true.mp three _ ((kernel_iff _).mp k)
  simp only [Bool.and_eq_true,beq_iff_eq] at len
  have sub : o.home ⊆ allowed w := by
    intro a h
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (o.good.on a h),?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun z => unoccupied e z h)
  apply (List.perm_ext_iff_of_nodup o.good.different (List.nodup_range.filter _)).mpr
  intro a
  refine ⟨fun h => sub h,?_⟩
  intro ha
  by_contra j
  have m : a::o.home ⊆ allowed w := by
    intro b hb;rcases List.mem_cons.mp hb with rfl|h
    · exact ha
    · exact sub h
  have u := (List.nodup_cons.mpr ⟨j,o.good.different⟩).length_le_of_subset m
  rw [List.length_cons,o.size,len.2] at u
  contradiction

theorem missing (o : Origin 13) (e : play o.home w=some t) (k : KernelWord w) :
    gaps o.home=required w := by
  have d := occupancy o e k
  unfold gaps required
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp [d.mem_iff,allowed,ha]

theorem perm_gaps (o b : Origin 13) (h : gaps o.home=gaps b.home) :
    o.home.Perm b.home := by
  apply (List.perm_ext_iff_of_nodup o.good.different b.good.different).mpr
  intro a
  by_cases k : a<16
  · have z : a∈gaps o.home ↔ a∈gaps b.home := by rw [h]
    apply not_iff_not.mp
    simpa [gaps,k] using z
  · exact iff_of_false (fun l => k (o.good.on _ l)) (fun l => k (b.good.on _ l))

theorem same_seats (o b : Origin 13) (h : o.home.Perm b.home) :
    ∃ ρ : Equiv.Perm (Fin 13), Rename.rotated ρ o=b := by
  have d := onBoard b.good b.size
  have pos : ∀ j, ∃ i, seats o.home o.size i=seats b.home b.size j := by
    intro j
    apply List.mem_ofFn.mp
    rw [seats_list];exact h.mem_iff.mpr (d.mem j)
  choose f hf using pos
  have inj : Function.Injective f := by
    intro i j z
    apply d.inj
    rw [←hf,←hf,z]
  let ρ : Equiv.Perm (Fin 13) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp inj)
  have eq : Rename.sites ρ o=seats b.home b.size := funext hf
  have y : (Rename.rotated ρ o).home=b.home := by
    change List.ofFn (Rename.sites ρ o)=_
    rw [eq,seats_list]
  refine ⟨ρ,?_⟩
  revert y
  generalize Rename.rotated ρ o=p
  cases p;cases b
  simp

/-- The condition refers to the actual ordered starting list, not to
    a word realized on an unspecified, possibly different, board. -/
def AtBoard (o : Origin 13) (w : Script) : Prop :=
  w.length=8 ∧ ∃ e : play o.home w=some o.home,
    liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem reassigned (o b : Origin 13) (p : o.home.Perm b.home) (x : AtBoard o w) :
    AtBoard b w := by
  obtain ⟨ρ,rfl⟩ := same_seats o b p
  obtain ⟨l,e,z,t⟩ := x
  have m := ((exact_thirteen.2.2.2 _).mp t).resolve_left z
  have u : Rename.onX ρ (liftClass o e (1:ℤ))=
      liftClass (Rename.rotated ρ o) (Rename.closes ρ o e) (1:ℤ) :=
    congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) (Rename.with_squares ρ o e)
  refine ⟨l,Rename.closes ρ o e,?_⟩
  rw [←u,m,Rename.fixed_class]
  exact ⟨exact_thirteen.2.1,(exact_thirteen.2.2.2 _).mpr (.inr rfl)⟩

theorem at_board (o : Origin 13) :
    AtBoard o w ↔ BentCross w ∧ gaps o.home=required w := by
  constructor
  · rintro ⟨l,e,z,t⟩
    have k : KernelWord w := ⟨l,o,e,z,t⟩
    exact ⟨(cross_iff _).mp k,missing o e k⟩
  · rintro ⟨b,h⟩
    have k := (cross_iff _).mpr b
    obtain ⟨l,r,e,z,t⟩ := k
    exact reassigned r o (perm_gaps r o ((missing r e ⟨l,r,e,z,t⟩).trans h.symm)) ⟨l,e,z,t⟩

theorem any_labels (o : Origin 13) (e : play o.home w=some o.home) (l : w.length=8) :
    liftClass o e (1:ℤ)=obstruction (1:ℤ) ↔ BentCross w := by
  constructor
  · intro u
    apply (cross_iff _).mp
    refine ⟨l,o,e,?_,?_⟩
    · rw [u];exact exact_thirteen.2.1
    · exact (exact_thirteen.2.2.2 _).mpr (.inr u)
  · intro b
    obtain ⟨_,_,z,t⟩ := (at_board o).mpr ⟨b,missing o e ((cross_iff _).mpr b)⟩
    exact ((exact_thirteen.2.2.2 _).mp t).resolve_left z

#print axioms at_board
#print axioms any_labels
end FourByFour.Schedule
end FileEveryStart

/- InitialCounts.lean -/
section FileInitialCounts
/- The distribution includes all triples of vacant sites. The equality
   for AtBoard uses singular homology with the actual initial labels. -/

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
end FileInitialCounts

/- StraightFill.lean -/
section FileStraightFill
/- Straight interpolation into the ordered point space. No movement
   of the original squares is asserted during this contraction. -/
noncomputable section
open scoped unitInterval
namespace LabelledSquare.Chamber

variable {n : ℕ} {b : Plane n}

def interpolate (γ : Path b b) (s t : I) : Board n :=
  fun i d => (1-(s:ℝ)) * (γ t).val i d + (s:ℝ) * b.val i d

theorem linear_joint (γ : Path b b) :
    Continuous (fun z : I × I => interpolate γ z.1 z.2) := by
  have h := joint (fun _ _ => 0) γ
  have e : deform (fun _ _ => 0) γ = interpolate γ := by
    funext s t i d
    simp [deform,interpolate]
  rw [e] at h;exact h

variable {γ : Path b b} {s t : I} {i j : Fin n}

theorem Before.separate_line (h : Before b.val γ i j) (p : (0:ℝ)<s) :
    interpolate γ s t i ≠ interpolate γ s t j := by
  obtain ⟨d,a,w⟩ := h
  have e : interpolate γ s t i d < interpolate γ s t j d :=
    add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (w t) (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left a p)
  exact fun g => e.ne (congrFun g d)

theorem linear_safe (h : Compatible b.val γ) (s t : I) :
    Function.Injective (interpolate γ s t) := by
  by_cases a : s=0
  · subst s
    rw [show interpolate γ 0 t=(γ t).val by funext i d;simp [interpolate]]
    exact (γ t).property
  have p : (0:ℝ)<s := lt_of_le_of_ne s.property.1 (fun d => a (Subtype.ext d.symm))
  intro i j h'
  by_contra g
  exact (h i j g).elim (fun k => k.separate_line p h') (fun k => k.separate_line p h'.symm)

def linear_filling (h : Compatible b.val γ) : γ.Homotopy (Path.refl b) where
  toFun z := ⟨interpolate γ z.1 z.2, linear_safe h z.1 z.2⟩
  continuous_toFun := (linear_joint γ).subtype_mk _
  map_zero_left t := Subtype.ext (by funext i d; simp [interpolate])
  map_one_left t := Subtype.ext (by funext i d; simp [interpolate])
  prop' s t ht := by
    apply Subtype.ext
    funext i d
    rcases ht with rfl|rfl <;> simp [interpolate] <;> ring

#print axioms linear_safe
end LabelledSquare.Chamber
end
end FileStraightFill

/- NoCrossing.lean -/
section FileNoCrossing
/- Initial coordinate orders persist weakly on every bent cross loop.
   For a stationary label we use integrality of its position and the
   moving label's range of at most one on either side of its start. -/

namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open Compression
open scoped unitInterval

def mobile (w : Script) := (allowed w).filter (w.map Prod.fst).contains

def closeDigit (d : Fin 2) (x i : Nat) : Bool :=
  (digit x d ≤ digit i d+1) && (digit i d ≤ digit x d+1)

def limited (d : Fin 2) (x : Nat) : Nat → Script → Bool
  | u,[] => closeDigit d x u
  | u,m::q => closeDigit d x u && limited d x (jump m u) q

def ordered (d : Fin 2) (w : Script) : Bool :=
  let c := mobile w
  c.all fun i => limited d i i w && c.all fun j => digit j d ≤ digit i d || weak d i j w

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem horizontal : family.all (ordered 0)=true := by decide +kernel
theorem vertical : family.all (ordered 1)=true := by decide +kernel

variable {x y j u : Nat} {d : Fin 2} {w : Script}

theorem still (a : j∉w.map Prod.fst) : limited d j j w=true := by
  induction w with
  | nil => simp [limited,closeDigit]
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at a
    simp [limited,jump,a.1,closeDigit,ih a.2]

theorem right_fixed (k : j∉w.map Prod.fst) (e : limited d x u w=true)
    (a : digit x d < digit j d) : weak d u j w=true := by
  induction w generalizing u with
  | nil =>
    simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [weak,decide_eq_true_eq];omega
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at k
    rw [limited,Bool.and_eq_true] at e
    obtain ⟨b,v⟩ := e
    simp only [closeDigit,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [weak,Bool.and_eq_true,decide_eq_true_eq,show jump m j=j by simp [jump,k.1]]
    exact ⟨by omega,ih k.2 v⟩

theorem left_fixed (k : j∉w.map Prod.fst) (e : limited d x u w=true)
    (a : digit j d < digit x d) : weak d j u w=true := by
  induction w generalizing u with
  | nil =>
    simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [weak,decide_eq_true_eq];omega
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at k
    rw [limited,Bool.and_eq_true] at e
    obtain ⟨b,v⟩ := e
    simp only [closeDigit,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [weak,Bool.and_eq_true,decide_eq_true_eq,show jump m j=j by simp [jump,k.1]]
    exact ⟨by omega,ih k.2 v⟩

theorem monotonicity (k : KernelWord w) (a : x∈allowed w) (b : y∈allowed w)
    (lt : digit x d < digit y d) : weak d x y w=true := by
  have c := (kernel_iff _).mp k
  have m : ordered d w=true := by
    fin_cases d
    · exact List.all_eq_true.mp horizontal _ c
    · exact List.all_eq_true.mp vertical _ c
  have test (j : Nat) (hj : j∈mobile w) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp m j hj)
  by_cases v : x∈w.map Prod.fst
  · obtain ⟨l,o⟩ := test _ (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr v⟩)
    by_cases z : y∈w.map Prod.fst
    · have h := List.all_eq_true.mp o y (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩)
      exact (Bool.or_eq_true_iff.mp h).resolve_left (fun p => lt.not_ge (of_decide_eq_true p))
    · exact right_fixed z l lt
  · by_cases z : y∈w.map Prod.fst
    · exact left_fixed v (test _ (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩)).1 lt
    · exact right_fixed z (still v) lt

variable (o : Origin 13) (e : play o.home w=some o.home)

theorem coordinate (k : KernelWord w) {i j : Fin 13}
    (lt : digit (seats o.home o.size i) d < digit (seats o.home o.size j) d) :
    Chamber.Before (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) i j := by
  have p := onBoard o.good o.size
  have sub {i : Nat} : i∈o.home ↔ i∈allowed w := (occupancy o e k).mem_iff
  have h := monotonicity k (sub.mp (p.mem i)) (sub.mp (p.mem j)) lt
  refine ⟨d,?_,fun t => ?_⟩
  · change (digit (seats o.home o.size i) d : ℝ) + 1/2 <
      (digit (seats o.home o.size j) d : ℝ) + 1/2
    exact add_lt_add_left (by exact_mod_cast lt) _
  · change motion (seats o.home o.size) w t i d + 1/2 ≤
      motion (seats o.home o.size) w t j d + 1/2
    exact add_le_add (weak_le (p:=seats o.home o.size) (i:=i) (j:=j) h t) le_rfl

theorem lined_up (k : KernelWord w) :
    Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) := by
  intro i j h
  have ne := (onBoard o.good o.size).inj.ne h
  obtain ⟨d,hd⟩ : ∃ d, digit (seats o.home o.size i) d ≠ digit (seats o.home o.size j) d := by
    by_contra! b
    have r := b 0
    have s := b 1
    simp [digit] at r s
    omega
  rcases lt_or_gt_of_ne hd with lt|lt
  · exact .inl (coordinate o e k lt)
  · exact .inr (coordinate o e k lt)

theorem all_contract (k : KernelWord w) :
    (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) :=
  ⟨Chamber.linear_filling (lined_up o e k)⟩

#print axioms monotonicity
#print axioms all_contract
end FourByFour.Schedule
end FileNoCrossing

/- TransferBound.lean -/
section FileTransferBound
/- Moving the initial vacancies costs two slides per edge, one
   before and one after the loop. The entire motion lives in the
   original space of thirteen labelled squares. -/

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
end FileTransferBound

/- VacancyWalk.lean -/
section FileVacancyWalk
/- Reading a path on the list of vacancies. The inverse slide
   at each step acts on the tiles in their existing label order. -/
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
end FileVacancyWalk

/- BoardPlan.lean -/
section FileBoardPlan
/- Combining the cross and double-fork witnesses with verified access
   paths. The upper bound is unconditional for every labelled start. -/
namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection

variable {v : Board} {p : Script}

theorem from_keys (h : v∈keys) : Every v 8 := by
  intro o t
  exact exists_eight.mpr (t.symm ▸ h)

theorem double_passage (h : v∈exceptional) : Every v 12 := by
  obtain ⟨⟨z,a,w⟩,u,rfl⟩ := List.mem_map.mp h
  have j := List.all_eq_true.mp check12 _ u
  cases e : play start a with
  | none => simp [verify12,e] at j
  | some s =>
    simp only [verify12,e,Bool.and_eq_true,beq_iff_eq] at j
    obtain ⟨⟨⟨⟨gg,l⟩,c⟩,x⟩,k⟩ := j
    obtain ⟨b,m⟩ := runEnd Shortest.start13.good Shortest.start13.size e
    let o : Origin 13 := ⟨s,b,m⟩
    have r : Signal.Reach s := ⟨a,e⟩
    have y : Hits o 12 := hits_iff.mpr ⟨_,c,l,
      records_nonzero o c (records_fee r c k),silent_zero o c x⟩
    change gaps o.home=z at gg
    exact gg ▸ every_from_one y

theorem correct (r : fits (v,p)=true) : Every v (proposal v) ∧ proposal v≤18 := by
  cases a : play v (p.map Prod.swap) with
  | none => simp [fits,a] at r
  | some u =>
    simp only [fits,a,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
      beq_iff_eq,decide_eq_true_eq] at r
    refine ⟨fun o co => ?_,r.2⟩
    rcases r.1 with ⟨k,j⟩|⟨k,j⟩
    · rw [j];exact along_vacancies co a (from_keys k)
    · rw [j];exact along_vacancies co a (double_passage k)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem plan_census : menus.map Prod.fst=triples := by decide +kernel

theorem all_boards (o : Origin 13) :
    Hits o (proposal (gaps o.home)) ∧ proposal (gaps o.home)≤18 := by
  have x : gaps o.home∈menus.map Prod.fst := plan_census.symm ▸ holes_count o
  obtain ⟨⟨v,p⟩,a,t⟩ := List.mem_map.mp x
  change v=gaps o.home at t
  subst v
  have c := correct (List.all_eq_true.mp ready _ a)
  exact ⟨c.1 o rfl,c.2⟩

theorem keys_at_eight : keys.all (fun v => proposal v==8)=true := by decide +kernel

theorem exact_first_two (o : Origin 13) (m : proposal (gaps o.home)≤10) :
    IsLeast {k : Nat | Hits o k} (proposal (gaps o.home)) := by
  have y := (all_boards o).1
  refine ⟨y,?_⟩
  intro n h
  have c := lower_even y
  have d := lower_even (show Hits o n from h)
  by_cases a : proposal (gaps o.home)=10
  · rw [a]
    refine outside_ten ?_ h
    intro j
    have bad := eq_of_beq (List.all_eq_true.mp keys_at_eight _ j)
    omega
  · change proposal (gaps o.home)≤n;omega

#print axioms double_passage
#print axioms all_boards
end FourByFour.Schedule
end FileBoardPlan

/- BoardProfile.lean -/
section FileBoardProfile
/- The distribution of the constructive bounds. Shorter words have
   been excluded in Lean for the first two rows, at all labellings. -/

namespace FourByFour.Schedule
open FourByFour.Compression

noncomputable def population (n : Nat) :=
  Nat.card {v // v∈triples ∧ proposal v=n}

def freq (n : Nat) := (triples.filter (fun v => proposal v==n)).length

theorem pop_eq (n : Nat) : population n = freq n :=
  counter _ (total_triples.1.filter _) (fun v => by rw [List.mem_filter,beq_iff_eq])

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem computed :
    [freq 8, freq 10, freq 12, freq 14, freq 16, freq 18] =
      [40,144,216,116,40,4] := by decide +kernel

theorem bound_profile :
    [population 8, population 10, population 12, population 14,
      population 16, population 18] = [40,144,216,116,40,4] := by
  simp only [pop_eq];exact computed

theorem up_to_eighteen (o : Origin 13) :
    ∃ k, 8 ≤ k ∧ k ≤ 18 ∧ k%2=0 ∧ Hits o k := by
  obtain ⟨x,b⟩ := all_boards o
  exact ⟨_,(lower_even x).1,b,(lower_even x).2,x⟩

#print axioms bound_profile
#print axioms exact_first_two
#print axioms up_to_eighteen
end FourByFour.Schedule
end FileBoardProfile
