/- An active token which has not yet returned needs at least one
   further swap. Even parity may require two. Summing those individual
   requirements gives an admissible pruning criterion. -/
import Canonical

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
