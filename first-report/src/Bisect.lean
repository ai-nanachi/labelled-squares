/- Any failure of a proposed lower bound supplies two normalized
   paths of equal length to one ordered endpoint. We allow arbitrary
   label orders and remember the base point in the minimality test. -/
import CleanPaths

noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open Schedule Compression Compression.Cells
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Motion LabelledSquare.Realize LabelledSquare.Reading
variable {s t : FourByFour.Board} {p q w z l r : Script} {n : Nat} {o : Origin 13}

structure Bad (o : Origin 13) (w : Script) : Prop where
  loop : play o.home w=some o.home
  witness : liftClass o loop (1:ℤ)=obstruction (1:ℤ)

theorem Bad.hits (b : Bad o w) : Hits o w.length :=
  ⟨w,b.loop,rfl,b.witness⟩

theorem Bad.same (b : Bad o w) (e : play o.home z=some o.home)
    (k : Realize.count 13 o.home w=Realize.count 13 o.home z) : Bad o z := by
  have u : Reading.classOf o b.loop = Reading.classOf o e := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) _).trans
      (k.trans (in_chains (onBoard o.good o.size) (seats_list _ _) e).symm)
  refine ⟨e,Eq.trans ?_ b.witness⟩
  rw [liftClass,liftClass,u]

theorem undo_twice (w : Script) : undo (undo w)=w := by
  simp [undo,List.map_reverse,Function.comp_def]

theorem undo_size (w : Script) : (undo w).length=w.length := by simp [undo]

theorem undo_sum (g : FourByFour.Motion.Good s) (sz : s.length=13) (e : play s w=some t) :
    Realize.count 13 t (undo w) = -Realize.count 13 s w := by
  have route : Route 13 s t w := ⟨g,sz,_,List.Perm.refl _,e⟩
  have c : Realize.count 13 s (w++undo w)=0 :=
    (respects (defSame (Deform.roundTrip route))).trans (by simp [sum,traceLine])
  rw [count_add 13 e] at c
  exact (neg_eq_of_add_eq_zero_right c).symm

theorem halve (b : Bad o (p++undo q)) (a : play o.home p=some t) (c : play o.home q=some t)
    (h : play o.home l=some t) (k : play o.home r=some t)
    (i : Realize.count 13 o.home p=Realize.count 13 o.home l)
    (j : Realize.count 13 o.home q=Realize.count 13 o.home r) : Bad o (l++undo r) := by
  apply b.same ((Spin.play_append h _).trans (undo_play k))
  rw [count_add 13 a,count_add 13 h,undo_sum o.good o.size c,
    undo_sum o.good o.size k,i,j]

structure Tight (o : Origin 13) (p q : Script) : Prop where
  same_length : p.length=q.length
  endpoint : ∃ t, play o.home p=some t ∧ play o.home q=some t
  bad : Bad o (p++undo q)
  optimal : ∀ k, Hits o k → 2*p.length≤k
  left : admissible p
  right : admissible q

theorem bisect (b : Bad o w) (l : w.length=2*n)
    (small : ∀ k, Hits o k → 2*n ≤ k) : ∃ p q, Tight o p q ∧ p.length=n := by
  let a := w.take n
  let c := undo (w.drop n)
  have e : w=a++undo c := by simp [a,c,undo_twice]
  have la : a.length=n := by simp only [a,List.length_take];omega
  have lc : c.length=n := by rw [show c=undo (w.drop n) from rfl,undo_size,List.length_drop];omega
  have z : Bad o (a++undo c) := e ▸ b
  obtain ⟨t,x,y⟩ := splitPlay z.loop
  have k : play o.home c=some t := by simpa only [undo_twice] using undo_play y
  obtain ⟨p,u,i,v,r⟩ := choose_best x
  obtain ⟨q,h,j,m,s⟩ := choose_best k
  have good := halve z x k u h i j
  have d := small _ good.hits
  rw [List.length_append,undo_size] at d
  have lp : p.length=n := by omega
  exact ⟨p,q,⟨by omega,⟨t,u,h⟩,good,by rw [lp];exact small,
    best_normal o.good o.size u v,best_normal o.good o.size h m⟩,lp⟩

theorem obstruction_pair (x : Hits o n) :
    ∃ p q, Tight o p q ∧ 4≤p.length ∧ 2*p.length≤n := by
  classical
  have a : ∃ k, Hits o k := ⟨_,x⟩
  have m := Nat.find_spec a
  have d := lower_even m
  have v := Nat.find_min' a x
  obtain ⟨w,e,l,h⟩ := m
  obtain ⟨p,q,u,b⟩ := bisect (n:=Nat.find a / 2) (o:=o) (w:=w) ⟨e,h⟩
    (by omega) (fun _ z => by have := Nat.find_min' a z;omega)
  exact ⟨p,q,u,by omega,by omega⟩

theorem Tight.noDeletion (a : Tight o p q) {m : Move}
    (e : p++undo q=l++m::r) (z : back m r=true) : False := by
  have j : Bad o (l++m::r) := e ▸ a.bad
  obtain ⟨t,u,v⟩ := splitPlay j.loop
  obtain ⟨g,sz⟩ := runEnd o.good o.size u
  obtain ⟨w,k,h,b⟩ := shorten g sz v z
  have y : Bad o (l++w) := j.same ((Spin.play_append u w).trans k)
    (by rw [count_add _ u,count_add _ u,b])
  have r₁ := a.optimal _ y.hits
  have r₂ := congrArg List.length e
  have r₃ := a.same_length
  rw [List.length_append] at r₁
  rw [List.length_append,undo_size,List.length_append,List.length_cons] at r₂
  omega

#print axioms obstruction_pair
end FourByFour.Fence
