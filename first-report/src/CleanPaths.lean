/- A lexicographically least shortest representative in a fixed
   relative class cannot have an independent inversion or a cancellable
   reversal. This argument preserves the actual starting board. -/
import BestPath
namespace FourByFour.Fence
open Schedule Compression LabelledSquare.Realize
variable {s t : Board} {m a : Move} {p q l r w : Script}

theorem blocked (h : may m p=false) :
    ∃ l a u, p.reverse=l++a::u ∧ (∀ z∈u, apart z m=true) ∧
      (m=opposite a ∨ (apart a m=true ∧ ordinal m < ordinal a)) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rw [may] at h
    by_cases r : apart a m=true
    · by_cases d : ordinal m < ordinal a
      · exact ⟨p.reverse,a,[],List.reverse_cons,by simp,.inr ⟨r,d⟩⟩
      have b : may m p=false := by simpa [r,Nat.le_of_not_gt d] using h
      obtain ⟨l,z,u,q,k,g⟩ := ih b
      refine ⟨l,z,u++[a],by simp [q],?_,g⟩
      intro i hi
      rcases List.mem_append.mp hi with j|j
      · exact k _ j
      · rwa [List.mem_singleton.mp j]
    · refine ⟨p.reverse,a,[],List.reverse_cons,by simp,.inl ?_⟩
      simpa [r] using h

theorem flip {a m : Move} (h : apart a (opposite m)=true) : apart m a=true := by
  simp only [apart,opposite,Bool.and_eq_true,bne_iff_ne] at h ⊢
  exact ⟨⟨⟨h.1.1.2.symm,h.2.symm⟩,h.1.1.1.symm⟩,h.1.2.symm⟩

theorem skip_back (dis : ∀ z∈p, apart z (opposite a)=true) :
    back a (p++opposite a::q)=true := by
  induction p with
  | nil => simp [back]
  | cons m p ih =>
    have b := flip (dis m (List.mem_cons_self ..))
    have r := ih (fun z h => dis z (List.mem_cons_of_mem _ h))
    simp [back,b,r]

theorem best_normal (g : Motion.Good s) (sz : s.length=13)
    (e : play s w=some t) (a : Best s t w) : admissible w := by
  intro p m q l
  by_contra! bad
  obtain ⟨u,j,r,f,d,k⟩ := blocked (by simpa using bad : may m p.reverse=false)
  rw [List.reverse_reverse] at f
  subst w;subst p
  rw [List.append_assoc,List.cons_append] at e a
  obtain ⟨v,h,ok⟩ := splitPlay e
  have b := a.tail h
  obtain ⟨g',sz'⟩ := runEnd g sz h
  rcases k with rfl|⟨x,z⟩
  · obtain ⟨y,l',k',eq⟩ := shorten g' sz' ok (skip_back d)
    have y' := (b y l' eq).1
    rw [List.length_cons] at y'
    omega
  · have indep : ∀ i∈j::r, apart i m=true := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|j'
      · exact x
      · exact d _ j'
    obtain ⟨f,k⟩ := bubble g' sz' (p:=j::r) (m:=m) (q:=q) ok indep
    have u := (b _ f k).2 (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
    exact (cheaper (p:=r++m::q) z (Spin.play_legal f).tail
      (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])).not_ge u

#print axioms best_normal
end FourByFour.Fence
