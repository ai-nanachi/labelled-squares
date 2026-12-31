import GroupLogic

/- A signed Coxeter bound. Only products of the specified generators
   occur in the claim. No centrality in an ambient group is required. -/
noncomputable section
namespace FourByFour.Signed
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Strip.Normal FourByFour.Words
variable {G : Type} [Grp G] {z : G} {s : Nat → G} {n : Nat} {x y : G}

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

/-- The ordinary unsigned case, using the normal form already proved
    for the two-vacancy-pair argument. -/
theorem unsigned (h : Chain n s) (hn : 1≤n) :
    ∃ a : List G, a.length=fact n ∧ ∀ x, Gen n s x → x∈a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      refine ⟨[1],rfl,?_⟩
      rintro x ⟨w,hw,rfl⟩
      cases w with
      | nil => exact List.mem_singleton_self _
      | cons i u =>
        obtain ⟨a,b⟩ := hw i (List.mem_cons_self ..)
        omega
    obtain ⟨a,b,d⟩ := ih (h.shrink n (by omega)) (by omega)
    let g := fun k => a.map (fun x => x * down s (n+1) (k+1))
    refine ⟨(List.range (n+1)).flatMap g,?_,?_⟩
    · have size (l : List Nat) : (l.flatMap g).length = fact n * l.length := by
        induction l with
        | nil => simp
        | cons k l ihl => rw [List.flatMap_cons,List.length_append,ihl,List.length_cons,
            Nat.mul_succ,Nat.add_comm]; simp [g,b]
      rw [size,List.length_range,fact]
    · intro x hx
      obtain ⟨y,k,hy,hk,hk',rfl⟩ := h.reduce hn hx
      refine List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨y,d _ hy,by rw [Nat.sub_add_cancel hk]⟩

inductive Span (n : Nat) (s : Nat → G) (z : G) : G → Prop
  | one : Span n s z 1
  | extra : Span n s z z
  | step (i : Nat) (lo : 1≤i) (hi : i<n) : Span n s z (s i)
  | mul {a b} : Span n s z a → Span n s z b → Span n s z (a*b)
  | inv {a} : Span n s z a → Span n s z a⁻¹

structure Signs (n : Nat) (s : Nat → G) (z : G) : Prop where
  order : Invol z
  square : ∀ i, 1≤i → i<n → Invol (s i)
  braid : ∀ i, 1≤i → i+1<n →
    Braid (s i) (s (i+1)) ∨ s i*s (i+1)*s i*z=s (i+1)*s i*s (i+1)
  far : ∀ i j, 1≤i → i+1<j → j<n → s i*s j*s i=s j*z

theorem centre_right {a b : G} (ha : Invol a) (hb : Invol b)
    (hz : Invol z) (e : a*b*a=b*z) : Comm z b := by
  have q : (b*z)⁻¹=b*z := by
    rw [←e,rev,rev,inv_unique ha,inv_unique hb,assoc]
  rw [rev,inv_unique hz,inv_unique hb] at q
  exact q

theorem far_centre {a b : G} (ha : Invol a) (hb : Invol b)
    (hz : Invol z) (e : a*b*a=b*z) : Comm z a ∧ Comm z b := by
  have v := centre_right ha hb hz e
  have t : a*b*a*b=z := by
    rw [e,assoc b z b,show z*b=b*z from v,←assoc b b,hb,left]
  have u : b*a*b=a*z := by rw [←t,←assoc,←assoc,←assoc,ha,left]
  exact ⟨centre_right hb ha hz u,v⟩


/-- A central quotient by a two-element subgroup has fibres of size
    at most two. It is enough to list both possible representatives. -/
theorem fibre (hz : Invol z) (hc : ∀ a, Comm z a) (h : π z x=π z y) :
    y=x ∨ y=x*z := by
  have r : Normal z (x⁻¹*y) := show Normal.rel z x y from
    Quotient.exact (s:=Normal.S z) h
  have drop {u : G} (a : Normal z u) : u=1 ∨ u=z := by
    induction a with
    | one => exact .inl rfl
    | gen p =>
      right
      rw [conjug,assoc,show z*p=p*z from hc p,←assoc,linv,left]
    | mul _ _ i j =>
      rcases i with i|i <;> rcases j with j|j <;> rw [i,j] <;>
        simp only [left,right,show z*z=1 from hz,true_or,or_true]
    | inv _ i =>
      rcases i with h|h
      · rw [h];exact .inl (inv_unique (left 1))
      · rw [h];exact .inr (inv_unique hz)
  have t : x*(x⁻¹*y)=y := by rw [←assoc,rinv,left]
  rcases drop r with u|u <;> rw [u] at t
  · exact .inl (t.symm.trans (right _))
  · exact .inr t.symm

theorem doubled (hz : Invol z) (hc : ∀ a, Comm z a)
    (hn : 1≤n) (h : Chain n (π z ∘ s))
    (gen : ∀ a, Gen n (π z ∘ s) (π z a)) :
    ∃ l : List G, l.length=2*fact n ∧ ∀ a, a∈l := by
  obtain ⟨l,v,r⟩ := unsigned h hn
  have rep (q : Q z) : ∃ a, π z a=q := Quotient.exists_rep q
  let f := fun q => Classical.choose (rep q)
  refine ⟨l.map f ++ l.map (fun q => f q*z),?_,?_⟩
  · rw [List.length_append,List.length_map,List.length_map,v,Nat.two_mul]
  · intro a
    have m := r _ (gen a)
    have w : π z (f (π z a))=π z a := Classical.choose_spec (rep _)
    rw [List.mem_append]
    rcases fibre hz hc w with j|j
    · exact .inl (List.mem_map.mpr ⟨_,m,j.symm⟩)
    · exact .inr (List.mem_map.mpr ⟨_,m,j.symm⟩)

theorem Signs.central (h : Signs n s z) (hn : 5≤n) {i : Nat}
    (a : 1≤i) (b : i<n) : Comm z (s i) := by
  by_cases w : i≤2
  · exact (far_centre (h.square i a b) (h.square 4 (by decide) (by omega))
      h.order (h.far i 4 a (by omega) (by omega))).1
  · exact (far_centre (h.square 1 (by decide) (by omega)) (h.square i a b)
      h.order (h.far 1 i (by decide) (by omega) b)).2

theorem Signs.unsigned (h : Signs n s z) : Chain n (π z ∘ s) := by
  constructor
  · exact fun i hi he => congrArg (π z) (h.square i hi he)
  · intro i a b
    rcases h.braid i a b with u|u
    · exact congrArg (π z) u
    · have v : π z (s i*s (i+1)*s i) * π z z =
          π z (s (i+1)*s i*s (i+1)) := congrArg (π z) u
      rw [kill,right] at v
      exact v
  · intro i j a b c
    have v : π z (s i)*π z (s j)*π z (s i)=π z (s j)*π z z :=
      congrArg (π z) (h.far i j a b c)
    have w : π z (s i)*π z (s i)=1 := congrArg (π z) (h.square i a (by omega))
    apply rc (a:=π z (s i))
    rw [kill,right] at v
    change π z (s i)*π z (s j)*π z (s i) = π z (s j)*π z (s i)*π z (s i)
    rw [v,assoc,w,right]

/-- Work in the subgroup generated by the lifts and the possible sign. -/
abbrev Local (n : Nat) (s : Nat → G) (z : G) := {x : G // Span n s z x}

instance localGrp : Grp (Local n s z) where
  one := ⟨1,.one⟩
  mul a b := ⟨a.val*b.val,.mul a.property b.property⟩
  inv a := ⟨a.val⁻¹,.inv a.property⟩
  assoc _ _ _ := Subtype.ext (assoc _ _ _)
  left _ := Subtype.ext (left _)
  right _ := Subtype.ext (right _)
  linv _ := Subtype.ext (linv _)
  rinv _ := Subtype.ext (rinv _)

def inside (n : Nat) (s : Nat → G) (z : G) (i : Nat) : Local n s z :=
  if h : 1≤i ∧ i<n then ⟨s i,.step i h.1 h.2⟩ else 1

def sign (n : Nat) (s : Nat → G) (z : G) : Local n s z := ⟨z,.extra⟩

theorem inside_val {i : Nat} (a : 1≤i) (b : i<n) :
    (inside n s z i).val = s i := by rw [inside,dite_eq_left (show 1≤i ∧ i<n from ⟨a,b⟩)]

theorem Signs.localSigns (h : Signs n s z) :
    Signs n (inside n s z) (sign n s z) := by
  constructor
  · exact Subtype.ext h.order
  · intro i a b
    apply Subtype.ext
    change (inside n s z i).val * (inside n s z i).val = 1
    rw [inside_val a b]
    exact h.square i a b
  · intro i a b
    have e := inside_val (s:=s) (z:=z) a (show i<n by omega)
    have d := inside_val (s:=s) (z:=z) (show 1≤i+1 by omega) b
    generalize hu : inside n s z i = u at e ⊢
    generalize hv : inside n s z (i+1) = v at d ⊢
    rcases h.braid i a b with r|r
    · left
      apply Subtype.ext
      change u.val*v.val*u.val=v.val*u.val*v.val
      rw [e,d]
      exact r
    · right
      apply Subtype.ext
      change u.val*v.val*u.val*z=v.val*u.val*v.val
      rw [e,d,r]
  · intro i j a b c
    apply Subtype.ext
    change (inside n s z i).val*(inside n s z j).val*(inside n s z i).val =
      (inside n s z j).val*z
    rw [inside_val a (by omega),inside_val (show 1≤j by omega) c,h.far i j a b c]

theorem Signs.centralEach (h : Signs n s z) (hn : 5≤n) (p : Span n s z x) :
    Comm z x := by
  induction p with
  | one => exact (right _).trans (left _).symm
  | extra => rfl
  | step i a b => exact h.central hn a b
  | mul _ _ u v => exact u.pair v
  | inv _ t => exact t.inv

theorem Signs.spans (h : Signs n s z) (p : Span n s z x) :
    Gen n (π (sign n s z) ∘ inside n s z) (π (sign n s z) ⟨x,p⟩) := by
  induction p with
  | one => exact Gen.one
  | extra => rw [show (⟨z,Span.extra⟩ : Local n s z)=sign n s z from rfl,kill]; exact Gen.one
  | step i a b =>
    have e := Gen.single (g:=π (sign n s z) ∘ inside n s z) a b
    rw [Function.comp_apply,inside,dite_eq_left (show 1≤i ∧ i<n from ⟨a,b⟩)] at e
    exact e
  | mul _ _ u v => exact u.mul v
  | inv _ t => exact t.inverse h.localSigns.unsigned

theorem Signs.bound (h : Signs n s z) (hn : 5≤n) :
    ∃ l : List G, l.length=2*fact n ∧ ∀ x, Span n s z x → x∈l := by
  have act (a : Local n s z) : Comm (sign n s z) a :=
    Subtype.ext (h.centralEach hn a.property)
  have gen (a : Local n s z) : Gen n (π (sign n s z) ∘ inside n s z)
      (π (sign n s z) a) := h.spans a.property
  obtain ⟨l,r,m⟩ := doubled h.localSigns.order act (by omega) h.localSigns.unsigned gen
  refine ⟨l.map (fun a => a.val),by rw [List.length_map,r],?_⟩
  exact fun x p => List.mem_map.mpr ⟨⟨x,p⟩,m _,rfl⟩

theorem bound_words {f : Nat → G} {A : Names} (h : Signs n s z) (hn : 5≤n)
    (q : ∀ i∈A, Span n s z (f i)) : Bound f A (2*fact n) := by
  obtain ⟨l,r,m⟩ := h.bound hn
  refine ⟨l,Nat.le_of_eq r,?_⟩
  rintro x ⟨w,hw,rfl⟩
  apply m
  induction w with
  | nil => exact .one
  | cons i w ih =>
    apply Span.mul _ (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)))
    have a := q _ (hw i (List.mem_cons_self ..))
    unfold letter
    split
    · exact .one
    · split
      · exact a.inv
      · exact a

#print axioms bound_words

end FourByFour.Signed
