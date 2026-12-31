import GroupLogic

/- SignedChain.lean -/
section FileSignedChain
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
end
end FileSignedChain

/- Splice.lean -/
section FileSplice
noncomputable section

/- A replay of two-parent consequences. -/
section FileSplice
/- A small alternative replay for checked equation hints. Every transformation
   is justified under group evaluation. No reduction-normal-form assumption
   on the supplied words is made. If the fast replay does not produce a
   requested word literally, the certificate fails. -/
namespace FourByFour.Words.Splice
open FourByFour.Strip FourByFour.Strip.Grp
variable {G : Type} [Grp G] {f : Nat → G}

/-- Cyclic reduction is only needed when a cut is requested. -/
def finish (w : W) (k : Nat) : W :=
  if k=0 then w else reduce (turn w k)

theorem finish_ok {w : W} (h : known f w) (k : Nat) :
    known f (finish w k) := by
  unfold finish
  split
  · exact h
  · exact (read_reduce _ _).trans (h.turn k)

def twist (w : W) (key : Nat) :=
  if key = 0 then w else if key = 1 then bar w else orient w key

theorem twist_ok {w : W} (h : known f w) (k : Nat) : known f (twist w k) := by
  unfold twist
  split
  · exact h
  · split
    · exact h.polar true
    · exact h.orient k

/-- Left multiplication by an inverse. No intermediate inverse list. -/
def invJoin (w a : W) : W := w.foldl (fun t i => smart (-i) t) a

theorem inv_ok (w a : W) : read f (invJoin w a) = (read f w)⁻¹ * read f a := by
  induction w generalizing a with
  | nil => rw [read,inv_unique (left 1),left]; rfl
  | cons x w ih =>
    change read f (invJoin w (smart (-x) a))=_
    rw [ih,read_smart,letter_neg,read,rev,assoc]

def rewriteFast (u v : W) (a b k : Nat) :=
  finish (invJoin (twist v b) (twist u a)) k

theorem rewrite_ok {u v : W} (x : known f u) (y : known f v) (a b k : Nat) :
    known f (rewriteFast u v a b k) := by
  apply finish_ok
  unfold known
  rw [inv_ok,show read f (twist v b)=1 from twist_ok y b,
      inv_unique (left 1),left]
  exact twist_ok x a

structure Link where
  first : Nat
  second : Nat
  turn₁ : Nat
  turn₂ : Nat
  trim : Nat
  turn₃ : Nat

def make (db : Book) (n : Nat) (k : Link) : W :=
  if allowed n k.first && allowed n k.second then
    twist (rewriteFast (db.get k.first) (db.get k.second) k.turn₁ k.turn₂ k.trim) k.turn₃
  else []

theorem generated {db : Book} {n : Nat} (p : Facts f db n) (k : Link) :
    known f (make db n k) := by
  unfold make
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact twist_ok (rewrite_ok (pick p a) (pick p b) _ _ _) _
  · rfl

def certify (db : Book) : Nat → List Link → Bool
  | _, [] => true
  | n, q::l => (make db n q == db.get (n+1)) && certify db (n+1) l

theorem certify_sound {db : Book} {n : Nat} (p : Facts f db n) {l : List Link}
    (h : certify db n l=true) : Facts f db (n+l.length) := by
  induction l generalizing n with
  | nil => exact p
  | cons q l ih =>
    rw [certify,Bool.and_eq_true] at h
    have t := ih (more p (generated p q) (eq_of_beq h.1)) h.2
    rw [List.length_cons,show n + (l.length + 1) = n+1+l.length by omega]
    exact t

def matchesRow (db : Book) (n : Nat) (u v : W) (i r : Nat) (p : W) :=
  allowed n i && reduce (u++bar v) == reduce (bar p ++ twist (db.get i) r ++ p)

theorem extract {db : Book} {n : Nat} (h : Facts f db n) (u v : W) (i r : Nat) (p : W)
    (c : matchesRow db n u v i r p=true) : read f u=read f v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp c
  have k : known f (u++bar v) :=
    ((twist_ok (pick h a) r).conj p).of_eq (eq_of_beq b)
  unfold known at k
  rw [read_app,read_bar] at k
  exact rc (a:=(read f v)⁻¹) (k.trans (rinv _).symm)

#print axioms certify_sound
#print axioms extract
end FourByFour.Words.Splice
end FileSplice
end
end FileSplice

/- PairGluing.lean -/
section FilePairGluing
noncomputable section

/- The binary word table and all two-parent consequences. Each
   lookup is restricted to rows already proved in the given group. -/
namespace FourByFour.Signed.Data
open FourByFour.Strip FourByFour.Words
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def db : Book :=
  (.branch [-19,-20,22,20]
  (.branch [-17,-22,17,19]
   (.branch [-10,-17,11,14]
    (.branch [-4,-17,5,14]
     (.branch [-7,-17,8,14]
      (.branch [-2,-16,3,13]
       (.branch [-3,-9,4,4] (.branch [-4,-20,5,-20,17,16] (.branch [-1,11,8,-3,-8] (.branch [-10,14,-12,21,21] .endB .endB) .endB) (.branch [-6,-7,10,-18,7,18] (.branch [-15,-18,-15,-19,-21,19] .endB .endB) .endB)) (.branch [-1,3,-8,7,-10] (.branch [-1,9,-4,8,-11] (.branch [-1,-22,1,22] .endB .endB) .endB) (.branch [-2,21,3,-8,-21,7] .endB .endB)))
       (.branch [-5,-20,5,17,-18] (.branch [-8,11,-19,-11,9,16] (.branch [-4,-22,5,14,16,-14] (.branch [-19,20,-22,21] .endB .endB) .endB) (.branch [-4,-10,-10,5,18] .endB .endB)) (.branch [-10,16,-13,-11] (.branch [-3,4,-16,18,16] (.branch [-2,3,7,7,7,-11,10] .endB .endB) .endB) (.branch [-11,-22,12,-17,22] .endB .endB))))
      (.branch [-1,-6,1,-3,6,3]
       (.branch [-3,-17,-5,20,9,4] (.branch [-7,-15,8,14,-22] (.branch [-2,-10,3,-8,10,7] (.branch [-18,22,22,21,-22,-19] .endB .endB) .endB) (.branch [-6,-19,-7,10,19,7] (.branch [-7,-7,-7,-21,-22,-21,22,22] .endB .endB) .endB)) (.branch [-2,-13,3,-7,13,6] (.branch [-4,14,5,-12,-19] (.branch [-1,-1,9,8,-9,-4] .endB .endB) .endB) (.branch [-6,-11,10,-11,7,7] .endB .endB)))
       (.branch [-18,19,-18,19] (.branch [-1,-4,8,4,-10] (.branch [-13,-14,17,-19,14,15] (.branch [-16,-20,17,17] .endB .endB) .endB) (.branch [-2,17,-14,3,11] .endB .endB)) (.branch [-1,3,11,6,8] (.branch [-7,-19,21,7,19,-18] (.branch [-7,-7,-7,-22,21,-10,11,-21,22,-10,11] .endB .endB) .endB) (.branch [-7,-7,-18,7,7,-18] .endB .endB)))))
     (.branch [-3,-14,4,12]
      (.branch [-2,-3,8,3]
       (.branch [-21,-21] (.branch [-3,-18,4,17,-22] (.branch [-1,-6,-1,6] (.branch [-15,-15,-15,-21,-19,18] .endB .endB) .endB) (.branch [-6,-14,7,12,-21,-21] (.branch [-15,16,19,21,18,21] .endB .endB) .endB)) (.branch [-1,-7,2,2] (.branch [-3,4,19,-16] (.branch [-7,9,18,-15,-11,10] .endB .endB) .endB) (.branch [-1,-2,-1,-6,-7] .endB .endB)))
       (.branch [-19,21,-19,21] (.branch [-3,-19,4,8,13,-7] (.branch [-7,-16,-9,19,11,8] (.branch [-7,-9,12,8,-14] .endB .endB) .endB) (.branch [-1,2,21,-10,21] .endB .endB)) (.branch [-7,-8,-7,11,10] (.branch [-3,4,-19,-15,-21] (.branch [-2,3,-18,-11,10,-18] .endB .endB) .endB) (.branch [-6,7,10,7,7,7] .endB .endB))))
      (.branch [-7,10,-14,-8,11,14]
       (.branch [-8,-19,-20,22,9,17] (.branch [-7,8,8,10,-8] (.branch [-8,-10,11,8,-10] (.branch [-13,14,18,19,22] .endB .endB) .endB) (.branch [-6,15,-7,10,7,-15] (.branch [-7,-7,-7,-14,13,-21,22] .endB .endB) .endB)) (.branch [-1,-16,-4,19,7,3] (.branch [-2,-5,8,5] (.branch [-6,9,13,-19,-10,11,15,-18,-10] .endB .endB) .endB) (.branch [-6,18,-6,18,7,7,7] .endB .endB)))
       (.branch [-19,20,-19,20] (.branch [-2,-12,3,-6,12] (.branch [-2,18,-15,-4,8,3] (.branch [-10,17,12,-14,-22,-15] .endB .endB) .endB) (.branch [-2,3,-2,5,-15] .endB .endB)) (.branch [-6,-7,10,-11,8,8] (.branch [-1,3,-21,-11,21] (.branch [-15,-22,15,-19,22] .endB .endB) .endB) (.branch [-10,18,-21,10,21,-18] .endB .endB))))))
    (.branch [-15,-17,19,17]
     (.branch [-6,-14,7,12]
      (.branch [-3,-18,4,15]
       (.branch [-18,-19,-21,19] (.branch [-4,22,5,18,-22] (.branch [-1,-2,3,2,-1,3] (.branch [-7,-7,-7,-21,-19,18] .endB .endB) .endB) (.branch [-6,-7,-7,-10] (.branch [-15,-15,-19,-16,-21] .endB .endB) .endB)) (.branch [-1,-3,-1,8,6] (.branch [-4,11,-19,5,16,-7] (.branch [-7,-7,-7,-22,21,10,-21,22,10] .endB .endB) .endB) (.branch [-1,-2,-1,-7,10] .endB .endB)))
       (.branch [-4,-20,-21,20,5,15] (.branch [-3,-4,8,19,-16,4] (.branch [-8,-20,8,14,16,-14] (.branch [-15,-15,21,-16] .endB .endB) .endB) (.branch [-4,-10,5,18,7,-10] .endB .endB)) (.branch [-7,-7,8,8,11] (.branch [-15,19,-16,18] (.branch [-3,-4,5,3,-18] .endB .endB) .endB) (.branch [-10,-22,10,22] .endB .endB))))
      (.branch [-2,7,-12,-3,8,12]
       (.branch [-7,15,-17,-19,8,14] (.branch [-8,14,-17,8,10] (.branch [-2,8,-3,-7,-7] (.branch [-14,17,-14,17] .endB .endB) .endB) (.branch [-6,-19,6,21,-18,-19] (.branch [-10,11,16,-13] .endB .endB) .endB)) (.branch [-7,-8,19,11,-19,8] (.branch [-3,15,-14,-19,4,12] (.branch [-1,-1,6,9,-4] .endB .endB) .endB) (.branch [-6,18,18,-7,10,7] .endB .endB)))
       (.branch [-19,-22,21,-22,-19,21] (.branch [-1,-14,1,10,12] (.branch [-14,-18,14,16,-19] (.branch [-10,18,22,14,-12,-20] .endB .endB) .endB) (.branch [-11,12,-17] .endB .endB)) (.branch [-1,2,-7,6] (.branch [-11,-19,-19,11,19,19] (.branch [-15,22,17,-19,-22] .endB .endB) .endB) (.branch [-7,-7,-7,-18,10,18,10] .endB .endB)))))
     (.branch [-4,-19,5,16]
      (.branch [-4,9,-4,9]
       (.branch [-18,-19,-19,21] (.branch [-3,-17,-19,5,16,14] (.branch [-1,-6,3,11,8,-3,6,8] (.branch [-13,14,-17,16] .endB .endB) .endB) (.branch [-10,-19,14,15,-12] (.branch [-18,-21,22,-21,-19,-22,21] .endB .endB) .endB)) (.branch [-2,-13,3,-12,14,12] (.branch [-7,15,-14,-19,8,12] (.branch [-1,4,4,-8,-4] .endB .endB) .endB) (.branch [-1,10,2,6,10] .endB .endB)))
       (.branch [-20,22,-20,22] (.branch [-7,8,13,-16] (.branch [-7,15,-16,8,13,-15] (.branch [-7,-8,11,-17,9,14] .endB .endB) .endB) (.branch [-2,-21,3,-8,21,7] .endB .endB)) (.branch [-6,-7,-10,7] (.branch [-4,11,5,18,-7] (.branch [-7,-7,-7,-21,-10,11,21,-10,11] .endB .endB) .endB) (.branch [-15,18,-15,18] .endB .endB))))
      (.branch [-8,15,-17,8,-16,14]
       (.branch [-4,-5,9,22,-20,5] (.branch [-4,-7,8,4,-10] (.branch [-3,-7,-7,-7,-11,10,8,-3,-10,11,8] (.branch [-4,5,-9,8,15] .endB .endB) .endB) (.branch [-5,-10,5,6] (.branch [-15,16,-21,-19,18,-21] .endB .endB) .endB)) (.branch [-1,3,13,-16,-10] (.branch [-2,-18,3,-8,18,7] (.branch [-7,-7,11,7,11] .endB .endB) .endB) (.branch [-10,-17,11,-22,14,19] .endB .endB)))
       (.branch [-4,-21,5,17,15,-17] (.branch [-1,10,2,-7,-7] (.branch [-3,-7,-7,-7,18,-15,8,-3,15,-18,8] (.branch [-1,-10,2,-7,-7] .endB .endB) .endB) (.branch [-7,-22,-15,8,14] .endB .endB)) (.branch [-6,-8,-6,7,8] (.branch [-6,-14,7,-10,14] (.branch [-7,-7,-7,-22,21,15,-18,-21,22,15,-18] .endB .endB) .endB) (.branch [-11,12,-18,-17,21] .endB .endB)))))))
   (.branch [-8,-17,9,14]
    (.branch [-17,-21,17,18]
     (.branch [-3,-17,4,14]
      (.branch [-4,5,18]
       (.branch [-3,4,-14,-18,14] (.branch [-4,20,5,-17,19,19] (.branch [-2,3,-2,3] (.branch [-10,-21,12,-18,-14] .endB .endB) .endB) (.branch [-10,-10,18,18] (.branch [-16,-16,-21,-16,-19] .endB .endB) .endB)) (.branch [-1,8,-3,10,-7] (.branch [-1,9,3,-8,18,-5] (.branch [-1,2,21,-10,-21] .endB .endB) .endB) (.branch [-3,-7,-7,-7,-22,21,8,-3,-21,22,8] .endB .endB)))
       (.branch [-5,-20,21,5,-19,17] (.branch [-7,-16,-9,11,9,16] (.branch [-7,16,-17,8,14,-16] (.branch [-18,20,22,22] .endB .endB) .endB) (.branch [-4,-10,11,4,-10] .endB .endB)) (.branch [-7,8,-11,10] (.branch [-15,-19,16,16] (.branch [-2,3,-2,3,-18,-18] .endB .endB) .endB) (.branch [-10,-22,14,19,-12] .endB .endB))))
      (.branch [-2,7,-3,-11,8,3]
       (.branch [-4,-5,20,9,-17,5] (.branch [-7,8,14,-17] (.branch [-1,2,7,7,11,-8] (.branch [-15,16,18,19] .endB .endB) .endB) (.branch [-6,-19,6,19] (.branch [-7,-7,-7,-7,-7,-7] .endB .endB) .endB)) (.branch [-2,-13,-11,16,2,6] (.branch [-2,5,-12,-16,12] (.branch [-1,-1,6,1,7,10] .endB .endB) .endB) (.branch [-4,-11,4,7,-18,-18] .endB .endB)))
       (.branch [-21,22,-21,22] (.branch [-3,-7,-17,8,4,12] (.branch [-13,-14,-22,14,13,15] (.branch [-12,-20,12,16] .endB .endB) .endB) (.branch [-7,10,-7,12,-14] .endB .endB)) (.branch [-2,-8,3,-11,3,7] (.branch [-7,-21,7,-21] (.branch [-7,-7,-7,-21,15,-18,21,15,-18] .endB .endB) .endB) (.branch [-6,-18,-7,-7,18,10] .endB .endB)))))
     (.branch [-15,-16,19,16]
      (.branch [-1,-2,7,2]
       (.branch [-5,-21,5,18,-19] (.branch [-3,-22,-15,4,14] (.branch [-1,-6,3,2,11,7] (.branch [-7,-7,-7,18,-15,-15,18,15] .endB .endB) .endB) (.branch [-6,-21,-21,-14,7,12] (.branch [-18,-18,-21,-21] .endB .endB) .endB)) (.branch [-3,13,-14,-17,4,12] (.branch [-3,5,-15] (.branch [-6,-9,-11,-11,9,-10] .endB .endB) .endB) (.branch [-2,-10,2,7,-10] .endB .endB)))
       (.branch [-16,19,-16,19] (.branch [-3,-4,8,-11,4,8] (.branch [-7,-8,9,8,13,-19] (.branch [-8,-9,12,-20,9] .endB .endB) .endB) (.branch [-2,3,-7,21,8,-21] .endB .endB)) (.branch [-8,-8,10,8,11] (.branch [-3,-21,3,-21] (.branch [-7,-7,-7,-18,-10,11,18,-10,11] .endB .endB) .endB) (.branch [-6,7,-11,-10,11,11] .endB .endB))))
      (.branch [-6,-10,7,7]
       (.branch [-8,-20,9,22,17,-19] (.branch [-3,-17,4,10,12] (.branch [-1,3,-7,-11,10,8] (.branch [-16,17,22,22,21] .endB .endB) .endB) (.branch [-3,5,6,-15,-6] (.branch [-16,-19,21,-18,-16,19] .endB .endB) .endB)) (.branch [-1,-4,7,19,3,-16] (.branch [-2,-18,-9,3,5] (.branch [-10,-11,-11,18,-15,-11,10,18,-15,-10,11,15,-18] .endB .endB) .endB) (.branch [-6,-21,-6,21,7,7,7] .endB .endB)))
       (.branch [-18,-20,21,18,22] (.branch [-1,-14,10,2,-6,12] (.branch [-2,18,-15,3,13,-19] (.branch [-10,-15,18,15,-10,18,-15] .endB .endB) .endB) (.branch [-2,-15,2,17,-22] .endB .endB)) (.branch [-7,-8,11,11,7,-8] (.branch [-1,2,21,-7,21,-6] (.branch [-15,-22,-19,-15,-22,21,18] .endB .endB) .endB) (.branch [-14,-18,14,15,-18] .endB .endB))))))
    (.branch [-14,-19,14,15]
     (.branch [-7,-14,8,12]
      (.branch [-6,-7,10,7]
       (.branch [-5,-21,5,19,18] (.branch [-4,-22,4,-15,17] (.branch [-6,10,7,7] (.branch [-15,19,16,-19,-16] .endB .endB) .endB) (.branch [-6,-6,-18,-18] (.branch [-16,-19,-21,-18,-16,19] .endB .endB) .endB)) (.branch [-1,6,-1,6] (.branch [-5,-11,5,7] (.branch [-6,9,15,-18,11,11] .endB .endB) .endB) (.branch [-1,-1,-7,-2,10] .endB .endB)))
       (.branch [-16,19,-17,-22,20,17] (.branch [-3,-4,8,4,16,-13] (.branch [-8,-20,9,15,22] (.branch [-15,-18,15,17,-20] .endB .endB) .endB) (.branch [-6,21,10,-7,-21] .endB .endB)) (.branch [-7,11,-8,10] (.branch [-15,-19,-15,19,19] (.branch [-2,-5,8,4,-18] .endB .endB) .endB) (.branch [-6,-21,22,10,-7,-22,21] .endB .endB))))
      (.branch [-2,7,-3,-8,11,3]
       (.branch [-7,-17,8,-19,14,15] (.branch [-7,-11,8,8] (.branch [-1,3,-2,-8,7,3] (.branch [-13,14,-13,14] .endB .endB) .endB) (.branch [-7,10,-15,-10,7,15] (.branch [-18,19,21,22,22,22] .endB .endB) .endB)) (.branch [-7,-19,-8,19,11,8] (.branch [-2,-15,3,-2,5] (.branch [-6,9,-8,-9,8,9,-10] .endB .endB) .endB) (.branch [-6,7,-10,7,7,7] .endB .endB)))
       (.branch [-19,-20,-19,21,-22] (.branch [-1,-12,2,-3,12,2] (.branch [-15,16,-19,18] (.branch [-10,11,14,-22,-15] .endB .endB) .endB) (.branch [-2,-17,2,17] .endB .endB)) (.branch [-10,-11,10,-11] (.branch [-11,-18,11,-21,19,19] (.branch [-15,-22,15,21,20] .endB .endB) .endB) (.branch [-10,-18,21,19,10,19] .endB .endB)))))
     (.branch [-3,-16,4,13]
      (.branch [-1,-3,-10,7,6,3]
       (.branch [-8,-20,9,-20,17,16] (.branch [-3,-15,4,-14,16,14] (.branch [-3,-6,3,-8,-6,8,-3,6,8] (.branch [-18,22,20,20,20] .endB .endB) .endB) (.branch [-10,-19,10,19] (.branch [-19,20,21,22] .endB .endB) .endB)) (.branch [-6,-14,-17,8,14,12] (.branch [-12,-19,12,15] (.branch [-1,4,3,-9,-4] .endB .endB) .endB) (.branch [-6,-10,-6,10,6,10] .endB .endB)))
       (.branch [-19,-22,21,20,22] (.branch [-7,-9,11,9] (.branch [-8,-19,8,13,15,-13] (.branch [-11,-20,12,-20,17] .endB .endB) .endB) (.branch [-7,8,17,-14] .endB .endB)) (.branch [-6,-11,-11,-8] (.branch [-7,-18,7,-18] (.branch [-2,3,21,-10,11,-21] .endB .endB) .endB) (.branch [-15,-15,18,-15,-15,18] .endB .endB))))
      (.branch [-4,-17,4,-18,14]
       (.branch [-4,-5,9,4,-15] (.branch [-3,-7,-4,11,9,4] (.branch [-4,17,-19,4,16,-14] (.branch [-4,19,-21,5,15] .endB .endB) .endB) (.branch [-3,-18,5,18,15] (.branch [-7,-7,-7,-17,16,-21,22] .endB .endB) .endB)) (.branch [-1,16,2,-16,10] (.branch [-18,21,19,19] (.branch [-2,10,3,7,11] .endB .endB) .endB) (.branch [-10,-17,-22,11,14,19] .endB .endB)))
       (.branch [-3,-22,-18,4,17] (.branch [-1,-2,-1,10,7] (.branch [-3,9,-4,8] (.branch [-1,3,-22,-11,22] .endB .endB) .endB) (.branch [-2,-22,2,-7,22,7] .endB .endB)) (.branch [-2,7,-8,-11,3,3] (.branch [-6,-12,-7,14] (.branch [-15,16,19,18,21,18] .endB .endB) .endB) (.branch [-12,-21,12,18] .endB .endB))))))))
  (.branch [-16,-17,20,17]
   (.branch [-8,-20,9,17]
    (.branch [-13,-14,17,14]
     (.branch [-4,-11,4,7]
      (.branch [-11,-18,11,18]
       (.branch [-3,4,-3,4] (.branch [-5,-20,22,5,-20,17] (.branch [-2,11,8,-3,6,-8] (.branch [-10,-21,-21,12,-14] .endB .endB) .endB) (.branch [-6,-7,10,-18,-18,7] (.branch [-15,-18,-16,-16,-21,19] .endB .endB) .endB)) (.branch [-1,8,-3,7,-10] (.branch [-1,9,3,-8,-4] (.branch [-1,2,-22,-2,1,22] .endB .endB) .endB) (.branch [-2,-22,21,3,-8,-21,22,7] .endB .endB)))
       (.branch [-5,-20,5,-21,17] (.branch [-7,-8,11,-19,9,16] (.branch [-14,-22,-18,14,16] (.branch [-18,-21,22,19,22] .endB .endB) .endB) (.branch [-4,-10,5,-6,18] .endB .endB)) (.branch [-10,11,13,-16] (.branch [-16,-16,18,16,19] (.branch [-2,3,-2,3,-21,-21] .endB .endB) .endB) (.branch [-12,-22,12,19] .endB .endB))))
      (.branch [-7,10,-14,-11,8,14]
       (.branch [-3,-17,4,-5,17,4] (.branch [-7,-15,7,17,-22] (.branch [-6,-11,-7,-7,8] (.branch [-18,-19,18,-19] .endB .endB) .endB) (.branch [-6,-7,10,19,7,-19] (.branch [-6,7,7,7,7,-10] .endB .endB) .endB)) (.branch [-2,-16,11,3,-7,13] (.branch [-3,14,5,-12,-16] (.branch [-1,-6,-7,-2,-7] .endB .endB) .endB) (.branch [-6,-10,11,7,7,7,-6,-11,10] .endB .endB)))
       (.branch [-17,21,-22,17,18,-19] (.branch [-1,-14,-4,17,7,3] (.branch [-13,-14,22,17,-19,14] (.branch [-11,12,-16,-20,17] .endB .endB) .endB) (.branch [-10,12,-14] .endB .endB)) (.branch [-2,-8,3,3] (.branch [-7,-19,7,-21,19,-18] (.branch [-7,-7,-7,-21,-19,-18] .endB .endB) .endB) (.branch [-6,18,-7,-7,18,10] .endB .endB)))))
     (.branch [-18,-19,21,19]
      (.branch [-3,-11,3,7]
       (.branch [-4,21,5,19] (.branch [-3,-22,3,22] (.branch [-1,-2,6,1,-7] (.branch [-7,-7,-7,15,15,15] .endB .endB) .endB) (.branch [-10,14,21,21,-12] (.branch [-18,-21,-18,21,18,21] .endB .endB) .endB)) (.branch [-1,2,2,-6,-2] (.branch [-3,4,18,-15] (.branch [-7,-7,-9,11,11,9] .endB .endB) .endB) (.branch [-1,-1,-10,-2] .endB .endB)))
       (.branch [-5,19,-21,5,16,-19] (.branch [-3,-19,-11,4,8,13] (.branch [-8,-9,19,11,8,-13] (.branch [-8,-9,12,8,-17] .endB .endB) .endB) (.branch [-2,3,-21,-11,10,-21] .endB .endB)) (.branch [-7,-8,-10,8,10] (.branch [-3,21,4,-19,-15] (.branch [-2,3,-18,-10,11,18] .endB .endB) .endB) (.branch [-7,8,10,11] .endB .endB))))
      (.branch [-7,10,-7,10]
       (.branch [-8,-20,22,9,17,-19] (.branch [-10,-10] (.branch [-1,3,-7,8,-10] (.branch [-13,14,22,22,21] .endB .endB) .endB) (.branch [-6,-15,6,15] (.branch [-15,21,19,-16,-19] .endB .endB) .endB)) (.branch [-1,-16,-4,7,19,3] (.branch [-3,9,18,-5,8] (.branch [-6,9,-11,10,18,-15,-10,11,15,-18,-10] .endB .endB) .endB) (.branch [-6,15,-18,7,7,7,-6,18,-15] .endB .endB)))
       (.branch [-18,-20,19,19,22] (.branch [-1,-12,2,-6,12] (.branch [-3,-4,8,3,19,-13] (.branch [-10,17,-20,-10,18,-15] .endB .endB) .endB) (.branch [-2,-15,2,15] .endB .endB)) (.branch [-6,8,7,8,8] (.branch [-1,2,-7,-6] (.branch [-15,-22,-19,-15,19,22] .endB .endB) .endB) (.branch [-7,-7,-7,-21,10,21,10] .endB .endB))))))
    (.branch [-4,-21,5,19]
     (.branch [-3,-4,9,4]
      (.branch [-7,-15,7,15]
       (.branch [-4,5,-18] (.branch [-4,-22,4,22] (.branch [-1,-2,3,2,11] (.branch [-15,-21,19,-16,-19] .endB .endB) .endB) (.branch [-6,-6,-10,-10] (.branch [-16,-21,16,-21,-19] .endB .endB) .endB)) (.branch [-1,-8,1,3,6] (.branch [-5,-11,5,16,7,-16] (.branch [-7,-7,-7,-11,-11,-11] .endB .endB) .endB) (.branch [-1,-7,-2,7,1,2] .endB .endB)))
       (.branch [-20,-20,21,20,22] (.branch [-3,-4,8,19,3,-13] (.branch [-8,-20,8,18,22] (.branch [-15,-15,-18,20,-17] .endB .endB) .endB) (.branch [-6,18,10,-7,-18] .endB .endB)) (.branch [-6,-10,8,8,11] (.branch [-15,19,-16,-18] (.branch [-1,-4,5,3,-18,-11] .endB .endB) .endB) (.branch [-7,-22,7,-10,22,10] .endB .endB))))
      (.branch [-2,7,-2,7]
       (.branch [-7,-17,-19,8,14,15] (.branch [-7,8,8,-10,-8] (.branch [-3,-7,-7,-7,-10,8,-3,10,8] (.branch [-13,-17,14,14] .endB .endB) .endB) (.branch [-6,18,-21,6,21,-18] (.branch [-19,20,-22,-21] .endB .endB) .endB)) (.branch [-7,-8,19,11,8,-19] (.branch [-2,-15,3,-12,16,12] (.branch [-6,9,8,-9,-9] .endB .endB) .endB) (.branch [-6,15,-18,-18,6,-15] .endB .endB)))
       (.branch [-19,21,-22,-20,-22] (.branch [-1,-12,-3,8,12,2] (.branch [-3,4,16,-19] (.branch [-13,14,-22,-15,16] .endB .endB) .endB) (.branch [-2,-14,3,11,17] .endB .endB)) (.branch [-10,11,-10,11] (.branch [-11,-18,-21,11,19,19] (.branch [-15,22,17,-20,-20] .endB .endB) .endB) (.branch [-10,-19,10,21,-18,-19] .endB .endB)))))
     (.branch [-7,-16,8,13]
      (.branch [-3,8,-3,8]
       (.branch [-8,-20,-22,20,9,16] (.branch [-4,15,-17,-19,5,14] (.branch [-1,-6,1,-8,-6,8,-3,6,8] (.branch [-18,22,20,22,19] .endB .endB) .endB) (.branch [-10,-19,10,12,15,-12] (.branch [-7,-7,-7,-22,21,18,-21,22,18] .endB .endB) .endB)) (.branch [-7,13,-14,-17,8,12] (.branch [-8,-19,8,12,15,-12] (.branch [-3,4,-8,9] .endB .endB) .endB) (.branch [-1,2,7,10,6,10] .endB .endB)))
       (.branch [-19,-22,20,20] (.branch [-7,-16,7,16] (.branch [-7,15,-16,-19,8,13] (.branch [-8,-9,20,11,-17,9] .endB .endB) .endB) (.branch [-3,-7,-7,-7,-21,8,-3,21,8] .endB .endB)) (.branch [-6,-6] (.branch [-5,-11,5,-18,7,-18] (.branch [-2,3,-22,-3,2,22] .endB .endB) .endB) (.branch [-15,-18,-15,18] .endB .endB))))
      (.branch [-7,-15,8,-14,16,14]
       (.branch [-3,-18,-5,9,4] (.branch [-1,-4,-9,4,7,3] (.branch [-4,-22,5,18,22] (.branch [-5,19,-21,5,-8,9] .endB .endB) .endB) (.branch [-3,18,4,15] (.branch [-7,-7,-7,-16,15,21] .endB .endB) .endB)) (.branch [-1,16,2,-16,-10] (.branch [-3,-7,-7,-7,-18,8,-3,18,8] (.branch [-2,10,11,3,11] .endB .endB) .endB) (.branch [-10,19,-17,-22,11,14] .endB .endB)))
       (.branch [-3,-18,-20,21,4,17] (.branch [-1,-2,7,7,-2,7] (.branch [-3,4,-9,8] (.branch [-1,2,10,-7,-7,-7] .endB .endB) .endB) (.branch [-7,-22,7,22] .endB .endB)) (.branch [-1,2,8,-6,-8] (.branch [-18,-18,21,21] (.branch [-18,-19,-19,-21] .endB .endB) .endB) (.branch [-11,-21,12,-17,21] .endB .endB)))))))
   (.branch [-4,-20,5,17]
    (.branch [-11,-19,11,19]
     (.branch [-10,14,-12]
      (.branch [-10,-15,10,15]
       (.branch [-18,-18] (.branch [-4,22,5,-20,19,19] (.branch [-1,-2,3,-2,7,3] (.branch [-10,-19,18,-10,-21] .endB .endB) .endB) (.branch [-7,-10,-7,10] (.branch [-15,-15,-19,16,19,16] .endB .endB) .endB)) (.branch [-1,-3,7,-10,3,6] (.branch [-4,11,-19,-11,5,16] (.branch [-1,2,-22,21,-10,-21,22] .endB .endB) .endB) (.branch [-1,2,7,6,10,6] .endB .endB)))
       (.branch [-4,-20,5,-19,17,15] (.branch [-8,9,16,-19] (.branch [-7,16,-17,-20,8,14] (.branch [-16,17,-20,18,21] .endB .endB) .endB) (.branch [-4,-10,4,7,-10] .endB .endB)) (.branch [-7,8,-10,11] (.branch [-15,-19,18,16,19] (.branch [-3,-5,4,4,15] .endB .endB) .endB) (.branch [-10,-22,10,12,19,-12] .endB .endB))))
      (.branch [-2,7,-12,-8,3,12]
       (.branch [-4,-5,22,9,-20,5] (.branch [-7,-17,8,10,12] (.branch [-1,2,7,7,7,-10] (.branch [-16,17,-22,-19,-18] .endB .endB) .endB) (.branch [-6,-19,21,-18,6,-19] (.branch [-1,8,-3,6,-7,-7,-7] .endB .endB) .endB)) (.branch [-1,2,-13,-11,16] (.branch [-2,-14,-19,4,16,12] (.branch [-1,9,-4,-10,-7] .endB .endB) .endB) (.branch [-4,-11,4,10,7,-6] .endB .endB)))
       (.branch [-21,-22,21,-22] (.branch [-1,-14,-4,8,4,12] (.branch [-14,-22,14,19] (.branch [-10,14,16,-12,-20] .endB .endB) .endB) (.branch [-7,12,-17,-8,10] .endB .endB)) (.branch [-1,8,2,-7,-3] (.branch [-7,21,8,-10,11,21] (.branch [-15,17,-20,-20,21,20] .endB .endB) .endB) (.branch [-6,-18,-6,10,18,10] .endB .endB)))))
     (.branch [-8,-19,9,16]
      (.branch [-1,-3,7,3]
       (.branch [-18,-21,19,19] (.branch [-3,-15,4,14,-22] (.branch [-1,-6,3,2,8,8] (.branch [-15,-18,-15,-18] .endB .endB) .endB) (.branch [-6,-21,-21,6,21,21] (.branch [-18,-18,-21,22,-21,22] .endB .endB) .endB)) (.branch [-2,-14,-17,4,14,12] (.branch [-7,15,-14,8,12,-15] (.branch [-6,-9,-6,8,9,-10] .endB .endB) .endB) (.branch [-2,-10,2,7,10] .endB .endB)))
       (.branch [-16,19,-17,-20,22,17] (.branch [-3,-4,8,4,-7,8] (.branch [-7,18,-15,8,13,-19] (.branch [-7,-8,-20,9,8,14] .endB .endB) .endB) (.branch [-2,3,-7,-21,8,-21] .endB .endB)) (.branch [-6,8,11,11] (.branch [-2,-21,3,-21,-2,3] (.branch [-2,3,-21,-10,11,21] .endB .endB) .endB) (.branch [-7,-7,-7,-10,-11,-10,11,11] .endB .endB))))
      (.branch [-8,15,-17,-19,9,14]
       (.branch [-9,-22,9,22] (.branch [-4,14,-17,4,10] (.branch [-2,-11,10,3,-8,-10,11,7] (.branch [-8,9,18,-15] .endB .endB) .endB) (.branch [-3,10,5,-15,-6] (.branch [-15,21,16,18,-21] .endB .endB) .endB)) (.branch [-1,-16,1,16] (.branch [-1,9,18,2,-7,-5] (.branch [-7,-7,-7,-11,10,18,-15,-11,10,15,-18,-10,11,15,-18] .endB .endB) .endB) (.branch [-11,12,-19,-17,22] .endB .endB)))
       (.branch [-3,-18,-20,5,17,15] (.branch [-1,10,2,-6,-10] (.branch [-2,18,-15,3,-8,15,-18,7] (.branch [-7,-7,-7,18,-15,10,15,-18,10] .endB .endB) .endB) (.branch [-2,-22,2,22] .endB .endB)) (.branch [-6,11,11,7,8] (.branch [-6,-12,-10,7,12] (.branch [-15,-21,22,-21,-19,-15,-22,21,18] .endB .endB) .endB) (.branch [-10,-19,18,14,18,-12] .endB .endB))))))
    (.branch [-7,-8,11,8]
     (.branch [-2,-14,3,12]
      (.branch [-3,-10,3,6]
       (.branch [-5,-21,5,-21,19] (.branch [-15,17,-22] (.branch [-1,-2,-1,6,-7] (.branch [-15,-15,-21,-16] .endB .endB) .endB) (.branch [-6,-14,7,12,-18,-18] (.branch [-15,-21,16,18,21] .endB .endB) .endB)) (.branch [-1,-7,1,2,6] (.branch [-1,3,5,-7,-5] (.branch [-10,11,13,-19,15,-18] .endB .endB) .endB) (.branch [-1,-10,1,7,6] .endB .endB)))
       (.branch [-5,19,-21,5,19,-16] (.branch [-3,-19,-11,19,3,7] (.branch [-8,9,15,-18] (.branch [-7,-9,11,17,8,-14] .endB .endB) .endB) (.branch [-6,-21,10,-7,21] .endB .endB)) (.branch [-7,-11,7,8,10] (.branch [-15,-19,-15,-21,18] (.branch [-1,-4,5,2,18,-10] .endB .endB) .endB) (.branch [-6,-21,22,7,7,7,-6,-22,21] .endB .endB))))
      (.branch [-8,11,-8,11]
       (.branch [-8,-19,8,19] (.branch [-7,8,-7,8] (.branch [-1,3,-2,-11,10,3] (.branch [-13,14,-16,17] .endB .endB) .endB) (.branch [-6,-7,10,15,7,-15] (.branch [-7,-7,-7,22,22,22] .endB .endB) .endB)) (.branch [-7,-19,7,19] (.branch [-2,-8,5,-15,3] (.branch [-6,9,13,-19,-7,9,-10] .endB .endB) .endB) (.branch [-6,-18,-6,18,7,7,7] .endB .endB)))
       (.branch [-18,-19,20,19,22] (.branch [-2,-12,-10,3,12] (.branch [-3,4,15,-18] (.branch [-11,17,12,-14,-14] .endB .endB) .endB) (.branch [-2,-22,-15,2,17] .endB .endB)) (.branch [-7,-8,-7,10,-11] (.branch [-11,-21,11,21] (.branch [-19,22,-20,-21] .endB .endB) .endB) (.branch [-10,-18,21,10,21,-18] .endB .endB)))))
     (.branch [-3,-19,4,16]
      (.branch [-1,6,-3,-10,7,3]
       (.branch [-9,-20,22,9,-20,17] (.branch [-14,-14,16,14,22] (.branch [-1,3,-8,10,-7] (.branch [-18,22,22,19,20] .endB .endB) .endB) (.branch [-6,-7,-19,10,19,7] (.branch [-18,19,-22,-21,22,22] .endB .endB) .endB)) (.branch [-6,-13,7,-12,14,12] (.branch [-3,-14,4,19,12,-15] (.branch [-1,9,8,-3,-4] .endB .endB) .endB) (.branch [-6,-10,11,7,11] .endB .endB)))
       (.branch [-17,21,-22,17,19,-18] (.branch [-1,-4,7,4] (.branch [-13,-19,13,15] (.branch [-16,17,-16,17] .endB .endB) .endB) (.branch [-2,-8,7,3,11] .endB .endB)) (.branch [-1,3,-11] (.branch [-7,-19,-21,19,7,18] (.branch [-2,3,-22,21,-10,11,-21,22] .endB .endB) .endB) (.branch [-6,-7,-7,10] .endB .endB))))
      (.branch [-3,4,-14,18,14]
       (.branch [-4,22,-20,5,15] (.branch [-1,-4,-9,11,9,4] (.branch [-4,19,-17,-22,5,14] (.branch [-19,22,-20,21] .endB .endB) .endB) (.branch [-4,-18,-18,5,18] (.branch [-7,-7,-7,-19,18,21] .endB .endB) .endB)) (.branch [-1,2,-16,10,16] (.branch [-4,-19,4,-18,16] (.branch [-2,3,7,11,7,10] .endB .endB) .endB) (.branch [-11,-22,11,22] .endB .endB)))
       (.branch [-4,-20,-22,20,5,16] (.branch [-1,-2,-1,7,6] (.branch [-1,9,-4,7,-10] (.branch [-1,22,3,-22,-11] .endB .endB) .endB) (.branch [-2,3,-2,21,3,-21] .endB .endB)) (.branch [-3,-8,11,-3,11,8] (.branch [-7,-18,7,18] (.branch [-15,-18,19,16,19] .endB .endB) .endB) (.branch [-10,-10,21,21] .endB .endB)))))))))

def turns : List Nat := [4,5,4,4,4,4,4,4,4,5,4,4,4,5,5,4,4,4,5,4,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,4,5,4,5,5,2,2]

def batch0 : List Splice.Link := [
  ⟨38,43,0,6,1,9⟩,
  ⟨39,43,4,5,0,4⟩,
  ⟨46,47,2,4,0,10⟩,
  ⟨4,16,2,2,0,11⟩,
  ⟨40,41,2,3,0,10⟩,
  ⟨22,23,2,2,0,11⟩,
  ⟨45,51,0,3,0,2⟩,
  ⟨51,52,0,9,4,0⟩,
  ⟨53,50,0,0,0,8⟩,
  ⟨50,54,0,0,1,1⟩,
  ⟨55,49,0,3,0,2⟩,
  ⟨49,56,0,9,4,0⟩,
  ⟨38,57,2,0,0,6⟩,
  ⟨6,12,2,2,0,10⟩,
  ⟨27,59,2,6,0,7⟩,
  ⟨16,60,2,4,0,10⟩,
  ⟨8,34,4,2,0,6⟩,
  ⟨18,62,2,2,0,8⟩,
  ⟨21,44,2,0,0,6⟩,
  ⟨21,64,2,3,0,2⟩,
  ⟨63,65,0,0,0,7⟩,
  ⟨63,66,0,0,1,1⟩,
  ⟨25,67,0,0,0,7⟩,
  ⟨34,67,0,1,1,2⟩,
  ⟨13,69,0,0,0,2⟩,
  ⟨68,70,0,1,0,0⟩,
  ⟨25,68,0,0,1,1⟩,
  ⟨13,72,2,0,0,6⟩,
  ⟨34,73,0,0,0,2⟩,
  ⟨71,74,0,0,0,2⟩,
  ⟨67,75,0,0,0,6⟩,
  ⟨1,27,0,2,0,11⟩,
  ⟨3,5,0,0,1,7⟩,
  ⟨77,78,0,0,1,1⟩,
  ⟨7,21,0,2,0,11⟩]

theorem batchOK0 : Splice.certify db 45 batch0 = true := by decide +kernel

def batch1 : List Splice.Link := [
  ⟨8,18,0,0,1,7⟩,
  ⟨80,81,0,0,1,4⟩,
  ⟨79,82,0,5,1,2⟩,
  ⟨12,16,2,2,0,11⟩,
  ⟨37,84,2,9,0,10⟩,
  ⟨14,16,0,1,0,0⟩,
  ⟨85,86,0,0,2,2⟩,
  ⟨1,5,0,7,1,4⟩,
  ⟨87,88,0,0,0,3⟩,
  ⟨2,5,4,6,0,7⟩,
  ⟨89,90,0,0,2,1⟩,
  ⟨83,91,4,5,0,8⟩,
  ⟨21,34,2,0,0,8⟩,
  ⟨36,93,0,0,0,3⟩,
  ⟨92,94,0,0,0,2⟩,
  ⟨7,34,0,0,0,2⟩,
  ⟨10,96,0,3,1,0⟩,
  ⟨71,97,4,4,0,9⟩,
  ⟨7,12,0,0,1,6⟩,
  ⟨98,99,0,10,3,9⟩,
  ⟨95,100,0,0,2,8⟩,
  ⟨2,3,4,5,0,4⟩,
  ⟨13,28,0,0,0,2⟩,
  ⟨25,75,0,0,1,0⟩,
  ⟨103,104,2,3,0,7⟩,
  ⟨103,105,0,0,0,2⟩,
  ⟨106,102,0,0,0,8⟩,
  ⟨102,107,0,0,1,1⟩,
  ⟨1,108,2,0,0,6⟩,
  ⟨101,109,0,1,0,0⟩,
  ⟨2,10,0,0,0,2⟩,
  ⟨25,75,2,3,0,2⟩,
  ⟨111,112,0,2,2,4⟩,
  ⟨111,113,0,5,3,3⟩,
  ⟨72,114,0,0,0,6⟩]

theorem batchOK1 : Splice.certify db 80 batch1 = true := by decide +kernel

def batch2 : List Splice.Link := [
  ⟨104,115,0,1,1,10⟩,
  ⟨110,116,0,0,0,7⟩,
  ⟨1,117,0,5,2,6⟩,
  ⟨76,118,0,8,2,6⟩,
  ⟨1,109,2,3,0,2⟩,
  ⟨119,120,2,0,0,8⟩,
  ⟨75,121,0,8,2,7⟩,
  ⟨7,36,0,3,0,2⟩,
  ⟨12,13,4,6,0,7⟩,
  ⟨123,124,0,10,3,6⟩,
  ⟨122,125,0,2,0,9⟩,
  ⟨1,28,0,2,0,11⟩,
  ⟨3,7,0,0,1,7⟩,
  ⟨127,128,0,0,1,1⟩,
  ⟨98,73,4,2,0,11⟩,
  ⟨129,130,0,7,1,4⟩,
  ⟨121,131,2,6,0,5⟩,
  ⟨34,132,0,8,2,6⟩,
  ⟨7,95,2,4,0,8⟩,
  ⟨133,134,0,0,0,3⟩,
  ⟨36,135,0,1,1,4⟩,
  ⟨126,136,0,8,3,4⟩,
  ⟨18,135,2,3,0,8⟩,
  ⟨137,138,0,0,0,3⟩,
  ⟨18,28,4,7,0,8⟩,
  ⟨8,12,2,2,0,10⟩,
  ⟨140,141,2,4,0,10⟩,
  ⟨139,142,0,0,0,3⟩,
  ⟨61,143,0,8,3,4⟩,
  ⟨37,135,0,1,1,4⟩,
  ⟨144,145,0,0,1,2⟩,
  ⟨16,19,0,4,1,4⟩,
  ⟨22,147,0,0,1,1⟩,
  ⟨146,148,0,6,2,6⟩,
  ⟨15,55,2,0,0,6⟩]

theorem batchOK2 : Splice.certify db 115 batch2 = true := by decide +kernel

def batch3 : List Splice.Link := [
  ⟨15,150,2,3,0,2⟩,
  ⟨149,151,0,0,0,7⟩,
  ⟨152,149,0,0,1,1⟩,
  ⟨18,19,0,4,1,4⟩,
  ⟨24,154,0,0,1,1⟩,
  ⟨146,155,0,6,2,4⟩,
  ⟨21,43,0,2,0,11⟩,
  ⟨17,21,0,2,0,11⟩,
  ⟨157,158,0,1,3,6⟩,
  ⟨11,27,2,2,0,11⟩,
  ⟨15,27,0,1,1,6⟩,
  ⟨160,161,0,2,0,11⟩,
  ⟨27,87,0,0,0,2⟩,
  ⟨21,163,4,2,0,8⟩,
  ⟨30,164,2,8,0,5⟩,
  ⟨31,165,0,3,0,2⟩,
  ⟨11,41,0,2,0,11⟩,
  ⟨29,31,2,1,0,0⟩,
  ⟨167,168,0,3,3,6⟩,
  ⟨165,169,0,3,3,6⟩,
  ⟨17,170,2,6,0,7⟩,
  ⟨166,171,0,0,0,5⟩,
  ⟨29,172,0,6,2,4⟩,
  ⟨162,173,0,0,1,0⟩,
  ⟨159,174,4,2,0,4⟩,
  ⟨156,175,0,1,0,0⟩,
  ⟨18,43,0,2,0,11⟩,
  ⟨16,24,0,7,1,4⟩,
  ⟨177,178,0,1,3,6⟩,
  ⟨176,179,2,4,0,7⟩,
  ⟨42,51,2,0,0,10⟩,
  ⟨40,181,2,4,0,9⟩,
  ⟨19,23,2,5,0,4⟩,
  ⟨39,183,2,4,0,7⟩,
  ⟨182,184,0,1,3,4⟩]

theorem batchOK3 : Splice.certify db 150 batch3 = true := by decide +kernel

def batch4 : List Splice.Link := [
  ⟨19,185,0,4,1,11⟩,
  ⟨180,186,0,0,1,3⟩,
  ⟨187,58,0,4,2,4⟩,
  ⟨42,53,0,1,1,6⟩,
  ⟨188,189,0,9,3,2⟩,
  ⟨38,190,0,0,2,5⟩,
  ⟨176,171,2,2,0,8⟩,
  ⟨45,192,0,7,1,4⟩,
  ⟨193,57,0,3,2,4⟩,
  ⟨39,43,0,1,0,0⟩,
  ⟨194,195,0,9,3,2⟩,
  ⟨193,195,0,8,3,9⟩,
  ⟨196,197,2,3,0,2⟩,
  ⟨191,198,0,0,1,9⟩,
  ⟨52,181,0,10,4,7⟩,
  ⟨199,200,0,0,0,5⟩,
  ⟨9,24,2,2,0,11⟩,
  ⟨18,23,0,3,0,2⟩,
  ⟨202,203,4,2,0,11⟩,
  ⟨9,22,2,2,0,11⟩,
  ⟨16,20,0,3,0,2⟩,
  ⟨205,206,4,2,0,11⟩,
  ⟨204,207,0,0,3,6⟩,
  ⟨32,41,4,4,0,8⟩,
  ⟨208,209,4,6,0,8⟩,
  ⟨201,210,0,5,3,6⟩,
  ⟨11,15,4,4,0,9⟩,
  ⟨87,212,2,8,0,5⟩,
  ⟨15,87,2,0,0,10⟩,
  ⟨213,214,2,4,0,5⟩,
  ⟨31,43,0,2,0,11⟩,
  ⟨215,216,0,3,0,2⟩,
  ⟨31,175,4,6,0,7⟩,
  ⟨217,218,0,10,4,4⟩,
  ⟨176,166,2,2,0,8⟩]

theorem batchOK4 : Splice.certify db 185 batch4 = true := by decide +kernel

def batch5 : List Splice.Link := [
  ⟨32,220,0,6,2,9⟩,
  ⟨221,153,0,0,1,2⟩,
  ⟨219,222,2,7,0,8⟩,
  ⟨211,223,0,0,1,0⟩,
  ⟨153,224,0,0,0,6⟩,
  ⟨225,172,0,0,2,5⟩,
  ⟨226,151,0,0,0,5⟩,
  ⟨227,152,2,1,0,8⟩,
  ⟨58,228,0,1,2,6⟩,
  ⟨55,226,0,5,1,2⟩,
  ⟨150,149,0,6,2,6⟩,
  ⟨57,231,0,0,1,8⟩,
  ⟨230,232,0,4,0,7⟩,
  ⟨230,233,0,0,1,8⟩,
  ⟨229,234,2,5,0,6⟩,
  ⟨38,153,4,1,0,4⟩,
  ⟨38,236,0,7,3,0⟩,
  ⟨235,237,0,0,0,7⟩,
  ⟨220,225,0,2,3,2⟩,
  ⟨238,239,4,4,0,7⟩,
  ⟨40,45,2,0,0,6⟩,
  ⟨41,241,0,1,0,0⟩,
  ⟨239,242,0,8,2,8⟩,
  ⟨197,243,2,7,0,6⟩,
  ⟨227,226,0,0,0,0⟩,
  ⟨153,245,0,0,0,6⟩,
  ⟨232,246,0,1,2,4⟩,
  ⟨38,150,0,1,1,6⟩,
  ⟨247,248,0,8,3,9⟩,
  ⟨15,150,0,6,1,6⟩,
  ⟨249,250,2,9,0,8⟩,
  ⟨238,251,2,5,0,4⟩,
  ⟨244,252,0,7,2,6⟩,
  ⟨15,241,2,2,0,11⟩,
  ⟨54,254,0,0,1,6⟩]

theorem batchOK5 : Splice.certify db 220 batch5 = true := by decide +kernel

def batch6 : List Splice.Link := [
  ⟨239,255,0,9,2,8⟩,
  ⟨253,256,0,0,1,5⟩,
  ⟨40,241,2,3,0,2⟩,
  ⟨43,258,2,1,0,10⟩,
  ⟨200,259,2,3,0,2⟩,
  ⟨239,260,0,8,0,3⟩,
  ⟨58,153,2,0,0,6⟩,
  ⟨190,262,0,6,2,4⟩,
  ⟨198,237,0,1,1,6⟩,
  ⟨263,264,4,4,0,6⟩,
  ⟨261,265,0,0,0,2⟩,
  ⟨150,266,0,1,0,0⟩,
  ⟨257,267,0,5,1,2⟩,
  ⟨240,268,2,4,0,15⟩,
  ⟨48,269,0,0,0,1⟩,
  ⟨57,192,0,3,1,0⟩,
  ⟨188,271,0,0,1,3⟩,
  ⟨228,238,0,5,2,0⟩,
  ⟨253,273,4,8,0,8⟩,
  ⟨230,274,2,8,0,5⟩,
  ⟨193,275,0,0,2,4⟩,
  ⟨272,276,0,0,0,13⟩,
  ⟨43,241,2,3,0,10⟩,
  ⟨226,278,0,3,0,2⟩,
  ⟨149,226,0,0,0,8⟩,
  ⟨151,192,0,3,0,2⟩,
  ⟨280,281,0,0,2,7⟩,
  ⟨279,282,0,0,0,8⟩,
  ⟨276,283,0,0,0,16⟩,
  ⟨34,133,0,3,0,2⟩,
  ⟨18,31,0,0,0,3⟩,
  ⟨2,8,4,5,0,4⟩,
  ⟨286,287,2,7,0,10⟩,
  ⟨285,288,0,0,0,9⟩,
  ⟨16,173,0,0,0,2⟩]

theorem batchOK6 : Splice.certify db 255 batch6 = true := by decide +kernel

def batch7 : List Splice.Link := [
  ⟨3,16,2,2,0,11⟩,
  ⟨290,291,0,0,0,5⟩,
  ⟨289,292,0,10,2,5⟩,
  ⟨5,135,0,4,1,4⟩,
  ⟨293,294,0,0,1,3⟩,
  ⟨15,27,2,0,0,10⟩,
  ⟨29,296,0,0,0,3⟩,
  ⟨213,297,4,4,0,8⟩,
  ⟨295,298,0,2,0,11⟩,
  ⟨29,37,0,0,0,2⟩,
  ⟨26,29,2,2,0,11⟩,
  ⟨300,301,0,0,0,5⟩,
  ⟨87,302,0,0,0,7⟩,
  ⟨9,14,0,1,1,6⟩,
  ⟨2,9,4,4,0,9⟩,
  ⟨304,305,4,6,0,8⟩,
  ⟨303,306,0,0,2,3⟩,
  ⟨289,307,0,0,0,2⟩,
  ⟨63,308,0,1,3,4⟩,
  ⟨295,163,0,0,0,3⟩,
  ⟨309,310,0,6,2,4⟩,
  ⟨40,311,2,0,0,10⟩,
  ⟨166,309,6,2,0,6⟩,
  ⟨312,313,0,8,3,6⟩,
  ⟨299,314,0,0,2,9⟩,
  ⟨276,315,0,0,0,16⟩,
  ⟨309,163,0,0,2,4⟩,
  ⟨44,317,0,5,1,2⟩,
  ⟨318,192,0,7,1,4⟩,
  ⟨226,319,0,3,1,0⟩,
  ⟨320,170,0,8,3,6⟩,
  ⟨321,69,0,2,1,4⟩,
  ⟨11,28,2,2,0,11⟩,
  ⟨17,28,0,0,0,3⟩,
  ⟨323,324,0,0,0,4⟩]

theorem batchOK7 : Splice.certify db 290 batch7 = true := by decide +kernel

def batch8 : List Splice.Link := [
  ⟨173,325,0,3,1,0⟩,
  ⟨239,326,0,4,1,6⟩,
  ⟨66,308,0,6,3,4⟩,
  ⟨328,310,0,7,2,4⟩,
  ⟨69,329,0,5,1,2⟩,
  ⟨22,37,0,0,0,2⟩,
  ⟨14,22,4,5,0,4⟩,
  ⟨331,332,0,0,0,5⟩,
  ⟨87,333,0,0,0,7⟩,
  ⟨24,334,0,6,1,6⟩,
  ⟨330,335,0,0,1,4⟩,
  ⟨336,328,0,5,1,2⟩,
  ⟨23,337,2,7,0,8⟩,
  ⟨23,31,4,7,0,8⟩,
  ⟨14,24,4,5,0,4⟩,
  ⟨339,340,2,4,0,10⟩,
  ⟨338,341,0,7,3,0⟩,
  ⟨241,330,4,5,0,6⟩,
  ⟨342,343,2,6,0,6⟩,
  ⟨318,69,4,0,0,6⟩,
  ⟨344,345,2,6,0,8⟩,
  ⟨327,346,2,6,0,10⟩,
  ⟨322,347,0,0,1,2⟩,
  ⟨276,348,0,0,0,12⟩,
  ⟨72,75,0,2,0,7⟩,
  ⟨28,34,4,2,0,6⟩,
  ⟨31,351,2,2,0,8⟩,
  ⟨309,352,0,0,0,3⟩,
  ⟨26,106,2,0,0,6⟩,
  ⟨353,354,0,1,0,0⟩,
  ⟨311,328,0,0,0,3⟩,
  ⟨67,356,0,1,0,0⟩,
  ⟨355,357,4,1,0,6⟩,
  ⟨350,358,0,0,2,5⟩,
  ⟨311,359,0,3,2,6⟩]

theorem batchOK8 : Splice.certify db 325 batch8 = true := by decide +kernel

def batch9 : List Splice.Link := [
  ⟨13,330,4,2,0,9⟩,
  ⟨360,361,2,4,0,6⟩,
  ⟨258,362,0,1,1,10⟩,
  ⟨17,34,0,0,0,3⟩,
  ⟨69,364,0,0,0,4⟩,
  ⟨326,365,0,0,0,1⟩,
  ⟨68,366,0,2,0,4⟩,
  ⟨215,367,0,0,0,2⟩,
  ⟨215,68,0,7,1,6⟩,
  ⟨368,369,0,0,2,1⟩,
  ⟨227,370,0,0,0,2⟩,
  ⟨11,11,0,3,0,2⟩,
  ⟨75,372,0,11,2,6⟩,
  ⟨33,75,0,1,1,6⟩,
  ⟨373,374,0,0,2,2⟩,
  ⟨239,375,0,2,1,6⟩,
  ⟨237,244,0,1,0,0⟩,
  ⟨377,370,4,0,0,8⟩,
  ⟨19,20,2,5,0,4⟩,
  ⟨19,20,0,3,1,0⟩,
  ⟨350,76,0,7,2,2⟩,
  ⟨20,237,0,0,0,7⟩,
  ⟨67,366,0,0,1,3⟩,
  ⟨38,383,0,1,1,6⟩,
  ⟨366,384,0,3,1,0⟩,
  ⟨236,385,0,0,1,4⟩,
  ⟨57,153,0,1,1,6⟩,
  ⟨236,387,0,5,2,4⟩,
  ⟨58,388,0,7,2,2⟩,
  ⟨386,389,0,4,0,5⟩,
  ⟨382,390,0,2,0,11⟩,
  ⟨381,391,0,8,0,5⟩,
  ⟨380,392,0,0,0,6⟩,
  ⟨379,393,2,8,0,10⟩,
  ⟨394,392,0,8,3,6⟩]

theorem batchOK9 : Splice.certify db 360 batch9 = true := by decide +kernel

def batch10 : List Splice.Link := [
  ⟨14,19,0,3,0,2⟩,
  ⟨19,396,2,4,0,9⟩,
  ⟨334,397,0,10,2,3⟩,
  ⟨38,398,4,7,0,8⟩,
  ⟨215,399,0,2,0,11⟩,
  ⟨38,215,0,6,1,6⟩,
  ⟨400,401,0,10,4,4⟩,
  ⟨76,402,2,2,0,4⟩,
  ⟨76,402,4,1,0,0⟩,
  ⟨403,404,0,0,1,1⟩,
  ⟨35,37,2,2,0,11⟩,
  ⟨37,38,4,6,0,7⟩,
  ⟨406,407,4,5,0,4⟩,
  ⟨38,408,0,10,3,6⟩,
  ⟨330,409,0,4,1,6⟩,
  ⟨39,330,0,0,0,3⟩,
  ⟨410,411,0,0,2,0⟩,
  ⟨36,67,2,0,0,6⟩,
  ⟨34,36,0,3,0,2⟩,
  ⟨413,414,0,0,1,1⟩,
  ⟨415,386,2,1,0,8⟩,
  ⟨412,416,2,4,0,7⟩,
  ⟨156,226,2,0,0,8⟩,
  ⟨17,418,0,3,0,2⟩,
  ⟨34,419,0,5,0,4⟩,
  ⟨417,420,0,0,0,6⟩,
  ⟨405,421,0,0,1,3⟩,
  ⟨395,422,4,7,0,6⟩,
  ⟨378,423,0,2,3,4⟩,
  ⟨376,424,0,0,1,4⟩,
  ⟨371,425,0,9,3,2⟩,
  ⟨72,426,0,5,0,4⟩,
  ⟨363,427,0,4,3,6⟩,
  ⟨276,428,0,0,0,12⟩,
  ⟨146,151,0,0,0,5⟩]

theorem batchOK10 : Splice.certify db 395 batch10 = true := by decide +kernel

def batch11 : List Splice.Link := [
  ⟨239,278,0,0,0,3⟩,
  ⟨430,431,0,5,0,4⟩,
  ⟨19,153,0,0,0,5⟩,
  ⟨57,433,0,1,1,4⟩,
  ⟨430,434,0,0,1,7⟩,
  ⟨230,435,0,0,2,1⟩,
  ⟨23,436,0,4,1,4⟩,
  ⟨432,437,0,8,3,7⟩,
  ⟨135,438,2,5,0,4⟩,
  ⟨258,330,0,1,1,4⟩,
  ⟨342,440,0,8,3,4⟩,
  ⟨135,441,0,1,0,0⟩,
  ⟨439,442,0,8,3,4⟩,
  ⟨16,135,2,3,0,8⟩,
  ⟨144,444,2,4,0,5⟩,
  ⟨443,445,0,0,1,6⟩,
  ⟨72,363,0,2,0,7⟩,
  ⟨426,447,0,0,1,7⟩,
  ⟨446,448,4,11,0,12⟩,
  ⟨276,449,0,0,0,16⟩,
  ⟨244,388,4,4,0,8⟩,
  ⟨387,190,0,1,0,0⟩,
  ⟨200,200,0,6,1,9⟩,
  ⟨452,453,2,1,0,8⟩,
  ⟨188,244,4,2,0,9⟩,
  ⟨190,388,0,5,2,4⟩,
  ⟨455,456,0,5,3,2⟩,
  ⟨454,457,0,0,0,9⟩,
  ⟨153,458,0,0,1,3⟩,
  ⟨188,388,0,6,2,4⟩,
  ⟨459,460,0,5,0,4⟩,
  ⟨451,461,0,0,0,1⟩,
  ⟨150,229,0,8,2,7⟩,
  ⟨58,245,2,0,0,10⟩,
  ⟨463,464,0,7,1,10⟩]

theorem batchOK11 : Splice.certify db 430 batch11 = true := by decide +kernel

def batch12 : List Splice.Link := [
  ⟨69,364,2,4,0,10⟩,
  ⟨17,38,0,7,1,6⟩,
  ⟨466,467,0,0,0,11⟩,
  ⟨468,408,0,10,3,9⟩,
  ⟨57,262,0,4,1,11⟩,
  ⟨421,470,4,7,0,6⟩,
  ⟨67,471,0,2,0,13⟩,
  ⟨469,472,6,7,0,12⟩,
  ⟨422,470,4,7,0,6⟩,
  ⟨2,436,0,4,0,7⟩,
  ⟨4,307,0,1,1,6⟩,
  ⟨2,4,4,5,0,4⟩,
  ⟨398,477,2,9,0,10⟩,
  ⟨476,478,0,0,2,3⟩,
  ⟨436,479,0,3,0,2⟩,
  ⟨475,480,0,0,2,3⟩,
  ⟨19,307,2,7,0,8⟩,
  ⟨19,482,2,4,0,9⟩,
  ⟨481,483,0,10,2,3⟩,
  ⟨445,484,0,0,1,6⟩,
  ⟨423,485,4,5,0,10⟩,
  ⟨470,486,2,5,0,4⟩,
  ⟨387,262,0,4,1,11⟩,
  ⟨227,153,4,0,0,4⟩,
  ⟨235,489,2,2,0,10⟩,
  ⟨488,490,0,0,0,1⟩,
  ⟨310,356,2,3,0,2⟩,
  ⟨67,492,0,1,0,4⟩,
  ⟨493,492,2,1,0,4⟩,
  ⟨57,236,0,1,0,0⟩,
  ⟨383,366,0,7,1,4⟩,
  ⟨495,496,2,0,0,10⟩,
  ⟨67,497,0,9,0,8⟩,
  ⟨262,498,0,9,2,4⟩,
  ⟨471,499,0,0,0,1⟩]

theorem batchOK12 : Splice.certify db 465 batch12 = true := by decide +kernel

def batch13 : List Splice.Link := [
  ⟨76,398,4,1,0,0⟩,
  ⟨350,398,0,7,1,4⟩,
  ⟨501,502,0,3,1,0⟩,
  ⟨381,503,2,2,0,11⟩,
  ⟨500,504,6,9,0,8⟩,
  ⟨308,310,0,6,2,4⟩,
  ⟨396,506,4,4,0,8⟩,
  ⟨10,436,0,4,0,7⟩,
  ⟨436,375,0,3,0,2⟩,
  ⟨508,509,0,0,2,3⟩,
  ⟨381,386,0,1,0,0⟩,
  ⟨433,511,0,2,0,9⟩,
  ⟨153,512,0,0,0,8⟩,
  ⟨510,513,2,4,0,7⟩,
  ⟨507,514,0,7,3,4⟩,
  ⟨505,515,0,5,3,4⟩,
  ⟨310,359,0,0,1,7⟩,
  ⟨353,356,2,4,0,7⟩,
  ⟨517,518,0,9,3,2⟩,
  ⟨310,519,2,1,0,10⟩,
  ⟨516,520,0,0,3,6⟩,
  ⟨494,521,0,3,0,2⟩,
  ⟨67,493,0,1,0,0⟩,
  ⟨146,172,0,0,0,2⟩,
  ⟨25,117,2,0,0,8⟩,
  ⟨109,525,0,1,0,0⟩,
  ⟨109,526,0,8,2,7⟩,
  ⟨527,118,0,9,2,6⟩,
  ⟨74,70,0,0,0,0⟩,
  ⟨310,529,0,6,2,4⟩,
  ⟨135,530,0,0,0,4⟩,
  ⟨146,430,0,0,0,3⟩,
  ⟨9,532,2,0,0,6⟩,
  ⟨9,533,2,3,0,2⟩,
  ⟨524,534,0,0,0,5⟩]

theorem batchOK13 : Splice.certify db 500 batch13 = true := by decide +kernel

def batch14 : List Splice.Link := [
  ⟨531,535,0,4,0,7⟩,
  ⟨528,536,0,5,2,0⟩,
  ⟨524,537,0,0,0,1⟩,
  ⟨317,329,0,0,0,1⟩,
  ⟨34,539,0,6,1,6⟩,
  ⟨103,163,0,5,2,4⟩,
  ⟨540,541,2,11,0,8⟩,
  ⟨95,542,0,0,2,2⟩,
  ⟨104,543,0,0,1,6⟩,
  ⟨119,544,2,0,0,8⟩,
  ⟨110,545,0,3,0,2⟩,
  ⟨538,546,4,4,0,6⟩,
  ⟨72,519,0,4,0,5⟩,
  ⟨547,548,0,6,1,7⟩,
  ⟨523,549,0,2,0,6⟩,
  ⟨6,174,4,6,0,7⟩,
  ⟨436,551,0,7,1,4⟩,
  ⟨430,552,0,0,1,3⟩,
  ⟨5,553,0,3,1,0⟩,
  ⟨5,16,0,7,1,4⟩,
  ⟨6,15,0,1,0,0⟩,
  ⟨555,556,0,0,1,1⟩,
  ⟨554,557,0,0,1,2⟩,
  ⟨524,535,0,0,0,1⟩,
  ⟨3,559,0,0,1,7⟩,
  ⟨436,560,0,3,1,6⟩,
  ⟨558,561,0,0,2,2⟩,
  ⟨19,562,0,5,1,6⟩,
  ⟨289,563,0,6,2,11⟩,
  ⟨135,524,2,3,0,2⟩,
  ⟨225,565,0,3,2,6⟩,
  ⟨4,433,0,0,0,3⟩,
  ⟨566,567,2,9,0,10⟩,
  ⟨564,568,4,3,0,2⟩,
  ⟨550,569,0,6,2,13⟩]

theorem batchOK14 : Splice.certify db 535 batch14 = true := by decide +kernel

def batch15 : List Splice.Link := [
  ⟨522,570,0,8,3,8⟩,
  ⟨188,153,2,1,0,8⟩,
  ⟨458,572,2,2,0,11⟩,
  ⟨239,479,0,2,1,6⟩,
  ⟨137,239,4,2,0,9⟩,
  ⟨574,575,2,4,0,6⟩,
  ⟨443,576,2,2,0,11⟩,
  ⟨72,424,0,1,0,0⟩,
  ⟨577,578,6,7,0,8⟩,
  ⟨573,579,0,0,0,12⟩,
  ⟨251,273,0,0,1,9⟩,
  ⟨235,295,2,7,0,10⟩,
  ⟨225,356,0,6,1,6⟩,
  ⟨226,539,2,7,0,10⟩,
  ⟨174,174,0,7,1,4⟩,
  ⟨388,585,2,0,0,10⟩,
  ⟨235,586,0,9,2,4⟩,
  ⟨64,321,0,5,0,4⟩,
  ⟨163,328,0,5,2,0⟩,
  ⟨588,589,4,2,0,6⟩,
  ⟨45,321,0,5,1,2⟩,
  ⟨590,591,2,1,0,10⟩,
  ⟨42,456,0,0,0,5⟩,
  ⟨454,593,4,4,0,8⟩,
  ⟨387,319,0,3,1,0⟩,
  ⟨594,595,0,5,3,4⟩,
  ⟨592,596,0,0,1,2⟩,
  ⟨587,597,2,8,0,12⟩,
  ⟨298,598,2,5,0,4⟩,
  ⟨584,599,0,8,0,11⟩,
  ⟨583,600,4,4,0,19⟩,
  ⟨582,601,0,0,0,25⟩,
  ⟨581,602,0,6,2,22⟩,
  ⟨150,228,0,8,2,7⟩,
  ⟨489,431,0,5,0,4⟩]

theorem batchOK15 : Splice.certify db 570 batch15 = true := by decide +kernel

def batch16 : List Splice.Link := [
  ⟨41,605,0,3,0,2⟩,
  ⟨459,606,2,7,0,10⟩,
  ⟨604,607,4,6,0,9⟩,
  ⟨362,447,0,3,0,2⟩,
  ⟨381,609,0,5,2,0⟩,
  ⟨36,69,2,4,0,8⟩,
  ⟨311,611,2,6,0,8⟩,
  ⟨239,612,2,9,0,10⟩,
  ⟨34,344,2,6,0,5⟩,
  ⟨176,614,4,4,0,8⟩,
  ⟨613,615,0,0,0,4⟩,
  ⟨610,616,0,0,1,6⟩,
  ⟨608,617,0,0,0,5⟩,
  ⟨425,609,0,0,1,7⟩,
  ⟨608,619,0,0,0,5⟩,
  ⟨137,443,2,2,0,11⟩,
  ⟨425,609,0,4,0,9⟩,
  ⟨621,622,6,9,0,10⟩,
  ⟨608,623,0,0,0,5⟩,
  ⟨67,516,0,1,0,0⟩,
  ⟨359,625,2,8,0,11⟩,
  ⟨101,135,0,3,1,0⟩,
  ⟨2,135,4,2,0,9⟩,
  ⟨109,628,0,6,0,5⟩,
  ⟨627,629,2,4,0,8⟩,
  ⟨72,543,0,1,0,0⟩,
  ⟨630,631,0,5,2,4⟩,
  ⟨358,632,0,5,1,2⟩,
  ⟨633,545,0,0,2,6⟩,
  ⟨114,634,0,13,1,10⟩,
  ⟨625,635,6,6,0,16⟩,
  ⟨68,529,0,3,1,0⟩,
  ⟨310,637,4,4,0,8⟩,
  ⟨112,355,0,5,0,4⟩,
  ⟨68,493,0,1,0,0⟩]

theorem batchOK16 : Splice.certify db 605 batch16 = true := by decide +kernel

def batch17 : List Splice.Link := [
  ⟨354,640,0,4,0,9⟩,
  ⟨639,641,0,0,1,5⟩,
  ⟨26,354,2,1,0,10⟩,
  ⟨642,643,0,5,2,0⟩,
  ⟨548,644,0,0,0,7⟩,
  ⟨106,637,0,7,1,10⟩,
  ⟨517,646,0,4,3,6⟩,
  ⟨645,647,2,2,0,11⟩,
  ⟨638,648,0,0,0,1⟩,
  ⟨75,637,0,7,2,2⟩,
  ⟨115,650,0,6,0,7⟩,
  ⟨545,651,0,0,1,7⟩,
  ⟨516,652,6,6,0,12⟩,
  ⟨544,115,0,6,2,4⟩,
  ⟨546,654,2,2,0,10⟩,
  ⟨516,655,0,1,2,8⟩,
  ⟨244,275,0,0,0,1⟩,
  ⟨388,657,0,0,1,0⟩,
  ⟨194,262,6,2,0,8⟩,
  ⟨227,172,0,0,0,4⟩,
  ⟨631,108,2,2,0,6⟩,
  ⟨546,661,2,2,0,10⟩,
  ⟨516,662,0,1,3,6⟩,
  ⟨537,663,4,6,0,9⟩,
  ⟨72,517,0,2,0,9⟩,
  ⟨106,76,0,7,1,10⟩,
  ⟨665,666,0,4,3,6⟩,
  ⟨645,667,0,5,0,4⟩,
  ⟨516,668,0,10,3,6⟩,
  ⟨538,663,4,6,0,9⟩,
  ⟨310,669,0,3,0,2⟩]

theorem batchOK17 : Splice.certify db 640 batch17 = true := by decide +kernel

theorem finish {G : Type} [Grp G] {f : Nat → G}
    (h0 : Facts f db 45) : Facts f db 671 := by
  have h1 : Facts f db 80 := Splice.certify_sound h0 batchOK0
  have h2 : Facts f db 115 := Splice.certify_sound h1 batchOK1
  have h3 : Facts f db 150 := Splice.certify_sound h2 batchOK2
  have h4 : Facts f db 185 := Splice.certify_sound h3 batchOK3
  have h5 : Facts f db 220 := Splice.certify_sound h4 batchOK4
  have h6 : Facts f db 255 := Splice.certify_sound h5 batchOK5
  have h7 : Facts f db 290 := Splice.certify_sound h6 batchOK6
  have h8 : Facts f db 325 := Splice.certify_sound h7 batchOK7
  have h9 : Facts f db 360 := Splice.certify_sound h8 batchOK8
  have h10 : Facts f db 395 := Splice.certify_sound h9 batchOK9
  have h11 : Facts f db 430 := Splice.certify_sound h10 batchOK10
  have h12 : Facts f db 465 := Splice.certify_sound h11 batchOK11
  have h13 : Facts f db 500 := Splice.certify_sound h12 batchOK12
  have h14 : Facts f db 535 := Splice.certify_sound h13 batchOK13
  have h15 : Facts f db 570 := Splice.certify_sound h14 batchOK14
  have h16 : Facts f db 605 := Splice.certify_sound h15 batchOK15
  have h17 : Facts f db 640 := Splice.certify_sound h16 batchOK16
  have h18 : Facts f db 671 := Splice.certify_sound h17 batchOK17
  exact h18

#print axioms finish
end FourByFour.Signed.Data
end
end FilePairGluing

/- StripConsequences.lean -/
section FileStripConsequences
noncomputable section
namespace FourByFour.Signed.Data
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G] (f : Nat → G)

def s : Nat → G
  | 1 => f 8 * (f 3)⁻¹
  | 2 => f 6
  | 3 => f 10
  | 4 => (f 10)⁻¹ * f 11
  | 5 => f 15 * (f 18)⁻¹
  | 6 => f 18
  | 7 => f 21
  | 8 => (f 21)⁻¹ * f 22
  | _ => 1

def z := f 7 * f 7 * f 7

variable {f}

theorem eq0 (h : Facts f db 671) :
    s f 1 * s f 1 = 1 := by
  have e := Splice.extract h [8,-3,8,-3] [] 45 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq1 (h : Facts f db 671) :
    s f 1 * s f 2 * s f 1 = s f 2 * s f 1 * s f 2 := by
  have e := Splice.extract h [8,-3,6,8,-3] [6,8,-3,6] 270 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq2 (h : Facts f db 671) :
    s f 1 * s f 3 * s f 1 = s f 3 * z f := by
  have e := Splice.extract h [8,-3,10,8,-3] [10,7,7,7] 277 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq3 (h : Facts f db 671) :
    s f 1 * s f 4 * s f 1 = s f 4 * z f := by
  have e := Splice.extract h [8,-3,-10,11,8,-3] [-10,11,7,7,7] 284 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq4 (h : Facts f db 671) :
    s f 1 * s f 5 * s f 1 = s f 5 * z f := by
  have e := Splice.extract h [8,-3,15,-18,8,-3] [15,-18,7,7,7] 316 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq5 (h : Facts f db 671) :
    s f 1 * s f 6 * s f 1 = s f 6 * z f := by
  have e := Splice.extract h [8,-3,18,8,-3] [18,7,7,7] 349 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq6 (h : Facts f db 671) :
    s f 1 * s f 7 * s f 1 = s f 7 * z f := by
  have e := Splice.extract h [8,-3,21,8,-3] [21,7,7,7] 429 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq7 (h : Facts f db 671) :
    s f 1 * s f 8 * s f 1 = s f 8 * z f := by
  have e := Splice.extract h [8,-3,-21,22,8,-3] [-21,22,7,7,7] 450 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq8 (h : Facts f db 671) :
    s f 2 * s f 2 = 1 := by
  have e := Splice.extract h [6,6] [] 237 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq9 (h : Facts f db 671) :
    s f 2 * s f 3 * s f 2 = s f 3 * s f 2 * s f 3 := by
  have e := Splice.extract h [6,10,6] [10,6,10] 462 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq10 (h : Facts f db 671) :
    s f 2 * s f 4 * s f 2 = s f 4 * z f := by
  have e := Splice.extract h [6,-10,11,6] [-10,11,7,7,7] 465 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq11 (h : Facts f db 671) :
    s f 2 * s f 5 * s f 2 = s f 5 * z f := by
  have e := Splice.extract h [6,15,-18,6] [15,-18,7,7,7] 473 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq12 (h : Facts f db 671) :
    s f 2 * s f 6 * s f 2 = s f 6 * z f := by
  have e := Splice.extract h [6,18,6] [18,7,7,7] 471 9 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq13 (h : Facts f db 671) :
    s f 2 * s f 7 * s f 2 = s f 7 * z f := by
  have e := Splice.extract h [6,21,6] [21,7,7,7] 474 9 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq14 (h : Facts f db 671) :
    s f 2 * s f 8 * s f 2 = s f 8 * z f := by
  have e := Splice.extract h [6,-21,22,6] [-21,22,7,7,7] 487 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq15 (h : Facts f db 671) :
    s f 3 * s f 3 = 1 := by
  have e := Splice.extract h [10,10] [] 153 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq16 (h : Facts f db 671) :
    s f 3 * s f 4 * s f 3 * z f = s f 4 * s f 3 * s f 4 := by
  have e := Splice.extract h [10,-10,11,10,7,7,7] [-10,11,10,-10,11] 491 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq17 (h : Facts f db 671) :
    s f 3 * s f 5 * s f 3 = s f 5 * z f := by
  have e := Splice.extract h [10,15,-18,10] [15,-18,7,7,7] 571 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq18 (h : Facts f db 671) :
    s f 3 * s f 6 * s f 3 = s f 6 * z f := by
  have e := Splice.extract h [10,18,10] [18,7,7,7] 500 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq19 (h : Facts f db 671) :
    s f 3 * s f 7 * s f 3 = s f 7 * z f := by
  have e := Splice.extract h [10,21,10] [21,7,7,7] 505 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq20 (h : Facts f db 671) :
    s f 3 * s f 8 * s f 3 = s f 8 * z f := by
  have e := Splice.extract h [10,-21,22,10] [-21,22,7,7,7] 580 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq21 (h : Facts f db 671) :
    s f 4 * s f 4 = 1 := by
  have e := Splice.extract h [-10,11,-10,11] [] 245 0 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq22 (h : Facts f db 671) :
    s f 4 * s f 5 * s f 4 * z f = s f 5 * s f 4 * s f 5 := by
  have e := Splice.extract h [-10,11,15,-18,-10,11,7,7,7] [15,-18,-10,11,15,-18] 603 13 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq23 (h : Facts f db 671) :
    s f 4 * s f 6 * s f 4 = s f 6 * z f := by
  have e := Splice.extract h [-10,11,18,-10,11] [18,7,7,7] 618 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq24 (h : Facts f db 671) :
    s f 4 * s f 7 * s f 4 = s f 7 * z f := by
  have e := Splice.extract h [-10,11,21,-10,11] [21,7,7,7] 620 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq25 (h : Facts f db 671) :
    s f 4 * s f 8 * s f 4 = s f 8 * z f := by
  have e := Splice.extract h [-10,11,-21,22,-10,11] [-21,22,7,7,7] 624 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq26 (h : Facts f db 671) :
    s f 5 * s f 5 = 1 := by
  have e := Splice.extract h [15,-18,15,-18] [] 492 3 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq27 (h : Facts f db 671) :
    s f 5 * s f 6 * s f 5 * z f = s f 6 * s f 5 * s f 6 := by
  have e := Splice.extract h [15,-18,18,15,-18,7,7,7] [18,15,-18,18] 522 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq28 (h : Facts f db 671) :
    s f 5 * s f 7 * s f 5 = s f 7 * z f := by
  have e := Splice.extract h [15,-18,21,15,-18] [21,7,7,7] 626 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq29 (h : Facts f db 671) :
    s f 5 * s f 8 * s f 5 = s f 8 * z f := by
  have e := Splice.extract h [15,-18,-21,22,15,-18] [-21,22,7,7,7] 636 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq30 (h : Facts f db 671) :
    s f 6 * s f 6 = 1 := by
  have e := Splice.extract h [18,18] [] 67 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq31 (h : Facts f db 671) :
    s f 6 * s f 7 * s f 6 = s f 7 * s f 6 * s f 7 := by
  have e := Splice.extract h [18,21,18] [21,18,21] 649 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq32 (h : Facts f db 671) :
    s f 6 * s f 8 * s f 6 = s f 8 * z f := by
  have e := Splice.extract h [18,-21,22,18] [-21,22,7,7,7] 653 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq33 (h : Facts f db 671) :
    s f 7 * s f 7 = 1 := by
  have e := Splice.extract h [21,21] [] 72 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq34 (h : Facts f db 671) :
    s f 7 * s f 8 * s f 7 * z f = s f 8 * s f 7 * s f 8 := by
  have e := Splice.extract h [21,-21,22,21,7,7,7] [-21,22,21,-21,22] 656 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq35 (h : Facts f db 671) :
    s f 8 * s f 8 = 1 := by
  have e := Splice.extract h [-21,22,-21,22] [] 114 0 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq36 (h : Facts f db 671) :
    z f * z f = 1 := by
  have e := Splice.extract h [7,7,7,7,7,7] [] 658 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq37 (h : Facts f db 671) :
    f 1 * z f = s f 1 * f 6 := by
  have e := Splice.extract h [1,7,7,7] [8,-3,6] 659 13 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq38 (h : Facts f db 671) :
    f 2 * z f = f 1 * s f 3 := by
  have e := Splice.extract h [2,7,7,7] [1,10] 275 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq39 (h : Facts f db 671) :
    f 3 * z f = f 2 * s f 4 := by
  have e := Splice.extract h [3,7,7,7] [2,-10,11] 608 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq40 (h : Facts f db 671) :
    f 4 = f 3 * s f 5 := by
  have e := Splice.extract h [4] [3,15,-18] 329 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq41 (h : Facts f db 671) :
    f 5 = f 4 * s f 6 := by
  have e := Splice.extract h [5] [4,18] 69 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq42 (h : Facts f db 671) :
    f 7 * z f = f 6 * s f 3 := by
  have e := Splice.extract h [7,7,7,7] [6,10] 657 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq43 (h : Facts f db 671) :
    f 8 = f 7 * s f 4 := by
  have e := Splice.extract h [8] [7,-10,11] 226 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq44 (h : Facts f db 671) :
    f 9 = f 8 * s f 5 := by
  have e := Splice.extract h [9] [8,15,-18] 539 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq45 (f : Nat → G) :
    f 11 = f 10 * s f 4 := by
  have e := same f (u:=[11]) (v:=[10,-10,11]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq46 (h : Facts f db 671) :
    f 12 = s f 3 * f 14 := by
  have e := Splice.extract h [12] [10,14] 433 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq47 (h : Facts f db 671) :
    f 13 = s f 4 * f 16 := by
  have e := Splice.extract h [13] [-10,11,16] 660 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq48 (h : Facts f db 671) :
    f 14 * z f = f 13 * s f 8 := by
  have e := Splice.extract h [14,7,7,7] [13,-21,22] 664 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq49 (f : Nat → G) :
    f 15 = s f 5 * f 18 := by
  have e := same f (u:=[15]) (v:=[15,-18,18]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq50 (h : Facts f db 671) :
    f 16 * z f = f 15 * s f 7 := by
  have e := Splice.extract h [16,7,7,7] [15,21] 669 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq51 (h : Facts f db 671) :
    f 17 * z f = f 16 * s f 8 := by
  have e := Splice.extract h [17,7,7,7] [16,-21,22] 670 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq52 (h : Facts f db 671) :
    f 19 * z f = f 18 * s f 7 := by
  have e := Splice.extract h [19,7,7,7] [18,21] 671 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq53 (h : Facts f db 671) :
    f 20 = f 19 * s f 8 := by
  have e := Splice.extract h [20] [19,-21,22] 544 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq54 (f : Nat → G) :
    f 22 = f 21 * s f 8 := by
  have e := same f (u:=[22]) (v:=[21,-21,22]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem laws (h : Facts f db 671) : Signs 9 (s f) (z f) := by
  refine ⟨eq36 h,?_,?_,?_⟩
  · intro i lo hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact eq0 h
    · exact eq8 h
    · exact eq15 h
    · exact eq21 h
    · exact eq26 h
    · exact eq30 h
    · exact eq33 h
    · exact eq35 h
  · intro i lo hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (eq1 h)
    · exact .inl (eq9 h)
    · exact .inr (eq16 h)
    · exact .inr (eq22 h)
    · exact .inr (eq27 h)
    · exact .inl (eq31 h)
    · exact .inr (eq34 h)
  · intro i j lo gap hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · have w : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl
      · exact eq2 h
      · exact eq3 h
      · exact eq4 h
      · exact eq5 h
      · exact eq6 h
      · exact eq7 h
    · have w : j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl|rfl
      · exact eq10 h
      · exact eq11 h
      · exact eq12 h
      · exact eq13 h
      · exact eq14 h
    · have w : j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl
      · exact eq17 h
      · exact eq18 h
      · exact eq19 h
      · exact eq20 h
    · have w : j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl
      · exact eq23 h
      · exact eq24 h
      · exact eq25 h
    · have w : j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl
      · exact eq28 h
      · exact eq29 h
    · have w : j=8 := by omega
      rcases w with rfl
      · exact eq32 h

theorem generates (h : Facts f db 671) (i : Nat) (hi : i∈alphabet 22) :
    Span 9 (s f) (z f) (f i) := by
  let P := Span 9 (s f) (z f)
  have remove {x y : G} (e : x * z f=y) (hy : P y) : P x := by
    rw [←e] at hy
    have t := Span.mul hy (Span.extra (n:=9) (s:=s f) (z:=z f))
    rwa [assoc,eq36 h,right] at t
  have s1 : P (s f 1) := .step 1 (by decide) (by decide)
  have s2 : P (s f 2) := .step 2 (by decide) (by decide)
  have s3 : P (s f 3) := .step 3 (by decide) (by decide)
  have s4 : P (s f 4) := .step 4 (by decide) (by decide)
  have s5 : P (s f 5) := .step 5 (by decide) (by decide)
  have s6 : P (s f 6) := .step 6 (by decide) (by decide)
  have s7 : P (s f 7) := .step 7 (by decide) (by decide)
  have s8 : P (s f 8) := .step 8 (by decide) (by decide)
  have g6 : P (f 6) := s2
  have g1 : P (f 1) := remove (eq37 h) (Span.mul s1 g6)
  have g2 : P (f 2) := remove (eq38 h) (Span.mul g1 s3)
  have g3 : P (f 3) := remove (eq39 h) (Span.mul g2 s4)
  have g4 : P (f 4) := by rw [eq40 h]; exact Span.mul g3 s5
  have g5 : P (f 5) := by rw [eq41 h]; exact Span.mul g4 s6
  have g7 : P (f 7) := remove (eq42 h) (Span.mul g6 s3)
  have g8 : P (f 8) := by rw [eq43 h]; exact Span.mul g7 s4
  have g9 : P (f 9) := by rw [eq44 h]; exact Span.mul g8 s5
  have g10 : P (f 10) := s3
  have g11 : P (f 11) := by rw [eq45 f]; exact Span.mul g10 s4
  have g18 : P (f 18) := s6
  have g15 : P (f 15) := by rw [eq49 f]; exact Span.mul s5 g18
  have g16 : P (f 16) := remove (eq50 h) (Span.mul g15 s7)
  have g13 : P (f 13) := by rw [eq47 h]; exact Span.mul s4 g16
  have g14 : P (f 14) := remove (eq48 h) (Span.mul g13 s8)
  have g12 : P (f 12) := by rw [eq46 h]; exact Span.mul s3 g14
  have g17 : P (f 17) := remove (eq51 h) (Span.mul g16 s8)
  have g19 : P (f 19) := remove (eq52 h) (Span.mul g18 s7)
  have g20 : P (f 20) := by rw [eq53 h]; exact Span.mul g19 s8
  have g21 : P (f 21) := s7
  have g22 : P (f 22) := by rw [eq54 f]; exact Span.mul g21 s8
  change i∈[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20
  · exact g21
  · exact g22

theorem bound (h : Facts f db 45) : Bound f (alphabet 22) 725760 :=
  bound_words (laws (finish h)) (by decide) (generates (finish h))

#print axioms bound
end FourByFour.Signed.Data
end
end FileStripConsequences

/- StripIndex.lean -/
section FileStripIndex
noncomputable section

/- Original file NineGrid.lean -/
section FileNineGrid
/- Geometry of the three-hole strip. Symbols use one-based ranks. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp
variable {G : Type} [Grp G]

def order := [0,1,2,3,7,6,5,4,8,9,10,11]
def triples : List (Nat × Nat × Nat) := [
  (0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(1,3,9),(1,4,8),(1,4,9),(1,5,7),(1,5,8),(1,5,9),(1,6,7),(1,6,8),(1,6,9),(1,7,8),(1,7,9)]
def after (m i : Nat) := m ^^^ (17 * 2^i)
def position (m i : Nat) := 1 + (order.takeWhile (· != i)).countP m.testBit
def code (m i : Nat) : Int :=
  let p := position m i
  let q := position (after m i) (i+4)
  if p=q then 0 else Int.ofNat (1+triples.idxOf (i/4,p,q))
def onBoard (m : Nat) := m < 4096 && order.countP m.testBit == 9
def desc (m i : Nat) :=
  i<8 && m.testBit i && !m.testBit (i+4) && code m i ≤ 22

def legal (s i j : Nat) :=
  onBoard s && i<j && i+4 != j && desc s i && desc s j &&
  desc (after s i) j && desc (after s j) i

def square (s i j : Nat) : W :=
  [code s i, code (after s i) j, -code (after s j) i, -code s j].filter (· != 0)

def tests : List (Nat × Nat × Nat) := [
  (511,5,6),
  (511,5,7),
  (511,6,7),
  (959,2,7),
  (991,1,6),
  (991,1,7),
  (1007,0,6),
  (1007,0,7),
  (1015,6,7),
  (1279,5,7),
  (1471,2,5),
  (1471,5,7),
  (1519,0,5),
  (1527,5,7),
  (1951,1,2),
  (1951,1,7),
  (1967,0,2),
  (1967,0,7),
  (1975,2,7),
  (1981,2,7),
  (1999,0,1),
  (2007,1,7),
  (2014,1,7),
  (2023,0,7),
  (2303,5,6),
  (2431,5,6),
  (2527,1,6),
  (2543,0,6),
  (2911,1,6),
  (2927,0,6),
  (3023,0,6),
  (3038,1,6),
  (3263,2,5),
  (3311,0,5),
  (3391,2,5),
  (3439,0,5),
  (3517,2,5),
  (3871,1,2),
  (3887,0,2),
  (3919,0,1),
  (3983,0,2),
  (3998,1,2),
  (4013,0,2)]

def cells : List W := [
  [22,20,-19,-20],
  [22,17,-19,-17],
  [20,17,-16,-17],
  [11,14,-10,-17],
  [9,17,-8,-20],
  [9,14,-8,-17],
  [5,17,-4,-20],
  [5,14,-4,-17],
  [17,14,-13,-14],
  [21,17,-18,-17],
  [11,19,-11,-19],
  [19,17,-15,-17],
  [5,19,-4,-21],
  [19,14,-15,-14],
  [8,7,-8,-11],
  [8,14,-7,-17],
  [4,7,-4,-11],
  [4,14,-3,-17],
  [10,12,-14],
  [7,12,-6,-14],
  [4,3,-4,-9],
  [8,12,-7,-14],
  [3,12,-2,-14],
  [4,12,-3,-14],
  [21,19,-18,-19],
  [19,16,-15,-16],
  [9,16,-8,-19],
  [5,16,-4,-19],
  [8,13,-7,-16],
  [4,13,-3,-16],
  [4,16,-3,-19],
  [3,13,-2,-16],
  [11,18,-11,-18],
  [5,18,-4],
  [10,15,-10,-15],
  [4,15,-3,-18],
  [7,15,-7,-15],
  [7,6,-7,-10],
  [3,6,-3,-10],
  [3,2,-3,-8],
  [3,7,-3,-11],
  [2,1,-2,-7],
  [3,1,-3,-7]]

def gridLaw (f : Nat → G) :=
  ∀ m i j, (m,i,j) ∈ tests → legal m i j=true → known f (square m i j)

private theorem allTests {f : Nat → G} (hf : gridLaw f) (u : List (Nat × Nat × Nat)) (c : List W)
    (sub : u ⊆ tests) (ok : u.all (fun (m,i,j) => legal m i j) = true)
    (hw : u.map (fun (m,i,j) => square m i j) = c) : ∀ w ∈ c, known f w := by
  intro w h
  rw [← hw] at h
  obtain ⟨⟨m,i,j⟩,ht,rfl⟩ := List.mem_map.mp h
  exact hf m i j (sub ht) (List.all_eq_true.mp ok (m,i,j) ht)

theorem laws {f : Nat → G} (hf : gridLaw f) : ∀ w ∈ cells, known f w :=
  allTests hf tests cells (fun x h => h) (by decide +kernel) (by decide +kernel)

def T : W := [8,-3]
def X : W := T++T

def ex (s : Nat) :=
  let m := s ^^^ 34 ^^^ 3 ^^^ 48
  [code s 1,-code (m ^^^ 17) 0]

theorem exchange :
    onBoard 3983=true ∧ 3983 % 16 = 15 ∧ 3983/16%16=8 ∧ ex 3983=T := by decide +kernel

def transport (j : Int) (i : Nat) :=
  let (_,p,q) := triples[j.natAbs-1]?.getD (0,0,0)
  if j=0 then i
  else if 0<j then (if i=p then q else if p<i ∧ i≤q then i-1 else i)
  else (if i=q then p else if p≤i ∧ i<q then i+1 else i)

def perm (w : W) (i : Nat) := w.foldl (fun k j => transport j k) i

end FourByFour.Nine
end FileNineGrid

/- Original file NineClasp.lean -/
section FileNineClasp
/- Two special factors and 84 geometric relations. No corner square is
   set to one in this part. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp
variable {G : Type} [Grp G]

abbrev Block := Int × W
def source (i : Int) : W :=
  if i.natAbs=45 then X else cells[i.natAbs-1]?.getD []
def form (b : Block) := bar b.2 ++ polar (source b.1) (decide (b.1 < 0)) ++ b.2
def expand (l : List Block) : W := l.flatMap form
def exceptional (b : Block) : Bool := b.1.natAbs==45

theorem trivial {f : Nat → G} (h : gridLaw f) {b : Block} (hb : exceptional b = false) :
    known f (form b) := by
  have he : b.1.natAbs ≠ 45 := fun e => by simp [exceptional,e] at hb
  have hs : known f (source b.1) := by
    rw [source,ite_eq_right he]
    cases ht : cells[b.1.natAbs-1]? with
    | none => rfl
    | some r => exact laws h r (List.mem_of_getElem? ht)
  exact (hs.polar _).conj _

theorem thin {f : Nat → G} (h : gridLaw f) (l : List Block) :
    read f (expand l) = read f (expand (l.filter exceptional)) := by
  unfold expand
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases h' : exceptional u with
    | false =>
      simp only [List.flatMap_cons,read_app,List.filter_cons,h',Bool.false_eq_true,
        ite_false]
      rw [show read f (form u)=1 from trivial h h',left,ih]
    | true =>
      simp only [List.filter_cons,h',ite_true,List.flatMap_cons,read_app]
      rw [ih]

theorem typed {f : Nat → G} {p q : W} :
    read f (expand [(45,p),(-45,q)]) =
    conjug (read f p) (read f X) * (conjug (read f q) (read f X))⁻¹ := by
  change read f ((bar p ++ X ++ p) ++ ((bar q ++ bar X ++ q) ++ [])) = _
  simp only [List.append_nil,read_app,read_bar,conjug,rev,dual]
  simp only [assoc]

theorem turns_equal {f : Nat → G} (h : gridLaw f) (l : List Block) (p q : W)
    (ht : l.filter exceptional = [(45,p),(-45,q)])
    (he : reduce (expand l) = []) :
    Comm (read f X) (read f (p++bar q)) := by
  have hk : read f (expand l)=1 := (read_reduce f _).symm.trans (by rw [he];rfl)
  rw [thin h,ht,typed] at hk
  have equal : conjug (read f p) (read f X) = conjug (read f q) (read f X) := by
    apply rc (a:=(conjug (read f q) (read f X))⁻¹)
    rw [hk,rinv]
  have g := congrArg (conjug ((read f q)⁻¹)) equal
  rw [conjug_conjug,conjug_conjug,rinv,show conjug (1:G) (read f X) = 1⁻¹ * read f X * 1 from rfl,inv_unique (left 1),left,right] at g
  unfold Comm
  rw [read_app,read_bar]
  apply lc (a:=(read f p * (read f q)⁻¹)⁻¹)
  rw [← assoc _ _ (read f X),linv,left,← assoc]
  exact g

end FourByFour.Nine
end FileNineClasp

/- Original file Orbit.lean -/
section FileOrbit
/- Raw free identity for changing the parity of the spectator ordering. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp

def blocks : List Block := [
  (-41,[3,7,-3,-11,3,-4,11,4,-3,-11,3,-4,11]),
  (17,[4,7,-3,-11,3,-4,11]),
  (-43,[3,2,-3,-11,3,6,-2,1,-4]),
  (40,[3,2,-3,-8,7,3,-1,2,-3,-11,3,6,-2,1,-4]),
  (45,[3,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]),
  (-22,[8,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]),
  (23,[3,12,-2,-14,3,12,1,-3,-11,3,6,-2,1,-4]),
  (42,[2,1,-2,-7,-14,3,12,1,-3,-11,3,6,-2,1,-4]),
  (42,[2,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (-22,[3,12,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (23,[3,12,-2,7,-12,-8,3,12,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (-4,[11,14,-10,-17,11,14,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (39,[3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-31,[4,16,-3,11,-19,-11,4,8,-4,16,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (11,[19,11,-19,-11,4,8,-4,16,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-41,[3,7,-3,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-29,[8,13,-3,-16,4,-8,16,-3,11,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (30,[4,13,-3,-16,4,-8,16,7,-3,-16,4,-8,16,-3,11,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-24,[4,12,-3,-14,4,-8,14,7,-3,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (22,[8,12,-3,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (18,[4,14,-3,-17,4,8,-4,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (41,[3,7,-3,-11,-17,4,8,-4,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (12,[17,15,-17,-19,9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-6,[9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (27,[9,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-37,[15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-14,[14,15,-14,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (16,[8,14,-7,-17,8,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-41,[3,7,-3,-11,-19,4,16,7,-16,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-31,[4,16,-3,-19,4,16,7,-16,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (11,[11,4,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (31,[4,16,-3,-11,-19,11,4,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-15,[8,7,-4,-11,4,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (17,[4,7,-4,-11,4,-8,11,8,-4,-11,4,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-21,[4,3,-4,-9,-11,9,4,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-17,[4,7,-4,-11,9,4,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-43,[3,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (21,[4,3,-4,-9,4,7,3,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-27,[9,16,-8,-19,9,16,-7,-8,11,-19,9,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (15,[8,7,-8,-19,9,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-11,[19,11,-19,-11,9,16,7,-16,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (27,[9,16,-8,11,-19,-11,9,16,7,-16,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-40,[3,2,-3,7,-8,3,-7,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-15,[8,7,-8,3,-7,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (41,[3,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-40,[3,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (41,[3,7,-3,-11,8,3,-2,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-23,[3,12,-2,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (22,[8,12,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-23,[3,12,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (22,[8,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-45,[3,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-16,[8,14,-7,-17,8,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (14,[14,15,-14,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (37,[15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (-27,[9,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (6,[9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (-12,[17,15,-17,-19,9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (4,[11,14,-10,-17,19,11,-19,14,-10,4,6,-2,1,-4]),
  (-11,[19,11,-19,14,-10,-17,19,11,-19,14,-10,4,6,-2,1,-4]),
  (-41,[3,7,-3,-11,-17,4,8,-4,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-18,[4,14,-3,-17,4,8,-4,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-22,[8,12,-3,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (24,[4,12,-3,-14,4,-8,14,7,-3,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-30,[4,13,-3,-16,4,-8,16,7,-3,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (29,[8,13,-3,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (31,[4,16,-3,-19,4,8,-4,16,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (41,[3,7,-3,-11,-19,4,8,-4,16,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-24,[4,12,-3,-7,-17,8,4,12,-1,-14,-4,8,4,6,-2,1,-4]),
  (-16,[8,14,-7,-17,8,4,12,-1,-14,-4,8,4,6,-2,1,-4]),
  (18,[4,14,-3,-17,8,4,6,-2,1,-4]),
  (43,[3,1,-3,-7,-17,8,4,6,-2,1,-4]),
  (19,[10,12,-14,10,1,-4]),
  (-39,[3,12,-1,-14,10,1,-4]),
  (-19,[10,3,-6,12,-1,-14,10,1,-4]),
  (23,[3,12,-2,-12,3,-6,12,-1,-14,10,1,-4]),
  (-23,[3,12,-2,-14,8,3,-2,12,-2,-14,8,3,-6,12,-1,-14,10,1,-4]),
  (40,[3,12,-2,-14,8,3,-6,12,-1,-14,10,1,-4]),
  (-42,[-14,8,12,2,-1,-12,2,-6,12,-1,-14,10,1,-4]),
  (22,[8,12,-7,-14,8,12,2,-1,-2,-14,8,12,2,-1,-12,2,-6,12,-1,-14,10,1,-4]),
  (-19,[10,12,-3,-17,4,10,-4,14,-17,4,10,1,-4]),
  (-18,[4,14,-3,-17,4,10,-4,14,-17,4,10,1,-4]),
  (24,[4,12,-3,-17,4,10,1,-4]),
  (-22,[8,12,-7,-17,8,10,-8,4,1,-4]),
  (16,[8,14,-7,-17,8,10,-8,14,-17,8,10,-8,4,1,-4]),
  (19,[10,12,-7,-17,8,10,-8,14,-17,8,10,-8,4,1,-4])]

def startP : W := [3,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]
def endQ : W := [3,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]
def carry : W := startP ++ bar endQ

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem cancels : reduce (expand blocks) = [] := by decide +kernel

theorem centralizer {G : Type} [Grp G] {f : Nat → G} (h : gridLaw f) :
    Comm (read f X) (read f carry) :=
  turns_equal h blocks startP endQ (by decide +kernel) cancels

theorem odd_spectator :
    [1,2,3,4,5,6,7,8,9].map (perm (carry ++ T)) = [1,2,3,4,5,7,6,8,9] := by
  decide +kernel

theorem transported {G : Type} [Grp G] {f : Nat → G} (h : gridLaw f) :
    Comm (read f X) (read f (carry ++ T)) := by
  rw [read_app]
  apply (centralizer h).pair
  rw [X,read_app]
  exact assoc _ _ _

#print axioms transported
#print axioms odd_spectator
end FourByFour.Nine
end FileOrbit

/- Original file NineBound.lean -/
section FileNineBound
/- The upper bound for the nine-tile quotient, obtained from geometric
   square laws and a single corner-square identity. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G] {f : Nat → G}

def Y : W := [9,-4,9,-4]
def origin := cells ++ [Y, X]


theorem square_diff {a b c d : G}
    (p : a*b*c⁻¹*d⁻¹=1) : a*b=d*c := by
  apply rc (a:=c⁻¹)
  apply rc (a:=d⁻¹)
  rw [p, assoc d c,rinv,right,rinv]

theorem conjugate_relation {a b c d e k : G} (g : a*b=d*c) (h : e*b=d*k)
    (t : Invol (c*k⁻¹)) : Invol (a*e⁻¹) := by
  have he : (a*e⁻¹)*d=d*(c*k⁻¹) := by
    apply rc (a:=k)
    rw [assoc _ d k,← h,assoc a e⁻¹,← assoc e⁻¹,linv,left,g,assoc,assoc c k⁻¹,linv,right]
  exact same_square he.symm t

theorem second_corner (g : gridLaw f) (x : known f X) : known f Y := by
  have m := laws g [9,14,-8,-17] (by decide +kernel)
  have n := laws g [4,14,-3,-17] (by decide +kernel)
  change f 9 * (f 14 * ((f 8)⁻¹ * ((f 17)⁻¹ * 1))) = 1 at m
  change f 4 * (f 14 * ((f 3)⁻¹ * ((f 17)⁻¹ * 1))) = 1 at n
  change f 8 * ((f 3)⁻¹ * (f 8 * ((f 3)⁻¹ * 1))) = 1 at x
  change f 9 * ((f 4)⁻¹ * (f 9 * ((f 4)⁻¹ * 1))) = 1
  simp only [right,← assoc] at m n
  rw [right,← assoc (f 8)]
    at x
  rw [right,← assoc (f 9)]
  exact conjugate_relation (square_diff m) (square_diff n) x

theorem nine_bound (h : gridLaw f) (x : known f X) : Bound f (alphabet 22) 725760 := by
  have homes : ∀ w ∈ origin, known f w := by
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact laws h w hw
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact second_corner h x
      · exact x
  have ini : Facts f Signed.Data.db 0 := fun i h₁ h₂ => by omega
  have chk : seedCheck origin Signed.Data.db 0 Signed.Data.turns = true := by decide +kernel
  exact Signed.Data.bound (seed homes ini chk)

#print axioms nine_bound
end FourByFour.Nine
end FileNineBound
end
end FileStripIndex
