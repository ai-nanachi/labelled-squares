import Init
noncomputable section

/- Original file Elementary.lean -/
section FileElementary
/- Elementary group laws. The only dependencies here and in the strip
   calculation are Lean's Init modules. Products follow path order. -/
namespace FourByFour.Strip

class Grp (G : Type) extends One G, Inv G, Mul G where
  assoc (x y z : G) : (x*y)*z = x*(y*z)
  left (x : G) : 1*x = x
  right (x : G) : x*1 = x
  rinv (x : G) : x*x⁻¹ = 1
  linv (x : G) : x⁻¹*x = 1

variable {G : Type} [Grp G]
open Grp

theorem lc {a b c : G} (h : a*b = a*c) : b=c := by
  have h' := congrArg (fun t => a⁻¹*t) h
  simpa only [← assoc,linv,left] using h'

theorem rc {a b c : G} (h : b*a = c*a) : b=c := by
  have h' := congrArg (fun t => t*a⁻¹) h
  simpa only [assoc,rinv,right] using h'

theorem inv_unique {a b : G} (h : a*b = 1) : a⁻¹ = b := lc ((rinv a).trans h.symm)

theorem dual (a : G) : (a⁻¹)⁻¹ = a := inv_unique (linv a)
theorem rev (a b : G) : (a*b)⁻¹ = b⁻¹*a⁻¹ := by
  apply inv_unique
  rw [assoc,← assoc b,rinv,left,rinv]

def Comm (a b : G) : Prop := a*b=b*a
theorem Comm.flip {a b : G} (h : Comm a b) : Comm b a := Eq.symm h
theorem Comm.inv {a b : G} (h : Comm a b) : Comm a b⁻¹ := by
  apply lc (a:=b)
  unfold Comm at h
  rw [← assoc,← h,assoc,rinv,← assoc,rinv,left,right]

theorem Comm.pair {a b c : G} (h : Comm a b) (g : Comm a c) : Comm a (b*c) := by
  unfold Comm at *
  rw [← assoc, h,assoc,g,← assoc]

theorem Comm.leftPair {a b c : G} (h : Comm a c) (g : Comm b c) : Comm (a*b) c :=
  (h.flip.pair g.flip).flip

theorem Comm.remove {a b c : G} (h : Comm a (b*c)) (g : Comm a c) : Comm a b := by
  unfold Comm at *
  apply rc (a:=c)
  rw [assoc,h,assoc,← g,← assoc]

theorem Comm.pre {a b c : G} (h : Comm a (b*c)) (g : Comm a b) : Comm a c := by
  unfold Comm at *
  apply lc (a:=b)
  rw [← assoc,← g,assoc,h,assoc]

def Braid (x y : G) : Prop := x*y*x=y*x*y
theorem Braid.flip {x y : G} (h : Braid x y) : Braid y x := Eq.symm h

def Invol (a : G) := a*a=1

theorem same_square {a b c : G} (h : a*b=c*a) (e : Invol b) : Invol c := by
  unfold Invol at *
  apply rc (a:=a)
  rw [assoc,← h,← assoc,← h,assoc,e,right,left]

theorem across {a b : G} (h : Braid a b) (e : Invol a) : Invol b :=
  same_square (a:=a*b) (by rw [h,assoc]) e

end FourByFour.Strip
end FileElementary

/- Original file Diamonds.lean -/
section FileDiamonds
/- The 26 commuting squares, plus their half-turn images, imply the
   required factorisations and braid relations. No decision procedure
   for presentations is used. -/
namespace FourByFour.Strip

structure Side (G : Type) where
  a : G
  b : G
  c : G
  h : G
  i : G
  j : G
  k : G
  l : G
  m : G
  n : G
  o : G
  p : G

variable {G : Type} [Grp G]
open Grp

structure D (x y : Side G) : Prop where
  e1 : x.h*x.a = x.b*x.h
  e2 : x.i*x.a = x.b*x.i
  e3 : x.i*x.h = x.m*x.i
  e4 : x.i*x.b = x.c*x.i
  e5 : x.j*x.h = x.m*x.j
  e6 : x.j*x.b = x.c*x.j
  e7 : x.j*x.m = x.p*x.j
  e8 : x.k*x.m = x.p*x.k
  e9 : x.m*x.b = x.c*x.m
  e10 : x.k*x.j = x.o*x.k
  e11 : x.m*y.m = y.m*x.m
  e12 : x.c*y.c = y.c*x.c
  e13 : x.c*y.m = y.m*x.c
  e14 : x.p*y.h = y.h*x.p
  e15 : x.k = x.j*y.c
  e16 : x.l = x.k*y.b
  e17 : y.n*x.j = x.i*y.o
  e18 : y.n*x.m = x.b*y.o
  e19 : y.m*x.j = x.i*y.n
  e20 : y.m*x.n = x.m*y.n
  e21 : y.i*x.n = x.m*y.j
  e22 : y.i*x.j = x.i*y.j
  e23 : y.h*x.k = x.j*y.i
  e24 : y.i*x.p = x.c*y.j
  e25 : y.j*x.j = x.i*y.k
  e26 : y.j*x.i = x.h*y.k

def Side.d (x : Side G) := x.c⁻¹*x.p
theorem Side.cd (x : Side G) : x.c*x.d = x.p := by
  rw [Side.d,← assoc,rinv,left]

namespace D
variable {x y : Side G}

theorem nm (r : D x y) : y.n = y.m*x.d := by
  apply lc (a:=x.c)
  apply rc (a:=x.j)
  calc
    x.c*y.n*x.j = x.c*(x.i*y.o) := by rw [assoc,r.e17]
    _ = x.i*(x.b*y.o) := by rw [← assoc, ← r.e4,assoc]
    _ = x.i*(y.n*x.m) := by rw [r.e18]
    _ = y.m*(x.j*x.m) := by rw [← assoc,← r.e19,assoc]
    _ = y.m*(x.p*x.j) := by rw [r.e7]
    _ = x.c*(y.m*x.d)*x.j := by
      rw [← assoc x.c, r.e13,assoc y.m x.c,x.cd,assoc]

theorem n (r : D x y) : x.n = x.m*x.d := by
  apply lc (a:=y.m)
  rw [r.e20,r.nm,← assoc,r.e11,assoc]

theorem middle (r : D x y) (s : D y x) : x.d = y.d :=
  lc (r.n.symm.trans s.nm)

theorem im (r : D x y) : Comm y.i x.m := by
  unfold Comm
  apply lc (a:=x.j)
  rw [← assoc,← r.e23,assoc,r.e8,← assoc,← r.e14,assoc,r.e23,
    ← assoc,← r.e7,assoc]

theorem jd (r : D x y) : y.j = y.i*x.d := by
  apply lc (a:=x.m)
  rw [← r.e21, r.n, ← assoc,show y.i*x.m = x.m*y.i from r.im, assoc]

theorem j (r : D x y) (s : D y x) : x.j = x.i*x.d := (s.jd).trans (by rw [r.middle s])

theorem ii (r : D x y) (s : D y x) : Comm y.i x.i := by
  unfold Comm
  apply rc (a:=x.d)
  rw [assoc,← r.j s,r.e22,r.jd,assoc]

theorem ic (r : D x y) : Comm y.i x.c := by
  unfold Comm
  apply rc (a:=x.d)
  rw [assoc,x.cd,r.e24,r.jd,assoc]

theorem dj (r : D x y) (s : D y x) : x.d*x.j=x.j*x.c := by
  apply lc (a:=y.i)
  rw [← assoc,← r.jd,r.e25,s.e15,← assoc,← r.e22,assoc]

theorem center (r : D x y) (s : D y x) : Braid x.c x.d := by
  unfold Braid
  rw [x.cd,assoc x.d,x.cd]
  apply rc (a:=x.j)
  calc
    x.p*x.c*x.j = x.p*(x.j*x.b) := by rw [assoc, ← r.e6]
    _ = x.j*(x.m*x.b) := by rw [← assoc,← r.e7,assoc]
    _ = x.j*(x.c*x.m) := by rw [r.e9]
    _ = x.d*x.p*x.j := by rw [← assoc,← r.dj s,assoc,r.e7, assoc]

theorem m (r : D x y) (s : D y x) : x.m=x.b*x.c := by
  apply lc (a:=x.j)
  rw [r.e7,← x.cd,assoc,r.dj s,← assoc,← r.e6,assoc]

theorem h (r : D x y) (s : D y x) : x.h=x.a*x.b := by
  apply lc (a:=x.i)
  rw [r.e3,r.m s,assoc,← r.e4,← assoc,← r.e2,assoc]

theorem db (r : D x y) (s : D y x) : Comm x.d x.b := by
  unfold Comm
  apply lc (a:=x.i)
  rw [← assoc,← r.j s,r.e6,r.j s,← assoc,← r.e4,assoc]

theorem dh (r : D x y) (s : D y x) : Comm x.d x.h := by
  unfold Comm
  apply lc (a:=x.i)
  rw [← assoc,← r.j s,r.e5,r.j s,← assoc,← r.e3,assoc]

theorem da (r : D x y) (s : D y x) : Comm x.d x.a := by
  apply Comm.remove (c:=x.b) _ (r.db s)
  rw [← r.h s]
  exact r.dh s

theorem ih (r : D x y) (s : D y x) : Comm y.i x.h := by
  have h : Comm y.i (x.i*x.h) := by
    rw [r.e3]
    exact r.im.pair (r.ii s)
  exact h.pre (r.ii s)

theorem i (r : D x y) (s : D y x) : x.i = x.h*x.c := by
  have hj : Comm y.j x.h := by rw [r.jd]; exact (r.ih s).leftPair (r.dh s)
  unfold Comm at hj
  apply lc (a:=y.j)
  rw [r.e26,s.e15,← assoc,← hj,assoc]

theorem ab (r : D x y) (s : D y x) : Braid x.a x.b := by
  have z := r.e1
  rw [r.h s,← assoc x.b] at z
  exact z

theorem bc (r : D x y) (s : D y x) : Braid x.b x.c := by
  have z := r.e9
  rw [r.m s,← assoc x.c] at z
  exact z

theorem ca (r : D x y) (s : D y x) : Comm x.c x.a := by
  unfold Comm
  apply lc (a:=x.h)
  rw [← assoc,← r.i s,r.e2,r.i s,← assoc,← r.e1,assoc]

end D
end FourByFour.Strip
end FileDiamonds

/- Original file Chain.lean -/
section FileChain
/- Completion of the eight-tile algebra, before and after imposing one square. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def Side.trio (x : Side G) : List G := [x.a,x.b,x.c]
def Side.frame (x : Side G) : List G := [x.i,x.m,x.c]

theorem D.from_frame {x y : Side G} (r : D x y) (s : D y x)
    {z : G} (h : ∀ t ∈ x.frame, Comm z t) : ∀ t ∈ x.trio, Comm z t := by
  have zi := h x.i (by simp [Side.frame])
  have zm := h x.m (by simp [Side.frame])
  have zc := h x.c (by simp [Side.frame])
  have zb : Comm z x.b := by
    rw [r.m s] at zm
    exact zm.remove zc
  have za : Comm z x.a := by
    rw [r.i s,r.h s] at zi
    exact (zi.remove zc).remove zb
  intro t ht
  simp [Side.trio] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

theorem D.cross_frame {x y : Side G} (r : D x y) (s : D y x) :
    ∀ u ∈ x.frame, ∀ v ∈ y.frame, Comm u v := by
  intro u hu v hv
  simp [Side.frame] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  · exact s.ii r
  · exact s.im
  · exact s.ic
  · exact r.im.flip
  · exact r.e11
  · exact (Comm.flip s.e13)
  · exact r.ic.flip
  · exact r.e13
  · exact r.e12

theorem D.cross {x y : Side G} (r : D x y) (s : D y x) :
    ∀ u ∈ x.trio, ∀ v ∈ y.trio, Comm u v := by
  intro u hu
  apply s.from_frame r
  intro v hv
  exact (r.from_frame s (s.cross_frame r _ hv) u hu).flip

def gen (x y : Side G) (i : Nat) : G :=
  match i with
  | 1 => x.a
  | 2 => x.b
  | 3 => x.c
  | 4 => x.d
  | 5 => y.c
  | 6 => y.b
  | 7 => y.a
  | _ => 1

theorem D.braids {x y : Side G} (r : D x y) (s : D y x) :
    ∀ i : Nat, 1 ≤ i → i < 7 → Braid (gen x y i) (gen x y (i+1)) := by
  intro i h g
  have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact r.ab s
  · exact r.bc s
  · exact r.center s
  · change Braid x.d y.c
    rw [r.middle s]
    exact (s.center r).flip
  · exact (s.bc r).flip
  · exact (s.ab r).flip

theorem D.distant {x y : Side G} (r : D x y) (s : D y x) :
    ∀ i j : Nat, 1 ≤ i → i+1<j → j<8 → Comm (gen x y i) (gen x y j) := by
  intro i j hi gap hj
  by_cases left : i ≤ 3
  · by_cases right : 5 ≤ j
    · have u : gen x y i ∈ x.trio := by
        have : i=1 ∨ i=2 ∨ i=3 := by omega
        rcases this with rfl|rfl|rfl <;> simp [Side.trio,gen]
      have v : gen x y j ∈ y.trio := by
        have : j=5 ∨ j=6 ∨ j=7 := by omega
        rcases this with rfl|rfl|rfl <;> simp [Side.trio,gen]
      exact r.cross s _ u _ v
    have : (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (r.ca s).flip
    · exact (r.da s).flip
    · exact (r.db s).flip
  have : (i=4 ∧ j=6) ∨ (i=4 ∧ j=7) ∨ (i=5 ∧ j=7) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change Comm x.d y.b
    rw [r.middle s]
    exact s.db r
  · change Comm x.d y.a
    rw [r.middle s]
    exact s.da r
  · exact s.ca r

structure Chain (n : Nat) (g : Nat → G) : Prop where
  square : ∀ i, 1≤i → i<n → Invol (g i)
  braid : ∀ i, 1≤i → i+1<n → Braid (g i) (g (i+1))
  far : ∀ i j, 1≤i → i+1<j → j<n → Comm (g i) (g j)

theorem D.chain {x y : Side G} (r : D x y) (s : D y x) (ha : Invol x.a) :
    Chain 8 (gen x y) := by
  refine ⟨?_,fun i hi hj => r.braids s i hi (by omega),r.distant s⟩
  intro i hi hj
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases z : i=0
    · subst i; exact ha
    · exact across (r.braids s i (by omega) (by omega)) (ih (by omega) (by omega))

#print axioms D.chain
end FourByFour.Strip
end FileChain

/- Original file Coxeter.lean -/
section FileCoxeter
/- A direct symmetric-group normal form. An equality in a Coxeter quotient
   is certified by the action on positions, not by counting a search tree. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def value (g : Nat → G) : List Nat → G
  | [] => 1
  | a::l => g a * value g l

theorem value_app (g : Nat → G) (v w : List Nat) :
    value g (v++w) = value g v * value g w := by
  induction v with
  | nil => exact (left _).symm
  | cons i v ih => rw [List.cons_append,value,value,ih,assoc]

def good (n : Nat) (w : List Nat) := ∀ i ∈ w, 1≤i ∧ i<n
def Gen (n : Nat) (g : Nat → G) (x : G) : Prop :=
  ∃ w, good n w ∧ value g w = x

namespace Gen
variable {n : Nat} {g : Nat → G} {x y : G}
theorem one : Gen n g 1 := ⟨[],by simp [good],rfl⟩
theorem single {i : Nat} (hi : 1≤i) (hj : i<n) : Gen n g (g i) :=
  ⟨[i],by simp [good,hi,hj],right _⟩
theorem mul (a : Gen n g x) (b : Gen n g y) : Gen n g (x*y) := by
  obtain ⟨v,hv,rfl⟩ := a
  obtain ⟨w,hw,rfl⟩ := b
  refine ⟨v++w,?_,value_app g v w⟩
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · exact hv i hi
  · exact hw i hi
theorem inverse (a : Gen n g x) (c : Chain n g) : Gen n g x⁻¹ := by
  obtain ⟨v,hv,rfl⟩ := a
  induction v with
  | nil => rw [value,inv_unique (left (1:G))]; exact one
  | cons i v ih =>
    obtain ⟨h1,h2⟩ := hv i (List.mem_cons_self ..)
    rw [value,rev,inv_unique (c.square i h1 h2)]
    exact (ih (fun k hk => hv k (List.mem_cons_of_mem _ hk))).mul (single h1 h2)
end Gen

def swapAt (i k : Nat) := if k=i then i+1 else if k=i+1 then i else k

/-- Down n k = s_(n-1) ... s_k. -/
def down (g : Nat → G) : Nat → Nat → G
  | 0,_ => 1
  | m+1,k => if k ≤ m then g m * down g m k else 1

theorem down_top (g : Nat → G) (m : Nat) : down g m m = 1 := by
  cases m <;> simp [down] <;> omega

theorem down_next (g : Nat → G) {n k : Nat} (h : k<n) :
    down g n k = down g n (k+1)*g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [down.eq_2,down.eq_2 g _ n,ite_eq_left (by omega : k ≤ n)]
    by_cases a : k=n
    · subst k
      rw [ite_eq_right (by omega : ¬ n+1 ≤ n),down_top,left,right]
    · rw [ite_eq_left (by omega : k+1 ≤ n),ih (by omega),assoc]

theorem down_split (g : Nat → G) {n r k : Nat} (a : k≤r) (b : r≤n) :
    down g n k = down g n r * down g r k := by
  induction n with
  | zero => have : r=0 := by omega
            subst r; rw [down_top, left]
  | succ n ih =>
    by_cases eq : r=n+1
    · subst r; rw [down_top,left]
    · rw [down.eq_2,down.eq_2 g _ n,ite_eq_left (by omega : k≤n),ite_eq_left (by omega : r≤n),
        ih (by omega),assoc]

namespace Chain
variable {n : Nat} {g : Nat → G}

theorem comm_down (C : Chain n g) {i r k : Nat} (a : k≤r) (b : r≤n) (hi : 1≤i) (en : i<n)
    (far : i+1<k ∨ r<i) (lo : 1≤k) : Comm (g i) (down g r k) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : k=r+1
    · subst k
      rw [down_top]; unfold Comm; rw [left,right]
    rw [down,ite_eq_left (by omega : k ≤ r)]
    apply Comm.pair _ (ih (by omega) (by omega) (by omega))
    rcases far with far|far
    · exact C.far _ _ hi (by omega) (by omega)
    · exact (C.far _ _ (by omega) far en).flip

theorem push (C : Chain n g) {i k : Nat} (hi : 1≤i) (hin : i<n) (hk : 1≤k) (hkn : k≤n) :
    ∃ x, Gen (n-1) g x ∧ down g n k * g i = x * down g n (swapAt i k) := by
  by_cases a : i+1<k
  · refine ⟨g i, Gen.single hi (by omega), ?_⟩
    rw [show swapAt i k = k by unfold swapAt; repeat' first | split | omega]
    exact (C.comm_down hkn (Nat.le_refl _) hi hin (.inl a) hk).flip
  by_cases b : i+1=k
  · subst k
    refine ⟨1,Gen.one,?_⟩
    rw [show swapAt i (i+1)=i by simp [swapAt],left,← down_next g hin]
  by_cases c : i=k
  · subst k
    refine ⟨1,Gen.one,?_⟩
    rw [show swapAt i i = i+1 by simp [swapAt],left,down_next g hin,assoc,
      show g i * g i = 1 from C.square i hi hin,right]
  have lb : 1 ≤ i-1 := by omega
  refine ⟨g (i-1),Gen.single lb (by omega),?_⟩
  have mid : down g n k = down g n (i+1) * (g i * (g (i-1) * down g (i-1) k)) := by
    rw [down_split g (r:=i) (by omega) (by omega),down_next g hin,assoc]
    rw [show down g i k = g (i-1) * down g (i-1) k by
      cases i with
      | zero => omega
      | succ i => rw [down,ite_eq_left (by omega : k≤i)]; rfl]
  have cd : g i * down g (i-1) k = down g (i-1) k * g i :=
    C.comm_down (by omega) (by omega) hi hin (by omega) hk
  have ct : g (i-1) * down g n (i+1) = down g n (i+1) * g (i-1) :=
    C.comm_down (by omega) (by omega) lb (by omega) (by omega) (by omega)
  have br := C.braid (i-1) lb (by omega)
  rw [Nat.sub_add_cancel hi] at br
  unfold Braid at br
  have hsw : swapAt i k = k := by unfold swapAt; repeat' first | split | omega
  rw [hsw,mid,← assoc (g (i-1)) (down g n (i+1)),ct]
  simp only [assoc]
  rw [← cd, ← assoc (g i) (g (i-1)), ← assoc (g i*g (i-1)), ← br]
  simp only [assoc]

end Chain
end FourByFour.Strip
end FileCoxeter

/- Original file Normal.lean -/
section FileNormal
/- Detecting the identity in the ordered normal form. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G] {g : Nat → G} {n : Nat} {x y : G}

theorem Chain.shrink (c : Chain n g) (m : Nat) (h : m≤n) : Chain m g :=
  ⟨fun i h₁ h₂ => c.square i h₁ (by omega),
   fun i h₁ h₂ => c.braid i h₁ (by omega),fun i j h₁ h₂ h₃ => c.far i j h₁ h₂ (by omega)⟩

theorem fromBack {motive : List Nat → Prop} (w : List Nat)
    (nil : motive []) (append_singleton : ∀ w i, motive w → motive (w++[i])) : motive w := by
  suffices hr : ∀ l : List Nat, motive l.reverse by
    simpa only [List.reverse_reverse] using hr w.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons i v ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem Chain.reduce (c : Chain n g) (hp : 1≤n) (hx : Gen n g x) :
    ∃ y k, Gen (n-1) g y ∧ 1≤k ∧ k≤n ∧ x = y * down g n k := by
  obtain ⟨w,hg,rfl⟩ := hx
  induction w using fromBack with
  | nil =>
    refine ⟨1,n,Gen.one,hp,Nat.le_refl _,?_⟩
    rw [down_top,left]; rfl
  | append_singleton w i ih =>
    obtain ⟨ha,hb⟩ := hg i (by simp)
    obtain ⟨y,k,hy,hk,hk',he⟩ := ih (fun j hj => hg j (by simp [hj]))
    obtain ⟨z,hz,hm⟩ := c.push ha hb hk hk'
    have hl : 1≤swapAt i k ∧ swapAt i k ≤ n := by
      unfold swapAt; repeat' first | split | omega
    refine ⟨y*z,_,hy.mul hz,hl.1,hl.2,?_⟩
    rw [value_app,value,value,right,he,assoc,hm,assoc]

/-- Right action on ranks. It need only be a monoid action, and need
    not be faithful outside the subgroup generated by this chain. -/
structure Action (G : Type) [Grp G] where
  act : G → Nat → Nat
  unit : ∀ i, act 1 i = i
  comp : ∀ x y i, act (x*y) i = act y (act x i)

def Adjacent (p : Action G) (n : Nat) (g : Nat → G) :=
  ∀ i, 1≤i → i<n → ∀ k, p.act (g i) k = swapAt i k

theorem Adjacent.below {p : Action G} (a : Adjacent p n g) (h : Gen (n-1) g x) :
    p.act x n = n := by
  obtain ⟨w,hw,rfl⟩ := h
  induction w with
  | nil => exact p.unit _
  | cons i w ih =>
    obtain ⟨h1,h2⟩ := hw i (List.mem_cons_self ..)
    have eq : swapAt i n = n := by unfold swapAt; repeat' first | split | omega
    rw [value,p.comp,a i h1 (by omega),eq,ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))]

theorem Adjacent.fall {p : Action G} (a : Adjacent p n g) {k : Nat} (hk : 1≤k) (he : k≤n) :
    p.act (down g n k) n = k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k=n+1
    · subst k; rw [down_top,p.unit]
    rw [down,ite_eq_left (by omega : k≤n),p.comp,a n (by omega) (by omega),
      show swapAt n (n+1) = n by simp [swapAt]]
    exact ih (fun i hi hj => a i hi (by omega)) (by omega)

theorem Chain.detect {p : Action G} (c : Chain n g) (a : Adjacent p n g)
    (h : Gen n g x) (fixes : ∀ i, 1≤i → i ≤ n → p.act x i = i) : x = 1 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,hw,rfl⟩ := h
    cases w with
    | nil => rfl
    | cons i w => have hi := hw i (List.mem_cons_self ..); omega
  | succ n ih =>
    obtain ⟨y,k,hy,hk,hk',rfl⟩ := c.reduce (by omega) h
    have ht := fixes (n+1) (by omega) (by omega)
    rw [p.comp,a.below hy,a.fall hk hk'] at ht
    subst k
    rw [down_top,right] at fixes ⊢
    exact ih (c.shrink n (by omega)) (fun i hi hj => a i hi (by omega)) hy
      (fun i hi hj => fixes i hi (by omega))

#print axioms Chain.detect
end FourByFour.Strip
end FileNormal

/- Original file TwoStrips.lean -/
section FileTwoStrips
/- Two overlapping chains. Four specific interval moves at each end
   suffice to force every commutation missing from the two strips. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def Side.half (x : Side G) : List G := [x.j,x.m,x.c,x.p]
def Side.outer (x : Side G) : List G := [x.a,x.b,x.c,x.d]
def Side.names (x : Side G) := [x.a,x.b,x.c,x.h,x.i,x.j,x.k,x.l,x.m,x.n,x.o,x.p]

theorem D.outside {x y : Side G} (r : D x y) (s : D y x) {a : G}
    (h : ∀ t ∈ x.half, Comm a t) : ∀ t ∈ x.outer, Comm a t := by
  have hc := h x.c (by simp [Side.half])
  have hm := h x.m (by simp [Side.half])
  have hd : Comm a x.d := hc.inv.pair (h x.p (by simp [Side.half]))
  have hj := h x.j (by simp [Side.half])
  rw [r.j s] at hj
  have hi := hj.remove hd
  have hk : ∀ t ∈ x.frame, Comm a t := by
    intro t ht; simp [Side.frame] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  intro t ht
  by_cases h : t=x.d
  · exact h.symm ▸ hd
  apply r.from_frame s hk
  simpa [Side.trio,Side.outer,h] using ht

structure Both (x y u v : Side G) : Prop where
  rx : D x y
  ry : D y x
  ru : D u v
  rv : D v u
  start : Invol x.a
  five : y.c⁻¹ = u.a
  six : y.b⁻¹ = u.b
  seven : y.a⁻¹ = u.c
  twoHalves : ∀ a ∈ x.half, ∀ b ∈ v.half, Comm a b

def joined (x y u v : Side G) (i : Nat) := if i≤7 then gen x y i else gen u v (i-4)
namespace Both
variable {x y u v : Side G} (b : Both x y u v)
include b

theorem upper : Chain 8 (gen x y) := b.rx.chain b.ry b.start
theorem lower : Chain 8 (gen u v) := by
  have h : Invol y.c := b.upper.square 5 (by decide) (by decide)
  apply b.ru.chain b.rv
  rw [← b.five, inv_unique h]; exact h

theorem agree (i : Nat) (hi : 5≤i) (hj : i<12) :
    joined x y u v i = gen u v (i-4) := by
  unfold joined
  split
  · have : i=5 ∨ i=6 ∨ i=7 := by omega
    rcases this with rfl|rfl|rfl
    · exact (inv_unique (b.upper.square 5 (by decide) (by decide))).symm.trans b.five
    · exact (inv_unique (b.upper.square 6 (by decide) (by decide))).symm.trans b.six
    · exact (inv_unique (b.upper.square 7 (by decide) (by decide))).symm.trans b.seven
  · rfl

theorem commute_end : ∀ a ∈ x.outer, ∀ d ∈ v.outer, Comm a d := by
  intro a ha
  apply b.rv.outside b.ru
  intro d hd
  exact (b.rx.outside b.ry (fun t ht => (b.twoHalves t ht d hd).flip) a ha).flip

theorem chain : Chain 12 (joined x y u v) := by
  constructor
  · intro i hi hj
    by_cases h : i≤7
    · rw [joined,ite_eq_left h]; exact b.upper.square _ hi (by omega)
    · rw [b.agree i (by omega) hj]; exact b.lower.square _ (by omega) (by omega)
  · intro i hi hj
    by_cases h : i+1≤7
    · rw [joined,joined,ite_eq_left (by omega : i≤7),ite_eq_left h]
      exact b.upper.braid _ hi (by omega)
    · rw [b.agree i (by omega) (by omega),b.agree (i+1) (by omega) (by omega),
        show i+1-4=i-4+1 by omega]
      exact b.lower.braid _ (by omega) (by omega)
  · intro i j hi gap hj
    by_cases h : j≤7
    · rw [joined,joined,ite_eq_left (by omega : i≤7),ite_eq_left h]
      exact b.upper.far _ _ hi gap (by omega)
    rw [b.agree j (by omega) hj]
    by_cases k : 5≤i
    · rw [b.agree i k (by omega)]
      exact b.lower.far _ _ (by omega) (by omega) (by omega)
    rw [joined,ite_eq_left (by omega : i≤7)]
    apply b.commute_end
    · have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp [Side.outer,gen]
    · have : j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp [Side.outer,gen,b.ru.middle b.rv]

end Both

namespace D
variable {x y : Side G} {n : Nat} {g : Nat → G}

theorem generates (r : D x y) (s : D y x) (c : Chain n g)
    (gx : ∀ t ∈ x.outer, Gen n g t) (gy : ∀ t ∈ y.outer, Gen n g t) :
    ∀ t ∈ x.names, Gen n g t := by
  have a := gx x.a (by simp [Side.outer])
  have b := gx x.b (by simp [Side.outer])
  have c₁ := gx x.c (by simp [Side.outer])
  have d := gx x.d (by simp [Side.outer])
  have h : Gen n g x.h := by rw [r.h s]; exact a.mul b
  have i : Gen n g x.i := by rw [r.i s]; exact h.mul c₁
  have j : Gen n g x.j := by rw [r.j s]; exact i.mul d
  have k : Gen n g x.k := by rw [r.e15]; exact j.mul (gy _ (by simp [Side.outer]))
  have l : Gen n g x.l := by rw [r.e16]; exact k.mul (gy _ (by simp [Side.outer]))
  have m : Gen n g x.m := by rw [r.m s]; exact b.mul c₁
  have nn : Gen n g x.n := by rw [r.n]; exact m.mul d
  have o : Gen n g x.o := by
    have he : x.k*x.j*x.k⁻¹=x.o := by rw [r.e10,assoc,rinv,right]
    rw [← he]; exact (k.mul j).mul (k.inverse c)
  have p : Gen n g x.p := by rw [← x.cd]; exact c₁.mul d
  intro t ht
  simp [Side.names] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end D

end FourByFour.Strip
end FileTwoStrips

/- Original file TwelveAction.lean -/
section FileTwelveAction
/- An algebraic interface for the full four-row board. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

structure Extra (x u v : Side G) (b16 b20 b21 : G) : Prop where
  one : x.c * b16 = b20
  two : x.p * b20 = u.j * x.c
  three : b21 * v.c⁻¹ = b20

/-- The nine directly adjacent swaps and the two missing swaps.
    A descent of rank p to q moves p to q and shifts p+1,...,q
    left. The only non-adjacent action needed here is p to p+2. -/
def jump2 (p k : Nat) := if k=p then p+2 else if p<k ∧ k≤p+2 then k-1 else k

structure Indicates (a : Action G) (x y u v : Side G) : Prop where
  a1 : ∀ k, a.act x.a k = swapAt 1 k
  a2 : ∀ k, a.act x.b k = swapAt 2 k
  a3 : ∀ k, a.act x.c k = swapAt 3 k
  a35 : ∀ k, a.act x.p k = jump2 3 k
  a5 : ∀ k, a.act u.a k = swapAt 5 k
  a6 : ∀ k, a.act u.b k = swapAt 6 k
  a7 : ∀ k, a.act u.c k = swapAt 7 k
  a79 : ∀ k, a.act u.p k = jump2 7 k
  a9 : ∀ k, a.act v.c⁻¹ k = swapAt 9 k
  a10 : ∀ k, a.act v.b⁻¹ k = swapAt 10 k
  a11 : ∀ k, a.act v.a⁻¹ k = swapAt 11 k

namespace Both
variable {x y u v : Side G} (b : Both x y u v)
include b

theorem actions {a : Action G} (h : Indicates a x y u v) : Adjacent a 12 (joined x y u v) := by
  intro i hi he k
  by_cases g : 5 ≤ i
  · rw [b.agree i g he]
    have : i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.a5 _
    · exact h.a6 _
    · exact h.a7 _
    · change a.act (u.c⁻¹*u.p) k = _
      rw [inv_unique (show Invol u.c from b.lower.square 3 (by decide) (by decide)),
          a.comp,h.a7,h.a79]
      unfold jump2 swapAt; repeat' first | split | omega
    · have r := h.a9 k
      rw [inv_unique (show Invol v.c from b.lower.square 5 (by decide) (by decide))] at r
      exact r
    · have r := h.a10 k
      rw [inv_unique (show Invol v.b from b.lower.square 6 (by decide) (by decide))] at r
      exact r
    · have r := h.a11 k
      rw [inv_unique (show Invol v.a from b.lower.square 7 (by decide) (by decide))] at r
      exact r
  · have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact h.a1 _
    · exact h.a2 _
    · exact h.a3 _
    · change a.act (x.c⁻¹*x.p) k = _
      rw [inv_unique (show Invol x.c from b.upper.square 3 (by decide) (by decide)),
          a.comp,h.a3,h.a35]
      unfold jump2 swapAt; repeat' first | split | omega

omit b in
theorem byrank (i : Nat) (h : 1≤i) (t : i<12) :
    Gen 12 (joined x y u v) (joined x y u v i) := Gen.single h t

omit b in
theorem first : ∀ t ∈ x.outer, Gen 12 (joined x y u v) t := by
  intro t ht
  simp [Side.outer] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 1 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 2 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 3 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 4 (by decide) (by decide)
theorem second : ∀ t ∈ y.outer, Gen 12 (joined x y u v) t := by
  intro t ht
  simp [Side.outer] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 7 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 6 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 5 (by decide) (by decide)
  · rw [← b.rx.middle b.ry]; exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 4 (by decide) (by decide)

theorem third : ∀ t ∈ u.outer, Gen 12 (joined x y u v) t := by
  intro t ht
  simp [Side.outer] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [← b.five]; exact (b.second _ (by simp [Side.outer])).inverse b.chain
  · rw [← b.six]; exact (b.second _ (by simp [Side.outer])).inverse b.chain
  · rw [← b.seven]; exact (b.second _ (by simp [Side.outer])).inverse b.chain
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 8 (by decide) (by decide)
theorem fourth : ∀ t ∈ v.outer, Gen 12 (joined x y u v) t := by
  intro t ht
  simp [Side.outer] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 11 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 10 (by decide) (by decide)
  · exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 9 (by decide) (by decide)
  · rw [← b.ru.middle b.rv]; exact byrank (x:=x) (y:=y) (u:=u) (v:=v) 8 (by decide) (by decide)

theorem exports {b16 b20 b21 : G} (q : Extra x u v b16 b20 b21) :
    ∀ t ∈ (x.names ++ y.names ++ u.names ++ v.names ++ [b16,b20,b21]), Gen 12 (joined x y u v) t := by
  have gx := b.rx.generates b.ry b.chain (first (x:=x) (y:=y) (u:=u) (v:=v)) b.second
  have gy := b.ry.generates b.rx b.chain b.second (first (x:=x) (y:=y) (u:=u) (v:=v))
  have gu := b.ru.generates b.rv b.chain b.third b.fourth
  have gv := b.rv.generates b.ru b.chain b.fourth b.third
  have gc := (first (x:=x) (y:=y) (u:=u) (v:=v)) x.c (by simp [Side.outer])
  have h20 : Gen 12 (joined x y u v) b20 := by
    have h : b20 = x.p⁻¹ * (u.j * x.c) := by rw [← q.two,← assoc,linv,left]
    rw [h]
    exact ((gx _ (by simp [Side.names])).inverse b.chain).mul ((gu _ (by simp [Side.names])).mul gc)
  have h16 : Gen 12 (joined x y u v) b16 := by
    have h : b16 = x.c⁻¹ * b20 := by rw [← q.one,← assoc,linv,left]
    rw [h]; exact (gc.inverse b.chain).mul h20
  have h21 : Gen 12 (joined x y u v) b21 := by
    have h : b21 = b20 * v.c := by rw [← q.three,assoc,linv,right]
    rw [h]; exact h20.mul (b.fourth _ (by simp [Side.outer]))
  intro t ht
  simp only [List.mem_append] at ht
  rcases ht with (((h|h)|h)|h)|h
  · exact gx _ h
  · exact gy _ h
  · exact gu _ h
  · exact gv _ h
  · simp at h
    rcases h with rfl|rfl|rfl <;> assumption

end Both
end FourByFour.Strip
end FileTwelveAction

/- Original file Snake.lean -/
section FileSnake
/- A rank normalisation with no group-order computation. Cut the snake
   immediately before and after the two ends of a downward move. -/
namespace FourByFour.Strip
abbrev Bits := List Bool
def filled (xs : Bits) : Nat := xs.count true

theorem bool_total (xs : Bits) : xs.count false + filled xs = xs.length := by
  unfold filled
  induction xs with
  | nil => rfl
  | cons b l h =>
    rw [List.count_cons,List.count_cons,List.length_cons]
    cases b <;> simp <;> omega

theorem bits_perm {v w : Bits} (m : filled v = filled w) (h : v.length=w.length) :
    v.Perm w := by
  apply List.perm_iff_count.mpr
  intro b
  cases b
  · have a := bool_total v
    have c := bool_total w
    omega
  · exact m

theorem rearrange {A : Type} {f : Bits → A} {test : Bits → Prop}
    (fix : ∀ {l t : Bits}, l.Perm t → test l → test t)
    (slide : ∀ (p q : Bits) (a b : Bool), test (p++a::b::q) →
        f (p++a::b::q) = f (p++b::a::q)) {u v : Bits} (p : u.Perm v)
    (h : test u) : f u=f v := by
  suffices all : ∀ s : Bits, test (s++u) → f (s++u) = f (s++v) by exact all [] h
  clear h
  induction p with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro s hs
    simpa only [List.append_assoc,List.singleton_append] using
      ih (s++[a]) (by simpa only [List.append_assoc,List.singleton_append] using hs)
  | swap a b l => exact fun s hs => slide s l _ _ hs
  | trans p q ih jh =>
    intro s hs
    exact (ih s hs).trans (jh s (fix (p.append_left s) hs))

structure Arc where
  g : Nat
  offset : Nat
  l : Bits
  m : Bits
  r : Bits
  deriving DecidableEq, Repr

def occupancy (N : Nat) (v : Arc) : Bool :=
  v.g ≤ 2 && v.offset ≤ 3 &&
  v.l.length == 4*v.g+v.offset &&
  v.m.length+2*v.offset == 6 &&
  v.r.length+4*v.g == 8+v.offset &&
  filled v.l + filled v.m + filled v.r == N

abbrev arcOK := occupancy 11
abbrev Eligible (N : Nat) (v : Arc) := occupancy N v = true
abbrev Ok := Eligible 11
def Arc.p (v : Arc) := filled v.l + 1
def Arc.q (v : Arc) := v.p + filled v.m
def Arc.code (v : Arc) := if v.p=v.q then 0 else v.g*256+v.p*16+v.q
theorem ok_iff {N : Nat} (v : Arc) : Eligible N v ↔
    v.g≤2 ∧ v.offset≤3 ∧ v.l.length=4*v.g+v.offset ∧ v.m.length+2*v.offset=6 ∧
    v.r.length+4*v.g=8+v.offset ∧ filled v.l + filled v.m + filled v.r=N := by
  unfold Eligible occupancy
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩,
         fun ⟨a,b,c,d,e,f⟩ => ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩⟩

theorem capacity {v : Arc} (h : Ok v) :
    v.g≤2 ∧ 1≤v.p ∧ v.p≤v.q ∧ v.q≤12 ∧
    8*v.g+2 ≤ v.p+v.q ∧ v.p+v.q ≤ 8*v.g+8 ∧ v.q-v.p≤6 := by
  obtain ⟨a,b,c,d,e,f⟩ := (ok_iff v).mp h
  have l : filled v.l ≤ v.l.length := List.count_le_length
  have m : filled v.m ≤ v.m.length := List.count_le_length
  have r : filled v.r ≤ v.r.length := List.count_le_length
  unfold Arc.q Arc.p
  omega

theorem perm_ok {N g i : Nat} {l m r a b c : Bits} (hl : l.Perm a) (hm : m.Perm b) (hr : r.Perm c) :
    Eligible N ⟨g,i,l,m,r⟩ → Eligible N ⟨g,i,a,b,c⟩ := by
  simp only [ok_iff,filled,hl.length_eq,hm.length_eq,hr.length_eq,hl.count_eq true,
    hm.count_eq true,hr.count_eq true,imp_self]

variable {G : Type} [Grp G]

/-- Adjacent snake steps have already been set to the identity. The three
swap fields say that a disjoint spectator slide commutes with the moving
tile. Closing two vacancies around that move is the one-tile face rule. -/
structure Local (v : Arc → G) (N : Nat := 11) : Prop where
  straight : ∀ g i l r, Eligible N ⟨g,i,l,[],r⟩ → v ⟨g,i,l,[],r⟩ = 1
  swap0 : ∀ g i m r s t a b, Eligible N ⟨g,i,s++a::b::t,m,r⟩ →
    v ⟨g,i,s++a::b::t,m,r⟩ = v ⟨g,i,s++b::a::t,m,r⟩
  swap1 : ∀ g i l r s t a b, Eligible N ⟨g,i,l,s++a::b::t,r⟩ →
    v ⟨g,i,l,s++a::b::t,r⟩ = v ⟨g,i,l,s++b::a::t,r⟩
  swap2 : ∀ g i l m s t a b, Eligible N ⟨g,i,l,m,s++a::b::t⟩ →
    v ⟨g,i,l,m,s++a::b::t⟩ = v ⟨g,i,l,m,s++b::a::t⟩
  narrow : ∀ g i l m r, Eligible N ⟨g,i,l,false::(m++[false]),r⟩ →
    v ⟨g,i,l,false::(m++[false]),r⟩ = v ⟨g,i+1,l++[false],m,false::r⟩

namespace Local
variable {N : Nat} {v : Arc → G} (s : Local v N)
include s

theorem perm {g i : Nat} {l m r a b c : Bits} (h : Eligible N ⟨g,i,l,m,r⟩)
    (hl : l.Perm a) (hm : m.Perm b) (hr : r.Perm c) :
    v ⟨g,i,l,m,r⟩ = v ⟨g,i,a,b,c⟩ := by
  let t := @List.Perm.refl Bool
  calc
    _ = v ⟨g,i,a,m,r⟩ :=
      rearrange (test:=fun z => Eligible N ⟨g,i,z,m,r⟩) (f:=fun z => v ⟨g,i,z,m,r⟩)
        (fun p => perm_ok p (t m) (t r)) (s.swap0 g i m r) hl h
    _ = v ⟨g,i,a,b,r⟩ :=
      rearrange (test:=fun z => Eligible N ⟨g,i,a,z,r⟩) (f:=fun z => v ⟨g,i,a,z,r⟩)
        (fun p => perm_ok (t a) p (t r)) (s.swap1 g i a r) hm (perm_ok hl (t m) (t r) h)
    _ = v ⟨g,i,a,b,c⟩ :=
      rearrange (test:=fun z => Eligible N ⟨g,i,a,b,z⟩) (f:=fun z => v ⟨g,i,a,b,z⟩)
        (fun p => perm_ok (t a) (t b) p) (s.swap2 g i a b) hr (perm_ok hl hm (t r) h)

end Local
end FourByFour.Strip
end FileSnake

/- Original file Normalize.lean -/
section FileNormalize
/- Normalisation by moving the slide as close as possible to the turn. -/
namespace FourByFour.Strip
variable {G : Type} [Grp G] {N : Nat}

def packed (ones len : Nat) : Bits :=
  List.replicate ones true ++ List.replicate (len-ones) false

theorem pack_eq {ones len : Nat} (h : ones ≤ len) :
    filled (packed ones len) = ones ∧ (packed ones len).length = len := by
  simp [packed,filled,List.count_replicate]
  omega

def Same (a b : Arc) : Prop := a.g=b.g ∧ a.p=b.p ∧ a.q=b.q
def width (a : Arc) : Nat := (6 - (a.q-a.p))/2

theorem lower_bound {a : Arc} (ha : Eligible N a) : a.offset ≤ width a := by
  have hm : filled a.m ≤ a.m.length := List.count_le_length
  obtain ⟨_,_,_,h,_,_⟩ := (ok_iff a).mp ha
  unfold width Arc.q Arc.p
  omega

namespace Local
variable {v : Arc → G} (s : Local v N)
include s

theorem advance {a : Arc} (ha : Eligible N a) (h : a.offset < width a) :
    ∃ b, Eligible N b ∧ Same a b ∧ b.offset=a.offset+1 ∧ v a = v b := by
  let c := packed (filled a.m) (a.m.length-2)
  obtain ⟨g,i,l,m,r,n⟩ := (ok_iff a).mp ha
  unfold width Arc.q Arc.p at h
  have hc : filled c=filled a.m ∧ c.length=a.m.length-2 := pack_eq (by omega)
  have hp : a.m.Perm (false::(c++[false])) := by
    apply bits_perm
    · simp [filled,List.count_append] at hc ⊢
      exact hc.1.symm
    · simp only [List.length_cons,List.length_append,List.length_nil]; omega
  let b : Arc := ⟨a.g, a.offset+1,a.l++[false],c,false::a.r⟩
  have hx : filled (a.l++[false]) = filled a.l := by simp [filled]
  have hy : filled (false::a.r) = filled a.r := by simp [filled]
  refine ⟨b,?_,?_,rfl,?_⟩
  · rw [ok_iff]
    simp only [b,hx,hy,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp only [Same,Arc.q,Arc.p,b,hx,hc.1,and_self]
  · have eq := s.perm (g:=a.g) (i:=a.offset) ha (List.Perm.refl a.l) hp (List.Perm.refl a.r)
    exact eq.trans (s.narrow a.g a.offset a.l c a.r (perm_ok (List.Perm.refl a.l) hp
      (List.Perm.refl a.r) ha))

theorem maximize {a : Arc} (ha : Eligible N a) :
    ∃ b, Eligible N b ∧ Same a b ∧ b.offset=width a ∧ v a=v b := by
  suffices aux : ∀ k, 3≤a.offset+k → ∃ b, Eligible N b ∧ Same a b ∧ b.offset=width a ∧ v a=v b by
    exact aux 3 (by omega)
  intro k
  induction k generalizing a with
  | zero =>
    intro h
    have hl := lower_bound ha
    have h3 : width a≤3 := by unfold width; omega
    exact ⟨a,ha,⟨rfl,rfl,rfl⟩,by omega,rfl⟩
  | succ k ih =>
    intro he
    rcases Nat.eq_or_lt_of_le (lower_bound ha) with heq|hlt
    · exact ⟨a,ha,⟨rfl,rfl,rfl⟩,heq,rfl⟩
    obtain ⟨b,hb,⟨bg,bp,bq⟩,bo,be⟩ := s.advance ha hlt
    obtain ⟨c,hc,⟨cg,cp,cq⟩,co,ce⟩ := ih hb (by omega)
    refine ⟨c,hc,⟨bg.trans cg,bp.trans cp,bq.trans cq⟩,?_,be.trans ce⟩
    rw [co,width,width,bp,bq]

theorem equal_width {a b : Arc} (ha : Eligible N a) (hb : Eligible N b) (same : Same a b) (e : a.offset=b.offset) :
    v a = v b := by
  obtain ⟨aa,ab,ac,ad,ae,af⟩ := (ok_iff a).mp ha
  obtain ⟨ba,bb,bc,bd,be,bf⟩ := (ok_iff b).mp hb
  unfold Same Arc.q Arc.p at same
  have l : a.l.Perm b.l := bits_perm (by omega) (by omega)
  have m : a.m.Perm b.m := bits_perm (by omega) (by omega)
  have r : a.r.Perm b.r := bits_perm (by omega) (by omega)
  have h := s.perm (g:=a.g) (i:=a.offset) ha l m r
  rw [h,e,same.1]

theorem ranks {a b : Arc} (ha : Eligible N a) (hb : Eligible N b) (h : Same a b) : v a = v b := by
  obtain ⟨c,hc,⟨cg,cp,cq⟩,co,ce⟩ := s.maximize ha
  obtain ⟨d,hd,⟨dg,dp,dq⟩,do',de⟩ := s.maximize hb
  rw [ce,de]
  apply s.equal_width hc hd
  · unfold Same at h ⊢; grind
  · unfold Same at h
    rw [co,do',width,width,h.2.1,h.2.2]

theorem idle {a : Arc} (h : Eligible N a) (eq : a.p=a.q) : v a=1 := by
  obtain ⟨b,hb,_,bo,he⟩ := s.maximize h
  have h3 : b.offset=3 := by rw [bo,width,eq]; simp
  have hm : b.m=[] := by
    have ht := ((ok_iff b).mp hb).2.2.2.1
    apply List.eq_nil_of_length_eq_zero
    omega
  rw [he]
  have hh : b = ⟨b.g,b.offset,b.l,[],b.r⟩ := by rw [← hm]
  exact (congrArg v hh).trans (s.straight b.g b.offset b.l b.r (hh ▸ hb))

end Local
end FourByFour.Strip
end FileNormalize

/- Original file Table.lean -/
section FileTable
/- Finite presentations on the two ranked boards. Each row (a,b,c,d)
   stands for ab = cd in path order. A zero denotes the empty word.
   The list is checked against every physical square by geometry.py. -/
namespace FourByFour.Book

abbrev Cell := Nat × Nat × Nat × Nat
structure Catalogue where
  keys : List Nat
  rows : List Cell

def flip (r : Cell) : Cell := (r.2.2.1,r.2.2.2,r.1,r.2.1)
def Catalogue.licenses (s : Catalogue) (c : Cell) : Bool :=
  s.rows.contains c || s.rows.contains (flip c)

def keys12 : List Nat := [18,19,20,21,22,23,35,36,37,38,52,53,296,311,312,313,326,327,328,329,330,342,343,344,345,346,347,359,360,361,362,376,377,620,635,636,650,651,652,666,667,668,683,684,700]

def cells12 : List Cell := [
  (19,18,35,19),
  (19,296,312,18),
  (19,326,326,19),
  (19,620,620,19),
  (19,635,635,19),
  (19,650,650,19),
  (20,18,35,20),
  (20,19,36,20),
  (20,35,52,20),
  (20,296,312,19),
  (20,311,327,19),
  (20,312,328,19),
  (20,620,620,20),
  (20,635,635,20),
  (20,650,650,20),
  (21,19,36,21),
  (21,20,37,21),
  (21,35,52,21),
  (21,36,53,21),
  (21,296,312,20),
  (21,311,327,20),
  (21,312,328,20),
  (21,313,329,20),
  (21,326,342,20),
  (21,327,343,20),
  (21,328,344,20),
  (21,620,620,21),
  (21,635,635,21),
  (21,636,636,21),
  (21,650,650,21),
  (21,651,651,21),
  (21,652,652,21),
  (21,666,666,21),
  (21,667,667,21),
  (22,21,38,22),
  (22,36,53,22),
  (22,312,328,21),
  (22,313,329,21),
  (22,327,343,21),
  (22,328,344,21),
  (22,329,345,21),
  (22,342,0,21),
  (22,343,359,21),
  (22,344,360,21),
  (22,635,635,22),
  (22,636,636,22),
  (22,650,650,22),
  (22,651,651,22),
  (22,652,652,22),
  (22,666,666,22),
  (22,667,667,22),
  (23,328,344,22),
  (23,329,345,22),
  (23,330,346,22),
  (23,343,359,22),
  (23,344,360,22),
  (23,345,361,22),
  (23,359,0,22),
  (23,360,376,22),
  (23,650,650,23),
  (23,651,651,23),
  (23,652,652,23),
  (23,666,666,23),
  (23,667,667,23),
  (23,668,668,23),
  (23,683,683,23),
  (23,684,684,23),
  (35,296,312,0),
  (35,326,326,35),
  (35,620,620,35),
  (35,635,635,35),
  (35,650,650,35),
  (36,35,52,36),
  (36,296,312,35),
  (36,311,327,35),
  (36,312,328,35),
  (36,313,329,35),
  (36,342,342,36),
  (36,343,343,36),
  (36,620,620,36),
  (36,635,635,36),
  (36,636,636,36),
  (36,650,650,36),
  (36,651,651,36),
  (36,652,652,36),
  (36,666,666,36),
  (36,667,667,36),
  (37,36,53,37),
  (37,312,328,36),
  (37,313,329,36),
  (37,327,343,36),
  (37,328,344,36),
  (37,329,345,36),
  (37,620,620,37),
  (37,635,635,37),
  (37,636,636,37),
  (37,650,650,37),
  (37,651,651,37),
  (37,652,652,37),
  (37,666,666,37),
  (37,667,667,37),
  (38,328,344,37),
  (38,329,345,37),
  (38,330,346,37),
  (38,343,359,37),
  (38,344,360,37),
  (38,345,361,37),
  (38,635,635,38),
  (38,636,636,38),
  (38,650,650,38),
  (38,651,651,38),
  (38,652,652,38),
  (38,666,666,38),
  (38,667,667,38),
  (38,668,668,38),
  (38,683,683,38),
  (38,684,684,38),
  (52,312,328,0),
  (52,313,329,0),
  (52,342,342,52),
  (52,343,343,52),
  (52,620,620,52),
  (52,635,635,52),
  (52,636,636,52),
  (52,650,650,52),
  (52,651,651,52),
  (52,652,652,52),
  (52,666,666,52),
  (52,667,667,52),
  (53,328,344,52),
  (53,329,345,52),
  (53,330,346,52),
  (53,359,359,53),
  (53,360,360,53),
  (53,620,620,53),
  (53,635,635,53),
  (53,636,636,53),
  (53,650,650,53),
  (53,651,651,53),
  (53,652,652,53),
  (53,666,666,53),
  (53,667,667,53),
  (53,668,668,53),
  (53,683,683,53),
  (53,684,684,53),
  (313,620,636,312),
  (313,635,651,312),
  (313,650,666,312),
  (328,312,312,311),
  (328,620,636,327),
  (328,635,651,327),
  (329,620,636,328),
  (329,635,651,328),
  (329,636,652,328),
  (329,650,666,328),
  (329,651,667,328),
  (330,636,652,329),
  (330,651,667,329),
  (330,652,668,329),
  (330,666,0,329),
  (330,667,683,329),
  (343,312,312,326),
  (343,327,327,326),
  (343,328,328,326),
  (343,620,636,342),
  (343,650,650,343),
  (344,328,328,327),
  (344,620,636,343),
  (344,635,651,343),
  (344,636,652,343),
  (345,329,329,328),
  (345,620,636,344),
  (345,635,651,344),
  (345,636,652,344),
  (345,650,666,344),
  (345,651,667,344),
  (345,652,668,344),
  (346,636,652,345),
  (346,651,667,345),
  (346,652,668,345),
  (346,666,0,345),
  (346,667,683,345),
  (346,668,684,345),
  (347,652,668,346),
  (347,667,683,346),
  (347,668,684,346),
  (347,683,0,346),
  (347,684,700,346),
  (359,328,328,342),
  (359,343,343,342),
  (359,344,344,342),
  (359,620,636,0),
  (359,650,650,359),
  (360,328,328,343),
  (360,329,329,343),
  (360,344,344,343),
  (360,345,345,343),
  (360,620,636,359),
  (360,635,651,359),
  (360,636,652,359),
  (360,666,666,360),
  (360,667,667,360),
  (361,345,345,344),
  (361,636,652,360),
  (361,651,667,360),
  (361,652,668,360),
  (362,346,346,345),
  (362,652,668,361),
  (362,667,683,361),
  (362,668,684,361),
  (376,344,344,359),
  (376,345,345,359),
  (376,360,360,359),
  (376,636,652,0),
  (376,666,666,376),
  (376,667,667,376),
  (377,345,345,360),
  (377,346,346,360),
  (377,361,361,360),
  (377,652,668,376),
  (377,683,683,377),
  (377,684,684,377),
  (636,635,652,636),
  (636,650,667,636),
  (651,650,667,651),
  (652,650,667,652),
  (652,651,668,652),
  (652,666,683,652),
  (652,667,684,652),
  (667,666,683,667),
  (668,666,683,668),
  (668,667,684,668),
  (668,683,700,668),
  (684,683,700,684)]

def book12 : Catalogue := ⟨keys12,cells12⟩

def keys13 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]

def cells13 : List Cell := [
  (2,1,7,2),
  (3,1,7,3),
  (3,2,8,3),
  (3,6,10,3),
  (3,7,11,3),
  (3,12,14,2),
  (3,13,17,2),
  (3,27,27,3),
  (3,28,28,3),
  (3,30,30,3),
  (4,3,9,4),
  (4,7,11,4),
  (4,12,14,3),
  (4,13,17,3),
  (4,14,18,3),
  (4,16,21,3),
  (4,17,22,3),
  (4,27,27,4),
  (4,28,28,4),
  (4,30,30,4),
  (5,14,18,4),
  (5,15,19,4),
  (5,17,22,4),
  (5,18,23,4),
  (5,21,0,4),
  (5,22,25,4),
  (5,28,28,5),
  (5,29,29,5),
  (5,30,30,5),
  (5,31,31,5),
  (5,32,32,5),
  (5,33,33,5),
  (5,34,34,5),
  (7,6,10,7),
  (7,12,14,6),
  (7,16,16,7),
  (7,27,27,7),
  (7,28,28,7),
  (7,30,30,7),
  (8,7,11,8),
  (8,12,14,7),
  (8,13,17,7),
  (8,14,18,7),
  (8,27,27,8),
  (8,28,28,8),
  (8,30,30,8),
  (9,14,18,8),
  (9,15,19,8),
  (9,17,22,8),
  (9,18,23,8),
  (9,27,27,9),
  (9,28,28,9),
  (9,29,29,9),
  (9,30,30,9),
  (9,31,31,9),
  (9,32,32,9),
  (9,33,33,9),
  (9,34,34,9),
  (10,12,14,0),
  (10,16,16,10),
  (10,27,27,10),
  (10,28,28,10),
  (10,30,30,10),
  (11,14,18,10),
  (11,15,19,10),
  (11,21,21,11),
  (11,22,22,11),
  (11,27,27,11),
  (11,28,28,11),
  (11,29,29,11),
  (11,30,30,11),
  (11,31,31,11),
  (11,32,32,11),
  (11,33,33,11),
  (11,34,34,11),
  (15,27,29,14),
  (15,28,31,14),
  (15,30,33,14),
  (18,14,14,13),
  (18,27,29,17),
  (18,28,31,17),
  (19,27,29,18),
  (19,28,31,18),
  (19,29,32,18),
  (19,30,33,18),
  (19,31,34,18),
  (20,29,32,19),
  (20,31,34,19),
  (20,32,35,19),
  (20,33,0,19),
  (20,34,36,19),
  (22,14,14,16),
  (22,17,17,16),
  (22,18,18,16),
  (22,27,29,21),
  (22,30,30,22),
  (23,18,18,17),
  (23,27,29,22),
  (23,28,31,22),
  (23,29,32,22),
  (24,19,19,18),
  (24,29,32,23),
  (24,31,34,23),
  (24,32,35,23),
  (25,18,18,21),
  (25,22,22,21),
  (25,27,29,0),
  (25,30,30,25),
  (26,18,18,22),
  (26,19,19,22),
  (26,23,23,22),
  (26,29,32,25),
  (26,33,33,26),
  (26,34,34,26),
  (29,28,32,29),
  (29,30,34,29),
  (31,30,34,31),
  (32,30,34,32),
  (32,31,35,32),
  (32,33,36,32),
  (32,34,37,32),
  (34,33,36,34),
  (35,34,37,35)]

def book13 : Catalogue := ⟨keys13,cells13⟩

end FourByFour.Book
end FileTable

/- Original file GridRanks.lean -/
section FileGridRanks
/- Coordinates in the four-row board. A bit means that a site is occupied.
Slides are downward, upper source numbered 0 to 11. The 12 positions
are ordered by reading occupied sites along the snake. Code 0 is the
identity. Otherwise the hexadecimal digits are the gap, old rank, new rank. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def snake : List Nat := [0,1,2,3,7,6,5,4,8,9,10,11,15,14,13,12]
def slide (m i : Nat) := m ^^^ (17*2^i)
def vertical (m i : Nat) : Bool :=
  i<12 && m.testBit i && !m.testBit (i+4)
def full (m : Nat) : Bool := m<65536 && snake.countP m.testBit == 12
def unpack (m : Nat) := snake.map m.testBit
def cut (m i : Nat) : Arc :=
  let g := i/4
  let a := if g=1 then 3-i%4 else i%4
  let p := 4*g + a
  let q := 4*g + 7 - a
  let w := unpack m
  ⟨g, a, w.take p, (w.drop (p+1)).take (q-p-1), w.drop (q+1)⟩
def piece (b : Arc) := b.l ++ true::(b.m ++ false::b.r)
def after (b : Arc) := b.l ++ false::(b.m ++ true::b.r)
def tag (m i : Nat) := (cut m i).code
def checked (m i : Nat) :=
  vertical m i && arcOK (cut m i) && piece (cut m i) == unpack m &&
    after (cut m i) == unpack (slide m i)
def disjoint (m i j : Nat) : Bool :=
  full m && checked m i && checked m j && i != j &&
  i+4 != j && j+4 != i && checked (slide m i) j && checked (slide m j) i &&
  Book.book12.licenses (tag m i,tag (slide m i) j,tag m j,tag (slide m j) i)
def tet (m i j : Nat) (a b c d : Nat) : Bool :=
  disjoint m i j && tag m i == a && tag (slide m i) j == b &&
  tag m j == c && tag (slide m j) i == d

def entry (t : Nat → G) (k : Nat) : G := if k=0 then 1 else t k
def Flat (t : Nat → G) : Prop :=
  ∀ m i j, disjoint m i j = true →
  entry t (tag m i)*entry t (tag (slide m i) j) =
  entry t (tag m j)*entry t (tag (slide m j) i)

theorem Flat.sq {t : Nat → G} (h : Flat t) (m i j a b c d : Nat)
    (v : tet m i j a b c d = true) :
    entry t a * entry t b = entry t c * entry t d := by
  simp only [tet,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨⟨he,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := v
  exact h m i j he

theorem spinSquare {a b c d : G} (h : a*b=c*d) : d⁻¹*c⁻¹=b⁻¹*a⁻¹ := by
  rw [← rev,← rev,h]
theorem twistL {a b c d : G} (h : a*b=c*d) : c⁻¹*a = d*b⁻¹ := by
  apply rc (a:=b)
  rw [assoc,h,← assoc,linv,left,assoc,linv,right]
theorem twistR {a b c d : G} (h : a*b=c*d) : b*d⁻¹ = a⁻¹*c := by
  apply lc (a:=a)
  rw [← assoc,h,assoc,rinv,right,← assoc,rinv,left]
theorem shiftL {a b c : G} (h : a*b=1*c) : a = c*b⁻¹ := by
  rw [left] at h
  rw [← h,assoc,rinv,right]
theorem shiftR {a b c : G} (h : a*1=b*c) : c⁻¹ = a⁻¹*b := by
  simpa only [left] using twistR h

def xSide (t : Nat → G) : Side G :=
  ⟨t 18,t 35,t 52,t 19,t 20,t 21,t 22,t 23,t 36,t 37,t 38,t 53⟩
def ySide (t : Nat → G) : Side G :=
  ⟨(t 376)⁻¹,(t 359)⁻¹,(t 342)⁻¹,(t 360)⁻¹,(t 344)⁻¹,(t 328)⁻¹,(t 312)⁻¹,(t 296)⁻¹,(t 343)⁻¹,(t 327)⁻¹,(t 311)⁻¹,(t 326)⁻¹⟩
def uSide (t : Nat → G) : Side G :=
  ⟨t 342,t 359,t 376,t 343,t 344,t 345,t 346,t 347,t 360,t 361,t 362,t 377⟩
def vSide (t : Nat → G) : Side G :=
  ⟨(t 700)⁻¹,(t 683)⁻¹,(t 666)⁻¹,(t 684)⁻¹,(t 668)⁻¹,(t 652)⁻¹,(t 636)⁻¹,(t 620)⁻¹,(t 667)⁻¹,(t 651)⁻¹,(t 635)⁻¹,(t 650)⁻¹⟩
end FourByFour.Strip
end FileGridRanks

/- Original file BoardDiamonds.lean -/
section FileBoardDiamonds
/- The witnesses (occupancy mask, first source, second source) can be
read in each 'sq' line. The four rank codes on the two paths are recomputed
from the mask before the equality is used. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G] {t : Nat → G}

theorem Flat.di0 (h : Flat t) : D (xSide t) (ySide t) := by
  constructor
  · exact h.sq 65310 1 2 19 18 35 19 (by decide +kernel)
  · exact h.sq 65325 0 2 20 18 35 20 (by decide +kernel)
  · exact h.sq 65295 0 1 20 19 36 20 (by decide +kernel)
  · exact h.sq 65295 0 2 20 35 52 20 (by decide +kernel)
  · exact h.sq 63405 0 2 21 19 36 21 (by decide +kernel)
  · exact h.sq 63279 0 2 21 35 52 21 (by decide +kernel)
  · exact h.sq 63375 0 2 21 36 53 21 (by decide +kernel)
  · exact h.sq 62383 0 2 22 36 53 22 (by decide +kernel)
  · exact h.sq 65295 1 2 36 35 52 36 (by decide +kernel)
  · exact h.sq 62415 0 1 22 21 38 22 (by decide +kernel)
  · exact Comm.inv (h.sq 62909 2 5 36 343 343 36 (by decide +kernel))
  · exact Comm.inv (h.sq 64575 2 5 52 342 342 52 (by decide +kernel))
  · exact Comm.inv (h.sq 62783 2 5 52 343 343 52 (by decide +kernel))
  · exact Comm.inv (h.sq 61887 2 5 53 360 360 53 (by decide +kernel))
  · exact shiftL (h.sq 64623 0 5 22 342 0 21 (by decide +kernel))
  · exact shiftL (h.sq 62703 0 5 23 359 0 22 (by decide +kernel))
  · exact twistL (h.sq 64359 0 6 21 311 327 20 (by decide +kernel))
  · exact twistL (h.sq 64343 1 6 36 311 327 35 (by decide +kernel))
  · exact twistL (h.sq 64335 0 6 21 327 343 20 (by decide +kernel))
  · exact twistL (h.sq 63839 1 6 37 327 343 36 (by decide +kernel))
  · exact twistL (h.sq 62303 1 6 37 328 344 36 (by decide +kernel))
  · exact twistL (h.sq 63375 0 7 21 328 344 20 (by decide +kernel))
  · exact twistL (h.sq 62415 0 6 22 344 360 21 (by decide +kernel))
  · exact twistL (h.sq 61887 2 7 53 328 344 52 (by decide +kernel))
  · exact twistL (h.sq 62430 1 7 21 312 328 20 (by decide +kernel))
  · exact twistL (h.sq 63390 1 7 20 312 328 19 (by decide +kernel))

theorem Flat.di1 (h : Flat t) : D (ySide t) (xSide t) := by
  constructor
  · exact spinSquare (h.sq 61935 6 5 360 359 376 360 (by decide +kernel))
  · exact spinSquare (h.sq 61935 7 5 344 359 376 344 (by decide +kernel))
  · exact spinSquare (h.sq 62415 7 6 344 343 360 344 (by decide +kernel))
  · exact spinSquare (h.sq 62895 7 5 344 342 359 344 (by decide +kernel))
  · exact spinSquare (h.sq 61950 7 5 328 343 360 328 (by decide +kernel))
  · exact spinSquare (h.sq 62958 7 5 328 342 359 328 (by decide +kernel))
  · exact spinSquare (h.sq 62910 7 5 328 326 343 328 (by decide +kernel))
  · exact spinSquare (h.sq 62972 7 5 312 326 343 312 (by decide +kernel))
  · exact spinSquare (h.sq 63855 6 5 343 342 359 343 (by decide +kernel))
  · exact spinSquare (h.sq 62460 7 6 312 311 328 312 (by decide +kernel))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 63934 5 2 343 36 36 343 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 64935 5 2 342 52 52 342 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 64942 5 2 342 36 36 342 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 64956 5 2 326 19 19 326 (by decide +kernel))))
  · exact shiftR (h.sq 63399 7 2 328 0 52 312 (by decide +kernel))
  · exact shiftR (h.sq 63414 7 2 312 0 35 296 (by decide +kernel))
  · exact twistR (h.sq 63183 7 1 344 37 38 328 (by decide +kernel))
  · exact twistR (h.sq 64207 6 1 359 37 38 343 (by decide +kernel))
  · exact twistR (h.sq 63375 7 1 344 36 37 328 (by decide +kernel))
  · exact twistR (h.sq 64459 6 1 343 36 37 327 (by decide +kernel))
  · exact twistR (h.sq 64462 6 1 343 20 21 327 (by decide +kernel))
  · exact twistR (h.sq 63375 7 0 344 20 21 328 (by decide +kernel))
  · exact twistR (h.sq 63390 7 1 328 19 20 312 (by decide +kernel))
  · exact twistR (h.sq 65001 5 0 342 20 21 326 (by decide +kernel))
  · exact twistR (h.sq 62445 6 0 344 21 22 328 (by decide +kernel))
  · exact twistR (h.sq 62415 6 0 360 21 22 344 (by decide +kernel))

theorem Flat.di2 (h : Flat t) : D (uSide t) (vSide t) := by
  constructor
  · exact h.sq 63615 6 5 343 342 359 343 (by decide +kernel)
  · exact h.sq 62655 7 5 344 342 359 344 (by decide +kernel)
  · exact h.sq 61695 7 6 344 343 360 344 (by decide +kernel)
  · exact h.sq 61695 7 5 344 359 376 344 (by decide +kernel)
  · exact h.sq 58815 7 5 345 343 360 345 (by decide +kernel)
  · exact h.sq 58623 7 5 345 359 376 345 (by decide +kernel)
  · exact h.sq 57855 7 5 345 360 377 345 (by decide +kernel)
  · exact h.sq 50687 7 5 346 360 377 346 (by decide +kernel)
  · exact h.sq 61695 6 5 360 359 376 360 (by decide +kernel)
  · exact h.sq 50175 7 6 346 345 362 346 (by decide +kernel)
  · exact Comm.inv (h.sq 44479 5 10 360 667 667 360 (by decide +kernel))
  · exact Comm.inv (h.sq 15615 5 10 376 666 666 376 (by decide +kernel))
  · exact Comm.inv (h.sq 44287 5 10 376 667 667 376 (by decide +kernel))
  · exact Comm.inv (h.sq 36351 5 10 377 684 684 377 (by decide +kernel))
  · exact shiftL (h.sq 14079 7 10 346 666 0 345 (by decide +kernel))
  · exact shiftL (h.sq 10239 7 10 347 683 0 346 (by decide +kernel))
  · exact twistL (h.sq 55023 7 9 345 635 651 344 (by decide +kernel))
  · exact twistL (h.sq 56047 6 9 360 635 651 359 (by decide +kernel))
  · exact twistL (h.sq 54015 7 9 345 651 667 344 (by decide +kernel))
  · exact twistL (h.sq 39679 6 9 361 651 667 360 (by decide +kernel))
  · exact twistL (h.sq 51967 6 9 361 652 668 360 (by decide +kernel))
  · exact twistL (h.sq 57855 7 8 345 652 668 344 (by decide +kernel))
  · exact twistL (h.sq 50175 7 9 346 668 684 345 (by decide +kernel))
  · exact twistL (h.sq 36351 5 8 377 652 668 376 (by decide +kernel))
  · exact twistL (h.sq 52095 6 8 345 636 652 344 (by decide +kernel))
  · exact twistL (h.sq 59775 6 8 344 636 652 343 (by decide +kernel))

theorem Flat.di3 (h : Flat t) : D (vSide t) (uSide t) := by
  constructor
  · exact spinSquare (h.sq 34815 9 10 684 683 700 684 (by decide +kernel))
  · exact spinSquare (h.sq 34815 8 10 668 683 700 668 (by decide +kernel))
  · exact spinSquare (h.sq 50175 8 9 668 667 684 668 (by decide +kernel))
  · exact spinSquare (h.sq 42495 8 10 668 666 683 668 (by decide +kernel))
  · exact spinSquare (h.sq 36735 8 10 652 667 684 652 (by decide +kernel))
  · exact spinSquare (h.sq 42879 8 10 652 666 683 652 (by decide +kernel))
  · exact spinSquare (h.sq 44415 8 10 652 650 667 652 (by decide +kernel))
  · exact spinSquare (h.sq 44863 8 10 636 650 667 636 (by decide +kernel))
  · exact spinSquare (h.sq 38655 9 10 667 666 683 667 (by decide +kernel))
  · exact spinSquare (h.sq 53055 8 9 636 635 652 636 (by decide +kernel))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 40319 10 5 667 360 360 667 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 46575 10 5 666 376 376 666 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 46463 10 5 666 360 360 666 (by decide +kernel))))
  · exact Comm.flip (Comm.inv (Comm.flip (h.sq 48447 10 5 650 343 343 650 (by decide +kernel))))
  · exact shiftR (h.sq 58863 8 5 652 0 376 636 (by decide +kernel))
  · exact shiftR (h.sq 60783 8 5 636 0 359 620 (by decide +kernel))
  · exact twistR (h.sq 25599 8 6 668 361 362 652 (by decide +kernel))
  · exact twistR (h.sq 21503 9 6 683 361 362 667 (by decide +kernel))
  · exact twistR (h.sq 57855 8 6 668 360 361 652 (by decide +kernel))
  · exact twistR (h.sq 54239 9 6 667 360 361 651 (by decide +kernel))
  · exact twistR (h.sq 54143 9 6 667 344 345 651 (by decide +kernel))
  · exact twistR (h.sq 57855 8 7 668 344 345 652 (by decide +kernel))
  · exact twistR (h.sq 59775 8 6 652 343 344 636 (by decide +kernel))
  · exact twistR (h.sq 47007 10 7 666 344 345 650 (by decide +kernel))
  · exact twistR (h.sq 51135 9 7 668 345 346 652 (by decide +kernel))
  · exact twistR (h.sq 50175 9 7 684 345 346 668 (by decide +kernel))
theorem Flat.twoHalves (h : Flat t) :
    ∀ a ∈ (xSide t).half, ∀ b ∈ (vSide t).half, Comm a b := by
  intro a ha b hb
  simp only [Side.half,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  · exact Comm.inv (h.sq 53214 1 9 21 652 652 21 (by decide +kernel))
  · exact Comm.inv (h.sq 40926 1 10 21 667 667 21 (by decide +kernel))
  · exact Comm.inv (h.sq 16350 1 10 21 666 666 21 (by decide +kernel))
  · exact Comm.inv (h.sq 48606 1 10 21 650 650 21 (by decide +kernel))
  · exact Comm.inv (h.sq 53181 2 9 36 652 652 36 (by decide +kernel))
  · exact Comm.inv (h.sq 40893 2 10 36 667 667 36 (by decide +kernel))
  · exact Comm.inv (h.sq 16317 2 10 36 666 666 36 (by decide +kernel))
  · exact Comm.inv (h.sq 48573 2 10 36 650 650 36 (by decide +kernel))
  · exact Comm.inv (h.sq 53055 2 9 52 652 652 52 (by decide +kernel))
  · exact Comm.inv (h.sq 40767 2 10 52 667 667 52 (by decide +kernel))
  · exact Comm.inv (h.sq 16191 2 10 52 666 666 52 (by decide +kernel))
  · exact Comm.inv (h.sq 48447 2 10 52 650 650 52 (by decide +kernel))
  · exact Comm.inv (h.sq 12223 2 8 53 652 652 53 (by decide +kernel))
  · exact Comm.inv (h.sq 8127 2 9 53 667 667 53 (by decide +kernel))
  · exact Comm.inv (h.sq 15807 2 10 53 666 666 53 (by decide +kernel))
  · exact Comm.inv (h.sq 48319 2 10 53 650 650 53 (by decide +kernel))

theorem Flat.bridges (h : Flat t) :
    Extra (xSide t) (uSide t) (vSide t) (t 313) (t 329) (t 330) := by
  constructor
  · exact (h.sq 30647 2 7 52 313 329 0 (by decide +kernel)).trans (right _)
  · exact h.sq 29631 2 7 53 329 345 52 (by decide +kernel)
  · change t 330 * ((t 666)⁻¹)⁻¹ = t 329
    rw [dual]
    exact (h.sq 14327 7 10 330 666 0 329 (by decide +kernel)).trans (left _)

theorem Flat.both (h : Flat t) (corner : Invol (t 18)) :
    Both (xSide t) (ySide t) (uSide t) (vSide t) :=
  ⟨h.di0,h.di1,h.di2,h.di3,corner,dual _,dual _,dual _,h.twoHalves⟩

#print axioms Flat.both
#print axioms Flat.bridges

end FourByFour.Strip
end FileBoardDiamonds

/- Original file CodeCover.lean -/
section FileCodeCover
/- Reduction of every possible noncanonical downward slide to the
   45 codes of the two overlapping strips and the three bridge equations. -/
namespace FourByFour.Strip
open Grp

def posCodes := [18,35,52,19,20,21,22,23,36,37,38,53,342,359,376,343,344,345,346,347,360,361,362,377,313,329,330]
def negCodes := [376,359,342,360,344,328,312,296,343,327,311,326,700,683,666,684,668,652,636,620,667,651,635,650]
def fits (g p q : Nat) : Bool :=
  1≤p && p<q && q-p≤6 && 8*g+2≤p+q && p+q≤8*g+8

theorem code_cover : (List.range 3).all (fun g => (List.range 13).all (fun p =>
    (List.range 13).all fun q => !fits g p q || decide
        (g*256+p*16+q ∈ posCodes ∨ g*256+p*16+q ∈ negCodes))) = true := by
  decide +kernel

theorem cases_code {a : Arc} (ha : Ok a) :
    a.code = 0 ∨ a.code ∈ posCodes ∨ a.code ∈ negCodes := by
  obtain ⟨g,hp,pq,hq,ha1,ha2,ha3⟩ := capacity ha
  rw [Arc.code]
  split
  · exact .inl rfl
  rename_i h
  have u := List.all_eq_true.mp code_cover a.g (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u a.p (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v a.q (List.mem_range.mpr (by omega))
  have r : fits a.g a.p a.q = true := by
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
    omega
  right
  simpa only [r,Bool.not_true,Bool.false_or,decide_eq_true_eq] using w

variable {G : Type} [Grp G] {t : Nat → G}
def homes (t : Nat → G) := joined (xSide t) (ySide t) (uSide t) (vSide t)

theorem uses_code (h : Flat t) (c : Invol (t 18)) {a : Arc} (ha : Ok a) :
    Gen 12 (homes t) (entry t a.code) := by
  have b := h.both c
  have hh := b.exports h.bridges
  unfold entry
  split
  · exact Gen.one
  rename_i hn
  rcases (cases_code ha).resolve_left hn with hp | hm
  · have ih : t a.code ∈ (xSide t).names ++ (uSide t).names ++ [t 313,t 329,t 330] :=
      List.mem_map_of_mem (f:=t) hp
    simp only [List.mem_append] at ih
    apply hh
    simp only [List.mem_append]
    exact ih.elim (fun h' => .inl (.inl (h'.elim (fun z => .inl (.inl z)) Or.inr))) Or.inr
  · have ih : (t a.code)⁻¹ ∈ (ySide t).names ++ (vSide t).names :=
      List.mem_map_of_mem (f:=fun i => (t i)⁻¹) hm
    have hi : Gen 12 (homes t) (t a.code)⁻¹ := by
      apply hh
      simp only [List.mem_append] at ih ⊢
      exact .inl (ih.elim (fun z => .inl (.inl (.inr z))) Or.inr)
    have hh' := hi.inverse b.chain
    rwa [dual] at hh'

theorem unique_rank {a b : Arc} (h : Ok a) (j : Ok b) (e : a.code=b.code) (n : a.code≠0) :
    Same a b := by
  have g := capacity h
  have g' := capacity j
  unfold Arc.code at e n
  unfold Same
  split at n
  · contradiction
  · split at e <;> split at e <;> omega

noncomputable def rep (v : Arc → G) (k : Nat) : G := by
  classical
  exact if h : ∃ a, Ok a ∧ a.code = k then v (Classical.choose h) else 1

theorem Local.rep_eq {v : Arc → G} (s : Local v) {a : Arc} (h : Ok a) :
    entry (rep v) a.code = v a := by
  rw [entry]
  split
  · rename_i hz
    apply Eq.symm
    apply s.idle h
    have hl := capacity h
    unfold Arc.code at hz
    split at hz <;> omega
  · rename_i hz
    have ha : ∃ b, Ok b ∧ b.code = a.code := ⟨a,h,rfl⟩
    have hp := Classical.choose_spec ha
    unfold rep
    rw [dite_eq_left ha]
    exact (s.ranks h hp.1 (unique_rank h hp.1 hp.2.symm hz)).symm

end FourByFour.Strip
end FileCodeCover

/- Original file Twelve.lean -/
section FileTwelve
/- Main four-vacancy group calculation. See the accompanying paper for
   the geometric meaning of the input laws and the winding conclusion. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G] {v : Arc → G} {a : Action G}

/-- The action on positions when the item of rank p is placed at rank q. -/
def rankMove (p q k : Nat) := if k=p then q else if p<k ∧ k≤q then k-1 else k

theorem single_rank (p k : Nat) : rankMove p (p+1) k = swapAt p k := by
  unfold rankMove swapAt
  repeat' first | split | omega

def Diamonds (v : Arc → G) := ∀ m i j, disjoint m i j = true →
    v (cut m i) * v (cut (slide m i) j) = v (cut m j) * v (cut (slide m j) i)

def Acts (a : Action G) (v : Arc → G) :=
  ∀ t, Ok t → ∀ k, a.act (v t) k = rankMove t.p t.q k

theorem check_ok {m i : Nat} (h : checked m i = true) : Ok (cut m i) := by
  simp only [checked,Bool.and_eq_true] at h
  exact h.1.1.2

theorem Local.flat (h : Local v) (d : Diamonds v) : Flat (rep v) := by
  intro m i j he
  have hh := d m i j he
  simp only [disjoint,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,u⟩,w⟩,_⟩,_⟩,_⟩,b⟩,c⟩,_⟩ := he
  unfold tag
  rw [h.rep_eq (check_ok u),h.rep_eq (check_ok w),h.rep_eq (check_ok b),h.rep_eq (check_ok c)]
  exact hh

def sample (m i p q c : Nat) : Bool :=
  full m && checked m i && (cut m i).p == p && (cut m i).q == q && tag m i == c
theorem Local.tag_value (h : Local v) (m i p q c : Nat) (he : sample m i p q c = true) (hn : c ≠ 0) :
    rep v c = v (cut m i) := by
  simp only [sample,Bool.and_eq_true,beq_iff_eq] at he
  have hh := h.rep_eq (check_ok he.1.1.1.2)
  unfold tag at he
  rw [he.2,entry,ite_eq_right hn] at hh
  exact hh

theorem Local.tag_action (h : Local v) (t : Acts a v) (m i p q c : Nat)
    (he : sample m i p q c = true) (hn : c ≠ 0) (k : Nat) :
    a.act (rep v c) k = rankMove p q k := by
  rw [h.tag_value m i p q c he hn]
  simp only [sample,Bool.and_eq_true,beq_iff_eq] at he
  rw [t _ (check_ok he.1.1.1.2),he.1.2,he.1.1.2]

theorem Local.indicates (h : Local v) (t : Acts a v) :
    Indicates a (xSide (rep v)) (ySide (rep v)) (uSide (rep v)) (vSide (rep v)) := by
  constructor
  · intro k
    exact (h.tag_action t 65340 2 1 2 18 (by decide +kernel) (by decide) k).trans (single_rank 1 k)
  · intro k
    exact (h.tag_action t 32573 2 2 3 35 (by decide +kernel) (by decide) k).trans (single_rank 2 k)
  · intro k
    exact (h.tag_action t 16191 2 3 4 52 (by decide +kernel) (by decide) k).trans (single_rank 3 k)
  · intro k
    exact h.tag_action t 8127 2 3 5 53 (by decide +kernel) (by decide) k
  · intro k
    exact (h.tag_action t 64575 5 5 6 342 (by decide +kernel) (by decide) k).trans (single_rank 5 k)
  · intro k
    exact (h.tag_action t 31871 5 6 7 359 (by decide +kernel) (by decide) k).trans (single_rank 6 k)
  · intro k
    exact (h.tag_action t 15615 5 7 8 376 (by decide +kernel) (by decide) k).trans (single_rank 7 k)
  · intro k
    exact h.tag_action t 7679 5 7 9 377 (by decide +kernel) (by decide) k
  · intro k
    change a.act ((rep v 666)⁻¹)⁻¹ k = _
    rw [dual]
    exact (h.tag_action t 15615 10 9 10 666 (by decide +kernel) (by decide) k).trans (single_rank 9 k)
  · intro k
    change a.act ((rep v 683)⁻¹)⁻¹ k = _
    rw [dual]
    exact (h.tag_action t 6143 9 10 11 683 (by decide +kernel) (by decide) k).trans (single_rank 10 k)
  · intro k
    change a.act ((rep v 700)⁻¹)⁻¹ k = _
    rw [dual]
    exact (h.tag_action t 4095 10 11 12 700 (by decide +kernel) (by decide) k).trans (single_rank 11 k)

/-- An arbitrary product of normalised slides and their reverses. -/
inductive Made (v : Arc → G) : G → Prop
  | empty : Made v 1
  | down {t} (h : Ok t) : Made v (v t)
  | mul {g h} : Made v g → Made v h → Made v (g*h)
  | inv {g} : Made v g → Made v g⁻¹

/-- Every such product acting trivially on the twelve ranks is trivial
    after the single corner-square relation. -/
theorem twelve_quotient (h : Local v) (hd : Diamonds v) (ht : Acts a v)
    (corner : Invol (v (cut 65340 2))) {z : G} (hz : Made v z)
    (pure : ∀ k, 1≤k → k≤12 → a.act z k=k) : z=1 := by
  have fl := h.flat hd
  have b := fl.both (by
    rw [h.tag_value 65340 2 1 2 18 (by decide +kernel) (by decide)]; exact corner)
  apply b.chain.detect (b.actions (h.indicates ht)) _ pure
  clear pure
  induction hz with
  | empty => exact Gen.one
  | down ht' =>
    rw [← h.rep_eq ht']
    exact uses_code fl b.start ht'
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ ih => exact ih.inverse b.chain

#print axioms twelve_quotient
end FourByFour.Strip
end FileTwelve
