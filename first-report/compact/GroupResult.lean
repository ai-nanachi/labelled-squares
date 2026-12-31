import StripIndex
noncomputable section

/- Original file Counting.lean -/
section FileCounting
/- Covering a nine-slot interval from below. We do not enumerate 9!
   permutations. For the successive last ranks, different final positions
   give disjoint families of group elements. -/
namespace FourByFour.Assembly
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G] {s : Nat → G} {p : Action G}
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def sweep (s : Nat → G) (k r : Nat) : Nat → G
  | 0 => 1
  | n+1 => if r<n then s (k+n)*sweep s k r n else 1

def Above (p : Action G) (k : Nat) (x : G) := ∀ i, k<i → p.act x i=i

structure Stable (s : Nat → G) (H : G → Prop) (k : Nat) : Prop where
  one : H 1
  mul : ∀ {a b}, H a → H b → H (a*b)
  lifts : ∀ i, k<i → i<k+9 → H (s i)

theorem sweep_in {H : G → Prop} {r m k : Nat} (h : Stable s H k) (hm : m≤9) :
    H (sweep s k r m) := by
  induction m with
  | zero => exact h.one
  | succ n ih =>
    rw [sweep]
    split
    · exact h.mul (h.lifts _ (by omega) (by omega)) (ih (by omega))
    · exact h.one

theorem sweep_above {r m k : Nat} (a : Adjacent p 13 s) (hm : k+m≤13) :
    Above p (k+m) (sweep s k r m) := by
  induction m with
  | zero => exact fun i _ => p.unit i
  | succ n ih =>
    intro i hi
    rw [sweep]
    split
    · have he : swapAt (k+n) i = i := by unfold swapAt; repeat' first | split | omega
      rw [p.comp,a _ (by omega) (by omega),he]
      exact ih (by omega) _ (by omega)
    · exact p.unit _

theorem sweep_last {r m k : Nat} (a : Adjacent p 13 s) (hm : k+m≤13) (hr : r<m) :
    p.act (sweep s k r m) (k+m) = k+r+1 := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [sweep]
    split
    · have he : swapAt (k+n) (k+(n+1)) = k+n := by simp [swapAt,Nat.add_assoc]
      rw [p.comp,a _ (by omega) (by omega),he]
      exact ih (by omega) (by omega)
    · rw [p.unit]; omega

def fan (s : Nat → G) (k m : Nat) (l : List G) (r : Nat) :=
  l.map (fun x => x*sweep s k r m)

theorem fan_distinct {k m : Nat} (a : Adjacent p 13 s) (hm : k+(m+1)≤13)
    {l : List G} (hd : l.Nodup) (hs : ∀ x∈l, Above p (k+m) x)
    {t : List Nat} (ht : t.Nodup) (hu : ∀ r∈t, r<m+1) :
    (t.flatMap (fan s k (m+1) l)).Nodup := by
  induction t with
  | nil => exact List.nodup_nil
  | cons r t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp ht
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih ht (fun j hj => hu j (List.mem_cons_of_mem _ hj)),?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (rc e)) hd
    · intro x hx y hy he
      obtain ⟨q,hq,hq'⟩ := List.mem_flatMap.mp hy
      obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hq'
      have h := congrArg (fun z => p.act z (k+(m+1))) he
      have hr := hu r (List.mem_cons_self ..)
      have hq1 := hu q (List.mem_cons_of_mem _ hq)
      rw [p.comp,p.comp, hs x' hx' _ (by omega), hs y' hy' _ (by omega),
          sweep_last a hm hr,sweep_last a hm hq1] at h
      have e : r=q := by omega
      exact hn (e.symm ▸ hq)

theorem lots {H : G → Prop} {k : Nat} (a : Adjacent p 13 s) (h : Stable s H k)
    (hk : k≤4) {l : List G} (hd : l.Nodup) (hl : ∀ x∈l, H x ∧ Pure p x)
    (m : Nat) (hm : m≤9) : ∃ v : List G,
       v.length=fac m*l.length ∧ v.Nodup ∧ ∀ x∈v, H x ∧ Above p (k+m) x := by
  induction m with
  | zero =>
    refine ⟨l,by simp [fac],hd,?_⟩
    intro x hx; exact ⟨(hl x hx).1,fun i _ => (hl x hx).2 i⟩
  | succ m ih =>
    obtain ⟨u,len,nd,hu⟩ := ih (by omega)
    refine ⟨(List.range (m+1)).flatMap (fan s k (m+1) u),?_,?_,?_⟩
    · have z (w : List Nat) : (w.flatMap (fan s k (m+1) u)).length = w.length*u.length := by
        induction w with
        | nil => simp
        | cons r w ih =>
          rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
          simp [fan]
      rw [z,len,List.length_range,fac,Nat.mul_assoc]
    · exact fan_distinct a (by omega) nd (fun x hx => (hu x hx).2) List.nodup_range
        (fun _ hi => List.mem_range.mp hi)
    · intro x hx
      obtain ⟨r,hr,t⟩ := List.mem_flatMap.mp hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
      refine ⟨h.mul (hu y hy).1 (sweep_in h hm),?_⟩
      intro i hi
      rw [p.comp,(hu y hy).2 i (by omega)]
      exact sweep_above a (by omega : k+(m+1)≤13) _ hi

end FourByFour.Assembly
end FileCounting

/- Original file Rails.lean -/
section FileRails
/- A strip containing a nonidentity pure element z, with the centres
   still inducing nine adjacent ranks, has exactly one extra sheet. -/
namespace FourByFour.Assembly
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
variable {G : Type} [Grp G] {s f : Nat → G} {p : Action G} {z : G} {k : Nat}

def Mem (f : Nat → G) := Reach f (alphabet 22)

structure Rail (p : Action G) (s f : Nat → G) (z : G) (k : Nat) : Prop where
  shift : k≤4
  adj : Adjacent p 13 s
  on : ∀ i, k<i → i<k+9 → Mem f (s i)
  cells : gridLaw f
  square : known f X
  marked : Mem f z
  pure : Pure p z
  nz : z≠1

namespace Rail
variable (b : Rail p s f z k)
include b

theorem stable : Stable s (Mem f) k := ⟨Reach.unit, Reach.mul, b.on⟩

theorem count {l : List G} (hd : l.Nodup) (hl : ∀ x∈l, Mem f x ∧ Pure p x) :
    l.length ≤ 2 := by
  obtain ⟨out,ho,hb⟩ := nine_bound b.cells b.square
  obtain ⟨v,hv,nd,q⟩ := lots b.adj b.stable b.shift hd hl 9 (Nat.le_refl 9)
  have le := nd.length_le_of_subset (l₂:=out) (fun {x} hx => hb x (q x hx).1)
  rw [hv,show fac 9=362880 by decide +kernel] at le
  omega

theorem kernel {x : G} (hm : Mem f x) (hx : Pure p x) : x=1 ∨ x=z := by
  by_cases h : x=1 ∨ x=z
  · exact h
  have hd : [x,z,1].Nodup := by simp [b.nz]; exact ⟨fun l => h (.inr l),fun l => h (.inl l)⟩
  have le := b.count hd (by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨hm,hx⟩
    · exact ⟨b.marked,b.pure⟩
    · exact ⟨Reach.unit,p.unit⟩)
  exact False.elim (by simp at le)

theorem invz : Invol z := by
  rcases b.kernel (Reach.mul b.marked b.marked) (b.pure.mul b.pure) with h|h
  · exact h
  · have he : z*z=z*1 := h.trans (right z).symm
    exact False.elim (b.nz (lc he))

theorem center {x : G} (hx : Mem f x) : Comm z x := by
  have hz : Mem f (conjug x z) :=
    Reach.mul (Reach.mul (Reach.inv hx) b.marked) hx
  have eq := b.kernel hz (b.pure.shift x)
  have hub : x*conjug x z=z*x := by rw [conjug,← assoc,← assoc,rinv,left]
  rcases eq with h|h
  · rw [h,right] at hub
    have he : 1*x=z*x := (left x).trans hub
    exact False.elim (b.nz (rc he).symm)
  · rw [h] at hub; exact hub.symm

/-- The very same count proves generation. If a closed predicate contains
the chosen adjacent lifts and z then it contains the entire rail. -/
theorem saturate {H : G → Prop} (h : Stable s H k) (hz : H z)
    {x : G} (hx : Mem f x) : H x := by
  let P := fun y => H y ∧ Mem f y
  have g : Stable s P k :=
    ⟨⟨h.one,Reach.unit⟩,fun ha hb => ⟨h.mul ha.1 hb.1,Reach.mul ha.2 hb.2⟩,
      fun i a c => ⟨h.lifts i a c,b.on i a c⟩⟩
  have hd : [z,1].Nodup := by simp [b.nz]
  have hl : ∀ x ∈ [z,1], P x ∧ Pure p x := by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact ⟨⟨hz,b.marked⟩,b.pure⟩
    · exact ⟨g.one,p.unit⟩
  obtain ⟨v,hv,nd,q⟩ := lots b.adj g b.shift hd hl 9 (Nat.le_refl _)
  obtain ⟨out,ho,hb⟩ := nine_bound b.cells b.square
  by_cases hp : x∈v
  · exact (q x hp).1.1
  · have hs : (x::v).Nodup := List.nodup_cons.mpr ⟨hp,nd⟩
    have le := hs.length_le_of_subset (l₂:=out) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hb _ hx
      · exact hb _ (q y hy).1.2)
    rw [List.length_cons,hv,show fac 9*[z,1].length=725760 by rfl] at le
    omega

end Rail
#print axioms Rail.kernel
#print axioms Rail.saturate
end FourByFour.Assembly
end FileRails

/- Original file Lifts.lean -/
section FileLifts
/- The stabilizer lifts are established in the original group. In particular
   they do not rely on a commutation first proved modulo a corner square. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G] {t : Nat → G}

theorem Flat.endpoints (h : Flat t) :
    ∀ g ∈ (xSide t).outer, ∀ d ∈ (vSide t).outer, Comm g d := by
  intro g hg
  apply h.di3.outside h.di2
  intro d hd
  exact (h.di0.outside h.di1 (fun u hu => (h.twoHalves _ hu d hd).flip) _ hg).flip

/-- Choices of adjacent lifts in the group *before* dividing by the square. -/
def simple (t : Nat → G) (i : Nat) := match i with
  | 1 => t 18
  | 2 => t 35
  | 3 => t 52
  | 4 => (t 52)⁻¹ * t 53
  | 5 => t 342
  | 6 => t 359
  | 7 => t 376
  | 8 => (t 376)⁻¹ * t 377
  | 9 => t 666
  | 10 => t 683
  | 11 => t 700
  | _ => 1

theorem Flat.commutes (h : Flat t) {i : Nat} (hi : 3≤i) (he : i<12) : Comm (t 18) (simple t i) := by
  have a : (xSide t).a ∈ (xSide t).trio := by simp [Side.trio]
  have hr := h.di0.cross h.di1 _ a
  have hf := h.endpoints (xSide t).a (by simp [Side.outer])
  have : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.di0.ca h.di1).flip
  · exact (h.di0.da h.di1).flip
  · have hc := hr (ySide t).c (by simp [Side.trio])
    change Comm (t 18) ((t 342)⁻¹) at hc
    simpa only [dual,simple] using hc.inv
  · have hc := hr (ySide t).b (by simp [Side.trio])
    change Comm (t 18) ((t 359)⁻¹) at hc
    simpa only [dual,simple] using hc.inv
  · have hc := hr (ySide t).a (by simp [Side.trio])
    change Comm (t 18) ((t 376)⁻¹) at hc
    simpa only [dual,simple] using hc.inv
  · change Comm (xSide t).a (uSide t).d
    rw [h.di2.middle h.di3]
    exact hf _ (by simp [Side.outer])
  · have hc := hf (vSide t).c (by simp [Side.outer])
    change Comm (t 18) ((t 666)⁻¹) at hc
    simpa only [dual,simple] using hc.inv
  · have hc := hf (vSide t).b (by simp [Side.outer])
    change Comm (t 18) ((t 683)⁻¹) at hc
    simpa only [dual,simple] using hc.inv
  · have hc := hf (vSide t).a (by simp [Side.outer])
    change Comm (t 18) ((t 700)⁻¹) at hc
    simpa only [dual,simple] using hc.inv

theorem swap_inverse {a : Action G} {x : G} {i : Nat}
    (h : ∀ k, a.act x k = swapAt i k) (k : Nat) : a.act x⁻¹ k = swapAt i k := by
  have hh := a.redo x k
  rw [h] at hh
  exact (swap_swap i _).symm.trans (congrArg (swapAt i) hh)

theorem Indicates.lifts {a : Action G}
    (h : Indicates a (xSide t) (ySide t) (uSide t) (vSide t)) : Adjacent a 12 (simple t) := by
  intro i hi hj k
  have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.a1 k
  · exact h.a2 k
  · exact h.a3 k
  · change a.act ((xSide t).c⁻¹ * (xSide t).p) k = _
    rw [a.comp,swap_inverse h.a3,h.a35]
    unfold swapAt jump2; repeat' first | split | omega
  · exact h.a5 k
  · exact h.a6 k
  · exact h.a7 k
  · change a.act ((uSide t).c⁻¹ * (uSide t).p) k = _
    rw [a.comp,swap_inverse h.a7,h.a79]
    unfold swapAt jump2; repeat' first | split | omega
  · have h' := h.a9 k
    change a.act (((t 666)⁻¹)⁻¹) k = _ at h'
    rw [dual] at h'; exact h'
  · have h' := h.a10 k
    change a.act (((t 683)⁻¹)⁻¹) k = _ at h'
    rw [dual] at h'; exact h'
  · have h' := h.a11 k
    change a.act (((t 700)⁻¹)⁻¹) k = _ at h'
    rw [dual] at h'; exact h'

namespace BoardGroup
variable (b : BoardGroup G)

noncomputable def step := simple (rep b.v)
theorem adjacent : Adjacent b.pos 12 b.step := (b.loc.indicates b.tracks).lifts
theorem commutes {i : Nat} (hi : 3≤i) (he : i<12) : Comm b.corner (b.step i) := by
  unfold corner
  rw [← b.loc.tag_value 65340 2 1 2 18 (by decide +kernel) (by decide)]
  exact (b.loc.flat b.dis).commutes hi he

theorem fixes_other {g : G} {k : Nat} (hk : k=0 ∨ 12<k) : b.pos.act g k = k := by
  induction b.generates g with
  | empty => exact b.pos.unit k
  | down hv =>
    have hh := capacity hv
    rw [b.tracks _ hv]
    unfold rankMove
    repeat' first | split | omega
  | mul _ _ i j => rw [b.pos.comp,i,j]
  | @inv y _ ih =>
    have e := b.pos.undo y k
    rw [ih] at e
    exact e

theorem within (g : G) {k : Nat} (hl : 1≤k) (hu : k≤12) :
    1 ≤ b.pos.act g k ∧ b.pos.act g k ≤ 12 := by
  by_cases out : b.pos.act g k=0 ∨ 12 < b.pos.act g k
  · have e := b.fixes_other (g:=g⁻¹) out
    rw [b.pos.undo] at e
    omega
  · omega

end BoardGroup
end FourByFour.Strip
end FileLifts

/- Original file Stabilizer.lean -/
section FileStabilizer
/- Sorting the ten spectators without touching the two distinguished ranks. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

theorem same_act {a : Action G} {x y : G} (h : ∀ i, a.act x i = a.act y i) :
    Pure a (x*y⁻¹) := fun i => by rw [a.comp,h,a.undo]

namespace BoardGroup
variable (b : BoardGroup G)
noncomputable def climb (k : Nat) : Nat → G
  | 0 => 1
  | n+1 => if k ≤ n then climb k n * b.step n else 1

theorem climb_put {k n : Nat} (l : 1≤k) (le : k≤n) (hi : n≤12) :
    b.pos.act (b.climb k n) k = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n+1
    · subst k; rw [climb,ite_eq_right (by omega : ¬n+1≤n),b.pos.unit]
    rw [climb,ite_eq_left (by omega : k≤n),b.pos.comp,ih (by omega) (by omega),
      b.adjacent _ (by omega) (by omega)]
    simp [swapAt]

theorem climb_keep {i k n : Nat} (l : 1≤k) (hi : n≤12) (out : i<k ∨ n<i) :
    b.pos.act (b.climb k n) i = i := by
  induction n with
  | zero => exact b.pos.unit i
  | succ n ih =>
    rw [climb]
    split
    · rw [b.pos.comp,ih (by omega) (by omega), b.adjacent _ (by omega) (by omega)]
      unfold swapAt; repeat' first | split | omega
    · exact b.pos.unit i

theorem climb_far {k n : Nat} (l : 3≤k) (hi : n≤12) :
    Comm b.corner (b.climb k n) := by
  have e : Comm b.corner 1 := by unfold Comm; rw [left,right]
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [climb]
    split
    · exact (ih (by omega)).pair (b.commutes (by omega) (by omega))
    · exact e

theorem pair_lift {i j : Nat} (lo : 1≤i) (lt : i<j) (hi : j≤12) :
    ∃ g, b.pos.act g 1=i ∧ b.pos.act g 2=j := by
  refine ⟨b.climb 2 j * b.climb 1 i,?_,?_⟩
  · rw [b.pos.comp,b.climb_keep (by omega) hi (by omega),b.climb_put (by omega) lo (by omega)]
  · rw [b.pos.comp,b.climb_put (by omega) (by omega) hi,b.climb_keep (by omega) (by omega) (by omega)]

theorem spectators (n : Nat) (hn : n≤12) (g : G)
    (a : b.pos.act g 1=1) (d : b.pos.act g 2=2)
    (out : ∀ i, n<i → b.pos.act g i=i) :
    ∃ z, Comm b.corner z ∧ ∀ i, b.pos.act g i=b.pos.act z i := by
  induction n generalizing g with
  | zero =>
    refine ⟨1,by unfold Comm; rw [left,right],?_⟩
    intro i
    rw [b.pos.unit]
    by_cases h : i=0
    · exact b.fixes_other (.inl h)
    · exact out _ (by omega)
  | succ n ih =>
    by_cases small : n<2
    · apply ih (by omega) g a d
      intro i hi
      by_cases h : n+1<i
      · exact out i h
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl <;> assumption
    let k := b.pos.act g (n+1)
    have kl : 3≤k := by
      have h0 := (b.within g (by omega : 1≤n+1) hn).1
      have h1 : k ≠ 1 := fun e => absurd (b.pos.inj g (e.trans a.symm)) (by omega)
      have h2 : k ≠ 2 := fun e => absurd (b.pos.inj g (e.trans d.symm)) (by omega)
      unfold k at *
      omega
    have kh : k≤n+1 := by
      by_cases h : n+1<k
      · have eq : b.pos.act g k = b.pos.act g (n+1) := out k h
        have := b.pos.inj g eq
        omega
      · omega
    let r := b.climb k (n+1)
    have fixed : ∀ i, n<i → b.pos.act (g*r) i = i := by
      intro i hi
      rw [b.pos.comp]
      by_cases eq : i=n+1
      · subst i; exact b.climb_put (by omega) kh hn
      · rw [out i (by omega)]; exact b.climb_keep (by omega) hn (by omega)
    obtain ⟨z,hz,same⟩ := ih (by omega) (g*r)
      (by rw [b.pos.comp,a]; exact b.climb_keep (by omega) hn (by omega))
      (by rw [b.pos.comp,d]; exact b.climb_keep (by omega) hn (by omega)) fixed
    refine ⟨z*r⁻¹,hz.pair (b.climb_far kl hn).inv,?_⟩
    intro i
    rw [b.pos.comp,← same i,b.pos.comp,b.pos.undo]

theorem stabilize (g : G)
    (a : (b.pos.act g 1=1 ∧ b.pos.act g 2=2) ∨ (b.pos.act g 1=2 ∧ b.pos.act g 2=1)) :
    ∃ z, Comm b.corner z ∧ ∀ i, b.pos.act g i=b.pos.act z i := by
  have lift (u : G) (h : b.pos.act u 1=1) (j : b.pos.act u 2=2) :=
    b.spectators 12 (by decide) u h j (fun _ hi => b.fixes_other (.inr hi))
  rcases a with ⟨a,d⟩ | ⟨a,d⟩
  · exact lift g a d
  · obtain ⟨z, h, eq⟩ := lift (b.corner*g)
      (by rw [b.pos.comp,b.corner_perm]; exact d)
      (by rw [b.pos.comp,b.corner_perm]; exact a)
    have co : Comm b.corner b.corner := rfl
    refine ⟨b.corner⁻¹*z,co.inv.pair h,?_⟩
    intro i
    rw [b.pos.comp,← eq,← b.pos.comp,← assoc,linv,left]

end BoardGroup
end FourByFour.Strip
end FileStabilizer

/- Original file JoinThirteen.lean -/
section FileJoinThirteen
/- Gluing two rank intervals inside the group where the first corner
   square has already been imposed. The common pure element is separated
   from the two corner squares by the sign character of the paper. -/
namespace FourByFour.Assembly
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
open FourByFour.Strip.Normal
variable {G : Type} [Grp G] {s f u : Nat → G} {p : Action G} {z : G} {k : Nat}

theorem far_swaps {i j : Nat} (h : i+1<j) (l : Nat) :
    swapAt j (swapAt i l) = swapAt i (swapAt j l) := by
  unfold swapAt
  repeat' first | split | omega

theorem braid_swaps (i l : Nat) :
    swapAt i (swapAt (i+1) (swapAt i l)) = swapAt (i+1) (swapAt i (swapAt (i+1) l)) := by
  have ne : i ≠ i+1+1 := by omega
  by_cases a : l=i
  · subst l; simp [swapAt,ne,Ne.symm ne]
  by_cases b : l=i+1
  · subst l; simp [swapAt,ne,Ne.symm ne]
  by_cases c : l=i+1+1
  · subst l; simp [swapAt,ne,Ne.symm ne]
  simp [swapAt,a,b,c]

namespace Rail
variable (r : Rail p s f z k)
include r

theorem agree {x y : G} (hx : Mem f x) (hy : Mem f y) (eq : ∀ m, p.act x m=p.act y m) :
    π z x=π z y := by
  have e : π z (x*y⁻¹)=1 := by
    rcases r.kernel (Reach.mul hx (Reach.inv hy)) (same_act eq) with t|t
    · rw [t]; rfl
    · rw [t,kill]
  apply rc (a:=(π z y)⁻¹)
  rw [rinv]
  exact e

theorem squareRank {i : Nat} (a : k<i) (b : i<k+9) : Invol (π z (s i)) := by
  have := r.shift
  apply r.agree (Reach.mul (r.on _ a b) (r.on _ a b)) (Reach.unit (f:=f) (A:=alphabet 22))
  intro j
  rw [p.comp,p.unit,r.adj _ (by omega) (by omega),r.adj _ (by omega) (by omega),swap_swap]

theorem braidRank {i : Nat} (a : k<i) (b : i+1<k+9) :
    Braid (π z (s i)) (π z (s (i+1))) := by
  have := r.shift
  have x := r.on i a (by omega)
  have y := r.on (i+1) (by omega) b
  apply r.agree (Reach.mul (Reach.mul x y) x) (Reach.mul (Reach.mul y x) y)
  intro j
  simp only [p.comp,r.adj i (by omega) (by omega), r.adj (i+1) (by omega) (by omega)]
  exact braid_swaps i j

theorem farRank {i j : Nat} (a : k<i) (d : i+1<j) (b : j<k+9) :
    Comm (π z (s i)) (π z (s j)) := by
  have := r.shift
  have x := r.on i a (by omega)
  have y := r.on j (by omega) b
  apply r.agree (Reach.mul x y) (Reach.mul y x)
  intro m
  simp only [p.comp,r.adj i (by omega) (by omega), r.adj j (by omega) (by omega)]
  exact far_swaps d m

end Rail

inductive Joined (f u : Nat → G) : G → Prop
  | first {x} : Mem f x → Joined f u x
  | second {x} : Mem u x → Joined f u x
  | mul {x y : G} : Joined f u x → Joined f u y → Joined f u (x*y)
  | inv {x : G} : Joined f u x → Joined f u x⁻¹

structure Patch (p : Action G) (s f u : Nat → G) (z : G) : Prop where
  upper : Rail p s f z 0
  lowCells : gridLaw u
  lowLifts : ∀ i, 4<i → i<13 → Mem u (s i)
  lowZ : Mem u z
  inside : Mem f (read u X)
  fixed : Pure p (read u X)
  separate : read u X ≠ z
  ends : ∀ i j, 1≤i → i≤4 → 9≤j → j<13 → Comm (s i) (s j*s 7)
  all : ∀ x, Joined f u x

namespace Patch
variable (d : Patch p s f u z)
include d
theorem lower : Rail p s u z 4 := by
  have t := (d.upper.kernel d.inside d.fixed).resolve_right d.separate
  exact ⟨by decide,d.upper.adj,d.lowLifts,d.lowCells,t,d.lowZ,d.upper.pure,d.upper.nz⟩

theorem chain : Chain 13 (π z ∘ s) := by
  constructor
  · intro i hi hj
    by_cases h : i≤8
    · exact d.upper.squareRank (by omega) (by omega)
    · exact d.lower.squareRank (by omega) (by omega)
  · intro i hi hj
    by_cases h : i+1≤8
    · exact d.upper.braidRank (by omega) (by omega)
    · exact d.lower.braidRank (by omega) (by omega)
  · intro i j lo gap hi
    by_cases h : j≤8
    · exact d.upper.farRank (by omega) gap (by omega)
    by_cases g : 5≤i
    · exact d.lower.farRank (by omega) gap (by omega)
    apply Comm.remove (c:=π z (s 7))
    · exact congrArg (π z) (d.ends i j lo (by omega) (by omega) hi)
    · exact d.upper.farRank (i:=i) (j:=7) (by omega) (by omega) (by omega)

theorem central (x : G) : Comm z x := by
  induction d.all x with
  | first h => exact d.upper.center h
  | second h => exact d.lower.center h
  | mul _ _ i j => exact i.pair j
  | inv _ i => exact i.inv

theorem exhaust (x : G) : Gen 13 (π z ∘ s) (π z x) := by
  let h := fun y => Gen 13 (π z ∘ s) (π z y)
  have a (k : Nat) (hk : k≤4) : Stable s h k := by
    refine ⟨Gen.one,fun m n => m.mul n,?_⟩
    intro i hi hj
    exact Gen.single (g:=π z ∘ s) (i:=i) (by omega) (by omega)
  have t : h z := by unfold h; rw [kill]; exact Gen.one
  induction d.all x with
  | first k => exact d.upper.saturate (a 0 (by decide)) t k
  | second k => exact d.lower.saturate (a 4 (by decide)) t k
  | mul _ _ i j => exact i.mul j
  | inv _ i => exact i.inverse d.chain

theorem central_normal {x : G} (hx : Normal z x) : x=1 ∨ x=z := by
  induction hx with
  | one => exact .inl rfl
  | gen a =>
    right
    rw [conjug,assoc,show z*a=a*z from d.central a,← assoc,linv,left]
  | mul _ _ i j =>
    have u : z*z=1 := d.upper.invz
    rcases i with i|i <;> rcases j with j|j <;> rw [i,j] <;> simp [left,right,u]
  | inv _ i =>
    rcases i with i|i
    · rw [i]; exact .inl (inv_unique (left 1))
    · rw [i]; exact .inr (inv_unique d.upper.invz)

theorem exactly_two {x : G} : Pure p x ↔ x=1 ∨ x=z := by
  constructor
  · intro h
    have a : Adjacent (quotientAct p d.upper.pure) 13 (π z ∘ s) := d.upper.adj
    have hh := d.chain.detect a (d.exhaust x) (fun i _ _ => h i)
    exact d.central_normal (Normal.get hh)
  · rintro (rfl|rfl)
    · exact p.unit
    · exact d.upper.pure

end Patch
#print axioms Patch.exactly_two
end FourByFour.Assembly
end FileJoinThirteen

/- Original file Integral.lean -/
section FileIntegral
/- Elementary integral coordinates. This is an abstract freeness lemma,
   also ruling out an unseen torsion class. -/
namespace FourByFour.Strip
open Grp

variable {H : Type} [Grp H]
def npow (x : H) : Nat → H
  | 0 => 1
  | n+1 => npow x n * x

def power (x : H) : Int → H
  | .ofNat n => npow x n
  | .negSucc n => npow x⁻¹ (n+1)

theorem add_step (x : H) (k : Int) : power x (k+1) = power x k * x := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by decide]
      change (1:H) = 1*x⁻¹*x
      rw [left,linv]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      change npow x⁻¹ (n+1) = npow x⁻¹ (n+1)*x⁻¹*x
      rw [assoc,linv,right]

theorem sub_step (x : H) (k : Int) : power x (k-1) = power x k * x⁻¹ := by
  apply rc (a:=x)
  rw [← add_step,Int.sub_add_cancel,assoc,linv,right]

theorem powers (x : H) (k m : Int) : power x (k+m) = power x k * power x m := by
  cases m with
  | ofNat n =>
    induction n with
    | zero => change power x (k+0)=power x k * 1; rw [right, Int.add_zero]
    | succ n ih =>
      rw [show k+Int.ofNat (n+1) = k+Int.ofNat n+1 by exact (Int.add_assoc k (↑n) 1).symm,add_step,ih,assoc]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      rw [show k+Int.negSucc 0=k-1 by omega,sub_step]
      change power x k*x⁻¹ = power x k*(1*x⁻¹)
      rw [left]
    | succ n ih =>
      rw [show k+Int.negSucc (n+1) = k+Int.negSucc n-1 by omega,sub_step,ih,assoc]
      rfl

variable {P : Type} [DecidableEq P]

def delta (p q : P) : Int := if p=q then 1 else 0

inductive Span (c : P → H) : H → Prop
  | one : Span c 1
  | base (i : P) : Span c (c i)
  | mul {x y : H} : Span c x → Span c y → Span c (x*y)
  | inv {x : H} : Span c x → Span c x⁻¹

structure IntegralBasis (c : P → H) (w : H → P → Int) : Prop where
  comm : ∀ x y : H, Comm x y
  add : ∀ x y i, w (x*y) i = w x i + w y i
  unit : ∀ i j, w (c i) j = delta i j
  generated : ∀ h, Span c h

def build (c : P → H) (f : P → Int) : List P → H
  | [] => 1
  | i::t => power (c i) (f i) * build c f t

namespace IntegralBasis
variable {c : P → H} {w : H → P → Int}

omit [DecidableEq P] in
theorem vec_mul (co : ∀ a b : H, Comm a b) (f g : P → Int) (l : List P) :
    build c (fun i => f i + g i) l = build c f l * build c g l := by
  induction l with
  | nil => rw [build,build,build,left]
  | cons i l ih =>
    simp only [build,powers,ih]
    rw [assoc, ← assoc (power _ (g _)),show power (c i) (g i)*build c f l = _ from
      co (power (c i) (g i)) (build c f l)]
    simp only [assoc]

omit [DecidableEq P] in
theorem zeros (l : List P) : build c (fun _ => 0) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [build,ih,right]
    rfl

theorem singleton (i : P) (l : List P) (h : l.Nodup) :
    build c (delta i) l = if i ∈ l then c i else 1 := by
  induction l with
  | nil => simp [build]
  | cons j t ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [build,ih hd]
    by_cases eq : i=j
    · subst j
      simp only [delta,ite_true,ite_eq_right hn,List.mem_cons,true_or]
      change (1*c i)*1=c i
      rw [right,left]
    · simp only [delta,List.mem_cons,eq,false_or]
      exact left _

variable (b : IntegralBasis c w)
include b

theorem zero (i : P) : w 1 i=0 := by
  have h := b.add 1 1 i
  rw [left] at h
  omega
theorem nega (x : H) (i : P) : w x⁻¹ i = -w x i := by
  have h := b.add x x⁻¹ i
  rw [rinv,b.zero] at h
  omega

theorem recover (l : List P) (hd : l.Nodup) (hall : ∀ i, i ∈ l) (x : H) :
    build c (w x) l = x := by
  induction b.generated x with
  | one => rw [show w 1=(fun _ => 0) from funext b.zero,zeros]
  | base i => rw [show w (c i)=delta i from funext (b.unit i),singleton i l hd,ite_eq_left (hall i)]
  | @mul x y _ _ ix iy =>
    rw [show w (x*y) = (fun i => w x i+w y i) from funext (b.add x y),vec_mul b.comm,ix,iy]
  | @inv x _ ix =>
    apply lc (a:=x)
    rw [rinv]
    calc
      x * build c (w x⁻¹) l = build c (w x) l * build c (w x⁻¹) l := by rw [ix]
      _ = _ := by
        rw [← vec_mul b.comm,show (fun i => w x i + w x⁻¹ i)=(fun _ => 0) from
          funext fun i => by have := b.nega x i; omega,zeros]

theorem power_col (i j : P) (k : Int) :
    w (power (c i) k) j = if i=j then k else 0 := by
  have hp (x : H) (n : Nat) : w (npow x n) j = (n : Int)*w x j := by
    induction n with
    | zero => simp [npow,b.zero]
    | succ n ih => rw [npow,b.add,ih]; simp [Int.add_mul]
  cases k with
  | ofNat n =>
    rw [power,hp,b.unit,delta]; split <;> simp
  | negSucc n =>
    rw [power,hp,b.nega,b.unit,delta]
    split <;> simp [Int.negSucc_eq]

theorem read_back (l : List P) (hd : l.Nodup) (f : P → Int) (i : P) :
    w (build c f l) i = if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp [build,b.zero]
  | cons j t ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp hd
    rw [build,b.add,b.power_col,ih hh]
    by_cases eq : i=j
    · subst j; simp [hn]
    · simp [eq,Ne.symm eq]

theorem unique (l : List P) (hd : l.Nodup) (hall : ∀ i, i∈l) (f : P → Int) :
    ∃ x, w x = f ∧ ∀ y, w y = f → y=x := by
  refine ⟨build c f l,funext fun i => (b.read_back l hd f i).trans (ite_eq_left (hall i)),?_⟩
  intro y hy
  rw [← hy]
  exact (b.recover l hd hall y).symm

end IntegralBasis
end FourByFour.Strip
end FileIntegral

/- Original file SixtySix.lean -/
section FileSixtySix
/- The 66 winding coordinates. The target H need only be an abelian
   quotient of the pure group on which the stated winding map is defined. -/
namespace FourByFour.Strip
open Grp

structure Pair where
  i : Nat
  j : Nat
  lo : 1≤i
  lt : i<j
  hi : j≤12
  deriving DecidableEq

def goodPair (p : Nat × Nat) : Option Pair :=
  if h : 1≤p.1 ∧ p.1<p.2 ∧ p.2≤12 then some ⟨p.1,p.2,h.1,h.2.1,h.2.2⟩ else none
def allPairs : List Pair :=
  ((List.range 13).flatMap (fun i => (List.range 13).map (fun j => (i,j)))).filterMap goodPair

theorem nPairs : allPairs.length = 66 := by decide +kernel
theorem distinctPairs : allPairs.Nodup := by decide +kernel
theorem memPairs (p : Pair) : p ∈ allPairs := by
  apply List.mem_filterMap.mpr
  refine ⟨(p.i,p.j),List.mem_flatMap.mpr ⟨p.i,?_,List.mem_map.mpr ⟨p.j,?_,rfl⟩⟩,?_⟩
  · have := p.hi; have := p.lt; apply List.mem_range.mpr; omega
  · exact List.mem_range.mpr (Nat.lt_succ_of_le p.hi)
  · rw [goodPair,dite_eq_left (show 1≤p.i ∧ p.i<p.j ∧ p.j≤12 from ⟨p.lo,p.lt,p.hi⟩)]

variable {G H : Type} [Grp G] [Grp H]

/-- The inputs from abelianization and elementary winding. The calibration
   is for the corner double, based along an arbitrary approach. -/
structure Reading (b : BoardGroup G) (H : Type) [Grp H] where
  take : G → H
  wind : H → Pair → Int
  ab : ∀ x y : H, Comm x y
  onto : ∀ z : H, ∃ g, Pure b.pos g ∧ take g=z
  combine : ∀ g h, Pure b.pos g → Pure b.pos h → take (g*h)=take g * take h
  add : ∀ x y i, wind (x*y) i = wind x i + wind y i
  calibration : ∀ g (p : Pair), b.pos.act g 1 = p.i → b.pos.act g 2 = p.j →
    ∀ k, wind (take (conjug g b.loop)) k = delta p k

namespace Reading
variable {b : BoardGroup G} (r : Reading b H)
theorem unit : r.take 1 = 1 := by
  have h := r.combine 1 1 b.pos.unit b.pos.unit
  rw [left] at h
  apply lc (a:=r.take 1)
  exact h.symm.trans (right _).symm

theorem inverse {x : G} (h : Pure b.pos x) : r.take x⁻¹ = (r.take x)⁻¹ := by
  apply Eq.symm
  apply inv_unique
  rw [← r.combine x _ h h.inv,rinv,r.unit]

theorem conj_pure {g t : G} (p : Pure b.pos g) (u : Pure b.pos t) :
    r.take (conjug g t) = r.take t := by
  rw [conjug,r.combine _ _ (p.inv.mul u) p,r.combine _ _ p.inv u, r.inverse p]
  rw [show (r.take g)⁻¹*r.take t = r.take t*(r.take g)⁻¹ from r.ab _ _,assoc,linv,right]

theorem agree {x y : G} (a : ∀ i, b.pos.act x i=b.pos.act y i) :
    r.take (conjug x b.loop) = r.take (conjug y b.loop) := by
  have p : Pure b.pos (y⁻¹*x) := fun i => by rw [b.pos.comp,a,b.pos.redo]
  have h := r.conj_pure p (b.pure_loop.shift y)
  rwa [conjug_conjug,← assoc,rinv,left] at h

theorem unordered {x y : G}
    (a : (b.pos.act x 1=b.pos.act y 1 ∧ b.pos.act x 2=b.pos.act y 2) ∨
         (b.pos.act x 1=b.pos.act y 2 ∧ b.pos.act x 2=b.pos.act y 1)) :
    r.take (conjug x b.loop) = r.take (conjug y b.loop) := by
  have he : (b.pos.act (x*y⁻¹) 1=1 ∧ b.pos.act (x*y⁻¹) 2=2) ∨
      (b.pos.act (x*y⁻¹) 1=2 ∧ b.pos.act (x*y⁻¹) 2=1) := by
    rcases a with ⟨l,h⟩|⟨l,h⟩
    · left; rw [b.pos.comp,b.pos.comp,l,h,b.pos.undo,b.pos.undo]; exact ⟨rfl,rfl⟩
    · right; rw [b.pos.comp,b.pos.comp,l,h,b.pos.undo,b.pos.undo]; exact ⟨rfl,rfl⟩
  obtain ⟨z,hz,ha⟩ := b.stabilize _ he
  have heq : ∀ i, b.pos.act x i=b.pos.act (z*y) i := by
    intro i
    rw [b.pos.comp,← ha,← b.pos.comp,assoc,linv,right]
  have h : b.loop * z = z*b.loop := hz.leftPair hz
  have hfix : conjug z b.loop = b.loop := by
    rw [conjug,assoc,h,← assoc,linv,left]
  rw [r.agree heq,← conjug_conjug,hfix]

noncomputable def pickPair (b : BoardGroup G) (p : Pair) :=
  Classical.choose (b.pair_lift p.lo p.lt p.hi)
noncomputable def basis (p : Pair) := r.take (conjug (pickPair b p) b.loop)

theorem placed (p : Pair) :
    b.pos.act (pickPair b p) 1=p.i ∧ b.pos.act (pickPair b p) 2=p.j :=
  Classical.choose_spec (b.pair_lift p.lo p.lt p.hi)

theorem column (p j : Pair) : r.wind (r.basis p) j = delta p j :=
  r.calibration _ p (placed p).1 (placed p).2 j

theorem corner_span (x : G) : Span r.basis (r.take (conjug x b.loop)) := by
  obtain ⟨al,ah⟩ := b.within x (by decide : 1≤1) (by decide)
  obtain ⟨bl,bh⟩ := b.within x (by decide : 1≤2) (by decide)
  have h : b.pos.act x 1 ≠ b.pos.act x 2 := fun e => absurd (b.pos.inj x e) (by decide)
  rcases Nat.lt_or_gt_of_ne h with lt|gt
  · let p : Pair := ⟨_,_,al,lt,bh⟩
    have hp := placed (b:=b) p
    rw [r.unordered (y:=pickPair b p) (.inl ⟨hp.1.symm,hp.2.symm⟩)]
    exact Span.base p
  · let p : Pair := ⟨_,_,bl,gt,ah⟩
    have hp := placed (b:=b) p
    rw [r.unordered (y:=pickPair b p) (.inr ⟨hp.2.symm,hp.1.symm⟩)]
    exact Span.base p

theorem spanning (z : H) : Span r.basis z := by
  obtain ⟨g,p,rfl⟩ := r.onto z
  have h := b.normal_iff.mpr p
  clear p
  induction h with
  | one => rw [r.unit]; exact .one
  | gen x => exact r.corner_span x
  | mul h k i j => rw [r.combine _ _ (b.normal_iff.mp h) (b.normal_iff.mp k)]; exact i.mul j
  | inv h i => rw [r.inverse (b.normal_iff.mp h)]; exact i.inv

theorem integral : IntegralBasis r.basis r.wind := ⟨r.ab,r.add,r.column,r.spanning⟩
theorem twelve (f : Pair → Int) : ∃ x, r.wind x = f ∧ ∀ y, r.wind y = f → y=x :=
  r.integral.unique allPairs distinctPairs memPairs f

#print axioms twelve
end Reading
end FourByFour.Strip
end FileSixtySix

/- Original file SortThirteen.lean -/
section FileSortThirteen
/- Spectator sorting for thirteen tiles uses commutation with the
   double exchange, which is weaker than commutation with the exchange. -/
namespace FourByFour.Assembly
open FourByFour.Strip FourByFour.Strip.Grp
variable {G : Type} [Grp G]

structure Action13 (G : Type) [Grp G] where
  pos : Action G
  step : Nat → G
  corner : G
  corner_perm : ∀ i, pos.act corner i = swapAt 1 i
  adjacent : Adjacent pos 13 step
  outside : ∀ g i, i=0 ∨ 13<i → pos.act g i = i
  spectator : ∀ i, 3≤i → i<13 → Comm (corner*corner) (step i)

namespace Action13
variable (b : Action13 G)
def loop := b.corner*b.corner

theorem commutes {i : Nat} (hi : 3≤i) (hj : i<13) : Comm b.loop (b.step i) :=
  b.spectator i hi hj

theorem fixes_other {g : G} {i : Nat} (h : i=0 ∨ 13<i) : b.pos.act g i=i :=
  b.outside g i h

theorem pure_loop : Pure b.pos b.loop := fun i => by
  rw [loop,b.pos.comp,b.corner_perm,b.corner_perm,swap_swap]

theorem within (g : G) {k : Nat} (hl : 1≤k) (hu : k≤13) :
    1 ≤ b.pos.act g k ∧ b.pos.act g k ≤ 13 := by
  by_cases out : b.pos.act g k=0 ∨ 13 < b.pos.act g k
  · have e := b.fixes_other (g:=g⁻¹) out
    rw [b.pos.undo] at e
    omega
  · omega


noncomputable def climb (k : Nat) : Nat → G
  | 0 => 1
  | n+1 => if k ≤ n then climb k n * b.step n else 1

theorem climb_put {k n : Nat} (l : 1≤k) (le : k≤n) (hi : n≤13) :
    b.pos.act (b.climb k n) k = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n+1
    · subst k; rw [climb,ite_eq_right (by omega : ¬n+1≤n),b.pos.unit]
    rw [climb,ite_eq_left (by omega : k≤n),b.pos.comp,ih (by omega) (by omega),
      b.adjacent _ (by omega) (by omega)]
    simp [swapAt]

theorem climb_keep {i k n : Nat} (l : 1≤k) (hi : n≤13) (out : i<k ∨ n<i) :
    b.pos.act (b.climb k n) i = i := by
  induction n with
  | zero => exact b.pos.unit i
  | succ n ih =>
    rw [climb]
    split
    · rw [b.pos.comp,ih (by omega) (by omega), b.adjacent _ (by omega) (by omega)]
      unfold swapAt; repeat' first | split | omega
    · exact b.pos.unit i

theorem climb_far {k n : Nat} (l : 3≤k) (hi : n≤13) :
    Comm b.loop (b.climb k n) := by
  have e : Comm b.loop 1 := by unfold Comm; rw [left,right]
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [climb]
    split
    · exact (ih (by omega)).pair (b.commutes (by omega) (by omega))
    · exact e

theorem pair_lift {i j : Nat} (lo : 1≤i) (lt : i<j) (hi : j≤13) :
    ∃ g, b.pos.act g 1=i ∧ b.pos.act g 2=j := by
  refine ⟨b.climb 2 j * b.climb 1 i,?_,?_⟩
  · rw [b.pos.comp,b.climb_keep (by omega) hi (by omega),b.climb_put (by omega) lo (by omega)]
  · rw [b.pos.comp,b.climb_put (by omega) (by omega) hi,b.climb_keep (by omega) (by omega) (by omega)]

theorem spectators (n : Nat) (hn : n≤13) (g : G)
    (a : b.pos.act g 1=1) (d : b.pos.act g 2=2)
    (out : ∀ i, n<i → b.pos.act g i=i) :
    ∃ z, Comm b.loop z ∧ ∀ i, b.pos.act g i=b.pos.act z i := by
  induction n generalizing g with
  | zero =>
    refine ⟨1,by unfold Comm; rw [left,right],?_⟩
    intro i
    rw [b.pos.unit]
    by_cases h : i=0
    · exact b.fixes_other (.inl h)
    · exact out _ (by omega)
  | succ n ih =>
    by_cases small : n<2
    · apply ih (by omega) g a d
      intro i hi
      by_cases h : n+1<i
      · exact out i h
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl <;> assumption
    let k := b.pos.act g (n+1)
    have kl : 3≤k := by
      have h0 := (b.within g (by omega : 1≤n+1) hn).1
      have h1 : k ≠ 1 := fun e => absurd (b.pos.inj g (e.trans a.symm)) (by omega)
      have h2 : k ≠ 2 := fun e => absurd (b.pos.inj g (e.trans d.symm)) (by omega)
      unfold k at *
      omega
    have kh : k≤n+1 := by
      by_cases h : n+1<k
      · have eq : b.pos.act g k = b.pos.act g (n+1) := out k h
        have := b.pos.inj g eq
        omega
      · omega
    let r := b.climb k (n+1)
    have fixed : ∀ i, n<i → b.pos.act (g*r) i = i := by
      intro i hi
      rw [b.pos.comp]
      by_cases eq : i=n+1
      · subst i; exact b.climb_put (by omega) kh hn
      · rw [out i (by omega)]; exact b.climb_keep (by omega) hn (by omega)
    obtain ⟨z,hz,same⟩ := ih (by omega) (g*r)
      (by rw [b.pos.comp,a]; exact b.climb_keep (by omega) hn (by omega))
      (by rw [b.pos.comp,d]; exact b.climb_keep (by omega) hn (by omega)) fixed
    refine ⟨z*r⁻¹,hz.pair (b.climb_far kl hn).inv,?_⟩
    intro i
    rw [b.pos.comp,← same i,b.pos.comp,b.pos.undo]

theorem stabilize (g : G)
    (a : (b.pos.act g 1=1 ∧ b.pos.act g 2=2) ∨ (b.pos.act g 1=2 ∧ b.pos.act g 2=1)) :
    ∃ z, Comm b.loop z ∧ ∀ i, b.pos.act g i=b.pos.act z i := by
  have lift (u : G) (h : b.pos.act u 1=1) (j : b.pos.act u 2=2) :=
    b.spectators 13 (by decide) u h j (fun _ hi => b.fixes_other (.inr hi))
  rcases a with ⟨a,d⟩ | ⟨a,d⟩
  · exact lift g a d
  · obtain ⟨z, h, eq⟩ := lift (b.corner*g)
      (by rw [b.pos.comp,b.corner_perm]; exact d)
      (by rw [b.pos.comp,b.corner_perm]; exact a)
    have co : Comm b.loop b.corner := assoc _ _ _
    refine ⟨b.corner⁻¹*z,co.inv.pair h,?_⟩
    intro i
    rw [b.pos.comp,← eq,← b.pos.comp,← assoc,linv,left]


end Action13
end FourByFour.Assembly
end FileSortThirteen

/- Original file SplitSign.lean -/
section FileSplitSign
/- A split sign character and arbitrary integral winding coordinates.
   Only the degree-zero part of the sign needs an integral basis. -/
namespace FourByFour.Strip
open Grp
variable {H P : Type} [Grp H]

structure Sign (H : Type) [Grp H] where
  bit : H → Bool
  mul : ∀ x y, bit (x*y) = (bit x ^^ bit y)

namespace Sign
variable (d : Sign H)

theorem unit : d.bit 1=false := by
  have h := d.mul 1 1
  rw [left] at h
  cases e : d.bit 1 <;> simp_all

theorem inverse (u : H) : d.bit u⁻¹=d.bit u := by
  have h := d.mul u u⁻¹
  rw [rinv,d.unit] at h
  cases e : d.bit u <;> cases e' : d.bit u⁻¹ <;> simp_all

def Even := {x : H // d.bit x=false}

instance instEven : Grp d.Even where
  one := ⟨1,d.unit⟩
  mul x y := ⟨x.val*y.val,by rw [d.mul,x.property,y.property];rfl⟩
  inv x := ⟨x.val⁻¹, by rw [d.inverse,x.property]⟩
  left x := Subtype.ext (left x.val)
  right x := Subtype.ext (right x.val)
  assoc x y z := Subtype.ext (assoc x.val y.val z.val)
  linv x := Subtype.ext (linv x.val)
  rinv x := Subtype.ext (rinv x.val)

def restrict (w : H → P → Int) (x : d.Even) := w x.val

theorem full [DecidableEq P] {w : H → P → Int}
    (add : ∀ x y i, w (x*y) i = w x i + w y i)
    {c : P → d.Even} (basis : IntegralBasis c (d.restrict w))
    (l : List P) (hd : l.Nodup) (ha : ∀ i, i ∈ l)
    (z : H) (hz : d.bit z=true) (zero : ∀ i, w z i=0)
    (f : P → Int) (b : Bool) :
    ∃ x, (w x = f ∧ d.bit x=b) ∧ ∀ y, w y=f → d.bit y=b → y=x := by
  obtain ⟨a,hw,he⟩ := basis.unique l hd ha f
  have one (i : P) : w 1 i = 0 := basis.zero i
  cases b
  · refine ⟨a.val,⟨hw,a.property⟩,?_⟩
    intro y hy by'
    exact congrArg Subtype.val (he ⟨y,by'⟩ hy)
  · refine ⟨a.val*z,⟨?_,?_⟩,?_⟩
    · funext i
      rw [add,zero,Int.add_zero]
      exact congrFun hw i
    · rw [d.mul,a.property,hz];rfl
    · intro y hy by'
      have e : d.bit (y*z⁻¹)=false := by rw [d.mul,d.inverse,hz,by'];rfl
      have eq : w (y*z⁻¹) = f := by
        funext i
        have h := add z z⁻¹ i
        rw [rinv,one,zero,Int.zero_add] at h
        rw [add,← h,Int.add_zero,hy]
      have et : y*z⁻¹=a.val := congrArg Subtype.val (he ⟨y*z⁻¹,e⟩ eq)
      rw [← et,assoc,linv,right]
end Sign
end FourByFour.Strip
end FileSplitSign

/- Original file SeventyEight.lean -/
section FileSeventyEight
/- Combining the two-sheet quotient with the integral basis of its
   even part. The final statement is relative to the geometric data
   listed in Action13, Reading and Patch. -/
namespace FourByFour.Assembly
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Strip.Normal
namespace Result

structure Pair where
  i : Nat
  j : Nat
  lo : 1≤i
  lt : i<j
  hi : j≤13
  deriving DecidableEq

def goodPair (p : Nat × Nat) : Option Pair :=
  if h : 1≤p.1 ∧ p.1<p.2 ∧ p.2≤13 then some ⟨p.1,p.2,h.1,h.2.1,h.2.2⟩ else none
def allPairs : List Pair :=
  ((List.range 14).flatMap (fun i => (List.range 14).map (fun j => (i,j)))).filterMap goodPair

theorem nPairs : allPairs.length = 78 := by decide +kernel
theorem distinctPairs : allPairs.Nodup := by decide +kernel
theorem memPairs (p : Pair) : p ∈ allPairs := by
  apply List.mem_filterMap.mpr
  refine ⟨(p.i,p.j),List.mem_flatMap.mpr ⟨p.i,?_,List.mem_map.mpr ⟨p.j,?_,rfl⟩⟩,?_⟩
  · have := p.hi; have := p.lt; apply List.mem_range.mpr; omega
  · exact List.mem_range.mpr (Nat.lt_succ_of_le p.hi)
  · rw [goodPair,dite_eq_left (show 1≤p.i ∧ p.i<p.j ∧ p.j≤13 from ⟨p.lo,p.lt,p.hi⟩)]


variable {G H : Type} [Grp G] [Grp H]
structure Reading (b : Action13 G) (H : Type) [Grp H] where
  take : G → H
  wind : H → Pair → Int
  ab : ∀ x y : H, Comm x y
  onto : ∀ z : H, ∃ g, Pure b.pos g ∧ take g=z
  combine : ∀ g h, Pure b.pos g → Pure b.pos h → take (g*h)=take g * take h
  add : ∀ x y i, wind (x*y) i = wind x i + wind y i
  calibration : ∀ g (p : Pair), b.pos.act g 1 = p.i → b.pos.act g 2 = p.j →
    ∀ k, wind (take (conjug g b.loop)) k = delta p k

  sign : Sign H
  exactSign : ∀ g, sign.bit (take (conjug g b.loop))=false

namespace Reading
variable {b : Action13 G} (r : Reading b H)
theorem unit : r.take 1 = 1 := by
  have h := r.combine 1 1 b.pos.unit b.pos.unit
  rw [left] at h
  apply lc (a:=r.take 1)
  exact h.symm.trans (right _).symm

theorem inverse {x : G} (h : Pure b.pos x) : r.take x⁻¹ = (r.take x)⁻¹ := by
  apply Eq.symm
  apply inv_unique
  rw [← r.combine x _ h h.inv,rinv,r.unit]

theorem conj_pure {g t : G} (p : Pure b.pos g) (u : Pure b.pos t) :
    r.take (conjug g t) = r.take t := by
  rw [conjug,r.combine _ _ (p.inv.mul u) p,r.combine _ _ p.inv u, r.inverse p]
  rw [show (r.take g)⁻¹*r.take t = r.take t*(r.take g)⁻¹ from r.ab _ _,assoc,linv,right]

theorem agree {x y : G} (a : ∀ i, b.pos.act x i=b.pos.act y i) :
    r.take (conjug x b.loop) = r.take (conjug y b.loop) := by
  have p : Pure b.pos (y⁻¹*x) := fun i => by rw [b.pos.comp,a,b.pos.redo]
  have h := r.conj_pure p (b.pure_loop.shift y)
  rwa [conjug_conjug,← assoc,rinv,left] at h

theorem unordered {x y : G}
    (a : (b.pos.act x 1=b.pos.act y 1 ∧ b.pos.act x 2=b.pos.act y 2) ∨
         (b.pos.act x 1=b.pos.act y 2 ∧ b.pos.act x 2=b.pos.act y 1)) :
    r.take (conjug x b.loop) = r.take (conjug y b.loop) := by
  have he : (b.pos.act (x*y⁻¹) 1=1 ∧ b.pos.act (x*y⁻¹) 2=2) ∨
      (b.pos.act (x*y⁻¹) 1=2 ∧ b.pos.act (x*y⁻¹) 2=1) := by
    rcases a with ⟨l,h⟩|⟨l,h⟩
    · left; rw [b.pos.comp,b.pos.comp,l,h,b.pos.undo,b.pos.undo]; exact ⟨rfl,rfl⟩
    · right; rw [b.pos.comp,b.pos.comp,l,h,b.pos.undo,b.pos.undo]; exact ⟨rfl,rfl⟩
  obtain ⟨z,hz,ha⟩ := b.stabilize _ he
  have heq : ∀ i, b.pos.act x i=b.pos.act (z*y) i := by
    intro i
    rw [b.pos.comp,← ha,← b.pos.comp,assoc,linv,right]
  have h : b.loop * z = z*b.loop := hz
  have hfix : conjug z b.loop = b.loop := by
    rw [conjug,assoc,h,← assoc,linv,left]
  rw [r.agree heq,← conjug_conjug,hfix]

noncomputable def pickPair (b : Action13 G) (p : Pair) :=
  Classical.choose (b.pair_lift p.lo p.lt p.hi)

def circuit (x : G) : r.sign.Even := ⟨r.take (conjug x b.loop),r.exactSign x⟩
noncomputable def basis (p : Pair) := r.circuit (pickPair b p)

theorem placed (p : Pair) :
    b.pos.act (pickPair b p) 1=p.i ∧ b.pos.act (pickPair b p) 2=p.j :=
  Classical.choose_spec (b.pair_lift p.lo p.lt p.hi)

theorem column (p j : Pair) : r.sign.restrict r.wind (r.basis p) j = delta p j :=
  r.calibration _ p (placed p).1 (placed p).2 j

theorem corner_span (x : G) : Span r.basis (r.circuit x) := by
  obtain ⟨al,ah⟩ := b.within x (by decide : 1≤1) (by decide)
  obtain ⟨bl,bh⟩ := b.within x (by decide : 1≤2) (by decide)
  have h : b.pos.act x 1 ≠ b.pos.act x 2 := fun e => absurd (b.pos.inj x e) (by decide)
  rcases Nat.lt_or_gt_of_ne h with lt|gt
  · let p : Pair := ⟨_,_,al,lt,bh⟩
    have hp := placed (b:=b) p
    have e : r.circuit x = r.basis p := Subtype.ext
      (r.unordered (y:=pickPair b p) (.inl ⟨hp.1.symm,hp.2.symm⟩))
    rw [e]
    exact Span.base p
  · let p : Pair := ⟨_,_,bl,gt,ah⟩
    have hp := placed (b:=b) p
    have e : r.circuit x = r.basis p := Subtype.ext
      (r.unordered (y:=pickPair b p) (.inr ⟨hp.2.symm,hp.1.symm⟩))
    rw [e]
    exact Span.base p



theorem span_from_normal {g : G} (a : Normal b.loop g) :
    ∃ y : r.sign.Even, y.val = r.take g ∧ Span r.basis y := by
  induction a with
  | one => exact ⟨1,r.unit.symm,.one⟩
  | gen x => exact ⟨_,rfl,r.corner_span x⟩
  | mul h k i j =>
    obtain ⟨x,hx,u⟩ := i
    obtain ⟨y,hy,v⟩ := j
    refine ⟨x*y,?_,u.mul v⟩
    change x.val*y.val=_
    rw [hx,hy,r.combine _ _ (b.pure_loop.include_normal h) (b.pure_loop.include_normal k)]
  | inv h i =>
    obtain ⟨x,hx,u⟩ := i
    refine ⟨x⁻¹,?_,u.inv⟩
    change (x.val)⁻¹=_
    rw [hx,r.inverse (b.pure_loop.include_normal h)]

variable {s f u : Nat → Q b.loop} {z : G}
theorem even_generates
    (bands : Patch (quotientAct b.pos b.pure_loop) s f u (π b.loop z))
    (pz : Pure b.pos z) (hz : r.sign.bit (r.take z)=true) (a : r.sign.Even) : Span r.basis a := by
  obtain ⟨g,pg,hg⟩ := r.onto a.val
  have qg : Pure (quotientAct b.pos b.pure_loop) (π b.loop g) := pg
  rcases bands.exactly_two.mp qg with zero|odd
  · obtain ⟨y,hy,t⟩ := r.span_from_normal (Normal.get zero)
    exact (Subtype.ext (hy.trans hg) : y=a) ▸ t
  · have hm : Normal b.loop (g*z⁻¹) := by
      apply Normal.get
      change π b.loop g * (π b.loop z)⁻¹ = 1
      rw [odd,rinv]
    obtain ⟨y,hy,_⟩ := r.span_from_normal hm
    have e := y.property
    rw [hy, r.combine g z⁻¹ pg pz.inv, r.inverse pz, r.sign.mul, r.sign.inverse, hz, hg,
      a.property] at e
    contradiction

theorem exact_thirteen
    (bands : Patch (quotientAct b.pos b.pure_loop) s f u (π b.loop z))
    (pz : Pure b.pos z) (hz : r.sign.bit (r.take z)=true)
    (a : Pair → Int) (bit : Bool) :
    ∃ x, (r.wind x=a ∧ r.sign.bit x=bit) ∧ ∀ y, r.wind y=a → r.sign.bit y=bit → y=x := by
  have even : IntegralBasis r.basis (r.sign.restrict r.wind) :=
    ⟨fun x y => Subtype.ext (r.ab x.val y.val),fun x y i => r.add x.val y.val i,
     r.column,r.even_generates bands pz hz⟩
  obtain ⟨w,hw,_⟩ := even.unique allPairs distinctPairs memPairs (r.wind (r.take z))
  have hsg : r.sign.bit (w.val⁻¹ * r.take z)=true := by
    rw [r.sign.mul,r.sign.inverse,w.property,hz];rfl
  have hzero (i : Pair) : r.wind (w.val⁻¹ * r.take z) i=0 := by
    have he : r.wind w.val i=r.wind (r.take z) i := congrFun hw i
    have h := r.add w.val⁻¹ w.val i
    have h0 : r.wind 1 i=0 := even.zero i
    rw [linv,h0,he] at h
    rw [r.add]; exact h.symm
  exact r.sign.full r.add even allPairs distinctPairs memPairs _ hsg hzero a bit

#print axioms exact_thirteen
end Reading
end Result
end FourByFour.Assembly
end FileSeventyEight

/- Original file Chart.lean -/
section FileChart
/- The 37 nontrivial rank letters in the four-row chart with three
   vacancies. The algebra starts with the two families of strip laws. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
open FourByFour.Assembly
variable {G : Type} [Grp G]

def positions : List (Nat × Nat) := [
  (1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,9),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,13),(8,12),(8,13),(9,11),(9,12),(9,13),(10,11),(10,12),(10,13),(11,12),(11,13)]
def topLetters : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,21,22,23,25,26]
def bottomLetters : List Nat := [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
def top (t : Nat → G) (i : Nat) := t (topLetters[i-1]?.getD 0)
def bottom (t : Nat → G) (i : Nat) := t (bottomLetters[i-1]?.getD 0)

def moveRank (i : Int) (l : Nat) :=
  let (a,b) := positions[i.natAbs-1]?.getD (0,0)
  if i=0 then l
  else if i<0 then
    (if l=b then a else if a≤l ∧ l<b then l+1 else l)
  else rankMove a b l

def actWord (w : W) (l : Nat) := w.foldl (fun k x => moveRank x k) l
def lifts (i : Nat) : W := match i with
  | 1 => [3,-8]
  | 2 => [7,10]
  | 3 => [10]
  | 4 => [10,11]
  | 5 => [16,-21]
  | 6 => [21]
  | 7 => [25]
  | 8 => [-25,26]
  | 9 => [-27,-27,30,27,30,27,-25]
  | 10 => [-27,30,-28,-28,30,27,-25]
  | 11 => [-27,28,27,-28,-28,30,-25]
  | 12 => [28,-27,-27,28,-25]
  | _ => []
def ranks := (List.range 13).map (·+1)
def stripT (t : Nat → G) := read (top t) T
def cWord : W := carry++T

structure Input (G : Type) [Grp G] where
  t : Nat → G
  p : Action G
  generate : ∀ a, Reach t (alphabet 37) a
  off : ∀ g i, i=0 ∨ 13<i → p.act g i=i
  signed : ∀ i : Int, 1≤i.natAbs → i.natAbs≤37 → ∀ k, p.act (letter t i) k = moveRank i k
  topSq : gridLaw (top t)
  bottomSq : gridLaw (bottom t)
  bridge : t 11*t 15 = t 19*t 10
  remote : ∀ i∈([3,7,8,10,11] : Names), ∀ j∈([27,28,30] : Names), Comm (t i) (t j)
  outer : ∀ i, 3≤i → i<13 → ∃ g, Comm (stripT t) g ∧ p.act g 6=i ∧ p.act g 7=i+1

namespace Input
variable (a : Input G)

def raw (i : Nat) := read a.t (lifts i)
def t0 := stripT a.t
def exchange := a.t0*a.t0
def other := read (bottom a.t) X
def alt : G := read (top a.t) cWord
def mark : G := a.raw 6 * a.raw 8 * (a.raw 6)⁻¹ * (a.raw 8)⁻¹

theorem read_act {w : W} (hw : w.all (fun i => decide (1≤i.natAbs ∧ i.natAbs≤37))=true)
    (l : Nat) : a.p.act (read a.t w) l = actWord w l := by
  induction w generalizing l with
  | nil => exact a.p.unit l
  | cons i v ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    rw [Words.read,a.p.comp,a.signed i hw.1.1 hw.1.2,ih hw.2]
    rfl

def tests (w : W) (i : Nat) :=
  w.all (fun j => decide (1≤j.natAbs ∧ j.natAbs≤37)) &&
  ranks.all (fun k => actWord w k == swapAt i k)

theorem checked_perm {w : W} {i : Nat} (hi : 1≤i) (he : i<13)
    (h : tests w i=true) (k : Nat) : a.p.act (read a.t w) k=swapAt i k := by
  rw [tests,Bool.and_eq_true] at h
  by_cases hout : k=0 ∨ 13<k
  · rw [a.off _ k hout]; unfold swapAt; repeat' first | split | omega
  have hr : k∈ranks := List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by omega⟩
  rw [a.read_act h.1]
  exact eq_of_beq (List.all_eq_true.mp h.2 _ hr)

theorem raw_action : Adjacent a.p 13 a.raw := by
  have chk : (List.range 12).all (fun j => tests (lifts (j+1)) (j+1))=true := by decide +kernel
  intro i hi he
  have h := List.all_eq_true.mp chk (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at h
  exact a.checked_perm hi he h

theorem t0_action (i : Nat) : a.p.act a.t0 i = swapAt 1 i := by
  exact a.checked_perm (w:=[8,-3]) (by decide) (by decide) (by decide +kernel) i

theorem alt_comm : Comm a.exchange a.alt := by
  have hh := transported a.topSq
  rw [X,read_app] at hh
  exact hh

def remap (j : Int) :=
  if j<0 then -(topLetters[j.natAbs-1]?.getD 0 : Int)
  else (↑(topLetters[j.natAbs-1]?.getD 0) : Int)

theorem read_remap (w : W) (h : w.all (fun k => decide (1≤k.natAbs ∧ k.natAbs≤22))=true) :
    read (top a.t) w = read a.t (w.map remap) := by
  have ht : (List.range 22).all (fun i => decide (0<topLetters[i]?.getD 0))=true := by decide +kernel
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := of_decide_eq_true (List.all_eq_true.mp ht (k.natAbs-1) (List.mem_range.mpr (by omega)))
    have hl : letter (top a.t) k = letter a.t (remap k) := by
      unfold remap
      split
      · rename_i hneg
        rw [letter_neg]
        simp only [letter,top,ite_eq_left hneg,ite_eq_right (show k≠0 by omega)]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        rfl
      · rename_i hpos
        simp only [letter,top,ite_eq_right hpos,ite_eq_right (show k≠0 by omega)]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        rfl
    rw [Words.read,List.map_cons,Words.read,hl,ih h.2]

theorem alt_action (i : Nat) : a.p.act a.alt i=swapAt 6 i := by
  rw [alt,a.read_remap cWord (by decide +kernel)]
  exact a.checked_perm (by decide) (by decide) (by decide +kernel) i

end Input
end FourByFour.Full
end FileChart
