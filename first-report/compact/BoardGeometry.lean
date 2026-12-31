import PhysicalWalks
noncomputable section

/- Original file Descent.lean -/
section FileDescent
/- Supplement to Sections 4 and B. Independence of packing in a
   completely arbitrary group with the physical diamond law. -/
namespace FourByFour.Compression
open FourByFour.Motion FourByFour.Census FourByFour.Strip FourByFour.Strip.Grp

def go (s : Board) (a b : Nat) := s.map (jump (a,b))
structure Legal (n : Nat) (s : Board) (a b : Nat) : Prop where
  board : Good s
  size : s.length=n
  edge : adjacent a b=true
  fromSite : a∈s
  intoHole : b∉s

def Short (a b : Nat) := index b+1=index a
variable {s t u : Board} {a b c d n : Nat}
namespace Legal

theorem across (p : Legal n s a b) : Across s (go s a b) a b :=
  link p.board p.edge p.fromSite p.intoHole
theorem valid (p : Legal n s a b) : Good (go s a b) := p.across.reverse.valid.1
theorem size' (p : Legal n s a b) : (go s a b).length=n := p.across.eqSize.symm.trans p.size
theorem reverse (p : Legal n s a b) : Legal n (go s a b) b a :=
  ⟨p.valid,p.size',adj_back p.edge,p.across.reverse.valid.2.1,p.across.reverse.valid.2.2.1⟩
theorem undo (p : Legal n s a b) : go (go s a b) b a = s := by
  rw [go,go,List.map_map]
  have h : s.map (jump (b,a) ∘ jump (a,b))=s.map id :=
    List.map_congr_left (fun x hx => swapped (show x≠b from fun h => p.intoHole (h ▸ hx)))
  exact h.trans (List.map_id _)
theorem perm (p : Legal n s a b) (e : s.Perm t) : Legal n t a b :=
  ⟨p.board.perm e,e.length_eq.symm.trans p.size,p.edge,e.mem_iff.mp p.fromSite,
   fun h => p.intoHole (e.mem_iff.mpr h)⟩
theorem survives (p : Legal n s a b) (q : Legal n s c d) (h : a≠c) (k : b≠d) :
    Legal n (go s a b) c d := by
  refine ⟨p.valid,p.size',q.edge,?_,?_⟩
  · exact List.mem_map.mpr ⟨c,q.fromSite,stays b (Ne.symm h)⟩
  intro hx
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hx
  by_cases r : z=a
  · subst z;rw [sw] at e;exact k e
  · rw [stays _ r] at e;exact q.intoHole (e ▸ hz)

theorem twoWays (p : Legal n s a b) (q : Legal n s c d) (h : a≠c) :
    go (go s a b) c d=go (go s c d) a b := by
  have bc : b≠c := fun e => p.intoHole (e.symm ▸ q.fromSite)
  have da : d≠a := fun e => q.intoHole (e.symm ▸ p.fromSite)
  simp only [go,List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases ea : x=a
  · subst x; simp only [Function.comp_apply,sw,stays d h,stays d bc]
  by_cases ec : x=c
  · subst x; simp only [Function.comp_apply,sw,stays b (Ne.symm h),stays b da]
  simp only [Function.comp_apply,stays b ea,stays d ec]

theorem sameSource (p : Legal n s a b) (q : Legal n s a d)
    (h : Short a b) (k : Short a d) : b=d := by
  unfold Short at *
  exact inject p.across.valid.2.2.2 q.across.valid.2.2.2 (by omega)
theorem different (p : Legal n s a b) (q : Legal n s c d)
    (h : Short a b) (k : Short c d) (j : a≠c) : b≠d := by
  intro e;subst d;unfold Short at *
  exact j (inject (p.board.on _ p.fromSite) (q.board.on _ q.fromSite) (by omega))

theorem drop (p : Legal n s a b) (z : Short a b) : cost (go s a b)<cost s := by
  obtain ⟨v,i,j,_⟩ := p.across.remainder
  unfold Short at z
  unfold cost;rw [(j.map index).sum_nat,(i.map index).sum_nat,List.map_cons,
    List.map_cons,List.sum_cons,List.sum_cons];omega
end Legal

variable {G : Type} [Grp G]
structure Weights (n : Nat) (G : Type) [Grp G] where
  w : Board → Nat → Nat → G
  names : ∀ {s t a b}, Legal n s a b → s.Perm t → w s a b=w t a b
  invert : ∀ {s a b}, Legal n s a b → w s a b*w (go s a b) b a=1
  square : ∀ {s a b c d}, Legal n s a b → Legal n s c d → a≠c → b≠d →
    w s a b*w (go s a b) c d = w s c d*w (go s c d) a b

inductive Fall (f : Weights n G) : Board → G → Prop
  | rest {s : Board} : Good s → s.length=n → Packed s → Fall f s 1
  | step {s : Board} {a b : Nat} {x : G} : Legal n s a b → Short a b → Fall f (go s a b) x → Fall f s (f.w s a b*x)

namespace Fall
variable {f : Weights n G} {x y : G}
theorem transport (h : Fall f s x) (e : s.Perm t) : Fall f t x := by
  induction h generalizing t with
  | rest gs sz p =>
    refine rest (gs.perm e) (e.length_eq.symm.trans sz) ?_
    exact fun a ha b u l => e.mem_iff.mp (p a (e.mem_iff.mpr ha) b u l)
  | step p h _ ih =>
    rw [f.names p e]
    exact step (p.perm e) h (ih (e.map _))

theorem moveFirst (h : Fall f s x) (l : Legal n s a b) (z : Short a b) :
    ∃ y, Fall f (go s a b) y ∧ x=f.w s a b*y := by
  induction h with
  | rest _ _ p =>
    exact False.elim (l.intoHole (p _ l.fromSite _ l.across.valid.2.2.2 z))
  | @step s c d x p v t ih =>
    by_cases h : c=a
    · subst c;have e := p.sameSource l v z;subst d;exact ⟨_,t,rfl⟩
    have k := p.different l v z h
    obtain ⟨y,hy,ey⟩ := ih (p.survives l h k)
    rw [p.twoWays l h] at hy
    refine ⟨_,step (l.survives p (Ne.symm h) (Ne.symm k)) v hy,?_⟩
    rw [ey,← assoc,f.square p l h k,assoc]

theorem aUnique (h : Fall f s x) (g : Fall f s y) : x=y := by
  induction h generalizing y with
  | rest _ _ p =>
    cases g with
    | rest => rfl
    | step l z _ => exact False.elim (l.intoHole (p _ l.fromSite _ l.across.valid.2.2.2 z))
  | step p z _ ih =>
    obtain ⟨q,k,e⟩ := g.moveFirst p z
    rw [e,ih k]
end Fall
end FourByFour.Compression
end FileDescent

/- Original file Gauge.lean -/
section FileGauge
/- Gauge normalization and the independence of every snake walk,
   including undirected walks and arbitrary choices at a diamond. -/
namespace FourByFour.Compression
open FourByFour.Motion FourByFour.Census FourByFour.Strip FourByFour.Strip.Grp
variable {s t : Board} {a b c d n : Nat} {G : Type} [Grp G]
namespace Weights
variable (f : Weights n G)

theorem descent (g : Good s) (len : s.length=n) : ∃ r, Fall f s r := by
  suffices h : ∀ k, cost s ≤ k → ∃ r, Fall f s r by exact h _ (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro le
    by_cases e : Packed s
    · exact ⟨_,Fall.rest g len e⟩
    have alt : ∃ a∈s, ∃ b, b<16 ∧ index b+1=index a ∧ b∉s := by
      apply Classical.byContradiction
      intro u; apply e
      intro a ha b hb eq
      exact Classical.byContradiction (fun v => u ⟨a,ha,b,hb,eq,v⟩)
    obtain ⟨a,ha,b,hb,eq,k'⟩ := alt
    have p : Legal n s a b := ⟨g,len,stepsAgree (g.on _ ha) hb eq,ha,k'⟩
    obtain ⟨q,hq⟩ := ih _ (Nat.lt_of_lt_of_le (p.drop eq) le) p.valid p.size' (Nat.le_refl _)
    exact ⟨_,Fall.step p eq hq⟩

noncomputable def potential (s : Board) : G := by
  classical
  exact if h : Good s ∧ s.length=n then Classical.choose (f.descent h.1 h.2) else 1

theorem potential_ok (gs : Good s) (len : s.length=n) : Fall f s (f.potential s) := by
  rw [potential,dite_eq_left (And.intro gs len)]
  exact Classical.choose_spec _

theorem labels (gs : Good s) (len : s.length=n) (p : s.Perm t) :
    f.potential s=f.potential t :=
  ((f.potential_ok gs len).transport p).aUnique
    (f.potential_ok (gs.perm p) (p.length_eq.symm.trans len))

theorem packStep (p : Legal n s a b) (z : Short a b) :
    f.w s a b*f.potential (go s a b)=f.potential s :=
  (Fall.step p z (f.potential_ok p.valid p.size')).aUnique (f.potential_ok p.board p.size)

def gauge (h : Board → G) (name : ∀ {s t : Board}, Good s → s.length=n → s.Perm t → h s=h t) :
    Weights n G where
  w s a b := (h s)⁻¹ * f.w s a b * h (go s a b)
  names := by
    intro s t a b p q
    rw [f.names p q,name p.board p.size q,name p.valid p.size' (q.map _)];rfl
  invert := by
    intro s a b p
    rw [p.undo,assoc,← assoc (h (go s a b)),← assoc (h (go s a b)),rinv,left,← assoc,
      assoc _ (f.w s a b),f.invert p,right,linv]
  square := by
    intro s a b c d p q e k
    rw [p.twoWays q e]
    simp only [assoc]
    rw [← assoc (h (go s a b)),rinv,left,← assoc (h (go s c d)),rinv,left,
      ← assoc (f.w s a b),← assoc (f.w s c d),f.square p q e k]

noncomputable def standard := f.gauge f.potential f.labels

theorem trivial (p : Legal n s a b) (z : Short a b ∨ Short b a) :
    f.standard.w s a b=1 := by
  have direct {u i j} (t : Legal n u i j) (r : Short i j) :
      f.standard.w u i j=1 := by
    change (f.potential u)⁻¹ * f.w u i j * f.potential (go u i j)=1
    rw [assoc,f.packStep t r,linv]
  rcases z with r|r
  · exact direct p r
  · have q := f.standard.invert p
    rwa [direct p.reverse r,right] at q

def energy (f : Weights n G) (s : Board) : List Move → G
  | [] => 1
  | (a,b)::w => f.w s a b*f.energy (go s a b) w

theorem telescope (gs : Good s) (len : s.length=n) {w : List Move}
    (e : play s w=some t) :
    f.standard.energy s w=(f.potential s)⁻¹*f.energy s w*f.potential t := by
  induction w generalizing s with
  | nil =>
    have h : s=t := Option.some.inj e
    subst t;rw [energy,energy,right,linv]
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [play] at e;split at e
    · rename_i u
      simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at u
      have p : Legal n s a b := ⟨gs,len,u.1.1,u.1.2,fun h => Bool.false_ne_true
        (u.2.symm.trans (List.contains_iff_mem.mpr h))⟩
      rw [energy,energy,ih p.valid p.size' e]
      unfold standard gauge
      simp only [assoc]
      rw [← assoc (f.potential (go s a b)),rinv,left]
    · contradiction

def SnakeWalk (w : List Move) := ∀ m ∈ w, Short m.1 m.2 ∨ Short m.2 m.1
theorem eraseSnake (gs : Good s) (len : s.length=n) {w : List Move}
    (e : play s w=some t) (u : SnakeWalk w) : f.standard.energy s w=1 := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [play] at e;split at e
    · rename_i z
      simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at z
      have p : Legal n s a b := ⟨gs,len,z.1.1,z.1.2,fun h => Bool.false_ne_true
        (z.2.symm.trans (List.contains_iff_mem.mpr h))⟩
      rw [energy,f.trivial p (u _ (List.mem_cons_self ..)),left]
      exact ih p.valid p.size' e (fun _ h => u _ (List.mem_cons_of_mem _ h))
    · contradiction

theorem snakeLoop (gs : Good s) (len : s.length=n) {w : List Move}
    (e : play s w=some t) (u : SnakeWalk w) (v : s.Perm t) : f.energy s w=1 := by
  have h := f.eraseSnake gs len e u
  rw [f.telescope gs len e,← f.labels gs len v] at h
  apply lc (a:=(f.potential s)⁻¹)
  apply rc (a:=f.potential s)
  rw [h,right,linv]

end Weights
#print axioms Weights.snakeLoop
end FourByFour.Compression
end FileGauge

/- Original file Intervals.lean -/
section FileIntervals
/- Recover an actual arc, with the other holes specified in snake
   order. The count is proved for arbitrary intervals, not by sampling. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip

def band (z u v first width : Nat) : Bits :=
  (List.range' first width).map (fun i => i != z && i != u && i != v)
theorem width (z u v first len : Nat) : (band z u v first len).length=len := by
  simp [band]

theorem tick (x k : Nat) :
    low x (k+1)=low x k + if k=x then 1 else 0 := by
  unfold low;repeat' first | omega | split

theorem skip {z u v a : Nat} (az : a≠z) (au : a≠u) (av : a≠v) :
    loss z u v (a+1)=loss z u v a := by
  simp only [loss,tick,ite_eq_right az,ite_eq_right au,ite_eq_right av,Nat.add_zero]

theorem interval {z u v : Nat} (p : z≠u) (q : z≠v) (r : u≠v) (f k : Nat) :
    filled (band z u v f k) + loss z u v (f+k) = k + loss z u v f := by
  induction k with
  | zero => simp [filled,band]
  | succ k ih =>
    have h : band z u v f (k+1)=band z u v f k ++ [f+k != z && f+k != u && f+k != v] := by
      simp only [band,List.range'_1_concat,List.map_append,List.map_cons,List.map_nil]
    rw [h]
    have t : ∀ a : Bits, ∀ b : Bool, filled (a++[b])=filled a+if b=true then 1 else 0 := by
      intro a b;cases b <;> simp [filled,List.count_append]
    rw [t]
    simp only [Bool.and_eq_true,bne_iff_ne]
    rw [Nat.add_succ]
    unfold loss at *
    rw [tick,tick,tick]
    repeat' first | omega | split

def raw (i z u v : Nat) : Arc :=
  let a := index i
  let b := index (i+4)
  ⟨i/4,a%4,band z u v 0 a,band z u v (a+1) (b-a-1),band z u v (b+1) (15-b)⟩

structure Vacancies (n i z u v : Nat) : Prop where
  range : i<12
  small : z<16
  lower : u<16
  size : n=12 ∧ v<16 ∨ n=13 ∧ v=16
  zu : z≠u
  zv : z≠v
  uv : u≠v
  in0 : index i≠z
  in1 : index i≠u
  in2 : index i≠v
  out0 : index (i+4)≠z
  out1 : index (i+4)≠u
  out2 : index (i+4)≠v

theorem chart {i : Nat} (h : i<12) :
    index i=4*(i/4)+index i%4 ∧ index i+index (i+4)=8*(i/4)+7 ∧
    index i<index (i+4) ∧ index (i+4)<16 := by
  have t : (List.range 12).all (fun k => decide
      (index k=4*(k/4)+index k%4 ∧ index k+index (k+4)=8*(k/4)+7 ∧
        index k<index (k+4) ∧ index (k+4)<16))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr h))

theorem raw_counts {n i z u v : Nat} (h : Vacancies n i z u v) :
    Eligible (n-1) (raw i z u v) ∧ label n (raw i z u v)=code n i z u v := by
  have hi := h.range
  obtain ⟨a,b,d,e⟩ := chart hi
  have li := interval h.zu h.zv h.uv
  have low0 : loss z u v 0=0 := by simp [loss,low]
  have full : loss z u v 16=15-n := by
    have := h.lower; have := h.small; have := h.size
    unfold loss low;repeat' first | omega | split
  have le := li 0 (index i)
  have mid := li (index i+1) (index (i+4)-index i-1)
  have re := li (index (i+4)+1) (15-index (i+4))
  rw [Nat.zero_add,low0] at le
  rw [show index i+1+(index (i+4)-index i-1)=index (i+4) by omega,skip h.in0 h.in1 h.in2] at mid
  rw [show index (i+4)+1+(15-index (i+4))=16 by omega,full,skip h.out0 h.out1 h.out2] at re
  have hn := h.size
  constructor
  · rw [ok_iff];simp only [raw,width];omega
  · unfold label code
    simp only [raw,Arc.q,Arc.p]
    congr 1 <;> omega

#print axioms raw_counts
end FourByFour.Compression
end FileIntervals

/- Original file RawBoard.lean -/
section FileRawBoard
/- Both simultaneous descents, in both orders, at the level of
   literal bit patterns. No equality of rank labels is imposed here. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book
variable {G : Type} [Grp G] {n : Nat}
variable {i j u v z : Nat}

def fresh (i j z : Nat) :=
  z≠index i ∧ z≠index (i+4) ∧ z≠index j ∧ z≠index (j+4)

theorem spare {z : Nat} (h : free i j z=true) : fresh i j z := by
  simp only [free,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem configurations (hn : admitN n) (h : ok n ⟨i,j,u,v⟩=true) :
    Vacancies n i (index (j+4)) u v ∧ Vacancies n j (index i) u v ∧
    Vacancies n j (index (i+4)) u v ∧ Vacancies n i (index j) u v := by
  simp only [ok,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ab,jr⟩,ne⟩,uv⟩,f⟩,sc⟩ := h
  obtain ⟨a,b,c,d⟩ := spare f
  have ir : i<12 := by omega
  have iv := (idx (by omega : i<16)).1
  have jv := (idx (by omega : j<16)).1
  have ie := (idx (by omega : i+4<16)).1
  have je := (idx (by omega : j+4<16)).1
  have kin : n=12 ∧ v<16 ∨ n=13 ∧ v=16 := by
    rcases hn with rfl|rfl
    · rw [ite_eq_left rfl,Bool.and_eq_true] at sc
      exact Or.inl ⟨rfl,of_decide_eq_true sc.1⟩
    · exact Or.inr ⟨rfl,eq_of_beq (show (v==16)=true from sc)⟩
  have m : fresh i j v := by
    rcases hn with rfl|rfl
    · rw [ite_eq_left rfl,Bool.and_eq_true] at sc
      exact spare sc.2
    · unfold fresh;omega
  obtain ⟨e,g,k,l⟩ := m
  have u16 : u<16 := by omega
  have ij : index i ≠ index j := fun q => absurd
    (inject (by omega : i<16) (by omega : j<16) q) (by omega)
  have ib : index i ≠ index (j+4) := fun q => absurd
    (inject (by omega : i<16) (by omega : j+4<16) q) (by omega)
  have aj : index (i+4) ≠ index j := fun q => ne (inject (by omega) (by omega) q)
  have bb : index (i+4) ≠ index (j+4) := fun q => absurd
    (inject (by omega : i+4<16) (by omega : j+4<16) q) (by omega)
  refine ⟨⟨ir,je,u16,kin,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨jr,iv,u16,kin,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨jr,ie,u16,kin,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨ir,jv,u16,kin,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> omega

def RawSquare (f : Arc → G) (p : SitePair) :=
  f (raw p.i (index (p.j+4)) p.u p.v) * f (raw p.j (index p.i) p.u p.v) =
  f (raw p.j (index (p.i+4)) p.u p.v) * f (raw p.i (index p.j) p.u p.v)

structure Arcs (n : Nat) (f : Arc → G) : Prop where
  localSteps : Local f (n-1)
  cells : ∀ p, ok n p=true → RawSquare f p

theorem convert (hn : admitN n) {f : Arc → G} {r : Nat → G} (e : Spells n f r)
    {p : SitePair} (h : ok n p=true) : RawSquare f p ↔ law r (cell n p) := by
  obtain ⟨i,j,u,v⟩ := p
  obtain ⟨a,b,c,d⟩ := configurations hn h
  have eq {x z} (q : Vacancies n x z u v) :
      f (raw x z u v) = r (code n x z u v) :=
    (e.read _ (raw_counts q).1).trans (congrArg r (raw_counts q).2)
  simp only [RawSquare,cell,law,eq a,eq b,eq c,eq d]

theorem canonical (hn : admitN n) {r : Nat → G} (e : Model (book n) r) :
    Arcs n (fun x => r (label n x)) :=
  ⟨letters _ _ e.zero,fun _ h => (convert hn
    (f:=fun x => r (label n x)) ⟨e.zero,e.outside,fun _ _ => rfl⟩ h).mpr
      (((physical hn r).mp e).2.2 _ h)⟩

theorem raw_universal (hn : admitN n) {f : Arc → G} (h : Arcs n f) :
    ∃ a : Hom (book n).Group G,
      (∀ x, Eligible (n-1) x → a.f ((book n).sym (label n x))=f x) ∧
      ∀ b : Hom (book n).Group G,
        (∀ x, Eligible (n-1) x → b.f ((book n).sym (label n x))=f x) →
          ∀ t, b.f t=a.f t := by
  obtain ⟨r,er,_,qr⟩ := Census.realize hn f h.localSteps
  obtain ⟨a,p,q⟩ := qr.mp (fun t ht => (convert hn er ht).mp (h.cells t ht))
  refine ⟨a,fun x hx => (p _).trans (er.read x hx).symm,?_⟩
  intro b hb
  apply q b
  intro i
  by_cases j : i ∈ (book n).keys
  · obtain ⟨x,hx,rfl⟩ := represented hn j
    exact (hb x hx).trans (er.read _ hx)
  · rw [(book n).model.outside _ j,b.unit,er.outside _ j]

#print axioms canonical
#print axioms raw_universal
end FourByFour.Compression
end FileRawBoard

/- Original file Literal.lean -/
section FileLiteral
/- Read an arc directly from the array of occupied sites. -/
namespace FourByFour.Compression
open FourByFour.Motion FourByFour.Census FourByFour.Strip
variable {s t : Board} {a b n k : Nat}

def bits (s : Board) (j d : Nat) : Bits :=
  (List.range' j d).map (fun i => s.contains (index i))
def array (s : Board) (i : Nat) : Arc :=
  let a := index i
  let b := index (i+4)
  ⟨i/4,a%4,bits s 0 a,bits s (a+1) (b-a-1),bits s (b+1) (15-b)⟩

theorem oneCount (g : Good s) (h : k<16) :
    count s (k+1)=count s k + if index k∈s then 1 else 0 := by
  induction s with
  | nil => simp [count]
  | cons x s ih =>
    have u := List.nodup_cons.mp g.different
    have e := g.on x (List.mem_cons_self ..)
    have r : Good s := ⟨u.2,fun _ ht => g.on _ (List.mem_cons_of_mem _ ht)⟩
    rw [tally,tally,ih r]
    simp only [List.mem_cons]
    by_cases hk : index x=k
    · subst k
      rw [(idx e).2,ite_eq_left (Or.inl rfl),ite_eq_right u.1,ite_eq_right (Nat.lt_irrefl _),
        ite_eq_left (Nat.lt_succ_self _)]
    · have hn : index k≠x := fun t => hk ((congrArg index t.symm).trans (idx h).2)
      simp only [hn,false_or]
      repeat' first | omega | split

theorem bitsCount (g : Good s) (j d : Nat) (h : j+d≤16) :
    filled (bits s j d) + count s j = count s (j+d) := by
  induction d with
  | zero => simp [bits,filled]
  | succ d ih =>
    have he : bits s j (d+1) = bits s j d ++ [s.contains (index (j+d))] := by
      simp only [bits,List.range'_1_concat,List.map_append,List.map_cons,List.map_nil]
    have t : ∀ f : Bits, ∀ b : Bool, filled (f++[b])=filled f+if b=true then 1 else 0 := by
      intro f b;cases b <;> simp [filled,List.count_append]
    have l := ih (by omega)
    rw [he,t,Nat.add_succ,oneCount g (by omega)]
    simp only [List.contains_iff_mem]
    omega

theorem count_after (h : Legal n s a b) (e : index a<index b) :
    count s (index b)=rank (go s a b) b := by
  obtain ⟨c,x,y,_⟩ := h.across.remainder
  rw [count_perm x,rank_perm y,atFront,tally,ite_eq_left e,rank,Nat.add_comm]

theorem fullSize (h : Legal n s a (a+4)) :
    Eligible (n-1) (array s a) ∧ (array s a).p=rank s a ∧
      (array s a).q=rank (go s a (a+4)) (a+4) := by
  have i : a<12 := by have u := h.across.valid.2.2.2;omega
  have ⟨u,v,lt,hi⟩ := chart i
  have c := bitsCount h.board 0 (index a) (by omega)
  have m := bitsCount h.board (index a+1) (index (a+4)-index a-1) (by omega)
  have r := bitsCount h.board (index (a+4)+1) (15-index (a+4)) (by omega)
  have z : count s 0=0 := List.countP_eq_zero.mpr
    (fun _ _ e => Nat.not_lt_zero _ (of_decide_eq_true e))
  have j : count s 16=n := (List.countP_eq_length.mpr
      (fun x hx => decide_eq_true (idx (h.board.on x hx)).1)).trans h.size
  have ta := h.board.on _ h.fromSite
  have tb := h.across.valid.2.2.2
  rw [z,Nat.zero_add] at c
  rw [show index a+1+(index (a+4)-index a-1)=index (a+4) by omega,
    oneCount h.board (by omega),(idx ta).2,ite_eq_left h.fromSite] at m
  rw [show index (a+4)+1+(15-index (a+4))=16 by omega,
    oneCount h.board hi,(idx tb).2,ite_eq_right h.intoHole,j] at r
  have l (x y : Nat) : (bits s x y).length=y := by simp [bits]
  have last := count_after h lt
  constructor
  · rw [ok_iff];simp only [array,l];omega
  · simp only [array,Arc.q,Arc.p,rank] at *
    omega

#print axioms fullSize
end FourByFour.Compression
end FileLiteral
