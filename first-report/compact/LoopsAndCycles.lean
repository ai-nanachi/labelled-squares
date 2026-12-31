import CellsRaw
noncomputable section

/- Original file Route.lean -/
section FileRoute
/- Paths in the unlabelled graph. Permutations relate lists of
   occupied sites. Each individual play still records every label. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

theorem runStep (h : Legal n s a b) (w : List Move) :
    play s ((a,b)::w)=play (go s a b) w := by
  rw [play,ite_eq_left];rfl
  simp [h.edge,h.fromSite,h.intoHole]

theorem unstep (gs : Good s) (l : s.length=n) (h : play s ((a,b)::w)=some t) :
    Legal n s a b ∧ play (go s a b) w=some t := by
  obtain ⟨i,j,k,e⟩ := Spin.play_cons h
  exact ⟨⟨gs,l,i,j,k⟩,e⟩

theorem runPerm (u : s.Perm t) (h : play s w=some r) :
    ∃ v, r.Perm v ∧ play t w=some v := by
  induction w generalizing s t with
  | nil =>
    have e : s=r := Option.some.inj h
    subst r;exact ⟨_,u,rfl⟩
  | cons m w ih =>
    obtain ⟨a,b,c,d⟩ := Spin.play_cons h
    obtain ⟨v,p,q⟩ := ih (u.map _) d
    refine ⟨v,p,?_⟩
    rw [play,ite_eq_left];exact q
    simp [a,u.mem_iff.mp b,show m.2∉t from fun e => c (u.mem_iff.mpr e)]

theorem runEnd (g : Good s) (l : s.length=n) (h : play s w=some t) :
    Good t ∧ t.length=n := by
  induction w generalizing s with
  | nil =>
    have e : s=t := Option.some.inj h
    exact e ▸ And.intro g l
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    have ⟨u,v⟩ := unstep g l h
    exact ih u.valid u.size' v

theorem productNames (n : Nat) (u : s.Perm t) (w : List Move) :
    product n s w=product n t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    have p := u.map (jump (a,b))
    simp only [product,record,rise,rank_perm u,rank_perm p,ih p]

structure Route (n : Nat) (s t : Board) (w : List Move) : Prop where
  valid : Good s
  size : s.length=n
  plays : ∃ r, t.Perm r ∧ play s w=some r

theorem Legal.route (z : Legal n s a b) : Route n s (go s a b) [(a,b)] :=
  ⟨z.board,z.size,_,List.Perm.refl _,runStep z []⟩

namespace Route
theorem finish (z : Route n s t w) : Good t ∧ t.length=n := by
  obtain ⟨_,p,h⟩ := z.plays
  have ⟨g,l⟩ := runEnd z.valid z.size h
  exact ⟨g.perm p.symm,p.length_eq.trans l⟩

theorem nil (g : Good s) (l : s.length=n) : Route n s s [] :=
  ⟨g,l,_,List.Perm.refl _,rfl⟩
theorem rename (z : Route n s t w) (u : s.Perm r) : Route n r t w := by
  obtain ⟨_,j,h⟩ := z.plays
  obtain ⟨_,p,e⟩ := runPerm u h
  exact ⟨z.valid.perm u,u.length_eq.symm.trans z.size,_,j.trans p,e⟩
theorem aim (z : Route n s t w) (u : t.Perm r) : Route n s r w := by
  obtain ⟨_,j,h⟩ := z.plays
  exact ⟨z.valid,z.size,_,u.symm.trans j,h⟩
theorem join (z : Route n s t w) (v : Route n t r p) : Route n s r (w++p) := by
  obtain ⟨_,j,h⟩ := z.plays
  obtain ⟨_,k,e⟩ := (v.rename j).plays
  exact ⟨z.valid,z.size,_,k,(Motion.append h p n).1.trans e⟩
theorem rev (z : Route n s t w) : Route n t s (undo w) := by
  obtain ⟨_,j,h⟩ := z.plays
  obtain ⟨_,p,e⟩ := runPerm j.symm (undo_play h)
  exact ⟨z.finish.1,z.finish.2,_,p,e⟩
theorem mul (z : Route n s t w) (p : List Move) :
    product n s (w++p)=product n s w*product n t p := by
  obtain ⟨_,j,h⟩ := z.plays
  rw [(Motion.append h p n).2,productNames n j p]
end Route

end FourByFour.Compression
end FileRoute

/- Original file Deform.lean -/
section FileDeform
/- Free elementary deformations, using legal substitutions in
   context. No reference to rank symbols or their group in the
   generators. A backtrack, a disjoint pair, and a one-tile face. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp

inductive Deform (n : Nat) : Board → List Move → List Move → Prop
  | ident {s w : _} : Deform n s w w
  | symm {s w x : _} : Deform n s w x → Deform n s x w
  | trans {s w x y : _} : Deform n s w x → Deform n s x y → Deform n s w y
  | join {s t w x p q : _} : Route n s t w → Route n s t x →
      Deform n s w x → Deform n t p q → Deform n s (w++p) (x++q)
  | back {s a b : _} : Legal n s a b → Deform n s [(a,b),(b,a)] []
  | two {s a b c d : _} : Legal n s a b → Legal n s c d → a≠c → b≠d →
      Deform n s [(a,b),(c,d)] [(c,d),(a,b)]
  | one {s a c : _} : Legal n s a (a+4) → Legal n s a c → a/4=c/4 → c+4∉s →
      Deform n s [(a,a+4),(a+4,c+4)] [(a,c),(c,c+4)]

variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
namespace Deform

theorem rename (z : Deform n s w x) (e : s.Perm r) : Deform n r w x := by
  induction z generalizing r with
  | ident => exact ident
  | symm _ h => exact (h e).symm
  | trans _ _ h k => exact (h e).trans (k e)
  | join a b _ v h _ => exact join (a.rename e) (b.rename e) (h e) v
  | back p => exact back (p.perm e)
  | two p q h k => exact two (p.perm e) (q.perm e) h k
  | one p q h k => exact one (p.perm e) (q.perm e) h (fun t => k (e.mem_iff.mpr t))

theorem endpoint (z : Deform n s w x) : play s w=play s x := by
  suffices h : ∀ r, s.Perm r → play r w=play r x from h s (List.Perm.refl _)
  induction z with
  | ident => exact fun _ _ => rfl
  | symm _ h => exact fun _ e => (h _ e).symm
  | trans _ _ h k => exact fun _ e => (h _ e).trans (k _ e)
  | @join s t w x p q a _ _ _ h k =>
    intro r e
    obtain ⟨v,l,u⟩ := (a.rename e).plays
    rw [(Motion.append u p n).1,(Motion.append ((h r e).symm.trans u) q n).1,k v l]
  | back p =>
    intro r e
    have u := p.perm e
    rw [runStep u,runStep u.reverse,u.undo]
  | two p q h k =>
    intro r e
    have u := p.perm e
    have v := q.perm e
    rw [runStep u,runStep (u.survives v h k),runStep v,
      runStep (v.survives u (Ne.symm h) (Ne.symm k)),u.twoWays v h]
  | one p q h k =>
    intro r e
    have u := p.perm e
    have v := q.perm e
    obtain ⟨g,j,t⟩ := corner u v h (fun d => k (e.mem_iff.mpr d))
    rw [runStep u,runStep g,runStep v,runStep j,t]

theorem stable (hn : admitN n) (z : Deform n s w x) :
    product n s w=product n s x := by
  induction z with
  | ident => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | join a b _ _ h k => rw [a.mul,b.mul,h,k]
  | back p =>
    rw [← gridRead hn,← gridRead hn]
    simp only [Weights.energy,right]
    exact (grid hn).invert p
  | two p q h k =>
    rw [← gridRead hn,← gridRead hn]
    simp only [Weights.energy,right]
    exact (grid hn).square p q h k
  | one p q h k =>
    rw [← gridRead hn,← gridRead hn]
    simp only [Weights.energy,right]
    exact grid_face hn p q h k

theorem roundTrip (v : Route n s t w) : Deform n s (w++undo w) [] := by
  induction w generalizing s with
  | nil => exact ident
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨_,k,h⟩ := v.plays
    have ⟨u,l⟩ := unstep v.valid v.size h
    have r : Route n (go s a b) t w := ⟨u.valid,u.size',_,k,l⟩
    have z := join (r.join r.rev) (Route.nil u.valid u.size') (ih r)
      (ident (w:=[(b,a)]))
    have y := join u.route u.route ident z
    rw [undo_cons,List.cons_append,← List.append_assoc]
    exact y.trans (back u)

theorem otherWay (v : Route n s t w) : Deform n t (undo w++w) [] := by
  have a : undo (undo w)=w := by simp [undo,List.map_reverse,Function.comp_def]
  have q := roundTrip v.rev
  rw [a] at q;exact q

end Deform
#print axioms Deform.stable
end FourByFour.Compression
end FileDeform

/- Original file Loops.lean -/
section FileLoops
/- The based group of grid loops, constructed without rank data.
   Vertices are occupied sets, so the end list may permute labels. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

structure Origin (n : Nat) where
  home : Board
  good : Good home
  size : home.length=n

namespace Origin
variable (o : Origin n)
abbrev Loop := {w : List Move // Route n o.home o.home w}
def edits : Setoid o.Loop where
  r a b := Deform n o.home a.val b.val
  iseqv := ⟨fun _ => Deform.ident,fun h => Deform.symm h,fun h j => Deform.trans h j⟩

def Pi := Quotient o.edits
def cls (z : Route n o.home o.home w) : o.Pi := Quotient.mk o.edits ⟨w,z⟩

theorem equal (z : Route n o.home o.home w) (u : Route n o.home o.home x) :
    o.cls z=o.cls u ↔ Deform n o.home w x :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def unit : o.Pi := o.cls (Route.nil o.good o.size)
def mul (x y : o.Pi) : o.Pi :=
  Quotient.liftOn₂ x y (fun u v => o.cls (u.property.join v.property))
    (fun a _ c _ h k => (o.equal _ _).mpr (Deform.join a.property c.property h k))

theorem mult (z : Route n o.home o.home w) (u : Route n o.home o.home x) :
    o.mul (o.cls z) (o.cls u)=o.cls (z.join u) := rfl

theorem assoc' (x y z : o.Pi) : o.mul (o.mul x y) z=o.mul x (o.mul y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  apply (o.equal ((a.property.join b.property).join c.property)
    (a.property.join (b.property.join c.property))).mpr
  rw [List.append_assoc];exact .ident
theorem left' (x : o.Pi) : o.mul o.unit x=x := by
  exact Quotient.inductionOn x (fun _ => rfl)
theorem right' (x : o.Pi) : o.mul x o.unit=x := by
  refine Quotient.inductionOn x ?_
  intro a
  apply (o.equal (a.property.join (Route.nil o.good o.size)) a.property).mpr
  rw [List.append_nil];exact .ident

theorem inverseExists (x : o.Pi) : ∃ y, o.mul x y=o.unit ∧ o.mul y x=o.unit := by
  refine Quotient.inductionOn x ?_
  intro a
  refine ⟨o.cls a.property.rev,?_,?_⟩
  · exact (o.equal (a.property.join a.property.rev) _).mpr (Deform.roundTrip a.property)
  · exact (o.equal (a.property.rev.join a.property) _).mpr (Deform.otherWay a.property)

noncomputable instance group : Grp o.Pi where
  one := o.unit
  mul := o.mul
  inv x := Classical.choose (o.inverseExists x)
  assoc := o.assoc'
  left := o.left'
  right := o.right'
  rinv x := (Classical.choose_spec (o.inverseExists x)).1
  linv x := (Classical.choose_spec (o.inverseExists x)).2

theorem concat (z : Route n o.home o.home w) (u : Route n o.home o.home x) :
    o.cls z*o.cls u=o.cls (z.join u) := rfl

end Origin
end FourByFour.Compression
end FileLoops

/- Original file Attach.lean -/
section FileAttach
/- Attach paths to a common origin. The connector depends only on
   the occupied set, so that an edge has a value in the actual loop
   group independent of the way its source is listed. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

noncomputable section
def firstPath (P : List Move → Prop) : List Move := by
  classical
  exact if P [] then [] else if h : ∃ w, P w then Classical.choose h else []

theorem firstPath_ok {P : List Move → Prop} (h : ∃ w, P w) : P (firstPath P) := by
  unfold firstPath
  split
  · assumption
  · exact Classical.choose_spec h

namespace Origin
variable (o : Origin n)
def road (s : Board) := firstPath (Route n o.home s)
theorem leads (g : Good s) (l : s.length=n) : Route n o.home s (o.road s) := by
  obtain ⟨w,t,e,z,_⟩ := (connected n o.good g (o.size.trans l.symm)).there _ (List.Perm.refl _)
  exact firstPath_ok ⟨w,o.good,o.size,t,e,z⟩

theorem same (h : s.Perm t) : o.road s=o.road t := by
  apply congrArg firstPath
  funext w
  exact propext ⟨fun p => p.aim h,fun p => p.aim h.symm⟩

theorem here : o.road o.home=[] := by
  unfold road firstPath
  rw [ite_eq_left (Route.nil o.good o.size)]

def wrap (p : Route n s t w) : o.Pi :=
  o.cls (((o.leads p.valid p.size).join p).join (o.leads p.finish.1 p.finish.2).rev)

theorem wraps (u : Route n s t w) (v : Route n s t x) (h : Deform n s w x) :
    o.wrap u=o.wrap v := by
  unfold wrap
  apply (o.equal _ _).mpr
  exact Deform.join ((o.leads u.valid u.size).join u) ((o.leads u.valid u.size).join v)
    (Deform.join (o.leads u.valid u.size) (o.leads u.valid u.size) .ident h) .ident

theorem wrapsSame (u : Route n s t w) {r' : Board} (v : Route n r r' w)
    (h : s.Perm r) (k : t.Perm r') : o.wrap u=o.wrap v := by
  unfold wrap
  apply (o.equal _ _).mpr
  rw [o.same h,o.same k];exact .ident

theorem wrapNil (g : Good s) (l : s.length=n) : o.wrap (Route.nil g l)=1 := by
  unfold wrap
  change _=o.cls (Route.nil o.good o.size)
  apply (o.equal _ _).mpr
  rw [List.append_nil]
  exact Deform.roundTrip (o.leads g l)

theorem wrapLoop (p : Route n o.home o.home w) : o.wrap p=o.cls p := by
  unfold wrap
  apply (o.equal _ _).mpr
  rw [o.here,List.nil_append,show undo []=[] from rfl,List.append_nil]
  exact .ident

theorem wrapMul (a : Route n s t w) (b : Route n t r x) :
    o.wrap a*o.wrap b=o.wrap (a.join b) := by
  have u := o.leads a.valid a.size
  have v := o.leads b.valid b.size
  have d := o.leads b.finish.1 b.finish.2
  have h := Deform.join (v.rev.join v) (Route.nil b.valid b.size) (Deform.otherWay v)
    (Deform.ident (s:=t) (w:=x++undo (o.road r)))
  have m := Deform.join (u.join a) (u.join a) .ident h
  unfold wrap;rw [o.concat]
  apply (o.equal _ _).mpr
  simp only [List.append_assoc,List.nil_append] at m ⊢
  exact m

end Origin
end
end FourByFour.Compression
end FileAttach

/- Original file Based.lean -/
section FileBased
/- Test paths with the group of the physical grid itself.
   Each elementary equality used here is an explicit deformation. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

noncomputable section
namespace Origin
variable (o : Origin n)

def value (s : Board) (a b : Nat) : o.Pi := by
  classical
  exact if p : Legal n s a b then o.wrap p.route else 1

theorem value_of (p : Legal n s a b) : o.value s a b=o.wrap p.route := by
  rw [value,dite_eq_left p]

theorem glue (u : Route n s t w) (v : Route n s r x) (e : t.Perm r)
    (h : Deform n s w x) : o.wrap u=o.wrap v := by
  exact (o.wraps u (v.aim e.symm) h).trans (o.wrapsSame _ v (List.Perm.refl _) e)

def physicalWeights : Weights n o.Pi where
  w := o.value
  names := by
    intro s t a b p e
    rw [o.value_of p,o.value_of (p.perm e)]
    exact o.wrapsSame _ _ e (e.map _)
  invert := by
    intro s a b p
    rw [o.value_of p,o.value_of p.reverse,o.wrapMul,← o.wrapNil p.board p.size]
    exact o.glue _ _ (by rw [p.undo]) (.back p)
  square := by
    intro s a b c d p q h k
    rw [o.value_of p,o.value_of q,o.value_of (p.survives q h k),
      o.value_of (q.survives p (Ne.symm h) (Ne.symm k)),o.wrapMul,o.wrapMul]
    exact o.glue _ _ (by rw [p.twoWays q h]) (.two p q h k)

theorem physicalFace : Face o.physicalWeights := by
  intro s a c p q h k
  obtain ⟨x,y,e⟩ := corner p q h k
  change o.value _ _ _*o.value _ _ _=o.value _ _ _*o.value _ _ _
  rw [o.value_of p,o.value_of q,o.value_of x,o.value_of y,o.wrapMul,o.wrapMul]
  exact o.glue _ _ (by rw [e]) (.one p q h k)

theorem follow_actual (z : Route n s t w) :
    o.physicalWeights.energy s w=o.wrap z := by
  induction w generalizing s with
  | nil =>
    obtain ⟨r,h,p⟩ := z.plays
    have e : s=r := Option.some.inj p
    subst r
    exact (o.wrapNil z.valid z.size).symm.trans
      (o.wrapsSame _ z (List.Perm.refl _) h.symm)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨r,k,h⟩ := z.plays
    obtain ⟨p,j⟩ := unstep z.valid z.size h
    have rest : Route n (go s a b) t w := ⟨p.valid,p.size',_,k,j⟩
    rw [Weights.energy,ih rest]
    change o.value s a b*o.wrap rest=o.wrap z
    rw [o.value_of p,o.wrapMul]

theorem based (hn : admitN n) (h : Route n o.home o.home w)
    (k : Route n o.home o.home x) :
    product n o.home w=product n o.home x ↔ Deform n o.home w x := by
  refine ⟨?_,Deform.stable hn⟩
  obtain ⟨_,a,b⟩ := h.plays
  obtain ⟨_,c,d⟩ := k.plays
  intro e
  have z := (all_grid_tests hn o.good o.size b d (a.symm.trans c)).mp e
    o.Pi o.physicalWeights o.physicalFace
  rw [o.follow_actual h,o.follow_actual k,o.wrapLoop h,o.wrapLoop k] at z
  exact (o.equal _ _).mp z

end Origin
end
#print axioms Origin.based
end FourByFour.Compression
end FileBased

/- Original file EditHomology.lean -/
section FileEditHomology
/- Abelianization by elementary relations directly on labelled
   move lists. No presentation key, pure subgroup or trace appears
   in this definition. Only whole based labelled loops commute. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

inductive Abel (n : Nat) (s : Board) : List Move → List Move → Prop
  | edit {p q : _} : Deform n s p q → Abel n s p q
  | symm {p q : _} : Abel n s p q → Abel n s q p
  | trans {p q w : _} : Abel n s p q → Abel n s q w → Abel n s p w
  | join {p q w x : _} : play s p=some s → play s q=some s →
      play s w=some s → play s x=some s → Abel n s p q → Abel n s w x →
      Abel n s (p++w) (q++x)
  | commute {p q : _} : play s p=some s → play s q=some s →
      Abel n s (p++q) (q++p)

theorem closedJoin (h : play s w=some s) (u : play s p=some s) : play s (w++p)=some s :=
  (Motion.append h p 0).1.trans u

namespace Abel
theorem endpoint (h : Abel n s p q) : play s p=play s q := by
  induction h with
  | edit e => exact e.endpoint
  | symm _ f => exact f.symm
  | trans _ _ f g => exact f.trans g
  | join a b c d _ _ _ _ => exact (closedJoin a c).trans (closedJoin b d).symm
  | commute a b => exact (closedJoin a b).trans (closedJoin b a).symm

theorem addGrade (hn : admitN n) (g : Good s) (l : s.length=n)
    (a : play s p=some s) (b : play s q=some s) :
    grade hn s (p++q)=grade hn s p*grade hn s q := by
  unfold grade
  rw [(Motion.append a q n).2,Ab.combine _ _ _ (pure_path hn g l a) (pure_path hn g l b)]

theorem stable (hn : admitN n) (g : Good s) (l : s.length=n) (e : Abel n s p q) :
    grade hn s p=grade hn s q := by
  induction e with
  | edit d => unfold grade;rw [d.stable hn]
  | symm _ f => exact f.symm
  | trans _ _ f h => exact f.trans h
  | join a b c d _ _ f h => rw [addGrade hn g l a c,addGrade hn g l b d,f,h]
  | commute a b =>
    rw [addGrade hn g l a b,addGrade hn g l b a]
    exact Ab.comm _ _ _
end Abel

namespace Origin
variable (o : Origin n)
abbrev Named := {w : List Move // play o.home w=some o.home}
def abelianEdits : Setoid o.Named where
  r a b := Abel n o.home a.val b.val
  iseqv := ⟨fun _ => Abel.edit .ident,fun h => Abel.symm h,fun h j => Abel.trans h j⟩

def H := Quotient o.abelianEdits
def box (z : play o.home w=some o.home) : o.H := Quotient.mk o.abelianEdits ⟨w,z⟩

theorem box_eq (z : play o.home w=some o.home) (u : play o.home x=some o.home) :
    o.box z=o.box u ↔ Abel n o.home w x :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def zero : o.H := o.box (w:=[]) rfl
def plus (x y : o.H) : o.H :=
  Quotient.liftOn₂ x y (fun u v => o.box (closedJoin u.property v.property))
    (fun a b c d h k => (o.box_eq _ _).mpr (Abel.join a.property c.property
      b.property d.property h k))

theorem namedRoute (z : play o.home w=some o.home) : Route n o.home o.home w :=
  ⟨o.good,o.size,_,List.Perm.refl _,z⟩

theorem subExists (x : o.H) : ∃ y, o.plus x y=o.zero ∧ o.plus y x=o.zero := by
  refine Quotient.inductionOn x ?_
  intro a
  have p := a.property
  have q := undo_play p
  refine ⟨o.box q,?_,?_⟩
  · exact (o.box_eq (closedJoin p q) _).mpr (.edit (.roundTrip (o.namedRoute p)))
  · exact (o.box_eq (closedJoin q p) _).mpr (.edit (.otherWay (o.namedRoute p)))

noncomputable instance homologyGroup : Grp o.H where
  one := o.zero
  mul := o.plus
  inv x := Classical.choose (o.subExists x)
  assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply (o.box_eq (closedJoin (closedJoin a.property b.property) c.property)
      (closedJoin a.property (closedJoin b.property c.property))).mpr
    rw [List.append_assoc];exact .edit .ident
  left x := Quotient.inductionOn x (fun _ => rfl)
  right x := by
    refine Quotient.inductionOn x ?_
    intro a
    apply (o.box_eq (closedJoin a.property (show play o.home []=some o.home from rfl))
      a.property).mpr
    rw [List.append_nil];exact .edit .ident
  rinv x := (Classical.choose_spec (o.subExists x)).1
  linv x := (Classical.choose_spec (o.subExists x)).2

theorem ab (x y : o.H) : Comm x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact (o.box_eq (closedJoin a.property b.property) (closedJoin b.property a.property)).mpr
    (.commute a.property b.property)

theorem glueBox (z : play o.home w=some o.home) (u : play o.home x=some o.home) :
    o.box z*o.box u=o.box (closedJoin z u) := rfl

end Origin
end FourByFour.Compression
end FileEditHomology

/- Original file FromLoops.lean -/
section FileFromLoops
/- Lifting every pure element at an arbitrary starting board gives
   a section into labelled loops. Equal products give elementary
   deformations. This identifies the two abelian quotients. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

noncomputable section
namespace Origin
variable (o : Origin n)
def represents (x : (book n).Group) (w : List Move) :=
  play o.home w=some o.home ∧ product n o.home w=x

def chooseLoop (x : (book n).Group) : o.H := by
  classical
  exact if a : ∃ w, o.represents x w then o.box (Classical.choose_spec a).1 else 1

theorem chosen (hn : admitN n) (a : play o.home w=some o.home) :
    o.chooseLoop (product n o.home w)=o.box a := by
  have t : ∃ v, o.represents (product n o.home w) v := ⟨w,a,rfl⟩
  rw [chooseLoop,dite_eq_left t]
  apply (o.box_eq _ _).mpr
  have b := Classical.choose_spec t
  exact .edit ((o.based hn (o.namedRoute b.1) (o.namedRoute a)).mp b.2)

def seen (hn : admitN n) : Observer (coordinates (detector hn)) o.H where
  ab := o.ab
  see := o.chooseLoop
  join := by
    intro x y e g
    obtain ⟨p,m,rfl⟩ := Motion.lift hn o.good o.size x e
    obtain ⟨q,l,rfl⟩ := Motion.lift hn o.good o.size y g
    rw [← (Motion.append m q n).2,o.chosen hn (closedJoin m l),
      o.chosen hn m,o.chosen hn l,o.glueBox]

theorem exact_edits (hn : admitN n) (a : play o.home w=some o.home)
    (b : play o.home x=some o.home) :
    Abel n o.home w x ↔ grade hn o.home w=grade hn o.home x := by
  refine ⟨Abel.stable hn o.good o.size,?_⟩
  intro h
  have e := congrArg (Ab.descend _ (o.seen hn)).f h
  unfold grade at e
  rw [Ab.computes _ _ _ (pure_path hn o.good o.size a),
    Ab.computes _ _ _ (pure_path hn o.good o.size b)] at e
  change o.chooseLoop (product n o.home w)=o.chooseLoop (product n o.home x) at e
  rw [o.chosen hn a,o.chosen hn b] at e
  exact (o.box_eq _ _).mp e

def rankClass (hn : admitN n) : Hom o.H (Ab.Group (coordinates (detector hn))) where
  f := Quotient.lift (s:=o.abelianEdits) (fun a => grade hn o.home a.val)
    (fun _ _ h => Abel.stable hn o.good o.size h)
  prod := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b => Abel.addGrade hn o.good o.size a.property b.property

theorem total (hn : admitN n) (x : Ab.Group (coordinates (detector hn))) :
    ∃ y : o.H, (o.rankClass hn).f y=x ∧ ∀ z, (o.rankClass hn).f z=x → z=y := by
  obtain ⟨w,p,rfl⟩ := Motion.onto hn o.good o.size x
  refine ⟨o.box p,rfl,?_⟩
  intro z
  refine Quotient.inductionOn z ?_
  intro a h
  exact (o.box_eq a.property p).mpr ((o.exact_edits hn a.property p).mpr h)

end Origin
end

#print axioms Origin.exact_edits
#print axioms Origin.total
end FourByFour.Compression
end FileFromLoops

/- Original file GridResult.lean -/
section FileGridResult
/- Integral classification for the quotient generated by actual
   moves, local grid deformations and commutation of labelled loops.
   Both displayed winding maps use the convention in Witness.lean. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

noncomputable section
namespace Origin

def for12 (o : Origin 12) (x : o.H) : Answer12 :=
  fun a => -Dozen.wind ((o.rankClass (Or.inl rfl)).f x) a
def for13 (o : Origin 13) (x : o.H) : Answer13 :=
  result13 ((o.rankClass (Or.inr rfl)).f x)

theorem grid12 (o : Origin 12) : IsAdditiveIso o.for12 sum12 := by
  apply isoOfUnique
  · intro x y;funext a
    let c : Hom o.H Dozen.Lattice := o.rankClass (Or.inl rfl)
    change -Dozen.wind (c.f (x*y)) a= -Dozen.wind (c.f x) a+ -Dozen.wind (c.f y) a
    rw [c.prod,iso12.1]
    unfold sum12;omega
  intro f
  obtain ⟨z,v,h⟩ := Dozen.twelve (fun i => -f i)
  obtain ⟨w,t,j⟩ := o.total (Or.inl rfl) z
  refine ⟨w,?_,?_⟩
  · funext a;rw [for12,t,v,Int.neg_neg]
  · intro x g
    apply j
    apply h
    funext a
    have l := congrFun g a
    change -Dozen.wind _ a=f a at l
    exact (Int.neg_neg _).symm.trans (congrArg Neg.neg l)

theorem grid13 (o : Origin 13) : IsAdditiveIso o.for13 sum13 := by
  apply isoOfUnique
  · intro x y;rw [for13,Hom.prod];exact iso13.1 _ _
  rintro ⟨f,b⟩
  obtain ⟨z,⟨v,u⟩,h⟩ := More.thirteen f b
  obtain ⟨w,t,j⟩ := o.total (Or.inr rfl) z
  refine ⟨w,?_,?_⟩
  · rw [for13,t];exact Prod.ext v u
  · intro x g;apply j;exact h _ (congrArg Prod.fst g) (congrArg Prod.snd g)

theorem count12 (o : Origin 12) (p : play o.home w=some o.home) :
    requests12 o.home (o.for12 (o.box p)) w := by
  intro a ha b hb k i j
  have e : a≠b := by intro f;subst b;have := k.lt;omega
  have l := winding (n:=12) (Or.inl rfl) o.good o.size p ha hb e
  rw [i,j] at l
  change turns a b w= -observe (detector (n:=12) (Or.inl rfl))
    (grade (n:=12) (Or.inl rfl) o.home w) k.i k.j
  unfold grade;rw [l,Int.neg_neg]

theorem count13 (o : Origin 13) (p : play o.home w=some o.home) :
    requests13 o.home (o.for13 (o.box p)) w := by
  refine ⟨rfl,?_⟩
  intro a ha b hb k i j
  have e : a≠b := by intro f;subst b;have := k.lt;omega
  have l := winding (n:=13) (Or.inr rfl) o.good o.size p ha hb e
  rw [i,j] at l
  change turns a b w= -observe (detector (n:=13) (Or.inr rfl))
    (grade (n:=13) (Or.inr rfl) o.home w) k.i k.j
  unfold grade;rw [l,Int.neg_neg]

end Origin

theorem precise_order :
    ¬Abel 13 start path [] ∧ Abel 13 start (path++path) [] := by
  have g : Good start :=
    ⟨by decide +kernel,by
      have t : start.all (fun i => decide (i<16))=true := by decide +kernel
      exact fun i h => of_decide_eq_true (List.all_eq_true.mp t i h)⟩
  let o : Origin 13 := ⟨start,g,rfl⟩
  have l : play o.home path=some o.home := legal_closed
  have z : grade (n:=13) (Or.inr rfl) o.home []=1 := by
    unfold grade;rw [product,Ab.take_box _ _ (Action.unit _)];rfl
  constructor
  · intro h
    exact twice_only.1 (((o.exact_edits (Or.inr rfl) l (w:=path) (x:=[]) rfl).mp h).trans z)
  · exact (o.exact_edits (Or.inr rfl) (closedJoin l l) (x:=[]) rfl).mpr
      (twice_only.2.trans z.symm)

theorem grid_homology :
    Exactly Strip.Pair 66 ∧ Exactly Pair13 78 ∧
    (∀ o : Origin 12, IsAdditiveIso o.for12 sum12 ∧
      ∀ (w : List Move) (h : play o.home w=some o.home), requests12 o.home (o.for12 (o.box h)) w) ∧
    (∀ o : Origin 13, IsAdditiveIso o.for13 sum13 ∧
      ∀ (w : List Move) (h : play o.home w=some o.home), requests13 o.home (o.for13 (o.box h)) w) ∧
    path.length=16 ∧ play start path=some start ∧
    (∀ i∈start, ∀ j∈start, i<j → turns i j path=0) ∧
    ¬Abel 13 start path [] ∧ Abel 13 start (path++path) [] :=
  ⟨discrete_result.1,discrete_result.2.1,fun o => ⟨o.grid12,fun _ => o.count12⟩,
    fun o => ⟨o.grid13,fun _ => o.count13⟩,rfl,legal_closed,
    fun _ h _ k l => winding_zero h k l,precise_order⟩

end
#print axioms grid_homology
end FourByFour.Compression
end FileGridResult

/- Original file PermuteLabels.lean -/
section FilePermuteLabels
/- Adjacent rank exchanges give all rearrangements, not merely
   the permutation detected by a prescribed word. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

theorem adjacentLifts (hn : admitN n) :
    ∃ g, Adjacent (coordinates (detector hn)) n g := by
  rcases hn with rfl|rfl
  · exact ⟨Dozen.board.step,Dozen.board.adjacent⟩
  · exact ⟨More.board.raw,More.board.raw_action⟩

variable {G : Type} [Grp G] {A : Action G} {g : Nat → G}
def exch (a b j : Nat) := if j=a then b else if j=b then a else j

theorem pairLift (z : Adjacent A n g) (l : 1≤a) (t : a<b) (h : b≤n) :
    ∃ x, ∀ i, A.act x i=exch a b i := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases j : a=b
    · subst b;exact ⟨g a,z a l h⟩
    obtain ⟨x,q⟩ := ih (by omega) (by omega)
    refine ⟨g b*x*g b,?_⟩
    intro i
    rw [A.comp,A.comp,z b (by omega) h,z b (by omega) h,q]
    unfold swapAt exch
    repeat' first | omega | split

theorem pairEither (z : Adjacent A n g) (l : 1≤a ∧ a≤n) (h : 1≤b ∧ b≤n) :
    ∃ x, ∀ i, A.act x i=exch a b i := by
  by_cases eq : a=b
  · subst a;refine ⟨1,fun i => ?_⟩;rw [A.unit];unfold exch;split <;> simp_all
  rcases Nat.lt_or_gt_of_ne eq with lt|lt
  · exact pairLift z l.1 lt h.2
  obtain ⟨x,k⟩ := pairLift z h.1 lt l.2
  refine ⟨x,fun i => ?_⟩
  rw [k];unfold exch
  repeat' first | omega | split

theorem lists (z : Adjacent A n g) (p : s.Perm t) (u : s.Nodup)
    (r : ∀ x∈s, 1≤x ∧ x≤n) : ∃ x, s.map (A.act x)=t ∧ ∀ i∉s, A.act x i=i := by
  induction p with
  | nil => exact ⟨1,rfl,fun i _ => A.unit i⟩
  | @cons a s t e ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp u
    obtain ⟨x,m,f⟩ := ih nd (fun i h => r i (List.mem_cons_of_mem _ h))
    refine ⟨x,by rw [List.map_cons,m,f _ no],fun i h => ?_⟩
    exact f _ (fun a => h (List.mem_cons_of_mem _ a))
  | swap a b s =>
    obtain ⟨k,d⟩ := List.nodup_cons.mp u
    have d' := (List.nodup_cons.mp d).1
    have e : b≠a := fun h => k (List.mem_cons.mpr (Or.inl h))
    obtain ⟨x,m⟩ := pairEither z (r a (by simp)) (r b (by simp))
    have ff (i : Nat) (d : i≠a) (l : i≠b) : A.act x i=i := by
      rw [m];simp [exch,d,l]
    have v : s.map (A.act x)=s := by
      apply Eq.trans _ (List.map_id s)
      exact List.map_congr_left (fun i u => ff i
        (fun l => d' (l ▸ u)) (fun l => k (List.mem_cons_of_mem _ (l ▸ u))))
    refine ⟨x,?_,?_⟩
    · rw [List.map_cons,List.map_cons,v,m,m];simp [exch,e]
    · intro i p;simp at p;exact ff _ p.2.1 p.1
  | @trans s t y e _ ih jh =>
    obtain ⟨x,k,f⟩ := ih u r
    obtain ⟨v,m,q⟩ := jh (e.nodup_iff.mp u) (fun i h => r _ (e.mem_iff.mpr h))
    refine ⟨x*v,?_,?_⟩
    · have he : A.act (x*v)=A.act v ∘ A.act x := funext (A.comp x v)
      rw [he,← List.map_map,k,m]
    · intro i h;rw [A.comp,f i h,q i (fun w => h (e.mem_iff.mpr w))]

end FourByFour.Compression
end FilePermuteLabels

/- Original file Reachable.lean -/
section FileReachable
/- Every legal labelled placement lies in one and the same
   component. This step matters for the homology of the entire space. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

theorem rankFaithful (g : Good s) (l : r⊆s) (h : t⊆s)
    (e : r.map (rank s)=t.map (rank s)) : r=t := by
  induction r generalizing t with
  | nil => simpa using e.symm
  | cons x r ih =>
    cases t with
    | nil => contradiction
    | cons y t =>
      have f := l (List.mem_cons_self ..)
      have j := h (List.mem_cons_self ..)
      rw [List.map_cons,List.map_cons,List.cons.injEq] at e
      have a := Across.before_iff g f j
      have b := Across.before_iff g j f
      have i : x=y := inject (g.on _ f) (g.on _ j) (by omega)
      rw [List.cons.injEq];refine ⟨i,?_⟩
      exact ih (fun _ m => l (List.mem_cons_of_mem _ m))
        (fun _ m => h (List.mem_cons_of_mem _ m)) e.2

theorem ranksAct (hn : admitN n) (gs : Good s) (l : s.length=n)
    (a : play s w=some t) (p : s.Perm t) :
    (s.map (rank s)).map ((coordinates (detector hn)).act (product n s w))=
      t.map (rank s) := by
  have e := Spin.play_map a
  rw [List.map_map]
  conv => rhs;rw [← e,List.map_map]
  apply List.map_congr_left
  intro x hx
  have sz : 2≤n := by rcases hn with rfl | rfl <;> decide
  obtain ⟨y,hy,q⟩ := covers gs (if rank s x=1 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
  have ne : x≠y := by intro h;subst y;split at q <;> omega
  exact (evaluate hn gs l a hx hy ne).1.trans (rank_perm p _).symm

theorem permute (hn : admitN n) (gs : Good s) (sz : s.length=n) (e : s.Perm t) :
    ∃ w, play s w=some t := by
  obtain ⟨g,h⟩ := adjacentLifts hn
  have all : ∀ x ∈ s.map (rank s), 1≤x ∧ x≤n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [← sz];exact lowRank hy
  obtain ⟨x,v,_⟩ := lists h (e.map (rank s)) (inOrder gs) all
  obtain ⟨w,t',p,r,rfl⟩ := cover hn gs sz x s (List.Perm.refl _)
  have j := (ranksAct hn gs sz r p).symm.trans v
  have eq := rankFaithful gs (fun _ y => p.mem_iff.mpr y) (fun _ y => e.mem_iff.mpr y) j
  exact ⟨w,r.trans (congrArg some eq)⟩

theorem labelled_connected (hn : admitN n) (gs : Good s) (gt : Good t)
    (l : s.length=n) (u : t.length=n) : ∃ w, play s w=some t := by
  obtain ⟨w,r,k,b,_⟩ := (connected n gs gt (l.trans u.symm)).there s (List.Perm.refl _)
  obtain ⟨x,p⟩ := permute hn (gt.perm k) (k.length_eq.symm.trans u) k.symm
  exact ⟨w++x,(Motion.append b x n).1.trans p⟩

#print axioms labelled_connected
end FourByFour.Compression
end FileReachable

/- Original file CellChains.lean -/
section FileCellChains
/- Integer one-chains on the labelled graph. Orientation encodes
   sign and repetitions encode multiplicity. Vertex balance is stated
   on full label lists. The relation below uses only the boundaries
   of physical squares, inverse cancellation and reordering. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
namespace Cells

structure Dart where
  src : Board
  a : Nat
  b : Nat

def Dart.dst (d : Dart) := go d.src d.a d.b
abbrev Line := List Dart
def allowed (n : Nat) (c : Line) := ∀ d ∈ c, Legal n d.src d.a d.b
def traceLine (s : Board) : List Move → Line
  | [] => []
  | (a,b)::w => ⟨s,a,b⟩::traceLine (go s a b) w

def Balanced (c : Line) := (c.map Dart.src).Perm (c.map Dart.dst)
def Cycle (n : Nat) (c : Line) := allowed n c ∧ Balanced c

inductive Same (n : Nat) : Line → Line → Prop
  | reorder {c d : _} : c.Perm d → Same n c d
  | symm {c d : _} : Same n c d → Same n d c
  | trans {c d e : _} : Same n c d → Same n d e → Same n c e
  | add {c d e f : _} : Same n c d → Same n e f → Same n (c++e) (d++f)
  | cancel {s a b : _} : Legal n s a b → Same n (traceLine s [(a,b),(b,a)]) []
  | square {s a b c d : _} : Legal n s a b → Legal n s c d → a≠c → b≠d →
      Same n (traceLine s [(a,b),(c,d)]) (traceLine s [(c,d),(a,b)])
  | tile {s a c : _} : Legal n s a (a+4) → Legal n s a c → a/4=c/4 → c+4∉s →
      Same n (traceLine s [(a,a+4),(a+4,c+4)]) (traceLine s [(a,c),(c,c+4)])

theorem refl {c : Line} : Same n c c := .reorder (List.Perm.refl _)

theorem walkSum (h : play s p=some t) (q : List Move) :
    traceLine s (p++q)=traceLine s p++traceLine t q := by
  induction p generalizing s with
  | nil => have e : s=t := Option.some.inj h;subst t;rfl
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [List.cons_append,traceLine,traceLine,List.cons_append,ih (s:=go s a b) (Spin.play_cons h).2.2.2]

theorem walkAllowed (g : Good s) (l : s.length=n) (h : play s p=some t) :
    allowed n (traceLine s p) ∧
      (t::(traceLine s p).map Dart.src).Perm (s::(traceLine s p).map Dart.dst) := by
  induction p generalizing s with
  | nil =>
    have e : s=t := Option.some.inj h;subst t
    exact ⟨fun _ h => False.elim (by contradiction),List.Perm.refl _⟩
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨j,k⟩ := unstep g l h
    obtain ⟨u,v⟩ := ih j.valid j.size' k
    constructor
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|r
      · exact j
      · exact u _ r
    · exact (List.Perm.swap _ _ _).trans (v.cons s)

theorem cycleOf (g : Good s) (l : s.length=n) (h : play s p=some s) :
    Cycle n (traceLine s p) :=
  ⟨(walkAllowed g l h).1,(walkAllowed g l h).2.cons_inv⟩

theorem defSame (h : Deform n s p q) : Same n (traceLine s p) (traceLine s q) := by
  suffices j : ∀ t, s.Perm t → Same n (traceLine t p) (traceLine t q) from j _ (List.Perm.refl _)
  induction h with
  | ident => exact fun _ _ => refl
  | symm _ f => exact fun _ p => (f _ p).symm
  | trans _ _ f g => exact fun _ p => (f _ p).trans (g _ p)
  | join a _ e _ f g =>
    intro r h
    obtain ⟨v,u,m⟩ := (a.rename h).plays
    rw [walkSum m,walkSum ((e.rename h).endpoint.symm.trans m)]
    exact (f _ h).add (g _ u)
  | back p => exact fun _ h => .cancel (p.perm h)
  | two p q j k => exact fun _ h => .square (p.perm h) (q.perm h) j k
  | one p q j k => exact fun _ h => .tile (p.perm h) (q.perm h) j (fun t => k (h.mem_iff.mpr t))

theorem abSame (h : Abel n s p q) : Same n (traceLine s p) (traceLine s q) := by
  induction h with
  | edit e => exact defSame e
  | symm _ ih => exact ih.symm
  | trans _ _ f g => exact f.trans g
  | join a b _ _ _ _ f g => rw [walkSum a,walkSum b];exact f.add g
  | commute a b => rw [walkSum a,walkSum b];exact .reorder List.perm_append_comm

end Cells
end FourByFour.Compression
end FileCellChains

/- Original file CellValue.lean -/
section FileCellValue
/- Lift a directed edge to a based labelled loop. Every approach
   ends with the prescribed ordering of labels, even at a non-base
   board. The final value is invariant under cellular relations. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
open Cells
noncomputable section
namespace Origin
variable (o : Origin n)

def approach (t : Board) := firstPath (fun w => play o.home w=some t)

theorem toVertex (hn : admitN n) (gt : Good t) (l : t.length=n) :
    play o.home (o.approach t)=some t :=
  firstPath_ok (labelled_connected hn o.good gt o.size l)

theorem atHome : o.approach o.home=[] := by
  unfold approach firstPath
  rw [ite_eq_left (show play o.home []=some o.home from rfl)]

def circle (s t : Board) (w : List Move) :=
  (o.approach s++w)++undo (o.approach t)

theorem circle_closed (hn : admitN n) (gs : Good s) (l : s.length=n)
    (e : play s w=some t) : play o.home (o.circle s t w)=some o.home := by
  have gt := runEnd gs l e
  have a := o.toVertex hn gs l
  have b := o.toVertex hn gt.1 gt.2
  exact (Motion.append ((Motion.append a w n).1.trans e) (undo _) n).1.trans (undo_play b)

def liftCell (hn : admitN n) (g : Good s) (l : s.length=n) (e : play s w=some t) :=
  o.box (o.circle_closed hn g l e)

theorem liftEqual (hn : admitN n) (g : Good s) (l : s.length=n)
    (a : play s p=some t) (b : play s q=some t) (e : Deform n s p q) :
    o.liftCell hn g l a=o.liftCell hn g l b := by
  have route : Route n o.home s (o.approach s) :=
    ⟨o.good,o.size,_,List.Perm.refl _,o.toVertex hn g l⟩
  apply (o.box_eq _ _).mpr
  exact .edit (.join (route.join ⟨g,l,_,List.Perm.refl _,a⟩)
    (route.join ⟨g,l,_,List.Perm.refl _,b⟩) (.join route route .ident e) .ident)

theorem liftEmpty (hn : admitN n) (gs : Good s) (l : s.length=n) :
    o.liftCell hn gs l (w:=[]) (t:=s) rfl=1 := by
  change o.box _=o.box (w:=[]) rfl
  apply (o.box_eq _ _).mpr
  rw [circle,List.append_nil]
  exact .edit (.roundTrip (t:=s) ⟨o.good,o.size,_,List.Perm.refl _,o.toVertex hn gs l⟩)

theorem liftSum (hn : admitN n) (gs : Good s) (l : s.length=n)
    (a : play s p=some t) (b : play t q=some r) :
    let gt := runEnd gs l a
    o.liftCell hn gs l a*o.liftCell hn gt.1 gt.2 b=
      o.liftCell hn gs l ((Motion.append a q n).1.trans b) := by
  have u : Route n o.home t (o.approach s++p) :=
    ⟨o.good,o.size,_,List.Perm.refl _,(Motion.append (o.toVertex hn gs l) p n).1.trans a⟩
  have v : Route n o.home t (o.approach t) :=
    ⟨o.good,o.size,_,List.Perm.refl _,o.toVertex hn u.finish.1 u.finish.2⟩
  have h := Deform.join (v.rev.join v) (Route.nil u.finish.1 u.finish.2) (Deform.otherWay v)
    (Deform.ident (s:=t) (w:=q++undo (o.approach r)))
  have e := Deform.join u u .ident h
  dsimp only [liftCell]
  rw [o.glueBox]
  apply (o.box_eq _ _).mpr
  apply Abel.edit
  simp only [circle,List.append_assoc,List.nil_append] at e ⊢
  exact e

def amount (hn : admitN n) (d : Dart) : o.H := by
  classical
  exact if h : Legal n d.src d.a d.b then
    o.liftCell hn h.board h.size (w:=[(d.a,d.b)]) (t:=d.dst) (runStep h []) else 1

def flux (hn : admitN n) : Line → o.H
  | [] => 1
  | d::xs => o.amount hn d*flux hn xs

theorem flux_path (hn : admitN n) (gs : Good s) (l : s.length=n)
    (a : play s p=some t) :
    o.flux hn (traceLine s p)=o.liftCell hn gs l a := by
  induction p generalizing s with
  | nil =>
    have e : s=t := Option.some.inj a
    subst t;exact (o.liftEmpty hn gs l).symm
  | cons m p ih =>
    obtain ⟨x,y⟩ := m
    obtain ⟨u,v⟩ := unstep gs l a
    rw [traceLine,flux,amount,dite_eq_left u,ih u.valid u.size' v]
    exact o.liftSum hn gs l (q:=p) (p:=[(x,y)]) (t:=go s x y) (runStep u []) v

theorem flux_loop (hn : admitN n) (a : play o.home p=some o.home) :
    o.flux hn (traceLine o.home p)=o.box a := by
  rw [o.flux_path hn o.good o.size a]
  apply (o.box_eq _ _).mpr
  rw [circle,o.atHome,List.nil_append,show undo []=[] from rfl,List.append_nil];exact .edit .ident

end Origin
end
end FourByFour.Compression
end FileCellValue

/- Original file Boundaries.lean -/
section FileBoundaries
/- Charges of one-chains descend through each boundary generator. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
open Cells
noncomputable section
namespace Origin
variable (o : Origin n)

theorem flux_app (hn : admitN n) (e f : Line) :
    o.flux hn (e++f)=o.flux hn e * o.flux hn f := by
  induction e with
  | nil => simp only [List.nil_append,flux,left]
  | cons d t ih => rw [List.cons_append,flux,flux,ih,assoc]

theorem flux_perm (hn : admitN n) {e f : Line} (h : e.Perm f) : o.flux hn e=o.flux hn f := by
  induction h with
  | nil => rfl
  | cons d _ i => rw [flux,flux,i]
  | swap a b t =>
    simp only [flux,← assoc]
    rw [show o.amount hn b*o.amount hn a=o.amount hn a*o.amount hn b from o.ab _ _]
  | trans _ _ i j => exact i.trans j

theorem flux_move (hn : admitN n) (g : Good s) (l : s.length=n)
    (a : play s p=some t) (e : Deform n s p q) :
    o.flux hn (traceLine s p)=o.flux hn (traceLine s q) := by
  have b := e.endpoint.symm.trans a
  rw [o.flux_path hn g l a,o.flux_path hn g l b]
  exact o.liftEqual hn g l a b e

theorem flux_same (hn : admitN n) {e f : Line} (h : Same n e f) : o.flux hn e=o.flux hn f := by
  induction h with
  | reorder p => exact o.flux_perm hn p
  | symm _ l => exact l.symm
  | trans _ _ l m => exact l.trans m
  | add _ _ l m => rw [o.flux_app,o.flux_app,l,m]
  | cancel p =>
    exact o.flux_move hn p.board p.size (t:=_) (by rw [runStep p,runStep p.reverse];rfl)
      (.back p)
  | square p q e k =>
    exact o.flux_move hn p.board p.size (t:=_)
      (by rw [runStep p,runStep (p.survives q e k)];rfl) (.two p q e k)
  | tile p q e k =>
    exact o.flux_move hn p.board p.size (t:=_)
      (by rw [runStep p,runStep (corner p q e k).1];rfl) (.one p q e k)

theorem loops_iff (hn : admitN n) (a : play o.home p=some o.home)
    (b : play o.home q=some o.home) :
    Same n (traceLine o.home p) (traceLine o.home q) ↔ Abel n o.home p q := by
  refine ⟨?_,abSame⟩
  intro z
  have h := o.flux_same hn z
  rw [o.flux_loop hn a,o.flux_loop hn b] at h
  exact (o.box_eq a b).mp h

end Origin
end
#print axioms Origin.loops_iff
end FourByFour.Compression
end FileBoundaries

/- Original file Collect.lean -/
section FileCollect
/- Every balanced chain is homologous to the edge chain of one
   based loop. The added approach and return paths cancel because
   the target and source lists agree as multisets of labelled boards. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}

open Cells

theorem shiftBlocks {α : Type} (a b c d : List α) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  have h : (b++c).Perm (c++b) := List.perm_append_comm
  simpa only [List.append_assoc] using (h.append_right d).append_left a

theorem shiftThree {α : Type} (a b c d e f : List α) :
    ((a++b++c)++(d++e++f)).Perm ((a++d)++(b++e)++(c++f)) := by
  have h := shiftBlocks (a++b) c (d++e) f
  exact h.trans ((shiftBlocks a b d e).append_right (c++f))

noncomputable section
namespace Origin
variable (o : Origin n)
def outTo (s : Board) := traceLine o.home (o.approach s)
def fromSite (s : Board) := traceLine s (undo (o.approach s))
def padded (d : Line) := d++(d.map Dart.src).flatMap o.outTo++(d.map Dart.dst).flatMap o.fromSite

theorem paired (hn : admitN n) (sites : List Board)
    (z : ∀ s∈sites, Good s ∧ s.length=n) :
    Same n (sites.flatMap o.outTo++sites.flatMap o.fromSite) [] := by
  induction sites with
  | nil => exact refl
  | cons s r ih =>
    obtain ⟨g,l⟩ := z s (List.mem_cons_self ..)
    have u := o.toVertex hn g l
    have h : Route n o.home s (o.approach s) := ⟨o.good,o.size,_,List.Perm.refl _,u⟩
    have e := defSame (Deform.roundTrip h)
    rw [walkSum u] at e
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (Same.reorder (shiftBlocks _ _ _ _)).trans
      (e.add (ih (fun _ x => z _ (List.mem_cons_of_mem _ x))))

theorem strip (hn : admitN n) {d : Line} (h : Cycle n d) : Same n (o.padded d) d := by
  have g : ∀ s∈d.map Dart.src, Good s ∧ s.length=n := by
    intro s p
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp p
    exact ⟨(h.1 j k).board,(h.1 j k).size⟩
  have e := o.paired hn _ g
  have v := List.Perm.flatMap_right o.fromSite (List.Perm.symm h.2)
  unfold padded
  rw [List.append_assoc]
  have k : Same n (d++[]) d := by rw [List.append_nil];exact refl
  exact (refl.add ((refl.add (.reorder v)).trans e)).trans k

theorem putTogether (hn : admitN n) {d : Line} (h : allowed n d) :
    ∃ w, play o.home w=some o.home ∧ Same n (traceLine o.home w) (o.padded d) := by
  induction d with
  | nil => exact ⟨[],rfl,refl⟩
  | cons j d ih =>
    obtain ⟨v,e,z⟩ := ih (fun _ l => h _ (List.mem_cons_of_mem _ l))
    have p := h j (List.mem_cons_self ..)
    have g : play j.src [(j.a,j.b)]=some j.dst := runStep p []
    have a := o.toVertex hn p.board p.size
    have l := o.circle_closed hn p.board p.size g
    have r : (traceLine o.home (o.circle j.src j.dst [(j.a,j.b)])).Perm
        ([j]++o.outTo j.src++o.fromSite j.dst) := by
      rw [circle,walkSum ((Motion.append a [(j.a,j.b)] n).1.trans g),walkSum a]
      exact List.perm_append_comm.append_right _
    refine ⟨_,closedJoin l e,?_⟩
    rw [walkSum l]
    refine ((Same.reorder r).add z).trans ?_
    exact Same.reorder (shiftThree [j] (o.outTo j.src) (o.fromSite j.dst) d
      ((d.map Dart.src).flatMap o.outTo) ((d.map Dart.dst).flatMap o.fromSite))

theorem representCycle (hn : admitN n) {d : Line} (h : Cycle n d) :
    ∃ w, play o.home w=some o.home ∧ Same n (traceLine o.home w) d := by
  obtain ⟨w,e,k⟩ := o.putTogether hn h.1
  exact ⟨w,e,k.trans (o.strip hn h)⟩

theorem flux_complete (hn : admitN n) {d e : Line} (p : Cycle n d) (q : Cycle n e) :
    Same n d e ↔ o.flux hn d=o.flux hn e := by
  refine ⟨o.flux_same hn,?_⟩
  intro f
  obtain ⟨w,a,h⟩ := o.representCycle hn p
  obtain ⟨v,b,k⟩ := o.representCycle hn q
  rw [← o.flux_same hn h,← o.flux_same hn k,o.flux_loop hn a,o.flux_loop hn b] at f
  exact h.symm.trans ((abSame ((o.box_eq a b).mp f)).trans k)

end Origin
end
#print axioms Origin.flux_complete
end FourByFour.Compression
end FileCollect

/- Original file CellGroup.lean -/
section FileCellGroup
/- The quotient of integral cycles by elementary square boundaries.
   Its group law is literal concatenation of the lists of signed
   summands, whether or not the edges form a composable path. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
namespace Cells

variable {c₁ c₂ : Line}
theorem Cycle.sum (a : Cycle n c₁) (b : Cycle n c₂) : Cycle n (c₁++c₂) := by
  constructor
  · intro d e;exact (List.mem_append.mp e).elim (a.1 d) (b.1 d)
  · unfold Balanced
    rw [List.map_append,List.map_append]
    exact List.Perm.append a.2 b.2

def cycles (n : Nat) : Setoid {c : Line // Cycle n c} where
  r a b := Same n a.val b.val
  iseqv := ⟨fun _ => refl,fun h => Same.symm h,fun a b => Same.trans a b⟩

def H1 (_hn : admitN n) := Quotient (cycles n)

def cl (hn : admitN n) (h : Cycle n c₁) : H1 hn := Quotient.mk (cycles n) ⟨c₁,h⟩

theorem cl_eq (hn : admitN n) (a : Cycle n c₁) (b : Cycle n c₂) :
    cl hn a=cl hn b ↔ Same n c₁ c₂ :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
def add (hn : admitN n) (x y : H1 hn) : H1 hn :=
  Quotient.liftOn₂ x y (fun a b => cl hn (a.property.sum b.property))
    (fun _ _ _ _ h k => Quotient.sound (Same.add h k))
def zero (hn : admitN n) : H1 hn :=
  cl hn (c₁:=[]) ⟨fun _ h => False.elim (by contradiction),List.Perm.refl _⟩

def vertex (hn : admitN n) : Origin n :=
  ⟨List.range n,⟨List.nodup_range,fun _ h =>
    Nat.lt_trans (List.mem_range.mp h) (by rcases hn with rfl|rfl <;> decide)⟩,List.length_range⟩

noncomputable section
def readCycle (o : Origin n) (hn : admitN n) : H1 hn → o.H :=
  Quotient.lift (s:=cycles n) (fun c => o.flux hn c.val) (fun _ _ h => o.flux_same hn h)

theorem addRead (o : Origin n) (hn : admitN n) (x y : H1 hn) :
    readCycle o hn (add hn x y)=readCycle o hn x*readCycle o hn y := by
  refine Quotient.inductionOn₂ x y ?_
  exact fun a b => o.flux_app hn a.val b.val

theorem faithful (o : Origin n) (hn : admitN n) (x y : H1 hn)
    (u : readCycle o hn x=readCycle o hn y) : x=y := by
  revert u
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact (cl_eq hn a.property b.property).mpr ((o.flux_complete hn a.property b.property).mpr h)

def tour (o : Origin n) (hn : admitN n) (p : play o.home w=some o.home) : H1 hn :=
  cl hn (cycleOf o.good o.size p)
theorem onTour (o : Origin n) (hn : admitN n) (p : play o.home w=some o.home) :
    readCycle o hn (tour o hn p)=o.box p := o.flux_loop hn p

theorem readOnto (o : Origin n) (hn : admitN n) (x : o.H) :
    ∃ z, readCycle o hn z=x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact ⟨tour o hn a.property,onTour o hn a.property⟩

def neg (hn : admitN n) (x : H1 hn) : H1 hn :=
  Classical.choose (readOnto (vertex hn) hn (readCycle (vertex hn) hn x)⁻¹)
theorem neg_value (hn : admitN n) (x : H1 hn) :
    readCycle (vertex hn) hn (neg hn x)=(readCycle (vertex hn) hn x)⁻¹ :=
  Classical.choose_spec (readOnto (vertex hn) hn (readCycle (vertex hn) hn x)⁻¹)
theorem zero_value (o : Origin n) (hn : admitN n) : readCycle o hn (zero hn)=1 := rfl

instance group (hn : admitN n) : Grp (H1 hn) where
  one := zero hn
  mul := add hn
  inv := neg hn
  assoc x y z := by
    change add hn (add hn x y) z=add hn x (add hn y z)
    apply faithful (vertex hn) hn
    simp only [addRead,assoc]
  left x := by
    change add hn (zero hn) x=x
    apply faithful (vertex hn) hn
    rw [addRead,zero_value,left]
  right x := by
    change add hn x (zero hn)=x
    apply faithful (vertex hn) hn
    rw [addRead,zero_value,right]
  rinv x := by
    change add hn x (neg hn x)=zero hn
    apply faithful (vertex hn) hn
    rw [addRead,neg_value,rinv,zero_value]
  linv x := by
    change add hn (neg hn x) x=zero hn
    apply faithful (vertex hn) hn
    rw [addRead,neg_value,linv,zero_value]

theorem cyclesAbelian (hn : admitN n) (x y : H1 hn) : Comm x y := by
  change add hn x y=add hn y x
  apply faithful (vertex hn) hn
  rw [addRead,addRead];exact (vertex hn).ab _ _

theorem identify (o : Origin n) (hn : admitN n) {A : Type}
    {f : o.H → A} {plus : A → A → A} (h : IsAdditiveIso f plus) :
    IsAdditiveIso (fun c => f (readCycle o hn c)) plus := by
  refine isoOfUnique ?_ ?_
  · intro x y;exact (congrArg f (addRead o hn x y)).trans (h.1 _ _)
  · intro a
    obtain ⟨g,l,r⟩ := h.2
    obtain ⟨z,eq⟩ := readOnto o hn (g a)
    refine ⟨z,(congrArg f eq).trans (r a),?_⟩
    intro y e;apply faithful o hn
    exact (l _).symm.trans ((congrArg g e).trans eq.symm)

end
end Cells
end FourByFour.Compression
end FileCellGroup

/- Original file CellResult.lean -/
section FileCellResult
/- Final chain-level statements. There is no rank-based equality
   assumption in the cycle group or in the two checks of order. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
namespace Cells

abbrev dozen : admitN 12 := Or.inl rfl
abbrev extra : admitN 13 := Or.inr rfl

theorem balance_test (l : Line) :
    Balanced l ↔ ∀ v, (l.map Dart.src).count v=(l.map Dart.dst).count v :=
  List.perm_iff_count

noncomputable def measure12 (o : Origin 12) (c : H1 dozen) := o.for12 (readCycle o dozen c)
noncomputable def measure13 (o : Origin 13) (c : H1 extra) := o.for13 (readCycle o extra c)

theorem tally12 (o : Origin 12) (h : play o.home p=some o.home) :
    requests12 o.home (measure12 o (tour o dozen h)) p := by
  rw [measure12,onTour];exact o.count12 h
theorem tally13 (o : Origin 13) (h : play o.home p=some o.home) :
    requests13 o.home (measure13 o (tour o extra h)) p := by
  rw [measure13,onTour];exact o.count13 h

theorem chain_order :
    Cycle 13 (traceLine start path) ∧ ¬Same 13 (traceLine start path) [] ∧
    Same 13 (traceLine start path++traceLine start path) [] := by
  have g : Good start :=
    ⟨by decide +kernel,by
      have t : start.all (fun i => decide (i<16))=true := by decide +kernel
      exact fun i h => of_decide_eq_true (List.all_eq_true.mp t i h)⟩
  let o : Origin 13 := ⟨start,g,rfl⟩
  have p : play start path=some start := legal_closed
  refine ⟨cycleOf g rfl p,?_,?_⟩
  · intro h
    exact precise_order.1 ((o.loops_iff extra p (q:=[]) rfl).mp h)
  · rw [← walkSum p];exact abSame precise_order.2

theorem cellular_result :
    Exactly Strip.Pair 66 ∧ Exactly Pair13 78 ∧
    (∀ o : Origin 12, IsAdditiveIso (measure12 o) sum12 ∧
      ∀ (w : List Move) (h : play o.home w=some o.home),
        requests12 o.home (measure12 o (tour o dozen h)) w) ∧
    (∀ o : Origin 13, IsAdditiveIso (measure13 o) sum13 ∧
      ∀ (w : List Move) (h : play o.home w=some o.home),
        requests13 o.home (measure13 o (tour o extra h)) w) ∧
    path.length=16 ∧ play start path=some start ∧
    (∀ i∈start, ∀ j∈start, i<j → turns i j path=0) ∧
    Cycle 13 (traceLine start path) ∧ ¬Same 13 (traceLine start path) [] ∧
    Same 13 (traceLine start path++traceLine start path) [] :=
  ⟨discrete_result.1,discrete_result.2.1,
    fun o => ⟨identify o dozen o.grid12,fun _ => tally12 o⟩,
    fun o => ⟨identify o extra o.grid13,fun _ => tally13 o⟩,
    rfl,legal_closed,fun _ h _ k l => winding_zero h k l,chain_order⟩

#print axioms cellular_result
end Cells
end FourByFour.Compression
end FileCellResult

/- Original file Balance.lean -/
section FileBalance
/- Audit of the input to the quotient. Every intermediate
   chain in a cellular equality at a cycle is again a legal cycle.
   In particular illegal terms cannot be introduced and removed. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}
variable {p q w x y : List Move}
namespace Cells

variable {l m : Line}
def boundary (l : Line) (s : Board) : Int :=
  ((l.map Dart.dst).count s : Int) - (l.map Dart.src).count s

theorem zeroBoundary (l : Line) : Balanced l ↔ ∀ s, boundary l s=0 := by
  rw [balance_test]
  exact forall_congr' fun _ => by unfold boundary;omega

theorem bdAdd (l m : Line) (s : Board) :
    boundary (l++m) s=boundary l s+boundary m s := by
  simp only [boundary,List.map_append,List.count_append];omega

theorem allowedAdd (l m : Line) : allowed n (l++m) ↔ allowed n l ∧ allowed n m := by
  simp only [allowed,List.mem_append]
  constructor
  · exact fun h => ⟨fun _ e => h _ (Or.inl e),fun _ e => h _ (Or.inr e)⟩
  · exact fun h d z => z.elim (h.1 d) (h.2 d)

def Audit (n : Nat) (l m : Line) :=
  (allowed n l ↔ allowed n m) ∧ ∀ s, boundary l s=boundary m s

theorem auditPaths (g : Good s) (e : s.length=n) (z : play s p=some t)
    (h : Deform n s p q) : Audit n (traceLine s p) (traceLine s q) := by
  have ⟨a,b⟩ := walkAllowed g e z
  have ⟨c,d⟩ := walkAllowed g e (h.endpoint.symm.trans z)
  refine ⟨iff_of_true a c,?_⟩
  intro v
  have j := b.count_eq v
  have k := d.count_eq v
  simp only [List.count_cons] at j k
  unfold boundary;omega

theorem same_check (u : Same n l m) : Audit n l m := by
  induction u with
  | reorder p =>
    refine ⟨⟨fun h i k => h _ (p.mem_iff.mpr k),fun h i k => h _ (p.mem_iff.mp k)⟩,?_⟩
    intro v;rw [boundary,boundary,(p.map Dart.src).count_eq,(p.map Dart.dst).count_eq]
  | symm _ z => exact ⟨z.1.symm,fun s => (z.2 s).symm⟩
  | trans _ _ h k => exact ⟨h.1.trans k.1,fun s => (h.2 s).trans (k.2 s)⟩
  | add _ _ h k =>
    refine ⟨?_,?_⟩
    · rw [allowedAdd,allowedAdd,h.1,k.1]
    · intro s;rw [bdAdd,bdAdd,h.2,k.2]
  | cancel p =>
    exact auditPaths p.board p.size (t:=_) (by rw [runStep p,runStep p.reverse];rfl) (.back p)
  | square p q h k =>
    exact auditPaths p.board p.size (t:=_) (by rw [runStep p,runStep (p.survives q h k)];rfl)
      (.two p q h k)
  | tile p q h k =>
    exact auditPaths p.board p.size (t:=_) (by rw [runStep p,runStep (corner p q h k).1];rfl)
      (.one p q h k)

theorem same_cycle (h : Same n l m) : Cycle n l ↔ Cycle n m := by
  obtain ⟨a,b⟩ := same_check h
  unfold Cycle
  rw [a,zeroBoundary,zeroBoundary]
  exact and_congr_right fun _ => forall_congr' fun s => by rw [b s]

#print axioms same_cycle
end Cells
end FourByFour.Compression
end FileBalance
