import BoardGeometry
noncomputable section

/- Original file Unranked.lean -/
section FileUnranked
/- Equality of the values of actual legal walks in the small
   presentation is equivalent to equality under every assignment on
   physical downward arcs satisfying the unranked grid laws. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp

variable {s t u : Board} {a b n : Nat} {G : Type} [Grp G] {v : Arc → G}

instance (i j : Nat) : Decidable (Short i j) := by unfold Short;infer_instance

def weightOf (v : Arc → G) (s : Board) (a b : Nat) :=
  if a+4=b then v (array s a)
  else if b+4=a then (v (array (go s a b) b))⁻¹ else 1

def follow (v : Arc → G) (s : Board) : List Move → G
  | [] => 1
  | (a,b)::w => weightOf v s a b*follow v (go s a b) w

theorem acrossTurn (p : Legal n s a b) (ab : a+4≠b) (ba : b+4≠a) :
    Short a b ∨ Short b a := by
  have c : (List.range 16).all (fun i => (List.range 16).all (fun j => decide
    (adjacent i j=true → i+4≠j → j+4≠i → Short i j ∨ Short j i)))=true := by
    decide +kernel
  have x := List.all_eq_true.mp (List.all_eq_true.mp c a
    (List.mem_range.mpr (p.board.on _ p.fromSite))) b (List.mem_range.mpr p.across.valid.2.2.2)
  exact of_decide_eq_true x p.edge ab ba

def base (n : Nat) (a : Arc) := (book n).sym (label n a)
def Sends (n : Nat) (v : Arc → G) (j : Hom (book n).Group G) :=
  ∀ x, Eligible (n-1) x → j.f (base n x)=v x

theorem down (h : Legal n s a (a+4)) {j : Hom (book n).Group G}
    (m : Sends n v j) : j.f (record n s (go s a (a+4)) a (a+4))=v (array s a) := by
  have z := chart (show a<12 by have := h.across.valid.2.2.2;omega)
  obtain ⟨l,p,q⟩ := fullSize h
  have u := m _ l
  unfold base label at u
  rw [p,q] at u
  rw [record,ite_eq_left z.2.2.1];exact u

theorem anyStep (h : Legal n s a b) {j : Hom (book n).Group G}
    (m : Sends n v j) : j.f (record n s (go s a b) a b)=weightOf v s a b := by
  unfold weightOf
  split
  · rename_i e;subst b;exact down h m
  split
  · rename_i e;subst a
    have q := down h.reverse m
    rw [h.undo,h.across.back,j.inv] at q
    rw [← q,dual]
  · rename_i i k
    have z : record n s (go s a b) a b=1 := by
      rcases acrossTurn h i k with e|e
      · have r := h.across.reverse.hop n e.symm
        have t := h.across.reverse.back n
        rw [r,inv_unique (left 1)] at t
        exact t
      · exact h.across.hop n e.symm
    rw [z,j.unit]

theorem anyPath {j : Hom (book n).Group G} (m : Sends n v j)
    {w : List Move} (g : Good s) (len : s.length=n) (h : play s w=some t) :
    j.f (product n s w)=follow v s w := by
  induction w generalizing s with
  | nil => exact j.unit
  | cons x w ih =>
    obtain ⟨a,b⟩ := x
    rw [play] at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at e
      have p : Legal n s a b := ⟨g,len,e.1.1,e.1.2,fun r =>
        Bool.false_ne_true (e.2.symm.trans (List.contains_iff_mem.mpr r))⟩
      change j.f (record n s (go s a b) a b*product n (go s a b) w)=_
      rw [j.prod,anyStep p m,ih p.valid p.size' h];rfl
    · contradiction

theorem toBase (_hn : admitN n) {w : List Move} (g : Good s) (len : s.length=n)
    (h : play s w=some t) : product n s w=follow (base n) s w := by
  let j : Hom (book n).Group (book n).Group := ⟨id,fun _ _ => rfl⟩
  exact anyPath (j:=j) (fun _ _ => rfl) g len h

theorem unranked (hn : admitN n) (g : Good s) (len : s.length=n)
    {w w' : List Move} (h : play s w=some t) (h' : play s w'=some u) :
    product n s w=product n s w' ↔
    ∀ (G : Type) [Grp G] (v : Arc → G), Arcs n v → follow v s w=follow v s w' := by
  constructor
  · intro e _ _ v p
    obtain ⟨j,m,_⟩ := raw_universal hn p
    rw [← anyPath (j:=j) m g len h,← anyPath (j:=j) m g len h',e]
  · intro all
    rw [toBase hn g len h,toBase hn g len h']
    exact all _ (base n) (canonical hn (book n).model)

#print axioms unranked
end FourByFour.Compression
end FileUnranked

/- Original file Holes.lean -/
section FileHoles
/- Recover the holes of two simultaneously legal descents in
   arbitrary orderings of the occupied sites. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book
variable {s t r : Board} {n a b c d i j u v : Nat}

def remaining (s : Board) := (List.range 16).filter fun x => !(s.contains x)
theorem others {x : Nat} : x∈remaining s ↔ x<16 ∧ x∉s := by
  simp [remaining]

theorem completes (h : Good s) : (s++remaining s).Perm (List.range 16) := by
  have u : (s++remaining s).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨h.different,List.filter_sublist.nodup List.nodup_range,?_⟩
    rintro a ha x hx rfl
    exact (others.mp hx).2 ha
  apply (List.perm_ext_iff_of_nodup u List.nodup_range).mpr
  intro x
  rw [List.mem_append,others,List.mem_range]
  by_cases e : x∈s
  · exact ⟨fun _ => h.on _ e,fun _ => Or.inl e⟩
  · exact ⟨fun j => j.elim (fun z => False.elim (e z)) And.left,fun l => Or.inr ⟨l,e⟩⟩

def FullAt (s r : Board) := ∀ k, k≤16 → count s k+count r k=k

theorem fills (g : Good s) : FullAt s (remaining s) := by
  have t : (List.range 17).all (fun k => count (List.range 16) k == k)=true := by decide +kernel
  intro k hk
  have u := count_perm (completes g) k
  have v := eq_of_beq (List.all_eq_true.mp t k (List.mem_range.mpr (by omega)))
  have e : count (s++remaining s) k=count s k+count (remaining s) k := List.countP_append
  exact e.symm.trans (u.trans v)

namespace FullAt
theorem cons (h : FullAt (a::s) r) : FullAt s (a::r) := by
  intro k e
  have t := h k e
  rw [tally] at t
  rw [tally];omega

theorem swap (h : FullAt s (a::b::r)) : FullAt s (b::a::r) := by
  intro k e
  rw [count_perm (List.Perm.swap _ _ _)];exact h k e

theorem step (h : FullAt s (b::r)) (p : Legal n s a b) : FullAt (go s a b) (a::r) := by
  obtain ⟨t,x,y,_⟩ := p.across.remainder
  intro k e
  have eq := h k e
  rw [count_perm x,tally,tally] at eq
  rw [count_perm y,tally,tally];omega
end FullAt

def Records (r : Board) (u v : Nat) := ∀ k, k≤16 → count r k=low u k+low v k

theorem exposed (p : Legal n s i (i+4)) (q : Legal n s j (j+4)) (k : i<j) :
    Good ((i+4)::(j+4)::s) := by
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨q.intoHole,p.board.different⟩⟩,?_⟩
  · intro e;rcases List.mem_cons.mp e with d|d
    · omega
    · exact p.intoHole d
  · intro t h
    rcases List.mem_cons.mp h with rfl|h
    · exact p.across.valid.2.2.2
    rcases List.mem_cons.mp h with rfl|h
    · exact q.across.valid.2.2.2
    · exact p.board.on _ h

theorem leftover (hn : admitN n) (p : Legal n s i (i+4)) (q : Legal n s j (j+4))
    (k : i<j) : ∃ u v r, ok n ⟨i,j,u,v⟩=true ∧ FullAt s ((i+4)::(j+4)::r) ∧ Records r u v := by
  let H := (i+4)::(j+4)::s
  let R := remaining H
  have gh := exposed p q k
  have f : FullAt s ((i+4)::(j+4)::R) := (fills gh).cons.cons.swap
  have d : n+2+R.length=16 := by
    have e := (completes gh).length_eq
    rw [List.length_append,List.length_cons,List.length_cons,p.size,List.length_range] at e
    exact e
  have js : j<12 := by have := q.across.valid.2.2.2;omega
  have e : i+4≠j := fun h => p.intoHole (h.symm ▸ q.fromSite)
  have valid (a : Nat) (h : a∈R) : a<16 ∧ index a<16 ∧ free i j (index a)=true := by
    have z := others.mp h
    have eq : ∀ y∈H, index a ≠ index y :=
      fun y hy he => z.2 ((inject z.1 (gh.on _ hy) he).symm ▸ hy)
    have t : index a ≠ index i := eq i (by simp [H,p.fromSite])
    have u : index a ≠ index j := eq j (by simp [H,q.fromSite])
    have v : index a ≠ index (i+4) := eq _ (by simp [H])
    have w : index a ≠ index (j+4) := eq _ (by simp [H])
    exact ⟨z.1,(idx z.1).1,by simp [free,t,u,v,w]⟩
  have nd : R.Nodup := List.filter_sublist.nodup List.nodup_range
  rcases hn with rfl|rfl
  · have hr : ∃ a b, R=[a,b] := by
      have : R.length=2 := by omega
      revert this
      cases R with
      | nil => intro h;contradiction
      | cons a t =>
        intro this
        obtain ⟨b,w⟩ := List.length_eq_one_iff.mp (show t.length=1 by rw [List.length_cons] at this;omega)
        exact ⟨a,b,by rw [w]⟩
    obtain ⟨a,b,h⟩ := hr
    have u := valid a (by simp [h]);have v := valid b (by simp [h])
    have ne : a≠b := by simpa [h] using nd
    have no : index a≠index b := fun g => ne (inject u.1 v.1 g)
    rw [h] at f
    rcases Nat.lt_or_gt_of_ne no with z|z
    · refine ⟨index a,index b,[a,b],?_,f,?_⟩
      · simp [ok,k,js,e,z,u.2.2,v.2.1,v.2.2]
      · intro x _;rw [tally,tally];simp [count,low,Nat.add_comm]
    · refine ⟨index b,index a,[a,b],?_,f,?_⟩
      · simp [ok,k,js,e,z,v.2.2,u.2.1,u.2.2]
      · intro x _;rw [tally,tally];simp [count,low]
  · obtain ⟨a,h⟩ := List.length_eq_one_iff.mp (show R.length=1 by omega)
    have u := valid a (by simp [h]);rw [h] at f
    refine ⟨index a,16,[a],?_,f,?_⟩
    · simp [ok,k,js,e,u.2.2,u.2.1]
    · intro x hx;rw [tally];simp [count,low,Nat.not_lt.mpr hx]

end FourByFour.Compression
end FileHoles

/- Original file Down.lean -/
section FileDown
/- Each simultaneous pair of legal downward moves on actual
   labelled positions is one of the physical census squares. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

def edge (n : Nat) (s : Board) (a b : Nat) := record n s (go s a b) a b

def Rect (n : Nat) (s : Board) (a b c d : Nat) :=
  edge n s a b*edge n (go s a b) c d=edge n s c d*edge n (go s c d) a b

theorem cutCode (p : Legal n s i (i+4)) (f : FullAt s ((i+4)::d::r)) (z : Records r u v) :
    label n (array s i)=code n i (index d) u v := by
  have e := chart (i:=i) (by have := p.across.valid.2.2.2;omega)
  have l := e.2.2.1
  have x : index i≤16 := by omega
  have y : index (i+4)≤16 := by omega
  have l' : ¬index (i+4)<index i := by omega
  have a := f _ x
  have b := (f.step p) _ y
  rw [tally,tally,z _ x,ite_eq_right l'] at a
  rw [tally,tally,z _ y,ite_eq_left l] at b
  have p1 : rank s i=index i+1-loss (index d) u v (index i) := by
    unfold rank loss;unfold low at *;omega
  have p2 : rank (go s i (i+4)) (i+4)=index (i+4)-loss (index d) u v (index (i+4)) := by
    unfold rank loss;unfold low at *;omega
  rw [label,(fullSize p).2.1,(fullSize p).2.2,p1,p2];rfl

theorem oneDown (p : Legal n s i (i+4)) (f : FullAt s ((i+4)::d::r)) (z : Records r u v) :
    edge n s i (i+4)=(book n).sym (code n i (index d) u v) := by
  rw [← cutCode p f z,label,(fullSize p).2.1,(fullSize p).2.2]
  have l := (chart (i:=i) (by have := p.across.valid.2.2.2;omega)).2.2.1
  rw [edge,record,ite_eq_left l];rfl

theorem bothDown (hn : admitN n) (p : Legal n s i (i+4)) (q : Legal n s j (j+4))
    (k : i<j) : Rect n s i (i+4) j (j+4) := by
  obtain ⟨u,v,r,okp,f,t⟩ := leftover hn p q k
  have y := ((physical hn _).mp (book n).model).2.2 _ okp
  have h := p.survives q (by omega) (by omega)
  have g := q.survives p (by omega) (by omega)
  rw [Rect,oneDown p f t,oneDown h (f.step p).swap t,oneDown q f.swap t,
    oneDown g (f.swap.step q).swap t]
  exact y

#print axioms bothDown
end FourByFour.Compression
end FileDown

/- Original file GridWeights.lean -/
section FileGridWeights
/- Square identities for arbitrary simultaneous slides, including
   mixed orientations and the horizontal edges of the rectangle. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

theorem backEdge (p : Legal n s a b) :
    edge n (go s a b) b a=(edge n s a b)⁻¹ := by
  rw [edge,p.undo];exact p.across.back n

theorem shortEdge (p : Legal n s a b) (z : Short a b ∨ Short b a) :
    edge n s a b=1 := by
  rcases z with e|e
  · have r := p.across.reverse.hop n e.symm
    have t := p.across.reverse.back n
    rw [r,inv_unique (left 1)] at t
    exact t
  · exact p.across.hop n e.symm

theorem unchanged (hn : admitN n) (p : Legal n s a b) (e : edge n s a b=1)
    (hc : c∈s) : rank s c=rank (go s a b) (jump (a,b) c) := by
  have sz : 2≤n := by rcases hn with rfl | rfl <;> decide
  have m := p.size
  obtain ⟨x,hx,q⟩ := covers p.board (if rank s c=1 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
  have ne : c≠x := by intro h;subst x;split at q <;> omega
  have r := (Motion.step p.across hn p.size hc hx ne).1
  unfold edge at e
  rw [e,Hom.unit] at r
  exact r

theorem shortRect (hn : admitN n) (p : Legal n s a b) (q : Legal n s c d)
    (h : a≠c) (k : b≠d) (z : Short a b ∨ Short b a) : Rect n s a b c d := by
  have l := q.survives p (Ne.symm h) (Ne.symm k)
  have eq := shortEdge p z
  have el := shortEdge l z
  have u := unchanged hn p eq q.fromSite
  have v := unchanged hn l el q.reverse.fromSite
  have da : d≠a := fun e => q.intoHole (e.symm ▸ p.fromSite)
  rw [stays b (Ne.symm h)] at u
  rw [stays b da,← p.twoWays q h] at v
  rw [Rect,eq,el,left,right]
  simp only [edge,record,rise,u,v]

theorem Rect.turn (t : Rect n s a b c d) : Rect n s c d a b := Eq.symm t

theorem Rect.flip (p : Legal n s a b) (q : Legal n s c d) (h : a≠c) (k : b≠d)
    (g : Rect n (go s a b) b a c d) : Rect n s a b c d := by
  have l := q.survives p (Ne.symm h) (Ne.symm k)
  rw [Rect,backEdge p,p.undo,p.twoWays q h,backEdge l] at g
  unfold Rect
  apply lc (a:=(edge n s a b)⁻¹)
  rw [← assoc,linv,left,← assoc,g,assoc,linv,right]

theorem rectTop (hn : admitN n) (p : Legal n s i (i+4)) (q : Legal n s c d)
    (h : i≠c) (k : i+4≠d) : Rect n s i (i+4) c d := by
  by_cases a : c+4=d
  · subst d
    rcases Nat.lt_or_gt_of_ne h with lt|lt
    · exact bothDown hn p q lt
    · exact (bothDown hn q p lt).turn
  by_cases b : d+4=c
  · subst c
    apply Rect.turn
    apply Rect.flip q p (Ne.symm h) (Ne.symm k)
    have f := q.survives p (Ne.symm h) (Ne.symm k)
    have x : d≠i := fun e => q.intoHole (e.symm ▸ p.fromSite)
    rcases Nat.lt_or_gt_of_ne x with lt|lt
    · exact bothDown hn q.reverse f lt
    · exact (bothDown hn f q.reverse lt).turn
  exact (shortRect hn q p (Ne.symm h) (Ne.symm k) (acrossTurn q a b)).turn

theorem allRect (hn : admitN n) (p : Legal n s a b) (q : Legal n s c d)
    (h : a≠c) (k : b≠d) : Rect n s a b c d := by
  by_cases x : a+4=b
  · subst b;exact rectTop hn p q h k
  by_cases y : b+4=a
  · subst a
    apply Rect.flip p q h k
    exact rectTop hn p.reverse (p.survives q h k)
      (fun z => p.intoHole (z.symm ▸ q.fromSite)) (fun z => q.intoHole (z ▸ p.fromSite))
  exact shortRect hn p q h k (acrossTurn p x y)

def grid (hn : admitN n) : Weights n (book n).Group where
  w := edge n
  names := by
    intro s t a b _ u
    have v : (go s a b).Perm (go t a b) := u.map _
    simp only [edge,record,rise,rank_perm u,rank_perm v]
  invert := by intro s a b p;rw [backEdge p,rinv]
  square := allRect hn

#print axioms allRect
end FourByFour.Compression
end FileGridWeights

/- Original file Face.lean -/
section FileFace
/- The other two-cell is a single tile moving in a 2 by 2 block.
   Either top corner can be the initial corner. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

def Face {G : Type} [Grp G] (f : Weights n G) :=
  ∀ {s a c}, Legal n s a (a+4) → Legal n s a c → a/4=c/4 → c+4∉s →
    f.w s a (a+4)*f.w (go s a (a+4)) (a+4) (c+4)=
    f.w s a c*f.w (go s a c) c (c+4)

theorem corner (p : Legal n s a (a+4)) (q : Legal n s a c) (eq : a/4=c/4)
    (k : c+4∉s) :
    Legal n (go s a (a+4)) (a+4) (c+4) ∧ Legal n (go s a c) c (c+4) ∧
    go (go s a (a+4)) (a+4) (c+4)=go (go s a c) c (c+4) := by
  have r := q.edge
  simp [adjacent] at r
  have u := p.across.valid.2.2.2
  have hole {d} (e : d≠c+4) : c+4∉go s a d := by
    intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    by_cases z : x=a
    · subst x;rw [sw] at he;exact e he
    · rw [stays _ z] at he;exact k (he ▸ hx)
  refine ⟨⟨p.valid,p.size',?_,p.reverse.fromSite,hole (by omega)⟩,
          ⟨q.valid,q.size',?_,q.reverse.fromSite,hole (by omega)⟩,?_⟩
  · simp [adjacent];omega
  · simp [adjacent];omega
  · simp only [go,List.map_map]
    apply List.map_congr_left
    intro x hx
    by_cases z : x=a
    · subst x;simp only [Function.comp_apply,sw]
    have nc : x≠c := fun e => q.intoHole (e ▸ hx)
    have nb : x≠a+4 := fun e => p.intoHole (e ▸ hx)
    simp only [Function.comp_apply,stays _ z,stays _ nc,stays _ nb]

theorem grid_face (hn : admitN n) : Face (grid hn) := by
  intro s a c p q h k
  obtain ⟨r,t,e⟩ := corner p q h k
  have z := shortEdge q (acrossTurn q (by omega) (by omega))
  have j := shortEdge r (acrossTurn r (by omega) (by omega))
  have x := unchanged hn q z q.fromSite
  have y := unchanged hn r j r.fromSite
  rw [sw] at x
  rw [sw,e] at y
  change edge n s a (a+4)*edge n _ (a+4) (c+4)=edge n s a c*edge n _ c (c+4)
  rw [j,z,left,right]
  have l := (chart (i:=a) (by have := p.across.valid.2.2.2;omega)).2.2.1
  have m := (chart (i:=c) (by have := t.across.valid.2.2.2;omega)).2.2.1
  simp only [edge,record,ite_eq_left l,ite_eq_left m,rise,h,x,y]

variable {G : Type} [Grp G] {f : Weights n G}

theorem Face.gauged (h : Face f) : Face f.standard := by
  intro s a c p q eq k
  have e := (corner p q eq k).2.2
  unfold Weights.standard Weights.gauge
  simp only [assoc]
  rw [e,← assoc (f.potential (go s a (a+4))),rinv,left,
    ← assoc (f.potential (go s a c)),rinv,left,← assoc (f.w s a (a+4)),
    ← assoc (f.w s a c),h p q eq k]

#print axioms grid_face
end FourByFour.Compression
end FileFace

/- Original file Seats.lean -/
section FileSeats
/- A word of occupancy bits in snake order describes a list of
   sites. The direction from words to actual configurations is useful
   for extending the factorization theorem to arbitrary edge weights. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

def seats (k : Nat) : Bits → Board
  | [] => []
  | true::r => index k :: seats (k+1) r
  | false::r => seats (k+1) r

theorem seat_length (k : Nat) (l : Bits) : (seats k l).length=filled l := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [seats,List.length_cons,ih,filled,List.count_cons] <;> simp

theorem seat_append (k : Nat) (l r : Bits) :
    seats k (l++r)=seats k l++seats (k+l.length) r := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [List.cons_append,seats,ih,List.length_cons] <;>
      rw [show k+1+l.length=k+(l.length+1) by omega]

theorem seat_limits {k x : Nat} {l : Bits} (e : k+l.length≤16) (h : x∈seats k l) :
    x<16 ∧ k≤index x ∧ index x<k+l.length := by
  induction l generalizing k with
  | nil => contradiction
  | cons b l ih =>
    rw [List.length_cons] at e ⊢
    have hi := idx (x:=k) (by omega)
    cases b
    · have q := ih (k:=k+1) (by omega) h;omega
    · rcases List.mem_cons.mp h with rfl|h
      · omega
      · have q := ih (k:=k+1) (by omega) h;omega

theorem seat_good {k : Nat} {l : Bits} (e : k+l.length≤16) : Good (seats k l) := by
  refine ⟨?_,fun _ h => (seat_limits e h).1⟩
  induction l generalizing k with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [List.length_cons] at e
    have h : k+1+l.length≤16 := by omega
    cases b
    · exact ih h
    · refine List.nodup_cons.mpr ⟨fun x => ?_,ih h⟩
      have t := seat_limits h x
      have u := idx (x:=k) (by omega);omega

theorem seat_extract {l r : Bits} (k : Nat) (b : Bool) (h : k+(l++b::r).length≤16) :
    index (k+l.length)∈seats k (l++b::r) ↔ b=true := by
  rw [List.length_append,List.length_cons] at h
  have lo : index (k+l.length)∉seats k l := by
    intro t
    have u := seat_limits (k:=k) (l:=l) (by omega) t
    have e := idx (x:=k+l.length) (by omega);omega
  have hi : index (k+l.length)∉seats (k+l.length+1) r := by
    intro t
    have u := seat_limits (k:=k+l.length+1) (l:=r) (by omega) t
    have e := idx (x:=k+l.length) (by omega);omega
  cases b <;> simp [seat_append,seats,lo,hi]

theorem actual_bits {x k d : Nat} (z : k+d≤16) (v : x<16) :
    x∈seats k (bits s k d) ↔ x∈s ∧ k≤index x ∧ index x<k+d := by
  induction d generalizing k with
  | zero => simp [bits,seats]
  | succ d ih =>
    have h := idx (x:=k) (by omega)
    have e : bits s k (d+1) = s.contains (index k)::bits s (k+1) d := by
      simp only [bits,List.range'_succ,List.map_cons]
    rw [e]
    have t := ih (k:=k+1) (by omega)
    cases u : s.contains (index k)
    · rw [seats,t]
      have n : x∈s → index x≠k := by
        intro m r
        rw [← r,(idx v).2,List.contains_iff_mem.mpr m] at u;contradiction
      constructor
      · rintro ⟨m,_⟩;exact ⟨m,by omega⟩
      · rintro ⟨m,w⟩;have := n m;exact ⟨m,by omega⟩
    · rw [seats,List.mem_cons,t]
      constructor
      · rintro (rfl|⟨m,_⟩)
        · exact ⟨List.contains_iff_mem.mp u,by omega⟩
        · exact ⟨m,by omega⟩
      · rintro ⟨m,w⟩
        by_cases j : index x=k
        · exact Or.inl (by rw [← j,(idx v).2])
        · exact Or.inr ⟨m,by omega⟩

theorem recovered (g : Good s) : s.Perm (seats 0 (bits s 0 16)) := by
  have l := seat_good (k:=0) (l:=bits s 0 16) (by simp [bits])
  apply (List.perm_ext_iff_of_nodup g.different l.different).mpr
  intro x
  by_cases m : x<16
  · rw [actual_bits (by decide) m]
    simp [(idx m).1]
  exact ⟨fun h => False.elim (m (g.on _ h)),fun h => False.elim (m (l.on _ h))⟩

end FourByFour.Compression
end FileSeats

/- Original file Decode.lean -/
section FileDecode
/- Realize every eligible cut, and recover every start board from
   its cut up to permutation of label names. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

def line (x : Arc) : Bits := x.l++true::(x.m++false::x.r)
def sit (x : Arc) : Board := seats 0 (line x)
def mark (x : Arc) : Nat := index x.l.length

theorem charts {g o : Nat} (h : g≤2) (k : o≤3) :
    index (4*g+o)<12 ∧ index (4*g+o)/4=g ∧
    index (8*g+7-(4*g+o))=index (4*g+o)+4 := by
  have f : (List.range 3).all (fun a => (List.range 4).all (fun b => decide
    (index (4*a+b)<12 ∧ index (4*a+b)/4=a ∧
      index (8*a+7-(4*a+b))=index (4*a+b)+4)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp f g
    (List.mem_range.mpr (by omega))) o (List.mem_range.mpr (by omega)))

theorem endpoints {x : Arc} (h : Eligible (n-1) x) :
    (line x).length=16 ∧ mark x<12 ∧ mark x/4=x.g ∧
    index (x.l.length+1+x.m.length)=mark x+4 := by
  obtain ⟨g,o,a,b,c,_⟩ := (ok_iff x).mp h
  have u := charts g o
  unfold mark line
  simp only [List.length_append,List.length_cons]
  rw [show x.l.length+1+x.m.length=8*x.g+7-(4*x.g+x.offset) by omega,a]
  exact ⟨by omega,u⟩

theorem literal {x : Arc} (hn : admitN n) (h : Eligible (n-1) x) :
    Legal n (sit x) (mark x) (mark x+4) := by
  have ⟨l,i,_,e⟩ := endpoints h
  have pos : 0<n := by rcases hn with rfl|rfl <;> decide
  have size : (sit x).length=n := by
    have s := ((ok_iff x).mp h).2.2.2.2.2
    simp only [sit,seat_length,line,filled,List.count_append,List.count_cons] at *
    simp;omega
  refine ⟨seat_good (by rw [l];decide),size,by simp [adjacent];omega,?_,?_⟩
  · have u := seat_extract (l:=x.l) (r:=x.m++false::x.r) 0 true
      (show 0+(line x).length≤16 by rw [l];decide)
    rw [Nat.zero_add] at u;exact u.mpr rfl
  · have w : line x=(x.l++true::x.m)++false::x.r := by simp [line]
    have u := seat_extract (l:=x.l++true::x.m) (r:=x.r) 0 false (by rw [← w,l];decide)
    rw [Nat.zero_add,List.length_append,List.length_cons,
      show x.l.length+(x.m.length+1)=x.l.length+1+x.m.length by omega,e,← w] at u
    exact fun j => Bool.false_ne_true (u.mp j)

theorem bits_add (s : Board) (k l m : Nat) :
    bits s k (l+m)=bits s k l++bits s (k+l) m := by
  simp only [bits,← List.range'_append_1,List.map_append]

theorem bits_head (s : Board) (k l : Nat) :
    bits s k (l+1)=s.contains (index k)::bits s (k+1) l := by
  simp only [bits,List.range'_succ,List.map_cons]

theorem literal_back (p : Legal n s i (i+4)) :
    mark (array s i)=i ∧ s.Perm (sit (array s i)) := by
  have ia := p.board.on _ p.fromSite
  have ib := p.across.valid.2.2.2
  have h := chart (i:=i) (by omega)
  have b : s.contains (i+4)=false := Bool.eq_false_iff.mpr
    (fun t => p.intoHole (List.contains_iff_mem.mp t))
  constructor
  · simp [array,mark,bits,(idx ia).2]
  · have z : line (array s i)=bits s 0 16 := by
      have u : 16=index i+(16-1-index i+1) := by omega
      have v : 16-1-index i=(index (i+4)-index i-1)+(15-index (i+4)+1) := by omega
      conv => rhs;rw [u,bits_add,Nat.zero_add,bits_head,(idx ia).2,
        List.contains_iff_mem.mpr p.fromSite,v,bits_add,
        show index i+1+(index (i+4)-index i-1)=index (i+4) by omega,
        bits_head,(idx ib).2,b]
      rfl
    rw [sit,z];exact recovered p.board

end FourByFour.Compression
end FileDecode

/- Original file Exchange.lean -/
section FileExchange
/- Swapping one occupied bit with an adjacent vacancy in a fixed
   interval is an actual spectator move. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

theorem noJump {l : Board} (x y : Nat) (h : x∉l) : l.map (jump (x,y))=l := by
  have u : l.map (jump (x,y))=l.map id :=
    List.map_congr_left fun z hz => stays y (fun t => h (t ▸ hz))
  exact u.trans (List.map_id _)

theorem exchange (l r : Bits) (k : (l++true::false::r).length=16) :
    let a := index l.length
    let b := index (l.length+1)
    let w := seats 0 (l++true::false::r)
    a∈w ∧ b∉w ∧ Short b a ∧ adjacent a b=true ∧
    go w a b=seats 0 (l++false::true::r) := by
  dsimp only
  have f := k
  simp only [List.length_append,List.length_cons] at f
  have x := idx (x:=l.length) (by omega)
  have y := idx (x:=l.length+1) (by omega)
  have h : Short (index (l.length+1)) (index l.length) := by
    unfold Short;rw [x.2,y.2]
  have e := seat_extract (l:=l) (r:=false::r) 0 true (by rw [k];decide)
  have t := seat_extract (l:=l++[true]) (r:=r) 0 false
    (by simp only [List.append_assoc,List.singleton_append,k];decide)
  simp only [List.length_append,List.length_singleton,Nat.zero_add,
    List.append_assoc,List.singleton_append] at e t
  have no : index l.length∉seats 0 l := by
    intro i
    have := seat_limits (k:=0) (l:=l) (by omega) i;omega
  have last : index l.length∉seats (l.length+1+1) r := by
    intro i
    have := seat_limits (k:=l.length+1+1) (l:=r) (by omega) i;omega
  refine ⟨e.mpr trivial,fun i => Bool.false_ne_true (t.mp i),h,adj_back (stepsAgree y.1 x.1 h),?_⟩
  simp only [go,seat_append,seats,Nat.zero_add,List.map_append,List.map_cons,sw,
    noJump _ _ no,noJump _ _ last]

variable {G : Type} [Grp G] {f : Weights n G}
def Flat (f : Weights n G) :=
  ∀ {s a b}, Legal n s a b → Short a b ∨ Short b a → f.w s a b=1

def readArc (f : Weights n G) (x : Arc) := f.w (sit x) (mark x) (mark x+4)

theorem swap01 (hn : admitN n) (z : Flat f) {x y : Arc}
    (p : Eligible (n-1) x) (q : Eligible (n-1) y) (e : mark x=mark y)
    (l r : Bits) (u : line x=l++true::false::r) (v : line y=l++false::true::r) :
    readArc f x=readArc f y := by
  let a := index l.length
  let b := index (l.length+1)
  have k := exchange l r (u ▸ (endpoints p).1)
  rw [← u,← v] at k
  have px := literal hn p
  have py := literal hn q
  rw [← e] at py
  have w : Legal n (sit x) a b := ⟨px.board,px.size,k.2.2.2.1,k.1,k.2.1⟩
  have eq : go (sit x) a b=sit y := k.2.2.2.2
  have ab : a≠mark x := by
    intro m
    have y : mark x∈go (sit x) a b := eq.symm ▸ py.fromSite
    exact w.reverse.intoHole (m.symm ▸ y)
  have cd : b≠mark x+4 := by
    intro m
    have h : b∈sit y := eq ▸ w.reverse.fromSite
    exact py.intoHole (m ▸ h)
  have t := f.square w px ab cd
  rw [z w (Or.inr k.2.2.1),z (px.survives w (Ne.symm ab) (Ne.symm cd)) (Or.inr k.2.2.1),
    left,right,eq] at t
  rw [readArc,readArc,← e];exact t.symm

theorem swapBits (hn : admitN n) (z : Flat f) {x y : Arc}
    (p : Eligible (n-1) x) (q : Eligible (n-1) y) (e : mark x=mark y)
    (l r : Bits) (a b : Bool) (u : line x=l++a::b::r) (v : line y=l++b::a::r) :
    readArc f x=readArc f y := by
  by_cases j : a=b
  · subst b
    have t : sit x=sit y := by rw [sit,sit,u,v]
    rw [readArc,readArc,t,e]
  cases a <;> cases b
  · contradiction
  · exact (swap01 hn z q p e.symm l r v u).symm
  · exact swap01 hn z p q e l r u v
  · contradiction

end FourByFour.Compression
end FileExchange

/- Original file Tile.lean -/
section FileTile
/- Recover the interval axioms from physical moves. A slide at the
   next column is reached across an empty one-tile face. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

variable {G : Type} [Grp G] {f : Weights n G}

theorem tighten {g i : Nat} {l m r : Bits} (hn : admitN n) (z : Flat f) (h : Face f)
    (b : Eligible (n-1) ⟨g,i,l,false::(m++[false]),r⟩) :
    readArc f ⟨g,i,l,false::(m++[false]),r⟩=readArc f ⟨g,i+1,l++[false],m,false::r⟩ := by
  let x : Arc := ⟨g,i,l,false::(m++[false]),r⟩
  let y : Arc := ⟨g,i+1,l++[false],m,false::r⟩
  have e : Eligible (n-1) y := by
    rw [ok_iff] at b ⊢
    simp [y,filled,List.count_append] at b ⊢
    omega
  have p : Legal n (sit x) (mark x) (mark x+4) := literal hn b
  have q := literal hn e
  have u : line x=l++true::false::(m++false::false::r) := by simp [line,x]
  have v : line y=l++false::true::(m++false::false::r) := by simp [line,y]
  have le : (line x).length=16 := (endpoints b).1
  have k := exchange l (m++false::false::r) (u ▸ le)
  rw [← u,← v] at k
  have w : mark y=index (l.length+1) := by simp [mark,y]
  rw [← w] at k
  have t : Legal n (sit x) (mark x) (mark y) := ⟨p.board,p.size,k.2.2.2.1,k.1,k.2.1⟩
  have j : go (sit x) (mark x) (mark y)=sit y := k.2.2.2.2
  have row : mark x/4=mark y/4 := (endpoints b).2.2.1.trans (endpoints e).2.2.1.symm
  have empty : mark y+4∉sit x := by
    intro m
    have ht := t.across.moves m
    rw [stays _ (show mark y+4≠mark x by omega),j] at ht
    exact q.intoHole ht
  have l := (corner p t row empty).1
  have m := h p t row empty
  rw [z t (Or.inr k.2.2.1),z l (acrossTurn l (by omega) (by omega)),left,right,j] at m
  exact m

theorem physicalLocal (hn : admitN n) (z : Flat f) (h : Face f) :
    Local (readArc f) (n-1) := by
  constructor
  · intro g i l r p
    have u := literal hn p
    have w := (endpoints p).2.2.2
    have le := (endpoints p).1
    simp only [line,List.length_append,List.length_cons,List.length_nil] at le
    let a := mark (⟨g,i,l,[],r⟩ : Arc)
    have e : index a=l.length := (idx (x:=l.length) (by omega)).2
    have d : index (a+4)=l.length+1 :=
      (congrArg index (show index (l.length+1)=a+4 from w).symm).trans
        (idx (by omega)).2
    exact z u (Or.inr (show index a+1=index (a+4) by omega))
  · intro g i m r l t a b p
    have q := perm_ok ((List.Perm.swap b a t).append_left l) (List.Perm.refl _)
      (List.Perm.refl _) p
    apply swapBits hn z p q _ l (t++true::(m++false::r)) a b <;> simp [mark,line]
  · intro g i l r x t a b p
    have q := perm_ok (List.Perm.refl _) ((List.Perm.swap b a t).append_left x)
      (List.Perm.refl _) p
    apply swapBits hn z p q rfl (l++true::x) (t++false::r) a b <;> simp [line]
  · intro g i l m x t a b p
    have q := perm_ok (List.Perm.refl _) (List.Perm.refl _)
      ((List.Perm.swap b a t).append_left x) p
    apply swapBits hn z p q rfl (l++true::(m++false::x)) t a b <;> simp [line]
  · intro g i l m r p;exact tighten hn z h p

#print axioms physicalLocal
end FourByFour.Compression
end FileTile

/- Original file MakePair.lean -/
section FileMakePair
/- Conversely, every admissible census square is realized by four
   legal grid edges. The symbol 16 denotes no site. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

theorem spareSites (hn : admitN n) (b : ok n ⟨i,j,u,v⟩=true) :
    ∃ r : Board, Good r ∧ i∉r ∧ i+4∉r ∧ j∉r ∧ j+4∉r ∧
      n+r.length=14 ∧ Records r u v := by
  obtain ⟨p,_,q,_⟩ := configurations hn b
  have l := idx p.lower
  have a := p.in1
  have d := p.out1
  have c := q.in1
  have e := q.out1
  have r : i≠index u := fun h => a ((congrArg index h).trans l.2)
  have t : i+4≠index u := fun h => d ((congrArg index h).trans l.2)
  have y : j≠index u := fun h => c ((congrArg index h).trans l.2)
  have z : j+4≠index u := fun h => e ((congrArg index h).trans l.2)
  rcases p.size with ⟨m,w⟩|⟨m,w⟩
  · have g := idx w
    have r' : i≠index v := fun h => p.in2 ((congrArg index h).trans g.2)
    have t' : i+4≠index v := fun h => p.out2 ((congrArg index h).trans g.2)
    have y' : j≠index v := fun h => q.in2 ((congrArg index h).trans g.2)
    have z' : j+4≠index v := fun h => q.out2 ((congrArg index h).trans g.2)
    have ne : index u≠index v := fun h => p.uv (inject p.lower w h)
    refine ⟨[index u,index v],⟨by simp [ne],?_⟩,by simp [r,r'],by simp [t,t'],
      by simp [y,y'],by simp [z,z'],by simp [m],?_⟩
    · intro x hx;rcases List.mem_cons.mp hx with rfl|k
      · exact l.1
      · rw [List.mem_singleton.mp k];exact g.1
    · intro k _;rw [tally,tally,l.2,g.2];simp [low,count,Nat.add_comm]
  · refine ⟨[index u],⟨by simp,?_⟩,by simp [r],by simp [t],by simp [y],by simp [z],
      by simp [m],?_⟩
    · intro x hx;rw [List.mem_singleton.mp hx];exact l.1
    · intro k hk;rw [tally,l.2,w];simp [low,count,Nat.not_lt.mpr hk]

theorem makePair (hn : admitN n) (b : ok n ⟨i,j,u,v⟩=true) :
    ∃ s r, i<j ∧ Legal n s i (i+4) ∧ Legal n s j (j+4) ∧
      FullAt s ((i+4)::(j+4)::r) ∧ Records r u v := by
  obtain ⟨r,g,x,y,z,w,m,f⟩ := spareSites hn b
  simp only [ok,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at b
  have ij : i<j := b.1.1.1.1.1
  have jr : j<12 := b.1.1.1.1.2
  have ne : i+4≠j := b.1.1.1.2
  let h := (i+4)::(j+4)::r
  have gh : Good h := by
    refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨w,g.different⟩⟩,?_⟩
    · simp [y];omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|p
      · omega
      rcases List.mem_cons.mp p with rfl|p
      · omega
      · exact g.on _ p
  let s := remaining h
  have gs : Good s := ⟨List.filter_sublist.nodup List.nodup_range,fun _ p => (others.mp p).1⟩
  have l : s.length=n := by
    have ll := (completes gh).length_eq
    rw [List.length_append,List.length_range] at ll
    have len : h.length=r.length+2 := rfl
    unfold s;omega
  refine ⟨s,r,ij,⟨gs,l,by simp [adjacent];omega,others.mpr ⟨by omega,?_⟩,?_⟩,
            ⟨gs,l,by simp [adjacent];omega,others.mpr ⟨by omega,?_⟩,?_⟩,?_,f⟩
  · simp [h,x];omega
  · exact fun k => (others.mp k).2 (List.mem_cons_self ..)
  · simp [h,z];omega
  · exact fun k => (others.mp k).2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro k hk;rw [Nat.add_comm];exact fills gh _ hk

#print axioms makePair
end FourByFour.Compression
end FileMakePair

/- Original file FromMoves.lean -/
section FileFromMoves
/- From arbitrary physical edge weights to the raw presentation,
   now recovering both kinds of square equations from the grid. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

variable {G : Type} [Grp G] {f : Weights n G}
theorem onCut (p : Legal n s i (i+4)) : readArc f (array s i)=f.w s i (i+4) := by
  rw [readArc,(literal_back p).1]
  exact (f.names p (literal_back p).2).symm

theorem actualDescent {w : Nat → G} (e : Spells n (readArc f) w)
    (p : Legal n s i (i+4)) (g : FullAt s ((i+4)::d::r)) (z : Records r u v) :
    f.w s i (i+4)=w (code n i (index d) u v) := by
  rw [← onCut p,e.read _ (fullSize p).1,cutCode p g z]

theorem fromMoves (hn : admitN n) (z : Flat f) (h : Face f) : Arcs n (readArc f) := by
  have l := physicalLocal hn z h
  obtain ⟨w,e,_⟩ := uniqueNames hn l
  refine ⟨l,?_⟩
  rintro ⟨i,j,u,v⟩ b
  apply (convert hn e b).mpr
  obtain ⟨s,r,ij,p,q,c,d⟩ := makePair hn b
  have a := p.survives q (by omega) (by omega)
  have m := q.survives p (by omega) (by omega)
  have t := f.square p q (by omega) (by omega)
  rw [actualDescent e p c d,actualDescent e a (c.step p).swap d,
    actualDescent e q c.swap d,actualDescent e m (c.swap.step q).swap d] at t
  exact t

theorem movesRead (z : Flat f) (p : Legal n s a b) :
    weightOf (readArc f) s a b=f.w s a b := by
  unfold weightOf
  split
  · rename_i e;subst b;exact onCut p
  split
  · rename_i e;subst a
    rw [onCut p.reverse,← inv_unique (f.invert p),dual]
  · rename_i r t
    exact (z p (acrossTurn p r t)).symm

theorem pathRead (z : Flat f) (g : Good s) (l : s.length=n) {w : List Move}
    (h : play s w=some t) : follow (readArc f) s w=f.energy s w := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [play] at h;split at h
    · rename_i e
      simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at e
      have p : Legal n s a b := ⟨g,l,e.1.1,e.1.2,fun r =>
        Bool.false_ne_true (e.2.symm.trans (List.contains_iff_mem.mpr r))⟩
      rw [follow,Weights.energy,movesRead z p,ih p.valid p.size' h]
    · contradiction

theorem gridRead (hn : admitN n) (s : Board) (w : List Move) :
    (grid hn).energy s w=product n s w := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [Weights.energy,product,ih];rfl

#print axioms fromMoves
end FourByFour.Compression
end FileFromMoves

/- Original file GridUniversal.lean -/
section FileGridUniversal
/- No local word, bit or rank laws in these hypotheses.
   Only physical moves, inversion, commutation of disjoint slides,
   single-tile squares and independence of label names are used. -/
namespace FourByFour.Compression
open FourByFour.Census FourByFour.Motion FourByFour.Strip FourByFour.Book FourByFour.Strip.Grp
variable {s t r : Board} {n a b c d i j u v : Nat}

variable {G : Type} [Grp G] {f : Weights n G}
def Reads (f : Weights n G) (j : Hom (book n).Group G) :=
  ∀ (s t : Board) (w : List Move), Good s → s.length=n → play s w=some t →
  j.f (product n s w)=(f.potential s)⁻¹*f.energy s w*f.potential t

theorem grid_universal (hn : admitN n) (f : Weights n G) (h : Face f) :
    ∃ j : Hom (book n).Group G, Reads f j ∧
      ∀ k : Hom (book n).Group G, Reads f k → ∀ x, k.f x=j.f x := by
  have z : Flat f.standard := fun p e => f.trivial p e
  have l := fromMoves hn z h.gauged
  obtain ⟨j,m,_⟩ := raw_universal hn l
  have r : Reads f j := by
    intro s t w gs len e
    rw [anyPath (j:=j) m gs len e,pathRead z gs len e,f.telescope gs len e]
  refine ⟨j,r,?_⟩
  intro k u x
  have g : Good (List.range n) := by
    refine ⟨List.nodup_range,?_⟩
    intro a ha
    have d := List.mem_range.mp ha
    rcases hn with rfl|rfl <;> omega
  obtain ⟨w,t,_,e,rfl⟩ := cover hn g List.length_range x _ (List.Perm.refl _)
  exact (u _ _ _ g List.length_range e).trans (r _ _ _ g List.length_range e).symm

theorem all_grid_tests (hn : admitN n) (gs : Good s) (len : s.length=n)
    {w w' : List Move} (h : play s w=some t) (h' : play s w'=some r)
    (e : t.Perm r) :
    product n s w=product n s w' ↔
    ∀ (G : Type) [Grp G] (f : Weights n G), Face f → f.energy s w=f.energy s w' := by
  constructor
  · intro a _ _ f hf
    obtain ⟨j,p,_⟩ := grid_universal hn f hf
    have b := p _ _ _ gs len h
    have t' : Good t ∧ t.length=n := by
      clear p b a h' e
      induction w generalizing s with
      | nil =>
        have q : s=t := Option.some.inj h
        exact q ▸ And.intro gs len
      | cons x w ih =>
        obtain ⟨a,b⟩ := x
        rw [play] at h;split at h
        · rename_i u
          simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at u
          have q : Legal n s a b := ⟨gs,len,u.1.1,u.1.2,fun t => Bool.false_ne_true
            (u.2.symm.trans (List.contains_iff_mem.mpr t))⟩
          exact ih q.valid q.size' h
        · contradiction
    rw [a,p _ _ _ gs len h',f.labels t'.1 t'.2 e] at b
    exact lc (rc b.symm)
  · intro a
    simpa only [gridRead] using a _ (grid hn) (grid_face hn)

#print axioms grid_universal
#print axioms all_grid_tests
end FourByFour.Compression
end FileGridUniversal
