import Independent
noncomputable section

/- Original file Theorem.lean -/
section FileTheorem
/- Entry points. The source groups of the isomorphisms below are
   concrete abelianizations, not unspecified groups with assumed maps.
   See SCOPE.md for the passage from the continuous problem. -/
namespace FourByFour
open Strip Strip.Grp Book

namespace Census
variable {G : Type} [Grp G] {n : Nat}

/-- Exactly the square equations, with missing subscripts interpreted
    as identity. Both directions hold for arbitrary target groups. -/
theorem physical (hn : n=12 ∨ n=13) (f : Nat → G) :
    Model (book n) f ↔
      f 0=1 ∧ (∀ i, i∉(book n).keys → f i=1) ∧
      ∀ p, ok n p=true → law f (cell n p) := by
  constructor
  · intro h
    exact ⟨h.zero,h.outside,(equivalence f hn h.zero).mp h.equations⟩
  · rintro ⟨z,u,q⟩
    exact ⟨z,u,(equivalence f hn z).mpr q⟩

/-- First apply the spectator and single-tile laws. They determine
    exactly one naming. Imposing the physical two-tile laws on these
    names is then equivalent to a unique homomorphism. -/
theorem realize (hn : n=12 ∨ n=13) (v : Arc → G) (h : Local v (n-1)) :
    ∃ f, Spells n v f ∧ (∀ f', Spells n v f' → f'=f) ∧
      ((∀ p, ok n p=true → law f (cell n p)) ↔
        ∃ r : Hom (book n).Group G, (∀ i, r.f ((book n).sym i)=f i) ∧
          ∀ d : Hom (book n).Group G, (∀ i, d.f ((book n).sym i)=f i) → ∀ x, d.f x=r.f x) := by
  obtain ⟨f,s,u⟩ := uniqueNames hn h
  refine ⟨f,s,u,?_⟩
  constructor
  · intro q
    have m := (physical hn f).mpr ⟨s.unit,s.outside,q⟩
    exact ⟨(book n).eval m,(book n).symbol m,(book n).unique m⟩
  · rintro ⟨r,t,_⟩
    apply (equivalence f hn s.unit).mp
    intro c hc
    have a := congrArg r.f ((book n).model.equations c hc)
    rw [r.prod,r.prod,t,t,t,t] at a
    exact a
end Census

def IsAdditiveIso {G A : Type} [Grp G] (f : G → A) (plus : A → A → A) : Prop :=
  (∀ x y, f (x*y)=plus (f x) (f y)) ∧
  ∃ g : A → G, (∀ x, g (f x)=x) ∧ ∀ y, f (g y)=y

theorem isoOfUnique {G A : Type} [Grp G] {f : G → A} {plus : A → A → A}
    (m : ∀ x y, f (x*y)=plus (f x) (f y))
    (h : ∀ a, ∃ x, f x=a ∧ ∀ y, f y=a → y=x) : IsAdditiveIso f plus := by
  let g := fun a => Classical.choose (h a)
  have l (a) : f (g a)=a ∧ ∀ y, f y=a → y=g a := Classical.choose_spec (h a)
  exact ⟨m,g,fun x => ((l _).2 x rfl).symm,fun a => (l a).1⟩

abbrev Pair13 := Assembly.Result.Pair
abbrev Answer12 := Strip.Pair → Int
abbrev Answer13 := (Pair13 → Int) × Bool
def sum12 (x y : Answer12) := fun i => x i+y i
def sum13 (x y : Answer13) : Answer13 := (fun i => x.1 i+y.1 i,x.2 ^^ y.2)
noncomputable def result13 (x : More.Lattice) : Answer13 := (More.wind x,More.sign.bit x)

theorem iso12 : IsAdditiveIso Dozen.wind sum12 :=
  isoOfUnique (fun x y => funext (Dozen.readings.add x y)) Dozen.twelve

theorem iso13 : IsAdditiveIso result13 sum13 := by
  apply isoOfUnique
  · intro x y
    exact Prod.ext (funext (More.readings.add x y)) (More.sign.mul x y)
  · rintro ⟨f,b⟩
    obtain ⟨x,⟨hx,hy⟩,u⟩ := More.thirteen f b
    refine ⟨x,Prod.ext hx hy,?_⟩
    intro y h
    exact u y (congrArg Prod.fst h) (congrArg Prod.snd h)

def Exactly (A : Type) (n : Nat) :=
  ∃ l : List A, l.length=n ∧ l.Nodup ∧ ∀ a, a∈l

/-- The conclusions on the two ranked grid presentations, in integral
    coordinates. Boolean addition is exclusive or. -/
theorem discrete_result :
    Exactly Strip.Pair 66 ∧ Exactly Pair13 78 ∧
    IsAdditiveIso Dozen.wind sum12 ∧ IsAdditiveIso result13 sum13 ∧
    path.length=16 ∧ Spin.Closed path ∧
    (∀ i∈start, ∀ j∈start, i<j → turns i j path=0) ∧ ¬Spin.H path [] ∧
    More.torsion≠1 ∧ More.torsion*More.torsion=1 ∧ More.sign.bit More.torsion=true ∧
    (∀ x, (∀ p, More.wind x p=0) ↔ x=1 ∨ x=More.torsion) :=
  ⟨⟨Strip.allPairs,Strip.nPairs,Strip.distinctPairs,Strip.memPairs⟩,
    ⟨Assembly.Result.allPairs,Assembly.Result.nPairs,
      Assembly.Result.distinctPairs,Assembly.Result.memPairs⟩,
    iso12,iso13,More.certificate⟩

#print axioms Census.realize
#print axioms discrete_result
end FourByFour
end FileTheorem

/- Original file Walks.lean -/
section FileWalks
/- Direct criteria on pairs of closed labelled walks. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip FourByFour.Words

variable {s : Board} {w u : List Move} {n : Nat}

def sameWinding (s : Board) (w u : List Move) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x≠y → turns x y w=turns x y u

noncomputable def grade (hn : admitN n) (s : Board) (w : List Move) :=
  Ab.take (coordinates (detector hn)) (product n s w)

theorem necessary (hn : admitN n) (gs : Good s) (sz : s.length=n)
    (a : play s w=some s) (b : play s u=some s)
    (h : grade hn s w=grade hn s u) : sameWinding s w u := by
  intro x hx y hy e
  have m := congrArg (fun k => observe (detector hn) k (rank s x) (rank s y)) h
  change observe _ (Ab.take _ _) _ _=observe _ (Ab.take _ _) _ _ at m
  rw [winding hn gs sz a hx hy e,winding hn gs sz b hx hy e] at m
  omega

theorem agree (hn : admitN n) (gs : Good s) (sz : s.length=n)
    (a : play s w=some s) (b : play s u=some s)
    (h : sameWinding s w u) (i j : Nat) (l : 1≤i) (lt : i<j) (e : j≤n) :
    observe (detector hn) (grade hn s w) i j=observe (detector hn) (grade hn s u) i j := by
  obtain ⟨x,hx,rfl⟩ := covers gs i l (by omega)
  obtain ⟨y,hy,rfl⟩ := covers gs j (by omega) (by omega)
  have ne : x≠y := by intro q;subst y;omega
  unfold grade;rw [winding hn gs sz a hx hy ne,winding hn gs sz b hx hy ne,h _ hx _ hy ne]

noncomputable def class12 (s : Board) (w : List Move) : Dozen.Lattice :=
  grade (n:=12) (Or.inl rfl) s w
noncomputable def class13 (s : Board) (w : List Move) : More.Lattice :=
  grade (n:=13) (Or.inr rfl) s w

theorem compare12 (gs : Good s) (sz : s.length=12)
    (a : play s w=some s) (b : play s u=some s) :
    class12 s w=class12 s u ↔ sameWinding s w u := by
  refine ⟨necessary (Or.inl rfl) gs sz a b,?_⟩
  intro h
  obtain ⟨z,_,f⟩ := Dozen.twelve (Dozen.wind (class12 s u))
  refine (f _ ?_).trans (f _ rfl).symm
  funext p
  exact agree (Or.inl rfl) gs sz a b h p.i p.j p.lo p.lt p.hi

noncomputable def parity (s : Board) (w : List Move) := More.sign.bit (class13 s w)

theorem compare13 (gs : Good s) (sz : s.length=13)
    (a : play s w=some s) (b : play s u=some s) :
    class13 s w=class13 s u ↔ sameWinding s w u ∧ parity s w=parity s u := by
  constructor
  · intro h
    exact ⟨necessary (Or.inr rfl) gs sz a b h,congrArg More.sign.bit h⟩
  · rintro ⟨h,t⟩
    obtain ⟨z,_,f⟩ := More.thirteen (More.wind (class13 s u)) (parity s u)
    refine (f _ ?_ t).trans (f _ rfl rfl).symm
    funext p
    exact congrArg Neg.neg (agree (Or.inr rfl) gs sz a b h p.i p.j p.lo p.lt p.hi)

def directCode (n : Nat) (s t : Board) (a b : Nat) : Int :=
  if index a<index b then ↑(number n (a/4) (rank s a) (rank t b))
  else -(number n (b/4) (rank t b) (rank s a) : Int)

theorem direct_letter (n : Nat) (s t : Board) (a b : Nat) :
    letter (book n).sym (directCode n s t a b) = record n s t a b := by
  unfold directCode record rise
  split
  · rw [Full.el,Catalogue.clear]
  · rw [letter_neg,Full.el,Catalogue.clear]

def codeWord (n : Nat) (s : Board) : List Move → W
  | [] => []
  | (a,b)::w =>
    let t := s.map (jump (a,b))
    directCode n s t a b :: codeWord n t w

theorem recode (n : Nat) (s : Board) (w : List Move) :
    product n s w = read (book n).sym (codeWord n s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons m w h =>
    obtain ⟨a,b⟩ := m
    simp only [product,codeWord,Words.read,direct_letter,h]

theorem actual : class13 start path=More.torsion := by
  have h : (codeWord 13 start path).filter (· != 0)=More.signal := by decide +kernel
  change Ab.take (coordinates t13) (product 13 start path)=_
  rw [recode,← Full.elide,h,More.displays];rfl

theorem twice_only : class13 start path≠1 ∧ class13 start (path++path)=1 := by
  have g : Good start :=
    ⟨by decide +kernel,by
      have t : start.all (fun i => decide (i<16))=true := by decide +kernel
      exact fun i h => of_decide_eq_true (List.all_eq_true.mp t i h)⟩
  have u := pure_path (n:=13) (Or.inr rfl) g rfl legal_closed
  have mult (a : Board) (p q : List Move) (h : play a p=some start) :
      product 13 a (p++q)=product 13 a p*product 13 start q := by
    induction p generalizing a with
    | nil =>
      simp only [play,Option.some.injEq] at h
      subst a;simp only [List.nil_append,product,Grp.left]
    | cons m p ih =>
      obtain ⟨i,j⟩ := m
      rw [play] at h
      split at h
      · simp only [List.cons_append,product,ih _ h,Grp.assoc]
      · contradiction
  have eq : class13 start (path++path)=class13 start path*class13 start path := by
    change Ab.take _ (product 13 start (path++path))=_
    rw [mult _ _ _ legal_closed,Ab.combine _ _ _ u u];rfl
  rw [eq,actual]
  exact More.hasOrderTwo

#print axioms compare12
#print axioms compare13
#print axioms twice_only
end FourByFour.Motion
end FileWalks

/- Original file Connect.lean -/
section FileConnect
/- Transport between unlabelled vertices by actual slide lists. The
   definition works for every labelling of the starting vertex. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp
variable {n a b : Nat} {s t u : Board} {p q : List Move}

theorem append (f : play s p=some t) (q : List Move) (n : Nat) :
    play s (p++q)=play t q ∧ product n s (p++q)=product n s p*product n t q := by
  induction p generalizing s with
  | nil =>
    simp only [play,Option.some.injEq] at f;subst t
    simp only [List.nil_append,product,left,and_self]
  | cons m p ih =>
    obtain ⟨a,b⟩ := m
    rw [play] at f
    split at f
    · rename_i e
      have ⟨k,l⟩ := ih f
      simp only [List.cons_append,play,e,ite_true,product,k,l,assoc,and_self]
    · contradiction

def Connect (n : Nat) (s t : Board) (g : (book n).Group) :=
  ∀ s', s.Perm s' → ∃ w t', t.Perm t' ∧ play s' w=some t' ∧ product n s' w=g

theorem permutes (n : Nat) (h : s.Perm t) : Connect n s t 1 :=
  fun s' h' => ⟨[],s',h.symm.trans h',rfl,rfl⟩

theorem Connect.comp {x y : (book n).Group} (h : Connect n s t x)
    (k : Connect n t u y) : Connect n s u (x*y) := by
  intro v hv
  obtain ⟨w,b,bp,wb,wx⟩ := h v hv
  obtain ⟨q,d,dp,qd,qy⟩ := k b bp
  have ⟨i,j⟩ := append wb q n
  exact ⟨w++q,d,dp,i.trans qd,j.trans (by rw [wx,qy])⟩

theorem Across.carry (h : Across s t a b) (n : Nat) :
    Connect n s t (record n s t a b) := by
  intro v hv
  obtain ⟨g,ha,hb,_⟩ := h.valid
  have x : a∈v := hv.mem_iff.mp ha
  have y : b∉v := fun e => hb (hv.mem_iff.mpr e)
  let r := v.map (jump (a,b))
  have j := link (g.perm hv) h.step x y
  have e : t.Perm r := by
    obtain ⟨c,m,l,_⟩ := h.remainder
    obtain ⟨c',m',l',_⟩ := j.remainder
    exact l.trans ((List.Perm.cons b (m.symm.trans (hv.trans m')).cons_inv).trans l'.symm)
  refine ⟨[(a,b)],r,e,?_,?_⟩
  · rw [play,ite_eq_left];rfl
    simp [h.step,x,y]
  · change record n v r a b * 1=_
    rw [right]
    simp only [record,rise,rank_perm hv,rank_perm e]

theorem Across.back (h : Across s t a b) (n : Nat) :
    record n t s b a=(record n s t a b)⁻¹ := by
  have z := h.valid
  have e : index a ≠ index b :=
    fun x => z.2.2.1 ((show a=b from inject (z.1.on _ z.2.1) z.2.2.2 x) ▸ z.2.1)
  unfold record
  split <;> split <;> first | omega | rfl | rw [dual]

theorem Across.hop (h : Across s t a b) (n : Nat) (z : index b=index a+1) :
    record n s t a b=1 := by
  have u : index a<index b := by omega
  obtain ⟨r,g,_,e,f⟩ := h.fullframe u
  have ha := separation g (Nat.le_of_lt u) (show index b≤16 by
    have := (idx h.valid.2.2.2).1;omega)
  have m : rank s a=rank t b := by
    have hh := (h.bounds u).2.1
    unfold rank at *;omega
  rw [record,ite_eq_left u,rise,m,number,ite_eq_left rfl,(book n).model.zero]

structure Canon (n : Nat) (s t : Board) : Prop where
  there : Connect n s t 1
  here : Connect n t s 1

theorem Canon.trans (f : Canon n s t) (g : Canon n t u) : Canon n s u := by
  constructor
  · simpa only [left] using f.there.comp g.there
  · simpa only [left] using g.here.comp f.here

theorem Across.small (h : Across s t a b) (n : Nat) (e : index b+1=index a) :
    Canon n s t := by
  have p := h.reverse.hop n e.symm
  have z := h.reverse.back n
  rw [p,inv_unique (left 1)] at z
  exact ⟨z ▸ h.carry n,p ▸ h.reverse.carry n⟩

end FourByFour.Motion
end FileConnect

/- Original file Packing.lean -/
section FilePacking
/- Connectivity by slides along the snake with unchanged ranks. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book
variable {s t : Board} {n x y : Nat}

def cost (s : Board) := (s.map index).sum
def Packed (s : Board) := ∀ a∈s, ∀ b, b<16 → index b+1=index a → b∈s

theorem stepsAgree {a b : Nat} (ha : a<16) (hb : b<16) (e : index b+1=index a) :
    adjacent a b=true := by
  have h : (List.range 16).all (fun i => (List.range 16).all (fun j =>
    (index j+1 != index i) || adjacent i j))=true := by decide +kernel
  have k := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb)
  simpa only [e,bne_self_eq_false,Bool.false_or] using k

theorem lower (h : Good s) (u : Packed s) (hx : x∈s)
    (hy : y<16) (e : index y≤index x) : y∈s := by
  suffices r : ∀ k, index x≤index y+k → y∈s by exact r (index x) (by omega)
  intro k
  induction k generalizing x with
  | zero =>
    intro k
    have z := inject (h.on x hx) hy (by omega)
    exact z ▸ hx
  | succ k ih =>
    intro l
    by_cases t : index y=index x
    · exact inject (h.on x hx) hy t.symm ▸ hx
    let a := index (index x-1)
    have v := (idx (h.on x hx)).1
    have ⟨ha,hb⟩ := idx (show index x-1<16 by omega)
    have m : index a+1=index x := by unfold a;omega
    exact ih (u x hx a ha m) (by omega) (by omega)

theorem sub {s t : Board} (h : Good s) (g : Good t) (p : Packed t)
    (u : s.length=t.length) (r : Packed s) : s⊆t := by
  intro x hx
  by_cases hxt : x∈t
  · exact hxt
  have inc : x::t ⊆ s := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hx
    have he : index a≤index x := by
      by_cases e : index a≤index x
      · exact e
      exact False.elim (hxt (lower g p ha (h.on _ hx) (by omega)))
    exact lower h r hx (g.on _ ha) he
  have le := (List.nodup_cons.mpr ⟨hxt,g.different⟩).length_le_of_subset inc
  rw [List.length_cons] at le;omega

theorem packedSame (h : Good s) (g : Good t) (d : s.length=t.length)
    (ps : Packed s) (pt : Packed t) : s.Perm t :=
  (List.perm_ext_iff_of_nodup h.different g.different).mpr
    (fun _ => ⟨fun e => sub h g pt d ps e,fun e => sub g h ps d.symm pt e⟩)

theorem pack (n : Nat) (h : Good s) :
    ∃ t, Good t ∧ s.length=t.length ∧ Packed t ∧ Canon n s t := by
  suffices r : ∀ k, cost s≤k → ∃ t, Good t ∧ s.length=t.length ∧ Packed t ∧ Canon n s t by
    exact r (cost s) (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro lt
    by_cases z : Packed s
    · exact ⟨s,h,rfl,z,permutes n (List.Perm.refl _),permutes n (List.Perm.refl _)⟩
    have alt : ∃ a∈s, ∃ b, b<16 ∧ index b+1=index a ∧ b∉s := by
      apply Classical.byContradiction
      intro na;apply z
      intro a ha b hb eq
      exact Classical.byContradiction (fun nb => na ⟨a,ha,b,hb,eq,nb⟩)
    obtain ⟨a,ha,b,hb,eq,nb⟩ := alt
    let r := s.map (jump (a,b))
    have v := link h (stepsAgree (h.on _ ha) hb eq) ha nb
    have smaller : cost r < cost s := by
      obtain ⟨c,j,m,_⟩ := v.remainder
      unfold cost r
      rw [(m.map index).sum_nat,(j.map index).sum_nat,List.map_cons,List.map_cons,
          List.sum_cons,List.sum_cons];omega
    obtain ⟨t,g,l,u,f⟩ := ih (cost r) (by omega) v.reverse.valid.1 (Nat.le_refl _)
    exact ⟨t,g,v.eqSize.trans l,u,(v.small n eq).trans f⟩

theorem connected (n : Nat) (h : Good s) (g : Good t) (e : s.length=t.length) :
    Canon n s t := by
  obtain ⟨a,ha,ma,pa,ca⟩ := pack n h
  obtain ⟨b,hb,mb,pb,cb⟩ := pack n g
  have d := packedSame ha hb (ma.symm.trans (e.trans mb)) pa pb
  exact ca.trans ((Canon.mk (permutes n d) (permutes n d.symm)).trans ⟨cb.here,cb.there⟩)
end FourByFour.Motion
end FilePacking

/- Original file ReachBoard.lean -/
section FileReachBoard
/- Every generator is represented by a physical arc. Using actual
   snake moves to reach its initial state and to return from its final
   state, realize any prescribed product and lift every pure product. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words

def snapshot (m : Nat) := (List.range 16).filter m.testBit
def sample (n : Nat) (p : Nat × Nat) :=
  let s := snapshot p.1
  let a := p.2
  let b := p.2+4
  let t := s.map (jump (a,b))
  (s.length==n && adjacent a b && s.contains a && !s.contains b &&
    decide (index a<index b) &&
    number n (a/4) (rank s a) (rank t b) == label n (cut p.1 a))

variable {n : Nat} {s t : Board} {g : (book n).Group}
theorem samples (hn : admitN n) : (reps n).all (sample n)=true := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem snapshot_ok (m : Nat) : Good (snapshot m) := by
  constructor
  · exact List.filter_sublist.nodup (by decide +kernel : (List.range 16).Nodup)
  · intro x hx;exact List.mem_range.mp (List.mem_filter.mp hx).1

theorem primitive (hn : admitN n) (i : Nat) (hi : i∈(book n).keys) :
    ∃ s t, Good s ∧ s.length=n ∧ Good t ∧ t.length=n ∧
      Connect n s t ((book n).sym i) ∧ Connect n t s ((book n).sym i)⁻¹ := by
  rw [(examples hn).1] at hi
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  have hit := List.all_eq_true.mp (samples hn) d hd
  simp only [sample,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem,
    Bool.not_eq_true'] at hit
  obtain ⟨⟨⟨⟨⟨e,r⟩,x⟩,y⟩,z⟩,q⟩ := hit
  let a := d.2
  let b := d.2+4
  let S := snapshot d.1
  let T := S.map (jump (a,b))
  have v := link (snapshot_ok d.1) r x (fun h => Bool.false_ne_true (y.symm.trans
    (List.contains_iff_mem.mpr h)))
  have m : record n S T a b=(book n).sym (label n (cut d.1 a)) := by
    unfold record;rw [ite_eq_left z];exact congrArg (book n).sym q
  refine ⟨S,T,snapshot_ok _,e,v.reverse.valid.1,v.eqSize.symm.trans e,?_,?_⟩
  · exact m ▸ v.carry n
  · have j := (v.back n).trans (congrArg Inv.inv m)
    exact j ▸ v.reverse.carry n

theorem useLetter (hn : admitN n) (gs : Good s) (len : s.length=n)
    {i : Int} (hi : i.natAbs ∈ (book n).keys) :
    Connect n s s (letter (book n).sym i) := by
  obtain ⟨a,b,o,d,p,e,h,k⟩ := primitive hn _ hi
  unfold letter
  split
  · exact permutes n (List.Perm.refl _)
  · have u := connected n gs o (len.trans d.symm)
    have v := connected n gs p (len.trans e.symm)
    split
    · simpa only [left,right] using (v.there.comp k).comp u.here
    · simpa only [left,right] using (u.there.comp h).comp v.here

theorem cover (hn : admitN n) (gs : Good s) (len : s.length=n)
    (g : (book n).Group) : Connect n s s g := by
  obtain ⟨w,r,rfl⟩ := (book n).reaches g
  induction w with
  | nil => exact permutes n (List.Perm.refl _)
  | cons i w ih =>
    rw [Words.read]
    exact (useLetter hn gs len (r i (List.mem_cons_self ..))).comp
      (ih (fun j h => r j (List.mem_cons_of_mem _ h)))

theorem close (hn : admitN n) (gs : Good s) (len : s.length=n) {w : List Move}
    (endpoints : s.Perm t) (h : play s w=some t)
    (hp : Pure (coordinates (detector hn)) (product n s w)) : t=s := by
  have m := Spin.play_map h
  have eq : s.map (fun x => trace x w)=s.map id := by
    apply List.map_eq_map_iff.mpr
    intro x hx
    have ns : 2≤n := by rcases hn with rfl|rfl <;> decide
    obtain ⟨y,hy,k⟩ := covers gs (if rank s x=1 then 2 else 1) (by split <;> omega)
      (by split <;> omega)
    have ne : x≠y := by intro e;subst y;split at k <;> omega
    have r := (evaluate hn gs len h hx hy ne).1
    have c : ((detector hn).f (product n s w)).step (rank s x)=rank s x := hp _
    rw [c,← rank_perm endpoints] at r
    have tr : trace x w∈s := by
      apply endpoints.mem_iff.mpr
      rw [← m]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    apply inject (gs.on _ tr) (gs.on _ hx)
    have a := Across.before_iff gs tr hx
    have b := Across.before_iff gs hx tr;omega
  rw [List.map_id] at eq
  exact m.symm.trans eq

theorem lift (hn : admitN n) (gs : Good s) (len : s.length=n)
    (g : (book n).Group) (p : Pure (coordinates (detector hn)) g) :
    ∃ w, play s w=some s ∧ product n s w=g := by
  obtain ⟨w,t,q,h,rfl⟩ := cover hn gs len g s (List.Perm.refl _)
  exact ⟨w,h.trans (congrArg some (close hn gs len q h p)),rfl⟩

theorem onto (hn : admitN n) (gs : Good s) (len : s.length=n)
    (x : Ab.Group (coordinates (detector hn))) :
    ∃ w, play s w=some s ∧ grade hn s w=x := by
  obtain ⟨g,p,rfl⟩ := Ab.onto _ x
  obtain ⟨w,h,e⟩ := lift hn gs len g p
  exact ⟨w,h,by unfold grade;rw [e]⟩

#print axioms onto
end FourByFour.Motion
end FileReachBoard

/- Original file OnTheBoard.lean -/
section FileOnTheBoard
/- Final physical-walk statements. Any labelling of any initial
   occupied set is allowed. An input vector is indexed by the ranks
   of its two initial sites. Positive rotation uses the ray convention
   in Witness.lean. -/
namespace FourByFour.Motion
open FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp

def requests12 (s : Board) (f : Answer12) (w : List Move) :=
  ∀ x∈s, ∀ y∈s, ∀ k : Pair, rank s x=k.i → rank s y=k.j → turns x y w=f k
def requests13 (s : Board) (f : Answer13) (w : List Move) :=
  parity s w=f.2 ∧
  ∀ x∈s, ∀ y∈s, ∀ k : Pair13, rank s x=k.i → rank s y=k.j → turns x y w=f.1 k

theorem prescribed12 {s : Board} (gs : Good s) (len : s.length=12) (f : Answer12) :
    ∃ w, play s w=some s ∧ requests12 s f w := by
  obtain ⟨z,h,_⟩ := Dozen.twelve (fun i => -f i)
  obtain ⟨w,e,r⟩ := onto (n:=12) (Or.inl rfl) gs len z
  refine ⟨w,e,?_⟩
  intro x hx y hy k ix jy
  have neq : x≠y := by
    intro t; subst y; have l := k.lt;omega
  have t := winding (n:=12) (Or.inl rfl) gs len e hx hy neq
  change observe t12 (grade (n:=12) (Or.inl rfl) s w) _ _ = _ at t
  rw [r,ix,jy] at t
  have u : observe t12 z k.i k.j= -f k := congrFun h k
  omega

theorem prescribed13 {s : Board} (gs : Good s) (len : s.length=13) (f : Answer13) :
    ∃ w, play s w=some s ∧ requests13 s f w := by
  obtain ⟨z,⟨h,b⟩,_⟩ := More.thirteen f.1 f.2
  obtain ⟨w,e,r⟩ := onto (n:=13) (Or.inr rfl) gs len z
  refine ⟨w,e,?_,?_⟩
  · exact (congrArg More.sign.bit r).trans b
  intro x hx y hy k ix jy
  have neq : x≠y := by
    intro t; subst y; have l := k.lt;omega
  have t := winding (n:=13) (Or.inr rfl) gs len e hx hy neq
  change observe t13 (grade (n:=13) (Or.inr rfl) s w) _ _ = _ at t
  rw [r,ix,jy] at t
  have u : -observe t13 z k.i k.j= f.1 k := congrFun h k
  omega

theorem board_result :
    (∀ s, Good s → s.length=12 →
      (∀ f, ∃ w, play s w=some s ∧ requests12 s f w) ∧
      ∀ w u, play s w=some s → play s u=some s →
        (class12 s w=class12 s u ↔ sameWinding s w u)) ∧
    (∀ s, Good s → s.length=13 →
      (∀ f, ∃ w, play s w=some s ∧ requests13 s f w) ∧
      ∀ w u, play s w=some s → play s u=some s →
        (class13 s w=class13 s u ↔ sameWinding s w u ∧ parity s w=parity s u)) ∧
    class13 start path≠1 ∧ class13 start (path++path)=1 :=
  ⟨fun _ g h => ⟨prescribed12 g h,fun _ _ => compare12 g h⟩,
    fun _ g h => ⟨prescribed13 g h,fun _ _ => compare13 g h⟩,twice_only⟩

#print axioms board_result
end FourByFour.Motion
end FileOnTheBoard
