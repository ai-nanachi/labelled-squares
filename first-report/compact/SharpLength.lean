import FullCentres

/- GridHexagon.lean -/
section FileGridHexagon
/- Geometry of a six-step circuit in a product of integer rays.
   A circuit without an opposite chord runs along three independent
   coordinate directions and then takes their inverses in order. -/

namespace LabelledSquare.Hex
open Box
variable {D : Type} {a b c d e f : Vtx D} {p q r : D}

structure Axis (p : D) (a b : Vtx D) : Prop where
  off : Off p a b
  unit : a p+1=b p ∨ b p+1=a p

theorem Axis.step (h : Axis p a b) : Next a b := ⟨p,h.off,h.unit⟩
theorem Axis.ne (h : Axis p a b) : a p≠b p := by have := h.unit;omega
theorem Axis.rev (h : Axis p a b) : Axis p b a := ⟨h.off.symm,h.unit.symm⟩
theorem axis (h : Next a b) : ∃ i, Axis i a b :=
  h.imp fun _ k => ⟨k.1,k.2⟩

theorem located (h : Next a b) (i : D) (k : a i ≠ b i) : Axis i a b := by
  obtain ⟨j,t⟩ := axis h
  by_cases e : i=j
  · exact e.symm ▸ t
  · exact (k (t.off i e)).elim

theorem copied (h : Next a b) (g : ∀ i, a i+d i=b i+c i) : Next c d := by
  obtain ⟨i,s⟩ := axis h
  refine ⟨i,?_,?_⟩
  · intro j n
    have := s.off j n
    have := g j
    omega
  · have := s.unit
    have := g i
    omega

theorem cancel_on (h : Next a b) (g : Next c d) (i : D)
    (k : (a i<b i ∧ d i<c i) ∨ (b i<a i ∧ c i<d i)) :
    ∀ j, a j+c j=b j+d j := by
  have v := located h i (by omega)
  have w := located g i (by omega)
  intro j
  by_cases s : j=i
  · subst j;have := v.unit;have := w.unit;omega
  · rw [v.off j s,w.off j s]

/-- A three-edge subpath with no chord cannot reverse any coordinate. -/
theorem monotone (ab : Next a b) (bc : Next b c) (cd : Next c d) (no : ¬Next a d)
    (i : D) : (a i≤b i ∧ b i≤c i ∧ c i≤d i) ∨ (d i≤c i ∧ c i≤b i ∧ b i≤a i) := by
  have first : ¬ ((a i<b i ∧ c i<b i) ∨ (b i<a i ∧ b i<c i)) := by
    intro op
    apply no
    apply copied cd
    intro j
    have := cancel_on ab bc i op j
    omega
  have middle : ¬ ((a i<b i ∧ d i<c i) ∨ (b i<a i ∧ c i<d i)) := by
    intro op
    apply no
    apply copied bc
    intro j
    have := cancel_on ab cd i op j
    omega
  have last : ¬ ((b i<c i ∧ d i<c i) ∨ (c i<b i ∧ c i<d i)) := by
    intro op
    apply no
    apply copied ab
    intro j
    have := cancel_on bc cd i op j
    omega
  omega

structure Chordless (a b c d e f : Vtx D) : Prop where
  ab : Next a b
  bc : Next b c
  cd : Next c d
  de : Next d e
  ef : Next e f
  fa : Next f a
  ad : ¬Next a d
  be : ¬Next b e
  cf : ¬Next c f

namespace Chordless
variable (h : Chordless a b c d e f)
include h

theorem rot : Chordless b c d e f a :=
  ⟨h.bc,h.cd,h.de,h.ef,h.fa,h.ab,h.be,h.cf,fun k => h.ad k.symm⟩

theorem half : Chordless d e f a b c := h.rot.rot.rot

theorem stripe (k : Axis p a b) :
    c p=b p ∧ d p=b p ∧ e p=a p ∧ f p=a p := by
  have he := monotone h.ab h.bc h.cd h.ad p
  have hs := monotone h.ef h.fa h.ab (fun q => h.be q.symm) p
  have ht := h.de.tight p
  have hn := k.unit
  omega

theorem opposite (k : Axis p a b) : Axis p d e := by
  have g := h.stripe k
  obtain ⟨i,v⟩ := axis h.de
  by_cases x : p=i
  · exact x.symm ▸ v
  · have := v.off p x
    exact (k.ne (by omega)).elim

theorem separate (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) :
    p≠q ∧ q≠r ∧ p≠r := by
  have g := h.stripe u
  have j := h.rot.stripe v
  refine ⟨?_,?_,?_⟩
  · rintro rfl;exact v.ne g.1.symm
  · rintro rfl;exact w.ne j.1.symm
  · rintro rfl;exact w.ne (g.1.trans g.2.1.symm)

variable [DecidableEq D]

theorem corners (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) :
    Axis q (put a q (c q)) a ∧ Axis p (put a q (c q)) c ∧ Axis r (put a q (c q)) e := by
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  obtain ⟨cp,dp,ep,_⟩ := h.stripe u
  obtain ⟨_,eq,_,_⟩ := h.rot.stripe v
  have m : Axis p (put a q (c q)) c := by
    refine ⟨?_,?_⟩
    · intro i k
      by_cases s : i=q
      · subst i;exact at_put ..
      · rw [put,ite_eq_right s,u.off i k,v.off i s]
    · rw [put,ite_eq_right pq,cp]
      exact u.unit
  have l : Axis p d e := h.opposite u
  refine ⟨⟨(put_off _ _ _).symm,?_⟩,m,⟨?_,?_⟩⟩
  · rw [at_put,u.off q pq.symm]
    exact v.unit.symm
  · intro i k
    by_cases t : i=p
    · subst i;rw [put,ite_eq_right pq,ep]
    · rw [m.off i t,w.off i k,l.off i t]
  · rw [m.off r pr.symm,←l.off r pr.symm]
    exact w.unit

theorem changes (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) (i : D) :
    put a q (c q) i ≠ put d q (f q) i ↔ i=p ∨ i=q ∨ i=r := by
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  constructor
  · intro z
    by_contra he
    simp only [not_or] at he
    exact z (by rw [put,put,ite_eq_right he.2.1,ite_eq_right he.2.1,u.off i he.1,v.off i he.2.1,
      w.off i he.2.2])
  · rintro (rfl|rfl|rfl)
    · rw [put,put,ite_eq_right pq,ite_eq_right pq,(h.stripe u).2.1];exact u.ne
    · rw [at_put,at_put,(h.rot.stripe v).2.2.1];exact Ne.symm v.ne
    · rw [put,put,ite_eq_right qr.symm,ite_eq_right qr.symm,u.off _ pr.symm,v.off _ qr.symm]
      exact w.ne

end Chordless
#print axioms Chordless.corners
#print axioms Chordless.changes
end LabelledSquare.Hex
end FileGridHexagon

/- MissingCorner.lean -/
section FileMissingCorner
/- Of the two missing corners of any chordless six-step circuit, at least
   one is valid. This is the only place the two spatial dimensions matter. -/

namespace LabelledSquare.Hex
open Corners Box Hull
variable {n : ℕ} {p q r : D n} {x y a b c d e f : V n}

/-- There is a valid grid vertex agreeing with x off the specified axis. -/
def Port (x : V n) (p : D n) := ∃ a : V n, Valid a ∧ Off p x a

theorem Port.hit {i j : Fin n} (k : i≠j) (v : num x i=num x j) (m : Port x p) :
    p.1=i ∨ p.1=j := by
  obtain ⟨a,h,w⟩ := m
  by_contra z
  rw [not_or] at z
  apply k
  apply h.inj
  rw [←off_num w (Ne.symm z.1),←off_num w (Ne.symm z.2),v]

theorem Port.bounds (h : Port x p) (k : Port x q) (pq : p≠q) :
    ∀ i, x i≤3 := by
  obtain ⟨a,v,s⟩ := h
  obtain ⟨b,u,t⟩ := k
  intro i
  by_cases j : i=p
  · subst i;rw [t p pq];exact u.bound p
  · rw [s i j];exact v.bound i

/-- If x is forbidden, then every repair changes one of the two
    colliding labels. Two different labels pin down that pair. -/
theorem conflict (pq : p.1 ≠ q.1) (h : Port x p) (k : Port x q) (m : Port x r)
    (w : ¬Valid x) :
    (r.1=p.1 ∨ r.1=q.1) ∧ ∀ u : Fin 2, x (p.1,u)=x (q.1,u) := by
  have ne : p≠q := fun e => pq (congrArg Prod.fst e)
  have limit := h.bounds k ne
  have t : ¬ Function.Injective (num x) := fun u => w ⟨limit,u⟩
  unfold Function.Injective at t
  push Not at t
  obtain ⟨i,j,e,v⟩ := t
  have z := h.hit v e
  have z' := k.hit v e
  have z'' := m.hit v e
  have u : (r.1=p.1 ∨ r.1=q.1) ∧ num x p.1=num x q.1 := by
    rcases z with u|u <;> rcases z' with a|a
    · exact (pq (u.trans a.symm)).elim
    · rw [u,a];exact ⟨z'',e⟩
    · rw [u,a];exact ⟨z''.symm,e.symm⟩
    · exact (pq (u.trans a.symm)).elim
  refine ⟨u.1,?_⟩
  have g := u.2
  have := limit (p.1,0)
  have := limit (q.1,0)
  unfold num at g
  intro k
  rcases (show k=0 ∨ k=1 by omega) with hk|hk <;> rw [hk] <;> omega

theorem shared (pq : p≠q) (qr : q≠r) (pr : p≠r) (same : p.2=q.2)
    (hx : Port x p) (kx : Port x q) (mx : Port x r)
    (hy : Port y p) (ky : Port y q) (my : Port y r)
    (delta : ∀ i, x i≠y i ↔ i=p ∨ i=q ∨ i=r) : Valid x ∨ Valid y := by
  by_contra h
  rw [not_or] at h
  have labels : p.1≠q.1 := fun t => pq (Prod.ext t same)
  obtain ⟨l,t⟩ := conflict labels hx kx mx h.1
  obtain ⟨_,u⟩ := conflict labels hy ky my h.2
  have dr := (delta r).mpr (Or.inr (Or.inr rfl))
  rcases l with a|a
  · have k : x (q.1,r.2)≠y (q.1,r.2) := by
      rw [←t,←u,←a];exact dr
    rcases (delta _).mp k with g|g|g
    · exact labels (congrArg Prod.fst g).symm
    · exact pr (Prod.ext a.symm (same.trans (congrArg Prod.snd g).symm))
    · exact labels (a.symm.trans (congrArg Prod.fst g).symm)
  · have k : x (p.1,r.2)≠y (p.1,r.2) := by
      rw [t,u,←a];exact dr
    rcases (delta _).mp k with g|g|g
    · exact qr (Prod.ext a.symm (same.symm.trans (congrArg Prod.snd g).symm))
    · exact labels (show (p.1,r.2).1=q.1 from congrArg Prod.fst g)
    · exact labels ((congrArg Prod.fst g).trans a)

theorem either_corner (pq : p≠q) (qr : q≠r) (pr : p≠r)
    (hx : Port x p) (kx : Port x q) (mx : Port x r)
    (hy : Port y p) (ky : Port y q) (my : Port y r)
    (delta : ∀ i, x i≠y i ↔ i=p ∨ i=q ∨ i=r) : Valid x ∨ Valid y := by
  rcases (show p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2 by omega) with k|k|k
  · exact shared pq qr pr k hx kx mx hy ky my delta
  · apply shared qr pr.symm pq.symm k kx mx hx ky my hy
    intro i
    rw [delta];tauto
  · apply shared pr.symm pq qr.symm k mx hx kx my hy ky
    intro i
    rw [delta];tauto

theorem fill (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (h : Chordless a b c d e f) :
    (∃ x, Valid x ∧ Next x a ∧ Next x c ∧ Next x e) ∨
    (∃ y, Valid y ∧ Next y d ∧ Next y f ∧ Next y b) := by
  obtain ⟨p,u⟩ := axis h.ab
  obtain ⟨q,v⟩ := axis h.bc
  obtain ⟨r,w⟩ := axis h.cd
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  obtain ⟨x₁,x₂,x₃⟩ := h.corners u v w
  obtain ⟨y₁,y₂,y₃⟩ := h.half.corners (h.opposite u) (h.rot.opposite v)
    (h.rot.rot.opposite w)
  have ok := either_corner pq qr pr
    ⟨_,hc,x₂.off⟩ ⟨_,ha,x₁.off⟩ ⟨_,he,x₃.off⟩
    ⟨_,hf,y₂.off⟩ ⟨_,hd,y₁.off⟩ ⟨_,hb,y₃.off⟩ (h.changes u v w)
  rcases ok with s|s
  · exact .inl ⟨_,s,x₁.step,x₂.step,x₃.step⟩
  · exact .inr ⟨_,s,y₁.step,y₂.step,y₃.step⟩

#print axioms fill
end LabelledSquare.Hex
end FileMissingCorner

/- SixSteps.lean -/
section FileSixSteps
/- A chord divides a hexagon into two squares. A valid missing corner
   fills a chordless hexagon with three squares. This proof works
   for every additive edge reading satisfying the two local laws. -/

noncomputable section
namespace LabelledSquare.Hex
open Corners Box Hull
variable {n : ℕ} {a b c d e f x : V n}
variable {A : Type} [AddCommGroup A] {t : V n → V n → A}

structure Flat (t : V n → V n → A) : Prop where
  cancel : ∀ {a b}, Valid a → Valid b → Next a b → t a b + t b a = 0
  square : ∀ {a b c d}, Valid a → Valid b → Valid c → Valid d →
    Next a b → Next b c → Next a d → Next d c → t a b+t b c=t a d+t d c

def six (t : V n → V n → A) (a b c d e f : V n) :=
  t a b + t b c + t c d + t d e + t e f + t f a

theorem rotate : six t a b c d e f = six t b c d e f a := by
  unfold six;abel

theorem through (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a)
    (ad : Next a d) : six t a b c d e f=0 := by
  have u := h.square ha hb hc hd ab bc ad cd.symm
  have v := h.square hd he hf ha de ef ad.symm fa.symm
  unfold six
  rw [u,add_assoc (t a d + t d c + t c d),v]
  calc
    _ = (t d c+t c d) + (t a f+t f a) + (t a d+t d a) := by abel
    _ = 0 := by rw [h.cancel hd hc cd.symm,h.cancel ha hf fa.symm,
                    h.cancel ha hd ad,zero_add,zero_add]

theorem hub (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a)
    (hx : Valid x) (xa : Next x a) (xc : Next x c) (xe : Next x e) :
    six t a b c d e f=0 := by
  have u := h.square ha hb hc hx ab bc xa.symm xc
  have v := h.square hc hd he hx cd de xc.symm xe
  have k := h.square he hf ha hx ef fa xe.symm xa
  calc
    six t a b c d e f = (t a b+t b c) + (t c d+t d e) + (t e f+t f a) := by
      unfold six;abel
    _ = (t a x+t x a) + (t c x+t x c) + (t e x+t x e) := by rw [u,v,k];abel
    _ = 0 := by rw [h.cancel ha hx xa.symm,h.cancel hc hx xc.symm,
                    h.cancel he hx xe.symm,zero_add,zero_add]

theorem hexagon (h : Flat t) (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fa : Next f a) :
    six t a b c d e f=0 := by
  by_cases ad : Next a d
  · exact through h ha hb hc hd he hf ab bc cd de ef fa ad
  by_cases be : Next b e
  · rw [rotate];exact through h hb hc hd he hf ha bc cd de ef fa ab be
  by_cases cf : Next c f
  · rw [rotate,rotate];exact through h hc hd he hf ha hb cd de ef fa ab bc cf
  have k : Chordless a b c d e f := ⟨ab,bc,cd,de,ef,fa,ad,be,cf⟩
  rcases fill ha hb hc hd he hf k with ⟨_,z,u,v,w⟩|⟨_,z,u,v,w⟩
  · exact hub h ha hb hc hd he hf ab bc cd de ef fa z u v w
  · rw [rotate,rotate,rotate];exact hub h hd he hf ha hb hc de ef fa ab bc cd z u v w

def shade (a : V n) : ℕ := ∑ i, a i

theorem inc_shade {i : D n} (h : Off i a b) (e : a i+1=b i) :
    shade a + 1=shade b := by
  have t (j : D n) : b j=a j+(if j=i then 1 else 0) := by
    by_cases r : j=i
    · subst j;simpa using e.symm
    · rw [h j r,ite_eq_right r,add_zero]
  simp only [shade,t,Finset.sum_add_distrib]
  simp

theorem next_shade (h : Next a b) : shade a+1=shade b ∨ shade b+1=shade a := by
  obtain ⟨i,u,e|e⟩ := h
  · exact .inl (inc_shade u e)
  · exact .inr (inc_shade u.symm e)

inductive Walk (t : V n → V n → A) : V n → V n → ℕ → A → Prop
  | stay {x : V n} : Valid x → Walk t x x 0 0
  | cons {x y z : V n} {d : ℕ} {r : A} : Valid x → Next x y → Walk t y z d r → Walk t x z (d+1) (t x y+r)

variable {k : ℕ} {r : A}

theorem Walk.parity (h : Walk t a b k r) : (shade a+k)%2=shade b%2 := by
  induction h with
  | stay _ => simp
  | cons _ e _ ih => have := next_shade e;omega

theorem short (h : Flat t) (p : Walk t a a k r) (hk : k<8) : r=0 := by
  have := p.parity
  rcases (show k=0 ∨ k=2 ∨ k=4 ∨ k=6 by omega) with rfl|rfl|rfl|rfl
  · cases p;rfl
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb ba t₂ =>
        cases t₂
        rw [add_zero,h.cancel ha hb ab]
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb bc t₂ =>
        cases t₂ with
        | cons hc cd t₃ =>
          cases t₃ with
          | cons hd da t₄ =>
            cases t₄
            rw [add_zero,←add_assoc,h.square ha hb hc hd ab bc da.symm cd.symm,
              add_assoc,←add_assoc _ _ (t _ _),h.cancel hd hc cd.symm,zero_add,h.cancel ha hd da.symm]
  · cases p with
    | cons ha ab t₁ =>
      cases t₁ with
      | cons hb bc t₂ =>
        cases t₂ with
        | cons hc cd t₃ =>
          cases t₃ with
          | cons hd de t₄ =>
            cases t₄ with
            | cons he ef t₅ =>
              cases t₅ with
              | cons hf fa t₆ =>
                cases t₆
                rw [add_zero]
                simp only [←add_assoc]
                exact hexagon h ha hb hc hd he hf ab bc cd de ef fa

#print axioms hexagon
#print axioms short
end LabelledSquare.Hex
end
end FileSixSteps

/- StarClass.lean -/
section FileStarClass
/- An eight-slide loop, with a prescribed base board. Its image is
   contractible after taking centres, and its integral homology class
   is the order-two element detected by the sixteen-slide argument. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Eight
open FourByFour FourByFour.CrossWord
open Motion Singular Statement

def marker : ACode := fun i d => if d=0 then i%4 else i/4

theorem separated :
    (pairs start).all (fun e => pass marker steps e.1 e.2)=true := by decide +kernel

def tilesLoop := gridLoop Thirteen.board CrossWord.legal
def projected := pointLoop Thirteen.board CrossWord.legal

theorem points_contract :
    projected.Homotopic (Path.refl (gridCentres 13 (home Thirteen.board))) :=
  contract_pairs Thirteen.board CrossWord.legal (by decide +kernel) separated

theorem all_times (r : I) :
    Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
    gridCentres 13 (tilesLoop r) = projected r :=
  ⟨(tilesLoop r).property, physical Thirteen.board CrossWord.legal r,rfl⟩

theorem winding_zero (i j : Fin 13) (lt : i < j) (k : ℤ) :
    Count tilesLoop i j k ↔ k=0 := by
  rw [tilesLoop,real_count Thirteen.board CrossWord.legal i j lt.ne k]
  rw [turns_zero (Thirteen.board.mem i) (Thirteen.board.mem j) (Thirteen.increasing lt)]

def gridClass : R ⟶ (integral 1).obj (TopCat.of (DF 13)) :=
  loopClass (X:=TopCat.of (DF 13)) tilesLoop.toContinuousMap
    (tilesLoop.source.trans tilesLoop.target.symm)

def slideClass : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) :=
  gridClass ≫ (integral 1).map (inc 13) ≫ (integral 1).map (toSquares 13)

/-- The square motion has nonzero class even though only two labels move. -/
theorem lives : gridClass ≠ 0 := by
  apply Singular.nontrivial (X:=DF 13) Measurement.local_rule
  intro zero
  have z : Signal.measure (u:=steps) CrossWord.legal = 0 := by
    have h : Dyadic.total (Measurement.increment (n:=13)) tilesLoop =
        Signal.measure (u:=steps) CrossWord.legal :=
      (Measurement.walk_total Thirteen.board Thirteen.list_labels CrossWord.legal).trans
        (Signal.home (u:=steps) CrossWord.legal)
    exact h.symm.trans zero
  let y : Spin.V := fun _ => Spin.Tri.p
  have d := congrArg (fun t : Signal.Value => t.act y 0) z
  change Spin.cube steps y 0=y 0 at d
  rw [negative] at d
  exact (by decide : -Spin.Tri.p ≠ Spin.Tri.p) d

theorem nonzero : slideClass ≠ 0 := by
  have := inclusion_H1 13
  intro h
  apply lives
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) h
  change slideClass ≫ _ = 0 ≫ _ at g
  rw [slideClass,Category.assoc,Category.assoc,← Functor.map_comp,roundtrip,(integral 1).map_id,
    Category.comp_id,Limits.zero_comp] at g
  rw [g,Limits.zero_comp]

theorem dies : slideClass ≫ (integral 1).map (takeCentres 13) = 0 := by
  let c : TopCat.of Seam.RingTime ⟶ TopCat.of (DF 13) := Seam.asMap tilesLoop
  have p : Thirteen.parameterClass ≫ (integral 1).map c = gridClass :=
    push_loop (X:=TopCat.of Seam.RingTime) Seam.time Seam.time_eq c
  have q : Seam.asMap projected = c ≫ gridCentres 13 := Seam.natural tilesLoop (gridCentres 13)
  have t : (integral 1).map c ≫ (integral 1).map (gridCentres 13) = 0 := by
    rw [← Functor.map_comp,← q]
    exact Seam.homology_zero points_contract 1 one_ne_zero
  have er : inc 13 ≫ toSquares 13 ≫ takeCentres 13 = gridCentres 13 ≫ toPoints 13 := rfl
  rw [slideClass,← p,Category.assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp (integral 1) (toSquares 13),← Functor.map_comp (integral 1) (inc 13),
    er,Functor.map_comp,← Category.assoc ((integral 1).map c),t,Limits.zero_comp,Limits.comp_zero]

theorem same_class : slideClass (1:ℤ)=obstruction (1:ℤ) := by
  have p := congrArg (fun m : R ⟶ Projection.PointH 13 => m (1:ℤ)) dies
  exact ((exact_thirteen.2.2.2 _).mp p).resolve_left (fun h => nonzero (Crossing.on_one h))

theorem classification :
    steps.length=8 ∧ play start steps=some start ∧
    slideClass (1:ℤ)≠0 ∧ slideClass (1:ℤ)+slideClass (1:ℤ)=0 ∧
    (∀ x, (integral 1).map (takeCentres 13) x=0 ↔ x=0 ∨ x=slideClass (1:ℤ)) := by
  rw [same_class]
  exact ⟨rfl,CrossWord.legal,exact_thirteen.2⟩

#print axioms points_contract
#print axioms lives
#print axioms classification
end LabelledSquare.Eight
end
end FileStarClass

/- LeastSlides.lean -/
section FileLeastSlides
/- Sharp lower bound in the unit-slide model. The estimate holds at
   every initial labelled position, without a winding assumption. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Shortest
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Motion Realize LabelledSquare.Hex LabelledSquare.Hull
open LabelledSquare.Statement
variable {n : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

theorem flat : Hex.Flat (price (n:=n)) where
  cancel := price_cancel
  square := fun a b c d u v j k => price_square a b d c u v j k

theorem walk (g : FourByFour.Motion.Good s) (z : s.length=n) (e : play s w=some t) :
    Hex.Walk price (code n s) (code n t) w.length (Realize.count n s w) := by
  induction w generalizing s with
  | nil =>
    have v : s=t := Option.some.inj e
    subst t
    exact .stay (code_valid g z)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,h₁,h₂,u⟩ := Winding.legal_cons e
    have v : Legal n s a b := ⟨g,z,adj,h₁,h₂⟩
    simp only [Realize.count,Realize.sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]
    exact .cons (code_valid g z) (next_play v) (ih v.valid v.size' u)

theorem short_sum (g : FourByFour.Motion.Good s) (z : s.length=n)
    (e : play s w=some s) (len : w.length<8) : Realize.count n s w=0 :=
  Hex.short flat (walk g z e) len

def grid (h : OnBoard p s) (e : play s w=some s) :
    Singular.R ⟶ (integral 1).obj (TopCat.of (DF n)) :=
  Singular.loopClass (X:=TopCat.of (DF n)) (gridLoop h e).toContinuousMap
    ((gridLoop h e).source.trans (gridLoop h e).target.symm)

def classOf (h : OnBoard p s) (e : play s w=some s) :
    Singular.R ⟶ (integral 1).obj (TopCat.of (Squares n)) :=
  grid h e ≫ (integral 1).map (inc n) ≫ (integral 1).map (toSquares n)

theorem short_grid (h : OnBoard p s) (full : List.ofFn p=s)
    (e : play s w=some s) (len : w.length<8) : grid h e=0 := by
  have good : FourByFour.Motion.Good s := by
    rw [←full]
    constructor
    · exact List.nodup_ofFn.mpr h.inj
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact h.bound j
  have z : s.length=n := by rw [←full,List.length_ofFn]
  apply (cancel_mono ((Singular.K (TopCat.of (DF n))).homologyι 1)).mp
  erw [Limits.zero_comp]
  exact (in_chains h full e).trans (short_sum good z e len)

theorem vanishes (h : OnBoard p s) (full : List.ofFn p=s)
    (e : play s w=some s) (len : w.length<8) : classOf h e=0 := by
  rw [classOf,short_grid h full e len,Limits.zero_comp]

def WitnessLength (n k : ℕ) : Prop :=
  ∃ (p : Sites n) (s : FourByFour.Board) (h : OnBoard p s) (w : List Move)
    (e : play s w=some s), List.ofFn p=s ∧ w.length=k ∧
    classOf h e (1:ℤ) ≠ 0 ∧ (integral 1).map (takeCentres n) (classOf h e (1:ℤ))=0

/-- The eight-slide word is shortest over all legal initial boards and
    label orders for a nonzero integral class killed by taking centres. -/
theorem eight_is_least : IsLeast {k : ℕ | WitnessLength 13 k} 8 := by
  constructor
  · refine ⟨Thirteen.labels,start,Thirteen.board,CrossWord.steps,CrossWord.legal,
       Thirteen.list_labels,rfl,Eight.classification.2.2.1,?_⟩
    exact congrArg (fun u : Singular.R ⟶ Projection.PointH 13 => u (1:ℤ)) Eight.dies
  · rintro k ⟨p,b,h,u,l,full,rfl,ne,_⟩
    by_contra! bad
    apply ne
    rw [vanishes h full l bad]
    rfl

#print axioms vanishes
#print axioms eight_is_least
end LabelledSquare.Shortest
end
end FileLeastSlides

/- UnitColumns.lean -/
section FileUnitColumns
/- Every elementary winding column at twelve or thirteen labels has a
   shortest representative of length eight, with the initial arrangement
   chosen for the column. Only the two selected labels move. -/

noncomputable section
namespace LabelledSquare.Shortest
open FourByFour FourByFour.Compression LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Statement
open CategoryTheory

variable {n : ℕ} {w : List Move}

theorem actual (o : Origin n) (e : play o.home w=some o.home) :
    liftClass o e = Shortest.classOf (onBoard o.good o.size) e := by
  rw [liftClass,intoSquares,Functor.map_comp]
  rfl

def column (a b i j : Fin n) : ℤ :=
  if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1 else 0

def UnitLength (a b : Fin n) (k : ℕ) : Prop :=
  ∃ (o : Origin n) (u : List Move) (e : play o.home u=some o.home),
    u.length=k ∧ ∀ i j (ne : i≠j),
      winding ne (centreH n (liftClass o e (1:ℤ)))=column a b i j

def twist := FourByFour.first ++ FourByFour.first

structure Ready (o : Origin n) (a b : Fin n) : Prop where
  closes : play o.home twist=some o.home
  columns : ∀ i j, i≠j →
    turns (seats o.home o.size i) (seats o.home o.size j) twist=column a b i j

theorem least {a b u v : Fin n} (ab : a≠b) (uv : u≠v)
    {o : Origin n} (h : Ready o u v) : IsLeast {k : ℕ | UnitLength a b k} 8 := by
  constructor
  · let p := Equiv.swap a u
    have pa : p a=u := Equiv.swap_apply_left a u
    have pb : p b≠u := fun e => ab (p.injective (pa.trans e.symm))
    let q := Equiv.swap (p b) v
    let ρ := p.trans q
    have ra : ρ a=u := by
      change q (p a)=u
      rw [pa]
      exact Equiv.swap_apply_of_ne_of_ne pb.symm uv
    have rb : ρ b=v := Equiv.swap_apply_left _ _
    refine ⟨Rename.rotated ρ o,twist,Rename.closes ρ o h.closes,rfl,?_⟩
    intro i j ne
    rw [winding_loop,Rename.row_seats]
    change turns (seats o.home o.size (ρ i)) (seats o.home o.size (ρ j)) twist=_
    rw [h.columns _ _ (ρ.injective.ne ne),←ra,←rb]
    simp only [column,ρ.injective.eq_iff]
  · rintro k ⟨r,u,e,rfl,c⟩
    by_contra! small
    have z : liftClass r e=0 := by
      rw [actual]
      exact vanishes _ (seats_list _ _) _ small
    have g := c a b ab
    rw [z] at g
    change winding ab (centreH n 0)=_ at g
    simp [column] at g

def start12 : Origin 12 :=
  ⟨[0,1,2,3,8,9,10,11,12,13,14,15],
    ⟨by decide +kernel,by decide +kernel⟩,rfl⟩

def start13 : Origin 13 :=
  ⟨start,⟨by decide +kernel,by decide +kernel⟩,rfl⟩

set_option maxHeartbeats 3000000 in
theorem base12 : Ready start12 0 1 :=
  ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem base13 : Ready start13 0 1 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pair12 (a b : Fin 12) (ab : a≠b) : IsLeast {k : ℕ | UnitLength a b k} 8 :=
  least ab (by decide : (0:Fin 12)≠1) base12
theorem pair13 (a b : Fin 13) (ab : a≠b) : IsLeast {k : ℕ | UnitLength a b k} 8 :=
  least ab (by decide : (0:Fin 13)≠1) base13

#print axioms pair12
#print axioms pair13
end LabelledSquare.Shortest
end
end FileUnitColumns
