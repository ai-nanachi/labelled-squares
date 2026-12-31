import SquaredThirteen
import LoopsAndCycles
import Mathlib.Data.ZMod.Basic

/- ChainValue.lean -/
section FileChainValue
/- Singular 1-chains modulo boundaries. We work before imposing
   the cycle equation, so endpoints can be kept through subdivisions. -/

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Chain
open Singular
abbrev Target (X : Type) [TopologicalSpace X] := R ⟶ (K (TopCat.of X)).opcycles 1

variable {X : Type} [TopologicalSpace X]

def val (p : C(I,X)) : Target X :=
  segment (X:=TopCat.of X) p ≫ (K (TopCat.of X)).pOpcycles 1

def edgeMap (c : C(Δ₂,X)) (i : Fin 3) : C(I,X) where
  toFun t := c (edge i t)
  continuous_toFun :=
    c.continuous.comp ((StdSimplex.continuous_map (R:=ℝ) i.succAbove).comp
      StdSimplex.homeomorphI.symm.continuous)

theorem faced (c : C(Δ₂,X)) (i : Fin 3) :
    simplex (X:=TopCat.of X) (edgeMap c i) =
      (sx X).δ i (((TopCat.of X).toSSetObjEquiv _).symm c) := by
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  apply ContinuousMap.ext;intro u
  rw [TopCat.toSSetObjEquiv_δ_apply,simplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change c (StdSimplex.map i.succAbove
    (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI u))) = _
  rw [Homeomorph.symm_apply_apply]

theorem triangle (c : C(Δ₂,X)) :
    val (edgeMap c 2) + val (edgeMap c 0) = val (edgeMap c 1) := by
  let Y := TopCat.of X
  have h := (K Y).d_pOpcycles 2 1
  have a := congrArg (fun k : (K Y).X 2 ⟶ (K Y).opcycles 1 =>
    (ss Y).ιChainComplex (R:=R) ((Y.toSSetObjEquiv _).symm c) ≫ k) h
  dsimp only at a
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three] at a
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,Limits.comp_zero] at a
  norm_num at a
  unfold val Singular.segment
  rw [faced,faced,faced]
  apply sub_eq_zero.mp
  convert a using 1
  abel

theorem constant (x : X) : val (ContinuousMap.const _ x)=0 := by
  have a := triangle (ContinuousMap.const _ x)
  change val (ContinuousMap.const _ x)+val (ContinuousMap.const _ x) =
    val (ContinuousMap.const _ x) at a
  exact add_left_cancel (show val (ContinuousMap.const _ x)+val (ContinuousMap.const _ x) =
    val (ContinuousMap.const _ x)+0 by rw [add_zero];exact a)

def coord (k : Fin 3) (u : Δ₂) : I :=
  ⟨u.weights k,StdSimplex.weights_nonneg _,StdSimplex.weights_apply_le_one _ _⟩

theorem continuous_coord (k : Fin 3) : Continuous (coord k) :=
  (StdSimplex.continuous_weights_apply ℝ k).subtype_mk _

def lsup (u : Δ₂) : I := unitInterval.symm (coord 0 u)
def linf (u : Δ₂) : I := coord 2 u

theorem upper_cont : Continuous lsup :=
  unitInterval.continuous_symm.comp (continuous_coord _)
theorem lower_cont : Continuous linf := continuous_coord _

theorem weights (i : Fin 3) (t : I) (k : Fin 3) :
    (coord k (edge i t):ℝ) =
      (if i.succAbove 0 = k then 1-(t:ℝ) else 0) +
      (if i.succAbove 1 = k then (t:ℝ) else 0) := by
  change (edge i t).weights k=_
  rw [edge_eq,along_points,StdSimplex.weights_duple]
  simp [Finsupp.single_apply]
  split <;> simp

theorem e0 (t : I) : lsup (edge 0 t)=1 ∧ linf (edge 0 t)=t := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]
theorem e1 (t : I) : lsup (edge 1 t)=t ∧ linf (edge 1 t)=t := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]
theorem e2 (t : I) : lsup (edge 2 t)=t ∧ linf (edge 2 t)=0 := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]


/-- Stokes' formula with the two triangles sharing the same diagonal. -/
theorem square (F : C(I × I,X)) :
    val ⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ +
    val ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
    val ⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ +
    val ⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
  let d : C(I,X) := ⟨fun t => F (t,t),F.continuous.comp (continuous_id.prodMk continuous_id)⟩
  let lo : C(Δ₂,X) :=
    ⟨fun u => F (lsup u,linf u),F.continuous.comp (upper_cont.prodMk lower_cont)⟩
  let hi : C(Δ₂,X) :=
    ⟨fun u => F (linf u,lsup u),F.continuous.comp (lower_cont.prodMk upper_cont)⟩
  have l := triangle lo
  have h := triangle hi
  have g : edgeMap lo 1 = d := ContinuousMap.ext fun t => by
    change F (lsup (edge 1 t),linf (edge 1 t)) = F (t,t)
    rw [(e1 t).1,(e1 t).2]
  have v : edgeMap hi 1 = d := ContinuousMap.ext fun t => by
    change F (linf (edge 1 t),lsup (edge 1 t)) = F (t,t)
    rw [(e1 t).1,(e1 t).2]
  rw [g] at l;rw [v] at h
  refine Eq.trans ?_ (Eq.trans (l.trans h.symm) ?_)
  · apply congrArg₂ (·+·) <;> apply congrArg val <;> apply ContinuousMap.ext <;> intro t
    · change F (t,0) = F (lsup (edge 2 t),linf (edge 2 t))
      rw [(e2 t).1,(e2 t).2]
    · change F (1,t) = F (lsup (edge 0 t),linf (edge 0 t))
      rw [(e0 t).1,(e0 t).2]
  · apply congrArg₂ (·+·) <;> apply congrArg val <;> apply ContinuousMap.ext <;> intro t
    · change F (linf (edge 2 t),lsup (edge 2 t)) = F (0,t)
      rw [(e2 t).1,(e2 t).2]
    · change F (linf (edge 0 t),lsup (edge 0 t)) = F (t,1)
      rw [(e0 t).1,(e0 t).2]

def halve (s t : I) : I := ⟨((s:ℝ)+t)/2,by
  constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]⟩
def early : C(I,I) := ⟨Dyadic.l,by unfold Dyadic.l;fun_prop⟩
def late : C(I,I) := ⟨Dyadic.r,by unfold Dyadic.r;fun_prop⟩

theorem halves (p : C(I,X)) :
    val p = val (p.comp early) + val (p.comp late) := by
  let h : C(Δ₂,I) := ⟨fun t => halve (lsup t) (linf t),by
    unfold halve
    exact Continuous.subtype_mk
      (((continuous_subtypeVal.comp upper_cont).add
        (continuous_subtypeVal.comp lower_cont)).div_const _) _⟩
  have e : edgeMap (p.comp h) 1 = p := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 1 t)) (linf (edge 1 t)))=p t
    rw [(e1 t).1,(e1 t).2]
    apply congrArg p; apply Subtype.ext;change ((t:ℝ)+t)/2=t;ring
  have a : edgeMap (p.comp h) 2 = p.comp early := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 2 t)) (linf (edge 2 t)))=p (Dyadic.l t)
    rw [(e2 t).1,(e2 t).2]
    apply congrArg p;apply Subtype.ext;change ((t:ℝ)+0)/2=(t:ℝ)/2;ring
  have b : edgeMap (p.comp h) 0 = p.comp late := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 0 t)) (linf (edge 0 t)))=p (Dyadic.r t)
    rw [(e0 t).1,(e0 t).2]
    apply congrArg p;apply Subtype.ext;change (1+(t:ℝ))/2=((t:ℝ)+1)/2;ring
  have g := triangle (p.comp h)
  rw [e,a,b] at g
  exact g.symm

#print axioms square
#print axioms halves

end LabelledSquare.Chain
end
end FileChainValue

/- Diamond.lean -/
section FileDiamond
/- Unit edges in an integer product. A genuine four-cycle with two
   distinct diagonals is a coordinate square. Every mixed corner is
   one of its four vertices. -/

namespace LabelledSquare.Box
variable {D : Type} {x y z r : Vtx D} {a b : D}

def Next (x y : Vtx D) :=
  ∃ d, Off d x y ∧ (x d + 1 = y d ∨ y d + 1 = x d)
def Tight (x y : Vtx D) :=
  ∀ d, x d ≤ y d + 1 ∧ y d ≤ x d + 1
def Mixed (x z w : Vtx D) :=
  ∀ d, w d = x d ∨ w d = z d

theorem Next.tight (h : Next x y) : Tight x y := by
  obtain ⟨a,g,k⟩ := h
  intro i
  by_cases e : i=a
  · subst i;omega
  have := g i e;omega

theorem Next.symm (h : Next x y) : Next y x := by
  obtain ⟨a,g,k⟩ := h
  exact ⟨a,g.symm,k.symm⟩

theorem Off.dims {c : D} (h : Off a x y) (g : Off b y z)
    (e : x c≠z c) : c=a ∨ c=b := by
  by_contra k;rw [not_or] at k
  exact e ((h c k.1).trans (g c k.2))

theorem axes [DecidableEq D] (p : Next x y) (q : Next y z) (u : Next x r) (v : Next r z)
    (e : x≠z) (f : y≠r) :
    ∃ a b, a≠b ∧ Off a x y ∧ Off b y z ∧ Off b x r ∧ Off a r z := by
  have ur := u.tight
  have vr := v.tight
  obtain ⟨a,ga,sa⟩ := p
  obtain ⟨b,gb,sb⟩ := q
  obtain ⟨c,gc,_⟩ := u
  obtain ⟨d,gd,_⟩ := v
  by_cases ab : a=b
  · subst b
    have diff : x a≠z a := fun k => e ((ga.trans gb).eq k)
    have := ur a;have := vr a
    have ca : a=c := by
      by_contra k
      have := gc a k
      omega
    subst c
    exact (f ((ga.symm.trans gc).eq (by omega))).elim
  have l : x a≠z a := by have := gb a ab;omega
  have k : x b≠z b := by have := ga b (Ne.symm ab);omega
  rcases gc.dims gd l with ac|ad <;> rcases gc.dims gd k with bc|bd
  · exact (ab (ac.trans bc.symm)).elim
  · subst c;subst d
    exact (f ((ga.symm.trans gc).eq ((gb a ab).trans (gd a ab).symm))).elim
  · subst c;subst d;exact ⟨a,b,ab,ga,gb,gc,gd⟩
  · exact (ab (ad.trans bd.symm)).elim

theorem quad [DecidableEq D] (p : Next x y) (q : Next y z) (u : Next x r) (v : Next r z)
    (e : x≠z) (f : y≠r) :
    Tight x z ∧ Mixed x z y ∧ Mixed x z r ∧
      ∀ w, Mixed x z w → w=x ∨ w=y ∨ w=r ∨ w=z := by
  obtain ⟨a,b,ab,h,g,j,k⟩ := axes p q u v e f
  have ba := Ne.symm ab
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    by_cases m : d=a
    · subst d; rw [← g a ab];exact p.tight a
    · rw [h d m];exact q.tight d
  · intro d
    by_cases m : d=a
    · subst d;exact Or.inr (g a ab)
    · exact Or.inl (h d m).symm
  · intro d
    by_cases m : d=b
    · subst d;exact Or.inr (k b ba)
    · exact Or.inl (j d m).symm
  intro w t
  have out (d : D) (a' : d≠a) (b' : d≠b) : w d=x d := by
    rw [h d a',g d b']
    exact (t d).elim (fun m => m.trans ((h d a').trans (g d b'))) id
  rcases t a with ca|ca <;> rcases t b with cb|cb
  · left
    funext d
    by_cases da : d=a
    · subst d;exact ca
    by_cases db : d=b
    · subst d;exact cb
    exact out d da db
  · right;right;left
    funext d
    by_cases da : d=a
    · subst d;exact ca.trans (j a ab)
    by_cases db : d=b
    · subst d;exact cb.trans (k b ba).symm
    exact (out d da db).trans (j d db)
  · right;left
    funext d
    by_cases da : d=a
    · subst d;exact ca.trans (g a ab).symm
    by_cases db : d=b
    · subst d;exact cb.trans (h b ba)
    exact (out d da db).trans (h d da)
  · right;right;right
    funext d
    by_cases da : d=a
    · subst d;exact ca
    by_cases db : d=b
    · subst d;exact cb
    exact (out d da db).trans ((h d da).trans (g d db))

end LabelledSquare.Box
end FileDiamond

/- Hull.lean -/
section FileHull
/- The closed carrier of a point of DF. Every integer half-space that
   contains a coordinate also contains the coordinate of any point of
   that carrier. This description is convenient for convex combinations. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners

variable {n : ℕ}

def Inside (c : DF n) (x : Board n) : Prop :=
  ∀ i d (k : ℕ), (c.val i d ≤ k → x i d ≤ k) ∧ ((k:ℝ) ≤ c.val i d → (k:ℝ) ≤ x i d)

theorem centre_point (c : DF n) : Inside c c.val := fun _ _ _ => ⟨id,id⟩

variable {c : DF n} {x y : Board n} {u v : V n}

theorem Inside.fits (h : Inside c x) : Fits x := by
  intro i d
  obtain ⟨l,r⟩ := c.property.1 i d
  have s := (h i d 0).2 (by simpa using l)
  have t := (h i d 3).1 (by simpa using r)
  simpa using And.intro s t

theorem transport {a b x y : ℝ} (g : Gap a b)
    (hx : ∀ j : ℕ, a ≤ j → x ≤ j) (hy : ∀ j : ℕ, (j:ℝ) ≤ b → (j:ℝ) ≤ y) : Gap x y := by
  obtain ⟨k,hk,v,w⟩ := g
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (m:ℝ)=k := by
    rcases hk with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
  subst k
  refine ⟨m,hk,hx m v,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using hy (m+1) (by simpa using w)

theorem Inside.grid (h : Inside c x) : Grid x := by
  refine ⟨h.fits,?_⟩
  intro i j ne
  obtain ⟨d,g⟩ := (disjoint_iff _ _).mp (c.property.2 i j ne)
  apply (disjoint_iff _ _).mpr
  exact ⟨d,g.imp (fun l => transport l (fun k => (h i d k).1) (fun k => (h j d k).2))
    (fun l => transport l (fun k => (h j d k).1) (fun k => (h i d k).2))⟩

def asBoard (u : V n) : Board n := fun i j => u (i,j)

theorem corner (h : At c u) : Inside c (asBoard u) := by
  intro i d k
  have g := abs_lt.mp (h (i,d))
  change (c.val i d ≤ (k:ℝ) → ((u (i,d)):ℝ) ≤ k) ∧
    ((k:ℝ) ≤ c.val i d → (k:ℝ) ≤ ((u (i,d)):ℝ))
  constructor
  · intro l
    have m : (u (i,d):ℝ) < k + (1:ℝ) := by dsimp only at g;linarith
    have b : u (i,d) < k+1 := by exact_mod_cast m
    exact_mod_cast (show u (i,d)≤k by omega)
  · intro l
    have m : (k:ℝ) < (u (i,d):ℝ)+1 := by dsimp only at g;linarith
    have b : k < u (i,d)+1 := by exact_mod_cast m
    exact_mod_cast (show k≤u (i,d) by omega)

def mix (x y : Board n) (r : I) : Board n :=
  fun i d => (1-(r:ℝ))*x i d + (r:ℝ)*y i d

@[simp] theorem mix_left (x y : Board n) : mix x y 0=x := by funext i d;simp [mix]
@[simp] theorem mix_right (x y : Board n) : mix x y 1=y := by funext i d;simp [mix]
@[simp] theorem mix_id (x : Board n) (r : I) : mix x x r=x := by funext i d;unfold mix;ring

theorem Inside.mix (h : Inside c x) (g : Inside c y) (r : I) :
    Inside c (Hull.mix x y r) := by
  intro i d k
  have e : (1-(r:ℝ))*k+(r:ℝ)*k = (k:ℝ) := by ring
  constructor
  · intro a
    exact (add_le_add
      (mul_le_mul_of_nonneg_left ((h i d k).1 a) (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left ((g i d k).1 a) r.property.1)).trans_eq e
  · intro a
    exact e.ge.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((h i d k).2 a) (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left ((g i d k).2 a) r.property.1))

theorem mix_cont {Y : Type} [TopologicalSpace Y] {a b : Y → Board n} {r : Y → I}
    (ha : Continuous a) (hb : Continuous b) (hr : Continuous r) :
    Continuous (fun t => mix (a t) (b t) (r t)) := by
  apply continuous_pi;intro i
  apply continuous_pi;intro d
  have u : Continuous (fun t => (r t:ℝ)) := continuous_subtypeVal.comp hr
  exact ((continuous_const.sub u).mul (continuous_pi_iff.mp (continuous_pi_iff.mp ha i) d)).add
    (u.mul (continuous_pi_iff.mp (continuous_pi_iff.mp hb i) d))

def chord (h : Inside c x) (g : Inside c y) : C(I, DF n) where
  toFun t := ⟨mix x y t,(h.mix g t).grid⟩
  continuous_toFun := (mix_cont continuous_const continuous_const continuous_id).subtype_mk _

theorem same_chord {d : DF n} (h : Inside c x) (g : Inside c y)
    (h' : Inside d x) (g' : Inside d y) : chord h g = chord h' g' := rfl

def part (h : Inside c x) (g : Inside c y) := Chain.val (chord h g)

theorem chord_zero (h : Inside c x) : part h h=0 := by
  have e : chord h h = ContinuousMap.const _ (⟨x,h.grid⟩ : DF n) := by
    apply ContinuousMap.ext
    intro t
    exact Subtype.ext (mix_id x t)
  rw [part,e,Chain.constant]

end LabelledSquare.Hull
end
end FileHull

/- Fan.lean -/
section FileFan
/- A short continuous segment admits a straight cone to the
   rounded initial vertex. This is true even as its carrier changes. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners
variable {n : ℕ} {x y z : Board n} {c : DF n} {γ : C(I,DF n)}

def cap (x : Board n) (γ : C(I,DF n))
    (h : ∀ u t, Grid (mix x (γ u).val t)) : C(I × I,DF n) where
  toFun v := ⟨mix x (γ v.1).val v.2,h _ _⟩
  continuous_toFun :=
    (mix_cont continuous_const (continuous_subtypeVal.comp
      (γ.continuous.comp continuous_fst)) continuous_snd).subtype_mk _

/-- The two straight ends may lie in different carriers. -/
theorem fan (h : ∀ u t, Grid (mix x (γ u).val t))
    (l r : C(I,DF n))
    (hl : ∀ t, (l t).val=mix x (γ 0).val t)
    (hr : ∀ t, (r t).val=mix x (γ 1).val t) :
    Chain.val r=Chain.val l+Chain.val γ := by
  let d : DF n := ⟨x,by simpa using h 0 0⟩
  let F := cap x γ h
  have a := Chain.square F
  have b : (⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,DF n)) = ContinuousMap.const _ d :=
    ContinuousMap.ext fun t => Subtype.ext (mix_left ..)
  have t : (⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,DF n)) = γ := ContinuousMap.ext fun t => Subtype.ext (mix_right ..)
  have u : (⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(I,DF n)) = l := ContinuousMap.ext fun t => Subtype.ext (hl t).symm
  have v : (⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(I,DF n)) = r := ContinuousMap.ext fun t => Subtype.ext (hr t).symm
  rw [b,t,u,v,Chain.constant,zero_add] at a
  exact a

theorem part_triangle (hx : Inside c x) (hy : Inside c y) (hz : Inside c z) :
    part hx hz=part hx hy+part hy hz := by
  apply fan (γ:=chord hy hz) (x:=x) (fun u t => (hx.mix (hy.mix hz u) t).grid)
  · intro t
    change mix x y t = mix x (mix y z 0) t
    rw [mix_left]
  · intro t
    change mix x z t = mix x (mix y z 1) t
    rw [mix_right]

theorem compare_inside (h : ∀ t, Inside c (γ t).val) :
    Chain.val γ = part (h 0) (h 1) := by
  have a := fan (γ:=γ) (x:=(γ 0).val) (fun u t => ((h 0).mix (h u) t).grid)
    (chord (h 0) (h 0)) (chord (h 0) (h 1)) (fun _ => rfl) (fun _ => rfl)
  change part (h 0) (h 1) = part (h 0) (h 0)+Chain.val γ at a
  rw [chord_zero,zero_add] at a
  exact a.symm

def tail (p : DF n) := part (corner (Corners.self p)) (centre_point p)

theorem short (h : ∀ t, dist (γ 0) (γ t)<1/2) :
    Chain.val γ =
      part (corner (near (p:=γ 1) (q:=γ 0) ((dist_comm _ _).trans_lt (h 1)))) (corner (Corners.self (γ 1)))
      + tail (γ 1) - tail (γ 0) := by
  have g (u : I) : Inside (γ u) (asBoard (nearest (γ 0))) :=
    corner (near ((dist_comm _ _).trans_lt (h u)))
  have z := fan (γ:=γ) (x:=asBoard (nearest (γ 0)))
    (fun u t => ((g u).mix (centre_point _) t).grid)
    (chord (g 0) (centre_point _)) (chord (g 1) (centre_point _)) (fun _ => rfl) (fun _ => rfl)
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact z.symm.trans (part_triangle (g 1) (corner (Corners.self _)) (centre_point _))

#print axioms short
end LabelledSquare.Hull
end
end FileFan

/- GaugeValue.lean -/
section FileGaugeValue
/- The abelian group of labelled slide loops, with the additive API
   used by Mathlib. An edge cost sums the based values of its darts.
   This file uses no information about the classification of braids. -/

noncomputable section
namespace LabelledSquare.Reading
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open FourByFour.Strip FourByFour.Census
open Corners Box

variable {n : ℕ} (o : Origin n)
abbrev Allowed (n : ℕ) := FourByFour.Motion.admitN n

structure Values (o : Origin n) where
  elem : o.H

theorem Values.ext {o : Origin n} {x y : Values o} (e : x.elem=y.elem) : x=y := by
  cases x; cases y; congr

instance : Zero (Values o) := ⟨⟨1⟩⟩
instance : Add (Values o) := ⟨fun x y => ⟨x.elem*y.elem⟩⟩
instance : Neg (Values o) := ⟨fun x => ⟨x.elem⁻¹⟩⟩
instance : AddCommGroup (Values o) where
  add_assoc x y z := Values.ext (Grp.assoc x.elem y.elem z.elem)
  add_comm x y := Values.ext (o.ab x.elem y.elem)
  add_zero x := Values.ext (Grp.right x.elem)
  zero_add x := Values.ext (Grp.left x.elem)
  neg_add_cancel x := Values.ext (Grp.linv x.elem)
  nsmul := nsmulRec
  zsmul := zsmulRec

def take (hn : Allowed n) (s : FourByFour.Board) (p : List Move) : Values o :=
  ⟨o.flux hn (traceLine s p)⟩

variable {s t : FourByFour.Board} {w v : List Move} (hn : Allowed n)

theorem take_add (e : play s w=some t) (v : List Move) :
    take o hn s (w++v) = take o hn s w + take o hn t v := by
  unfold take
  rw [walkSum e,o.flux_app];rfl

theorem take_equal (e : Same n (traceLine s w) (traceLine s v)) :
    take o hn s w = take o hn s v := Values.ext (o.flux_same hn e)

theorem take_loop (e : play o.home w=some o.home) :
    take o hn o.home w=⟨o.box e⟩ :=
  Values.ext (o.flux_loop hn e)

theorem take_zero (s : FourByFour.Board) : take o hn s []=0 := rfl

def costAxis (a : D n) (x y : V n) : Values o :=
  if x=y then 0 else take o hn (Corners.list x) (one a x y)

variable {c : DF n} {x y z r : V n} {a b : D n}

theorem good (h : At c x) : FourByFour.Motion.Good (Corners.list x) := by
  constructor
  · apply List.nodup_ofFn.mpr
    intro i j e
    by_contra ne
    exact h.different h ne e
  · intro i hi
    obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hi
    exact h.num_lt _

theorem legal (hx : At c x) (hy : At c y) (g : Off a x y) (ne : x≠y) :
    Legal n (Corners.list x) (num x a.1) (num y a.1) :=
  (unstep (good hx) (by simp [Corners.list]) (step_play hx hy g ne)).1

theorem axis_rev (hx : At c x) (hy : At c y) (g : Off a x y) :
    costAxis o hn a y x = -costAxis o hn a x y := by
  by_cases e : x=y
  · subst y; simp [costAxis]
  rw [costAxis,costAxis,ite_eq_right e,ite_eq_right (Ne.symm e)]
  have k := legal hx hy g e
  have eq : take o hn (Corners.list x) (one a x y ++ one a y x) = take o hn (Corners.list x) [] :=
    take_equal o hn (.cancel k)
  rw [take_add o hn (step_play hx hy g e),take_zero] at eq
  exact (neg_eq_of_add_eq_zero_right eq).symm

theorem axis_line (hx : At c x) (hy : At c y) (hz : At c z)
    (g : Off a x y) (k : Off a y z) :
    costAxis o hn a x z=costAxis o hn a x y + costAxis o hn a y z := by
  have h (x : V n) : costAxis o hn a x x=0 := by simp [costAxis]
  rcases hx.two hy hz a with f|f|f
  · rw [g.eq f,h,zero_add]
  · rw [k.eq f,h,add_zero]
  · have q := (g.trans k).eq f
    subst z; rw [h,axis_rev o hn hx hy g,add_neg_cancel]

theorem parallel_paths (hx : At c x) (hy : At c y) (hr : At c r)
    (ab : a.1≠b.1) (g : Off a x y) (h : Off b y z)
    (j : Off b x r) (k : Off a r z) (l : x≠y) (m : x≠r) :
    take o hn (Corners.list x) (one a x y ++ one b y z) =
      take o hn (Corners.list x) (one b x r ++ one a r z) := by
  apply take_equal
  unfold one
  rw [← off_num g ab.symm,← off_num k ab.symm,← off_num j ab,← off_num h ab]
  exact .square (legal hx hy g l) (legal hx hr j m) (hx.different hx ab) (hy.different hr ab)

end LabelledSquare.Reading
end
end FileGaugeValue

/- GridCost.lean -/
section FileGridCost
/- A complete lift of the cellular loop group to an abelian
   small-scale two-point function on the continuous grid. -/

noncomputable section
namespace LabelledSquare.Reading
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Corners Box
variable {n : ℕ} (o : Origin n) (hn : Allowed n)
variable {c : DF n} {x y z r : V n} {i : Fin n} {a b : D n}

theorem down_square (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z)
    (l : x≠y) (m : x≠r) (u : y≠z) (v : r≠z)
    (down : x (i,1)+1=r (i,1)) :
    costAxis o hn (i,0) x y + costAxis o hn (i,1) y z =
      costAxis o hn (i,1) x r + costAxis o hn (i,0) r z := by
  have e₁ : num r i=num x i+4 := by
    unfold num;rw [← j (i,0) (by simp),← down];omega
  have e₂ : num z i=num y i+4 := by
    unfold num;rw [← h (i,0) (by simp),← k (i,1) (by simp),← g (i,1) (by simp),← down];omega
  have sameRow : num x i/4=num y i/4 := by
    have := hx.bound (i,0);have := hy.bound (i,0)
    unfold num; rw [← g (i,1) (by simp)];omega
  have vacancy : num y i+4 ∉ Corners.list x := by
    intro hit
    obtain ⟨a,e⟩ := List.mem_ofFn.mp hit
    rw [← e₂] at e
    by_cases d : a=i
    · subst a
      have he := (hx.digits hz e).2
      have e' := k (i,1) (by simp)
      omega
    exact hx.different hz d e
  have p : Legal n (Corners.list x) (num x i) (num x i+4) := by
    rw [← e₁]; exact legal hx hr j m
  have q : Legal n (Corners.list x) (num x i) (num y i) := legal hx hy g l
  simp only [costAxis,ite_eq_right l,ite_eq_right m,ite_eq_right u,ite_eq_right v]
  rw [← take_add o hn (step_play hx hy g l),← take_add o hn (step_play hx hr j m)]
  apply take_equal
  simp only [one,e₁,e₂]
  exact .symm (.tile p q sameRow vacancy)

theorem any_tile (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z)
    (l : x≠y) (m : x≠r) (u : y≠z) (v : r≠z) :
    costAxis o hn (i,0) x y + costAxis o hn (i,1) y z =
      costAxis o hn (i,1) x r + costAxis o hn (i,0) r z := by
  have e : x (i,1)≠r (i,1) := fun d => m (j.eq d)
  have := hx.close hr (i,1)
  have := hr.close hx (i,1)
  rcases (show x (i,1)+1=r (i,1) ∨ r (i,1)+1=x (i,1) by omega) with f|f
  · exact down_square o hn hx hy hr hz g h j k l m u v f
  have t := down_square o hn hr hz hx hy k h.symm j.symm g v (Ne.symm m) (Ne.symm u) l f
  rw [axis_rev o hn hy hz h,axis_rev o hn hx hr j] at t
  rw [← sub_eq_add_neg,neg_add_eq_sub,sub_eq_sub_iff_add_eq_add] at t
  exact t.symm.trans (add_comm _ _)

theorem axis_square (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (ab : a≠b) (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) :
    costAxis o hn a x y + costAxis o hn b y z =
      costAxis o hn b x r + costAxis o hn a r z := by
  have opposite : x=y ↔ r=z := by
    constructor
    · intro e;subst y;exact k.eq ((j a ab).symm.trans (h a ab))
    · intro e;subst z;exact g.eq ((j a ab).trans (h a ab).symm)
  have parallel : x=r ↔ y=z := by
    constructor
    · intro e;subst r;exact h.eq ((g b ab.symm).symm.trans (k b ab.symm))
    · intro e;subst z;exact j.eq ((g b ab.symm).trans (k b ab.symm).symm)
  by_cases l : x=y
  · have u := opposite.mp l
    rw [l,u];simp [costAxis]
  by_cases m : x=r
  · have u := parallel.mp m
    rw [m,u];simp [costAxis]
  have rne := mt opposite.mpr l
  have yne := mt parallel.mpr m
  by_cases eq : a.1=b.1
  · obtain ⟨i,a⟩ := a; obtain ⟨i',b⟩ := b
    change i=i' at eq; subst i'
    have d : a≠b := fun f => ab (f ▸ rfl)
    rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact any_tile o hn hx hy hr hz g h j k l m yne rne
    · exact (any_tile o hn hx hr hy hz j k g h m l rne yne).symm
  · simp only [costAxis,ite_eq_right l,ite_eq_right m,ite_eq_right rne,ite_eq_right yne]
    rw [← take_add o hn (step_play hx hy g l),← take_add o hn (step_play hx hr j m)]
    exact parallel_paths o hn hx hy hr eq g h j k l m

theorem local_box (c : DF n) : Flat (At c) (costAxis o hn) :=
  ⟨fun x y => x.replace y,axis_line o hn,axis_square o hn⟩

def via (x y : DF n) := connect (costAxis o hn) (nearest x) (nearest y)
theorem law : Dyadic.Local (via o hn) :=
  fun c _ _ _ x y z => (local_box o hn c).triangle (near x) (near y) (near z)

#print axioms law
end LabelledSquare.Reading
end
end FileGridCost

/- GridEvaluation.lean -/
section FileGridEvaluation
/- The dyadic sum with the full abelian-loop values on every
   labelled walk, and the induced singular morphism on the grid. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Reading
open FourByFour FourByFour.Compression
open LabelledSquare.Motion LabelledSquare.Measurement LabelledSquare.Corners
open LabelledSquare.Dyadic
variable {n : ℕ} (o : Origin n) (hn : Allowed n)
variable {p : Sites n} {a b : ℕ} {s t : FourByFour.Board} {w : List Move}

theorem step (h : OnBoard p s) (full : List.ofFn p=s)
    (adj : adjacent a b=true) (ha : a∈s) (hb : b∉s) :
    total (via o hn) (drift (h.edge adj hb)) = take o hn s [(a,b)] := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show a∈List.ofFn p by rwa [full])
  obtain ⟨d,off,move⟩ := one_axis h adj hi
  let e := h.edge adj hb
  have sn : Corners.list (encoded p)=s := by rw [Corners.list,num_encoded,full]
  have b₀ : nearest (drift e 0)=encoded p := by rw [drift_start h,nearest_layout h]
  have b₁ : nearest (drift e 1)=encoded (after p (a,b)) := by
    rw [drift_end (h.next adj hb),nearest_layout (h.next adj hb)]
  have all := in_cell h adj hb
  have v₀ : At (drift e mid) (encoded p) := b₀ ▸ all 0
  have v₁ : At (drift e mid) (encoded (after p (a,b))) := b₁ ▸ all 1
  have ne : encoded p ≠ encoded (after p (a,b)) := by
    intro z
    have f := congrArg num z
    rw [num_encoded,num_encoded] at f
    have g := congrFun f i
    simp [after,jump,hi] at g
    exact hb (g ▸ ha)
  rw [Dyadic.endpoints (law o hn) (drift_cont e)
    (fun x y z => (local_box o hn (drift e mid)).triangle (all x) (all y) (all z)),
    via,b₀,b₁,(local_box o hn _).edge v₀ v₁ off,costAxis,ite_eq_right ne,sn,move]

theorem travel (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some t) :
    total (via o hn) (run h e) = take o hn s w := by
  induction w generalizing s p with
  | nil => exact Dyadic.const (law o hn) (home h)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,ha,hb,k⟩ := Winding.legal_cons e
    have le : play s [(a,b)] = some (s.map (jump (a,b))) := by
      rw [play]; simp [adj,ha,hb,play]
    have f : List.ofFn (after p (a,b))=s.map (jump (a,b)) := by
      rw [← full,List.map_ofFn];rfl
    have f₁ : run h e ∘ l = drift (h.edge adj hb) := by
      funext u;apply Subtype.ext
      exact trans_l (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    have f₂ : run h e ∘ r = run (h.next adj hb) k := by
      funext u;apply Subtype.ext
      exact trans_r (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    rw [Dyadic.split (law o hn) (cont_run h e),f₁,f₂, step o hn h full adj ha hb,
      ih (h.next adj hb) f k]
    exact (take_add o hn le w).symm

def seats (s : FourByFour.Board) (l : s.length=n) : Sites n :=
  fun i => s.get ⟨i.val,by rw [l];exact i.isLt⟩

theorem seats_list (s : FourByFour.Board) (l : s.length=n) :
    List.ofFn (seats s l)=s := by
  subst n
  exact List.ofFn_get s

theorem seats_eq (full : List.ofFn p=s) (l : s.length=n) : seats s l=p :=
  List.ofFn_injective ((seats_list s l).trans full.symm)

theorem onBoard (g : FourByFour.Motion.Good s) (l : s.length=n) : OnBoard (seats s l) s := by
  have mem (i : Fin n) : seats s l i∈s := List.get_mem ..
  refine ⟨fun i => g.on _ (mem i),mem,?_⟩
  apply List.nodup_ofFn.mp
  rw [seats_list]
  exact g.different

abbrev HomGrid (n : ℕ) := (integral 1).obj (TopCat.of (DF n))

def readGrid : HomGrid n ⟶ AddCommGrpCat.of (Values o) :=
  Singular.pairing (law o hn)

def classOf (e : play o.home w=some o.home) : Singular.R ⟶ HomGrid n :=
  let γ := gridLoop (onBoard o.good o.size) e
  Singular.loopClass (X:=TopCat.of (DF n)) γ.toContinuousMap (γ.source.trans γ.target.symm)

theorem evaluates (e : play o.home w=some o.home) :
    classOf o e ≫ readGrid o hn = Singular.evalOne (⟨o.box e⟩ : Values o) := by
  let γ := gridLoop (onBoard o.good o.size) e
  have eq : total (via o hn) γ = (⟨o.box e⟩ : Values o) :=
    (travel o hn (onBoard o.good o.size) (seats_list _ _) e).trans (take_loop o hn e)
  exact (Singular.evaluates (law o hn) γ.toContinuousMap (γ.source.trans γ.target.symm)).trans
    (congrArg Singular.evalOne eq)

#print axioms evaluates
end LabelledSquare.Reading
end
end FileGridEvaluation

/- CommonCell.lean -/
section FileCommonCell
/- Reconstruct a common carrier in the genuine grid from a family
   of admissible integer corners. An intersection of the label boxes
   would already force a collision at a mixed integer corner. -/

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners Box

variable {n : ℕ} {x y z r : V n} {c : DF n}

structure Valid (x : V n) : Prop where
  bound : ∀ d, x d ≤ 3
  inj : Function.Injective (num x)

theorem valid_of_at (h : At c x) : Valid x :=
  ⟨h.bound,fun _ _ e => Classical.byContradiction fun ne => h.different h ne e⟩

theorem all_axis {a b c d : ℕ}
    (s : a ≤ b+1 ∧ b ≤ a+1) (t : c ≤ d+1 ∧ d ≤ c+1)
    (g : ¬(Motion.Earlier a b c d ∨ Motion.Earlier c d a b)) :
    ∃ q, (q=a ∨ q=b) ∧ (q=c ∨ q=d) := by
  unfold Motion.Earlier at g
  by_cases h : (a=c ∨ a=d)
  · exact ⟨a,Or.inl rfl,h⟩
  exact ⟨b,Or.inr rfl,by omega⟩

theorem separation (h : Tight x z) (ok : ∀ w, Mixed x z w → Valid w)
    {i j : Fin n} (ne : i≠j) :
    ∃ d, Motion.Earlier (x (i,d)) (z (i,d)) (x (j,d)) (z (j,d)) ∨
         Motion.Earlier (x (j,d)) (z (j,d)) (x (i,d)) (z (i,d)) := by
  by_contra bad
  have meet (d : Fin 2) := all_axis (h (i,d)) (h (j,d)) (fun e => bad ⟨d,e⟩)
  let w : V n := fun d => if d.1=i ∨ d.1=j then (meet d.2).choose else x d
  have m : Mixed x z w := by
    rintro ⟨k,d⟩
    by_cases a : k=i
    · subst k; simpa [w] using (meet d).choose_spec.1
    by_cases b : k=j
    · subst k; simpa [w] using (meet d).choose_spec.2
    exact Or.inl (by simp [w,a,b])
  exact ne ((ok w m).inj (by simp [num,w]))

theorem carrier_of_mixed (h : Tight x z) (ok : ∀ w, Mixed x z w → Valid w) :
    ∃ c : DF n, ∀ w, Mixed x z w → At c w := by
  have a := ok x (fun _ => Or.inl rfl)
  have b := ok z (fun _ => Or.inr rfl)
  let μ := Measurement.mid
  have g : Grid (mix (asBoard x) (asBoard z) μ) := by
    constructor
    · intro i d
      have l := Motion.le_between (Nat.zero_le (x (i,d))) (Nat.zero_le (z (i,d))) μ
      have u := Motion.between_le (a.bound (i,d)) (b.bound (i,d)) μ
      change 0 ≤ Motion.between _ _ μ ∧ Motion.between _ _ μ ≤ 3
      exact ⟨by simpa using l,by simpa using u⟩
    · intro i j e
      apply (disjoint_iff _ _).mpr
      obtain ⟨d,q⟩ := separation h ok e
      refine ⟨d,?_⟩
      rcases q with u|u
      · exact Or.inl (u.gap (a.bound _) μ μ)
      · exact Or.inr (u.gap (a.bound _) μ μ)
  refine ⟨⟨_,g⟩,?_⟩
  intro w mw d
  change |(w d:ℝ)-((1-1/2)*(x d:ℝ)+(1/2)*(z d:ℝ))| < 1
  have e : (x d:ℝ) ≤ (z d:ℝ)+1 := by exact_mod_cast (h d).1
  have f : (z d:ℝ) ≤ (x d:ℝ)+1 := by exact_mod_cast (h d).2
  rcases mw d with l|l <;> rw [l,abs_lt] <;> constructor <;> linarith

theorem carrier_edge (a : Valid x) (b : Valid y) (e : Next x y) :
    ∃ c : DF n, At c x ∧ At c y := by
  have ok : ∀ w, Mixed x y w → Valid w := by
    obtain ⟨d,h,_⟩ := e
    intro w k
    have g : Off d w x := fun i ni => (k i).elim id (fun l => l.trans (h i ni).symm)
    rcases k d with t|t
    · exact (g.eq t).symm ▸ a
    · exact ((g.trans h).eq t).symm ▸ b
  obtain ⟨c,f⟩ := carrier_of_mixed e.tight ok
  exact ⟨c,f _ (fun _ => Or.inl rfl),f _ (fun _ => Or.inr rfl)⟩

open scoped Classical in
def price (x y : V n) : Chain.Target (DF n) :=
  if h : ∃ c : DF n, At c x ∧ At c y then
    part (corner h.choose_spec.1) (corner h.choose_spec.2)
  else 0

theorem price_eq (a : At c x) (b : At c y) :
    price x y=part (corner a) (corner b) := by
  rw [price,dite_eq_left (show ∃ c : DF n, At c x ∧ At c y from ⟨c,a,b⟩)];rfl

theorem price_add (a : At c x) (b : At c y) (d : At c z) :
    price x z=price x y+price y z := by
  rw [price_eq a d,price_eq a b,price_eq b d]
  exact part_triangle (corner a) (corner b) (corner d)

theorem price_nil (a : At c x) : price x x = 0 := by
  rw [price_eq a a];exact chord_zero _

theorem price_cancel (a : Valid x) (b : Valid y) (e : Next x y) :
    price x y + price y x = 0 := by
  obtain ⟨_,u,v⟩ := carrier_edge a b e
  exact (price_add u v u).symm.trans (price_nil u)

theorem price_square (a : Valid x) (b : Valid y) (d : Valid r) (f : Valid z)
    (u : Next x y) (v : Next y z) (j : Next x r) (k : Next r z) :
    price x y+price y z=price x r+price r z := by
  by_cases e : x=z
  · subst z;rw [price_cancel a b u,price_cancel a d j]
  by_cases m : y=r
  · rw [m]
  obtain ⟨h,l,g,t⟩ := quad u v j k e m
  have all (w : V n) (q : Mixed x z w) : Valid w := by
    rcases t w q with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨c,p⟩ := carrier_of_mixed h all
  have fx := p x (fun _ => Or.inl rfl)
  have fz := p z (fun _ => Or.inr rfl)
  exact (price_add fx (p _ l) fz).symm.trans (price_add fx (p _ g) fz)

#print axioms price_square
end LabelledSquare.Hull
end
end FileCommonCell

/- ToChains.lean -/
section FileToChains
/- The value of one directed edge in actual singular chains modulo
   singular boundaries. The three cellular relations hold without any
   enumeration of the boards. -/

noncomputable section
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Corners LabelledSquare.Hull LabelledSquare.Motion
open Reading Box
variable {n a b c d : ℕ} {s t : FourByFour.Board} {p : Sites n}
  {x y : V n} {m : D n} {w : List Move}

def code (n : ℕ) (s : FourByFour.Board) : V n :=
  if e : s.length=n then encoded (seats s e) else fun _ => 0

theorem code_of (full : List.ofFn p = s) : code n s = encoded p := by
  have h : s.length=n := by rw [← full,List.length_ofFn]
  rw [code,dite_eq_left h,seats_eq full h]

theorem code_list (h : s.length=n) : Corners.list (code n s) = s := by
  rw [code_of (seats_list s h),Corners.list,num_encoded,seats_list]

theorem code_valid (g : FourByFour.Motion.Good s) (h : s.length=n) :
    Valid (code n s) := by
  rw [code_of (seats_list s h)]
  have e := onBoard g h
  refine ⟨fun a => digit_le (e.bound a.1) a.2,?_⟩
  rw [num_encoded]
  exact e.inj

theorem at_code {q : DF n} (h : At q x) : code n (Corners.list x) = x := by
  rw [Corners.list,code_of (p:=num x) rfl]
  funext a
  obtain ⟨i,d⟩ := a
  have u := h.bound (i,0)
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    simp [encoded,digit,num] <;> omega

theorem next_play (l : Legal n s a b) : Next (code n s) (code n (go s a b)) := by
  let p := seats s l.size
  have h : OnBoard p s := onBoard l.board l.size
  have f : List.ofFn p=s := seats_list s l.size
  have g : List.ofFn (after p (a,b))=go s a b := by
    rw [go,← f,List.map_ofFn];rfl
  obtain ⟨i,e⟩ := List.mem_ofFn.mp (show a∈List.ofFn p by rw [f];exact l.fromSite)
  obtain ⟨d,k,m⟩ := Measurement.one_axis h l.edge e
  rw [code_of f,code_of g]
  have ne : encoded p≠encoded (after p (a,b)) := by
    intro eq
    have u := congrArg num eq
    rw [num_encoded,num_encoded] at u
    have v := congrFun u i
    simp [after,jump,e] at v
    exact (Spin.adj_data l.edge).2.2.1 v
  have u := Measurement.in_cell h l.edge l.intoHole
  have u₀ := u 0
  have u₁ := u 1
  dsimp only at u₀ u₁
  have x₀ : nearest (Measurement.drift (h.edge l.edge l.intoHole) 0) = encoded p := by
    rw [Measurement.drift_start h,nearest_layout h]
  have x₁ : nearest (Measurement.drift (h.edge l.edge l.intoHole) 1) = encoded (after p (a,b)) := by
    rw [Measurement.drift_end (h.next l.edge l.intoHole),nearest_layout (h.next l.edge l.intoHole)]
  rw [x₀] at u₀
  rw [x₁] at u₁
  have de : encoded p d≠encoded (after p (a,b)) d := fun z => ne (k.eq z)
  have := u₀.close u₁ d
  have := u₁.close u₀ d
  exact ⟨d,k,by omega⟩

def token (n : ℕ) (d : Dart) : Chain.Target (DF n) := price (code n d.src) (code n d.dst)
def sum (n : ℕ) (u : Line) : Chain.Target (DF n) := (u.map (token n)).sum
def count (n : ℕ) (s : FourByFour.Board) (w : List Move) := sum n (traceLine s w)

theorem sum_append (u v : Line) : sum n (u++v) = sum n u + sum n v := by
  simp [sum]

theorem count_add (n : ℕ) (e : play s w=some t) (u : List Move) :
    count n s (w++u)=count n s w+count n t u := by
  rw [count,walkSum e,sum_append];rfl

theorem two (l : Legal n s a b) (k : Legal n (go s a b) c d)
    {u v j i : ℕ} (q : Legal n s u v) (g : Legal n (go s u v) j i)
    (same : go (go s a b) c d=go (go s u v) j i) :
    count n s [(a,b),(c,d)]=count n s [(u,v),(j,i)] := by
  have v₁ := code_valid l.board l.size
  have v₂ := code_valid k.board k.size
  have v₃ := code_valid g.board g.size
  have v₄ := code_valid k.valid k.size'
  have e := next_play g
  rw [← same] at e
  have u' := price_square v₁ v₂ v₃ v₄ (next_play l) (next_play k) (next_play q) e
  simp only [count,sum,traceLine,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,token,Dart.dst,← same]
  exact u'

theorem respects {u v : Line} (e : Same n u v) : sum n u=sum n v := by
  induction e with
  | reorder p => exact (p.map (token n)).sum_eq
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add _ _ i j => rw [sum_append,sum_append,i,j]
  | cancel l =>
    simp only [sum,traceLine,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,token,Dart.dst,l.undo]
    exact price_cancel (code_valid l.board l.size) (code_valid l.valid l.size') (next_play l)
  | square p q h k =>
    exact two p (p.survives q h k) q (q.survives p h.symm k.symm) (p.twoWays q h)
  | tile p q h k =>
    obtain ⟨a,b,g⟩ := FourByFour.Compression.corner p q h k
    exact two p a q b g

#print axioms respects
end LabelledSquare.Realize
end
end FileToChains

/- PathSum.lean -/
section FilePathSum
/- From a legal word back to the singular 1-simplex of its motion,
   modulo actual singular 2-boundaries. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Motion LabelledSquare.Measurement
open Corners Hull Reading
variable {n a b : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

def pathOf (h : OnBoard p s) (e : play s w=some t) : C(I,DF n) :=
  ⟨run h e,cont_run h e⟩
def initial (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) : C(I,DF n) :=
  ⟨drift (h.edge adj hb),drift_cont _⟩

theorem initial_count (h : OnBoard p s) (full : List.ofFn p=s)
    (adj : adjacent a b=true) (hb : b∉s) :
    Chain.val (initial h adj hb) = price (code n s) (code n (go s a b)) := by
  have fin : List.ofFn (after p (a,b))=go s a b := by rw [go,← full,List.map_ofFn];rfl
  let c := drift (h.edge adj hb) mid
  have hc := in_cell h adj hb 0
  have hd := in_cell h adj hb 1
  dsimp only at hc hd
  rw [drift_start h,nearest_layout h] at hc
  rw [drift_end (h.next adj hb),nearest_layout (h.next adj hb)] at hd
  rw [code_of full,code_of fin,price_eq hc hd]
  rfl

theorem path_count (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some t) :
    Chain.val (pathOf h e) = count n s w := by
  induction w generalizing s p with
  | nil => exact Chain.constant (home h)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,ha,hb,k⟩ := Winding.legal_cons e
    have f : List.ofFn (after p (a,b))=go s a b := by rw [go,← full,List.map_ofFn];rfl
    have f₁ : (pathOf h e).comp Chain.early = initial h adj hb := by
      apply ContinuousMap.ext;intro u;apply Subtype.ext
      exact trans_l (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    have f₂ : (pathOf h e).comp Chain.late = pathOf (h.next adj hb) k := by
      apply ContinuousMap.ext;intro u;apply Subtype.ext
      exact trans_r (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    rw [Chain.halves (pathOf h e),f₁,f₂,initial_count h full adj hb,ih (h.next adj hb) f k]
    simp only [count,sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]
    rfl

theorem in_chains (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some s) :
    Singular.loopClass (X:=TopCat.of (DF n)) (gridLoop h e).toContinuousMap
      ((gridLoop h e).source.trans (gridLoop h e).target.symm) ≫
      (Singular.K (TopCat.of (DF n))).homologyι 1 = count n s w :=
  (Singular.loop_rep _ _).trans (path_count h full e)

end LabelledSquare.Realize

namespace LabelledSquare.Thirteen
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Realize

theorem grid_double : inGrid + inGrid = 0 := by
  have h : inGrid ≫ (Singular.K (TopCat.of (DF 13))).homologyι 1 =
      Realize.sum 13 (traceLine start path) :=
    in_chains board list_labels legal_closed
  apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
  erw [Preadditive.add_comp,Limits.zero_comp,h,← Realize.sum_append]
  exact Realize.respects chain_order.2.2

theorem squares_double : inSquares + inSquares = 0 := by
  rw [inSquares,← Preadditive.add_comp,grid_double,Limits.zero_comp]

end LabelledSquare.Thirteen

namespace LabelledSquare.Statement
theorem obstruction_double : obstruction + obstruction = 0 := by
  rw [obstruction,← Preadditive.add_comp,Thirteen.squares_double,Limits.zero_comp]

theorem order_two_kernel :
    ∃ c : (integral 1).obj (TopCat.of (Squares 13)), c≠0 ∧ c+c=0 ∧
      (integral 1).map (takeCentres 13) c=0 := by
  refine ⟨obstruction (1:ℤ),?_,?_,?_⟩
  · intro e
    apply nonzero
    apply AddCommGrpCat.ext
    intro z
    change ℤ at z
    change obstruction.hom z=0
    change obstruction.hom (1:ℤ)=0 at e
    calc
      _ = obstruction.hom (z • (1:ℤ)) := by simp
      _ = 0 := by rw [map_zsmul,e,smul_zero]
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
      u (1:ℤ)) obstruction_double
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Points 13)) =>
      u (1:ℤ)) vanishes

#print axioms order_two_kernel
end LabelledSquare.Statement
end
end FilePathSum

/- ClassMap.lean -/
section FileClassMap
/- Integration of a combinatorial class into singular homology.
   A return path for each vertex is used below only as a potential.
   Both the result and its inverse are defined on the actual quotients. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Reading Singular
variable {n : ℕ} (o : Origin n) (hn : Allowed n) {u v : List Move}

abbrev gr (n : ℕ) := TopCat.of (DF n)

def intoQ : o.H → Chain.Target (DF n) :=
  Quotient.lift (s:=o.abelianEdits) (fun p => count n o.home p.val)
    (fun _ _ e => respects (abSame e))

def raw (a : Values o) := intoQ o a.elem

theorem raw_box (e : play o.home u=some o.home) :
    raw o ⟨o.box e⟩ = count n o.home u := rfl

theorem raw_add (x y : Values o) : raw o (x+y) = raw o x + raw o y := by
  obtain ⟨x⟩ := x;obtain ⟨y⟩ := y
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  exact count_add n u.property v.val

theorem raw_zero : raw o 0=0 := rfl

def asH1 : o.H → (R ⟶ HomGrid n) :=
  Quotient.lift (s:=o.abelianEdits) (fun p => classOf o p.property) (by
    intro p q e
    apply (cancel_mono ((K (gr n)).homologyι 1)).mp
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) p.property).trans
      ((respects (abSame e)).trans (in_chains (onBoard o.good o.size) (seats_list _ _) q.property).symm))

def concrete (a : Values o) : R ⟶ HomGrid n := asH1 o a.elem

theorem realized (a : Values o) :
    concrete o a ≫ (K (gr n)).homologyι 1 = raw o a := by
  obtain ⟨a⟩ := a
  refine Quotient.inductionOn a ?_
  intro p
  exact in_chains (onBoard o.good o.size) (seats_list _ _) p.property

theorem from_add (a b : Values o) : concrete o (a+b) = concrete o a + concrete o b := by
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  erw [Preadditive.add_comp,realized,realized,realized,raw_add]

def toGrid : AddCommGrpCat.of (Values o) ⟶ HomGrid n :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a : Values o => concrete o a (1:ℤ)) (by
    intro a b
    rw [from_add];rfl))

theorem from_compat (a : Values o) : evalOne a ≫ toGrid o = concrete o a := by
  apply AddCommGrpCat.ext
  intro z
  change ℤ at z
  change toGrid o ((zmultiplesHom (Values o) a) z) = (concrete o a) z
  rw [zmultiplesHom_apply]
  change (toGrid o).hom (z • a) = (concrete o a).hom z
  rw [map_zsmul]
  change z • ((concrete o a).hom 1) = _
  rw [← map_zsmul];simp

theorem toGrid_raw (a : Values o) :
    evalOne a ≫ (toGrid o ≫ (K (gr n)).homologyι 1) = raw o a := by
  erw [← Category.assoc,from_compat,realized]

theorem left_inverse :
    toGrid o ≫ readGrid o hn = 𝟙 _ := by
  apply AddCommGrpCat.ext; intro a
  change Values o at a
  obtain ⟨a⟩ := a
  refine Quotient.inductionOn a ?_
  intro p
  have eq := Reading.evaluates o hn p.property
  have e := congrArg (fun u : R ⟶ AddCommGrpCat.of (Values o) => u (1:ℤ)) eq
  exact e.trans (eval_one _)

theorem realizes_value (e : play o.home u=some o.home) :
    evalOne (⟨o.box e⟩ : Values o) ≫ toGrid o = classOf o e :=
  from_compat o _

#print axioms left_inverse
end LabelledSquare.Realize
end
end FileClassMap

/- Potential.lean -/
section FilePotential
/- Changing the base paths contributes a coboundary. On a single
   carrier this identity holds even for non-neighbouring corners. -/

noncomputable section
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Reading Corners Box Hull
variable {n : ℕ} (o : Origin n) (hn : Allowed n)
variable {s t : FourByFour.Board} {w : List Move} {c : DF n} {x y z : V n} {d : D n}

def base (x : V n) := count n o.home (o.approach (Corners.list x))

theorem backwards (e : play o.home w=some t) :
    count n t (undo w) = -count n o.home w := by
  have route : Route n o.home t w := ⟨o.good,o.size,_,List.Perm.refl _,e⟩
  have z : count n o.home (w++undo w) = 0 :=
    respects (defSame (Deform.roundTrip route))
  rw [count_add n e] at z
  exact (neg_eq_of_add_eq_zero_right z).symm

theorem around (g : FourByFour.Motion.Good s) (l : s.length=n)
    (e : play s w=some t) :
    raw o (take o hn s w) = count n o.home (o.approach s)+count n s w-
      count n o.home (o.approach t) := by
  have f := o.toVertex hn g l
  have q := runEnd g l e
  have t' := o.toVertex hn q.1 q.2
  rw [take,o.flux_path hn g l e,Origin.liftCell,raw_box,Origin.circle,
      count_add n ((Spin.play_append f w).trans e),count_add n f,backwards o t',sub_eq_add_neg]

theorem price_single (a : At c x) (b : At c y) (l : play (Corners.list x) (one d x y) = some (Corners.list y)) :
    count n (Corners.list x) (one d x y) = price x y := by
  have r := Winding.play_traces l
  change go (Corners.list x) (num x d.1) (num y d.1) = Corners.list y at r
  simp only [count,one,traceLine,sum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,token,Dart.dst,r,at_code a,at_code b]

theorem axis (a : At c x) (b : At c y) (h : Off d x y) :
    raw o (costAxis o hn d x y) = base o x+price x y-base o y := by
  by_cases e : x=y
  · subst y
    rw [costAxis,ite_eq_left rfl,raw_zero,price_nil a,add_zero,sub_self]
  have m := step_play a b h e
  rw [costAxis,ite_eq_right e,around o hn (good a) (by simp [Corners.list]) m,
      price_single a b m]
  rfl

theorem via_list (a : At c x) (b : At c y) (l : List (D n)) :
    raw o (Box.cost (costAxis o hn) x y l) =
      base o x+price x (atEnd x y l)-base o (atEnd x y l) ∧ At c (atEnd x y l) := by
  induction l generalizing x with
  | nil =>
    rw [atEnd,Box.cost,raw_zero,price_nil a,add_zero,sub_self]
    exact ⟨rfl,a⟩
  | cons d l ih =>
    have g := a.replace b d
    obtain ⟨e,h⟩ := ih g
    rw [atEnd,Box.cost,raw_add,axis o hn a g (put_off _ _ _),e,price_add a g h]
    exact ⟨by abel,h⟩

theorem via_corners (a : At c x) (b : At c y) :
    raw o (connect (costAxis o hn) x y) = base o x + price x y - base o y := by
  have h := (via_list o hn a b Finset.univ.toList).1
  have k : atEnd x y Finset.univ.toList = y := by funext d;rw [end_apply];simp
  rw [k] at h
  exact h

def potential (p : DF n) := base o (nearest p) + Hull.tail p

theorem short_value {p : C(unitInterval,DF n)}
    (h : ∀ t, dist (p 0) (p t)<1/2) :
    Chain.val p = raw o (via o hn (p 0) (p 1)) + potential o (p 1) - potential o (p 0) := by
  have a : At (p 1) (nearest (p 0)) := near ((dist_comm _ _).trans_lt (h 1))
  have b := Corners.self (p 1)
  rw [via,via_corners o hn a b,Hull.short h,potential,potential,price_eq a b]
  abel

#print axioms short_value
end LabelledSquare.Realize
end
end FilePotential

/- Comparison.lean -/
section FileComparison
/- Close the other composite on all singular chains, using a
   correction on vertices. No generation theorem for loops and no
   presupposed comparison of cellular and singular homology is used. -/

noncomputable section
open CategoryTheory
open scoped unitInterval Simplicial
namespace LabelledSquare.Realize
open Reading Singular LabelledSquare.Dyadic
variable {n : ℕ} (o : FourByFour.Compression.Origin n) (hn : Allowed n)

theorem any_path (p : C(I,DF n)) :
    Chain.val p=raw o (total (via o hn) p)+potential o (p 1)-potential o (p 0) := by
  obtain ⟨m,g⟩ := can_sample p.continuous
  rw [compute (law o hn) g]
  induction m generalizing p with
  | zero =>
    exact short_value o hn (p:=p) (fun t => g _ _ (by simpa only [pow_zero] using diameter 0 t))
  | succ m ih =>
    have a := ih (p.comp Chain.early) (g.half dist_l)
    have b := ih (p.comp Chain.late) (g.half dist_r)
    rw [Chain.halves,a,b,sample,raw_add]
    change raw o (sample (via o hn) (p ∘ l) m)+potential o (p (l 1))-potential o (p (l 0))+
        (raw o (sample (via o hn) (p ∘ r) m)+potential o (p (r 1))-potential o (p (r 0))) = _
    rw [left,right,middle]
    abel

def atVertices : (K (gr n)).X 0 ⟶ (K (gr n)).opcycles 1 :=
  Limits.Sigma.desc (f:=fun _ : sx (DF n) _⦋0⦌ => R)
    (fun v => potential o (TopCat.toSSetObj₀Equiv v))

theorem boundary_value (x : DF n) :
    vertex (X:=gr n) x ≫ atVertices o = potential o x := by
  have f : ∀ v : sx (DF n) _⦋0⦌, (sx (DF n)).ιChainComplex v ≫ atVertices o =
      potential o (TopCat.toSSetObj₀Equiv v) :=
    fun v => Limits.Sigma.ι_comp_desc (f:=fun _ : sx (DF n) _⦋0⦌ => R)
      (fun p => potential o (TopCat.toSSetObj₀Equiv p)) v
  unfold vertex
  rw [f,Equiv.apply_symm_apply]

def backToChains : AddCommGrpCat.of (Values o) ⟶ (K (gr n)).opcycles 1 :=
  toGrid o ≫ (K (gr n)).homologyι 1

theorem on_segment (p : C(I,DF n)) :
    Singular.segment (X:=gr n) p ≫ (K (gr n)).pOpcycles 1 =
    Singular.segment (X:=gr n) p ≫
      (cochain (via o hn) ≫ backToChains o + (K (gr n)).d 1 0 ≫ atVertices o) := by
  rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,boundary,
    Preadditive.sub_comp,boundary_value,boundary_value]
  have h : Singular.segment (X:=gr n) p ≫ cochain (via o hn) =
      evalOne (total (via o hn) p) :=
    (on_cell _ _).trans (congrArg (fun w => evalOne (total (via o hn) w)) (curve_segment p))
  rw [h,backToChains,toGrid_raw,← add_sub_assoc]
  exact any_path o hn p

theorem coboundary :
    (K (gr n)).pOpcycles 1 =
    cochain (via o hn) ≫ backToChains o + (K (gr n)).d 1 0 ≫ atVertices o := by
  apply SSet.chainComplex_hom_ext
  intro c
  let p : C(I,DF n) :=
    ((gr n).toSSetObjEquiv _ c).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩
  have e : simplex (X:=gr n) p=c := by
    apply ((gr n).toSSetObjEquiv _).injective
    apply ContinuousMap.ext;intro t
    rw [simplex,Equiv.apply_symm_apply]
    change ((gr n).toSSetObjEquiv _ c)
      (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI t)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← e]
  exact on_segment o hn p

theorem cycle_comparison :
    (K (gr n)).iCycles 1 ≫ (K (gr n)).pOpcycles 1 =
      (K (gr n)).iCycles 1 ≫ cochain (via o hn) ≫ backToChains o := by
  rw [coboundary o hn,Preadditive.comp_add,← Category.assoc _ ((K (gr n)).d 1 0),
    HomologicalComplex.iCycles_d,Limits.zero_comp,add_zero]

theorem right_inverse :
    readGrid o hn ≫ toGrid o = 𝟙 _ := by
  let L := K (gr n)
  apply (cancel_mono (L.homologyι 1)).mp
  apply (cancel_epi (L.homologyπ 1)).mp
  let g : AddCommGrpCat.of (Values o) ⟶ L.homology 1 := toGrid o
  change L.homologyπ 1 ≫ ((L.homologyι 1 ≫
    L.descOpcycles (cochain (via o hn)) 2 (by simp) (cocycle (law o hn))) ≫ g) ≫
    L.homologyι 1 = L.homologyπ 1 ≫ (𝟙 (L.homology 1)) ≫ L.homologyι 1
  simp only [Category.id_comp,Category.assoc,HomologicalComplex.homology_π_ι,
    HomologicalComplex.homology_π_ι_assoc,HomologicalComplex.p_descOpcycles_assoc]
  exact (cycle_comparison o hn).symm

def gridIso : HomGrid n ≅ AddCommGrpCat.of (Values o) where
  hom := readGrid o hn
  inv := toGrid o
  hom_inv_id := right_inverse o hn
  inv_hom_id := left_inverse o hn

def spaceIso :
    (integral 1).obj (TopCat.of (SF n)) ≅ AddCommGrpCat.of (Values o) :=
  (homologyIso n 1).symm ≪≫ gridIso o hn

#print axioms right_inverse
#print axioms spaceIso
end LabelledSquare.Realize
end
end FileComparison

/- Classification.lean -/
section FileClassification
/- The two integral first singular homology groups. No identification
   with a group presentation, cellular homology or covering argument
   is an external premise. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.Classification
open FourByFour FourByFour.Compression Reading Realize Statement

def additive {X Y : AddCommGrpCat.{0}} (e : X ≅ Y) : X ≃+ Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun g : X ⟶ X => g x) e.hom_inv_id
  right_inv y := congrArg (fun g : Y ⟶ Y => g y) e.inv_hom_id
  map_add' x y := map_add e.hom.hom x y

def actualIso (n : ℕ) : TopCat.of (Squares n) ≅ TopCat.of (SF n) where
  hom := toSpace n
  inv := toSquares n
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev SquareH (n : ℕ) := (integral 1).obj (TopCat.of (Squares n))

def toValues {n : ℕ} (o : Origin n) (hn : Reading.Allowed n) :
    SquareH n ≃+ Values o :=
  additive ((integral 1).mapIso (actualIso n) ≪≫ spaceIso o hn)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
def unbit (x : ZMod 2) : Bool := decide (x=1)
theorem bit_unbit : ∀ x, bit (unbit x)=x := by decide +kernel
theorem unbit_bit : ∀ b, unbit (bit b)=b := by decide +kernel
theorem bit_add : ∀ b c, bit (b ^^ c)=bit b+bit c := by decide +kernel

def coordinates12 (o : Origin 12) : Values o ≃+ (Strip.Pair → ℤ) :=
  let g := o.grid12.2.choose
  let inv := o.grid12.2.choose_spec
  { toFun := fun a => o.for12 a.elem
    invFun := fun v => ⟨g v⟩
    left_inv := fun x => Values.ext (inv.1 x.elem)
    right_inv := fun v => inv.2 v
    map_add' := fun a b => o.grid12.1 a.elem b.elem }

def coordinates13 (o : Origin 13) : Values o ≃+ ((Pair13 → ℤ) × ZMod 2) :=
  let g := o.grid13.2.choose
  let inv := o.grid13.2.choose_spec
  { toFun := fun a => ((o.for13 a.elem).1,bit (o.for13 a.elem).2)
    invFun := fun v => ⟨g (v.1,unbit v.2)⟩
    left_inv := by
      intro x
      apply Values.ext
      change g ((o.for13 x.elem).1,unbit (bit (o.for13 x.elem).2)) = x.elem
      rw [unbit_bit]
      exact inv.1 x.elem
    right_inv := by
      rintro ⟨v,b⟩
      change ((o.for13 (g (v,unbit b))).1,bit (o.for13 (g (v,unbit b))).2)=(v,b)
      rw [inv.2,bit_unbit]
    map_add' := by
      intro x y
      change ((o.for13 (x.elem*y.elem)).1,bit (o.for13 (x.elem*y.elem)).2) = _
      rw [o.grid13.1]
      exact Prod.ext rfl (bit_add _ _) }

def twelve (o : Origin 12) : SquareH 12 ≃+ (Strip.Pair → ℤ) :=
  (toValues o Cells.dozen).trans (coordinates12 o)

def thirteen (o : Origin 13) : SquareH 13 ≃+ ((Pair13 → ℤ) × ZMod 2) :=
  (toValues o Cells.extra).trans (coordinates13 o)

def enumerate {A : Type} {m : ℕ} (e : Exactly A m) : Fin m ≃ A :=
  let l := e.choose
  let h := e.choose_spec
  let g : Fin l.length ≃ A := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.mp h.2.1,fun a => List.get_of_mem (h.2.2 a)⟩
  (finCongr h.1.symm).trans g

def reindex {A B : Type} (e : B ≃ A) : (A → ℤ) ≃+ (B → ℤ) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := funext fun i => congrArg f (e.apply_symm_apply i)
  right_inv f := funext fun i => congrArg f (e.symm_apply_apply i)
  map_add' _ _ := rfl

def H12 : SquareH 12 ≃+ (Fin 66 → ℤ) :=
  (twelve (Cells.vertex Cells.dozen)).trans (reindex (enumerate discrete_result.1))

def H13 : SquareH 13 ≃+ ((Fin 78 → ℤ) × ZMod 2) :=
  (thirteen (Cells.vertex Cells.extra)).trans
    ((reindex (enumerate discrete_result.2.1)).prodCongr (AddEquiv.refl _))

theorem integral_classification :
    Nonempty (SquareH 12 ≃+ (Fin 66 → ℤ)) ∧
    Nonempty (SquareH 13 ≃+ ((Fin 78 → ℤ) × ZMod 2)) :=
  ⟨⟨H12⟩,⟨H13⟩⟩

#print axioms H12
#print axioms H13
#print axioms integral_classification
end LabelledSquare.Classification
end
end FileClassification
