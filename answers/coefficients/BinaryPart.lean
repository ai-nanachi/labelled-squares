import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The part of a group seen both in A[2] and in A / 2A

All groups here are abelian. No topology or configuration-space theorem
is imported. The ranks below are cardinal dimensions, including at infinity.
-/

noncomputable section
namespace BinaryPart
open Cardinal

variable (A : Type) [AddCommGroup A]

/-- The homomorphism sending a to a+a. -/
def double : A →+ A := AddMonoidHom.id A + AddMonoidHom.id A

/-- C = A / 2A. -/
abbrev C := A ⧸ (double A).range

/-- T = A[2], the elements killed by doubling. -/
abbrev T := ↥(double A).ker

def reduce : A →+ C A := QuotientAddGroup.mk' _

theorem reduce_zero (a : A) : reduce A a = 0 ↔ ∃ b : A, b + b = a :=
  (QuotientAddGroup.eq_zero_iff _).trans AddMonoidHom.mem_range

theorem killed (c : C A) : c + c = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, reduce A x = c := QuotientAddGroup.mk'_surjective _ c
  rw [← map_add, reduce_zero]
  exact ⟨x, rfl⟩

scoped instance quotientModule : Module (ZMod 2) (C A) :=
  AddCommGroup.zmodModule (fun x => (two_nsmul x).trans (killed A x))

scoped instance torsionModule : Module (ZMod 2) (T A) :=
  AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    exact Subtype.ext (show x.val + x.val = 0 from x.property))

/-- The composite A[2] → A → A / 2A, regarded as a binary linear map. -/
def fromT : T A →ₗ[ZMod 2] C A :=
  ((reduce A).comp (double A).ker.subtype).toZModLinearMap 2

/-- V consists of the classes having a representative of order at most two. -/
abbrev V := ↥(fromT A).range

theorem in_image (c : C A) :
    c ∈ (fromT A).range ↔ ∃ a : A, a + a = 0 ∧ reduce A a = c := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨⟨a, h⟩, rfl⟩

/-- The dimension test for a nonzero summand that is invisible
in the isomorphism type. Both ranks are over the two-element field. -/
def Condition : Prop :=
  Nontrivial (C A) ∧
  ℵ₀ ≤ Module.rank (ZMod 2) (V A) ∧
  Module.rank (ZMod 2) (C A) ≤ Module.rank (ZMod 2) (V A)

/-- A choice of representatives of the surviving classes.
Every element killed by two is represented up to a double. -/
structure Representatives (X U : Type) [AddCommGroup X] [AddCommGroup U] where
  out : X →+ U
  lift : U →+ X
  recover : ∀ v, out (lift v) = v
  torsion : ∀ v, lift v + lift v = 0
  covers : ∀ x, x + x = 0 → ∃ y, y + y = x - lift (out x)

/-- Choose a section of A[2] → V and a projection C → V. -/
theorem representatives : Nonempty (Representatives A (V A)) := by
  let f := fromT A
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  have section_eq (v : V A) : reduce A (s v).val = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs v)
  have fixed (v : V A) : p v.val = v := LinearMap.congr_fun hp v
  refine ⟨⟨p.toAddMonoidHom.comp (reduce A), (double A).ker.subtype.comp s.toAddMonoidHom,
    ?_, ?_, ?_⟩⟩
  · intro v
    change p (reduce A (s v).val) = v
    rw [section_eq, fixed]
  · intro v
    exact (s v).property
  · intro a ha
    change ∃ y : A, y + y = a - (s (p (reduce A a))).val
    rw [← reduce_zero, map_sub, section_eq, sub_eq_zero]
    have m := (in_image A (reduce A a)).mpr ⟨a, ha, rfl⟩
    exact (congrArg Subtype.val (fixed ⟨_,m⟩)).symm

namespace Representatives

variable {X Y U W : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup U] [AddCommGroup W]

def identity (h : ∀ c : U, c + c = 0) : Representatives U U where
  out := AddMonoidHom.id U
  lift := AddMonoidHom.id U
  recover _ := rfl
  torsion := h
  covers x _ := ⟨0, by change (0:U) + 0 = x - x; rw [sub_self, zero_add]⟩

def pair (r : Representatives X U) (s : Representatives Y W) :
    Representatives (X × Y) (U × W) where
  out := AddMonoidHom.mk' (fun x => (r.out x.1, s.out x.2))
    (by intro x y; exact Prod.ext (map_add r.out _ _) (map_add s.out _ _))
  lift := AddMonoidHom.mk' (fun v => (r.lift v.1, s.lift v.2))
    (by intro v w; exact Prod.ext (map_add r.lift _ _) (map_add s.lift _ _))
  recover v := Prod.ext (r.recover _) (s.recover _)
  torsion v := Prod.ext (r.torsion _) (s.torsion _)
  covers x h := by
    obtain ⟨a,ha⟩ := r.covers x.1 (congrArg Prod.fst h)
    obtain ⟨b,hb⟩ := s.covers x.2 (congrArg Prod.snd h)
    exact ⟨(a,b), Prod.ext ha hb⟩

def copies (r : Representatives X U) (m : ℕ) :
    Representatives (Fin m → X) (Fin m → U) where
  out := AddMonoidHom.mk' (fun x i => r.out (x i)) (fun x y => funext fun i => map_add r.out _ _)
  lift := AddMonoidHom.mk' (fun v i => r.lift (v i)) (fun x y => funext fun i => map_add r.lift _ _)
  recover v := funext fun i => r.recover (v i)
  torsion v := funext fun i => r.torsion (v i)
  covers x h := by
    choose y hy using fun i => r.covers (x i) (congrFun h i)
    exact ⟨y, funext hy⟩

theorem out_double (r : Representatives X U) (x : X) :
    r.out (x + x) = 0 := by
  have h := congrArg r.out (r.torsion (r.out x))
  rw [map_add, r.recover, map_zero] at h
  exact (map_add r.out x x).trans h

/-- Every homomorphism to an elementary two-group kills doubles.
In particular, after applying a group isomorphism and reading out the
surviving classes, changing a representative makes no difference. -/
theorem forget_double (r : Representatives X U) (s : Representatives Y W)
    (e : X ≃+ Y) (x : X) (h : x + x = 0) :
    s.out (e (r.lift (r.out x))) = s.out (e x) := by
  obtain ⟨y, hy⟩ := r.covers x h
  have eq := congrArg (fun z => s.out (e z)) hy
  change s.out (e (y+y)) = s.out (e (x - r.lift (r.out x))) at eq
  rw [map_add, s.out_double, map_sub, map_sub] at eq
  exact (sub_eq_zero.mp eq.symm).symm

/-- An isomorphism of abelian groups induces one on the surviving classes. -/
def transport (r : Representatives X U) (s : Representatives Y W)
    (e : X ≃+ Y) : U ≃+ W where
  toFun v := s.out (e (r.lift v))
  invFun w := r.out (e.symm (s.lift w))
  left_inv v := by
    dsimp only
    rw [s.forget_double r e.symm (e (r.lift v)) (by rw [← map_add, r.torsion, map_zero]),
        e.symm_apply_apply, r.recover]
  right_inv w := by
    dsimp only
    rw [r.forget_double s e (e.symm (s.lift w)) (by rw [← map_add, s.torsion, map_zero]),
        e.apply_symm_apply, s.recover]
  map_add' x y := by rw [map_add, map_add, map_add]

/-- The quotient readout splits off the chosen copy of U in X. -/
def split (r : Representatives X U) : X ≃+ (r.out.ker × U) where
  toFun x := (⟨x - r.lift (r.out x), by
    rw [AddMonoidHom.mem_ker, map_sub, r.recover, sub_self]⟩, r.out x)
  invFun z := z.1.val + r.lift z.2
  left_inv x := sub_add_cancel _ _
  right_inv z := by
    have h : r.out (z.1.val + r.lift z.2) = z.2 := by
      rw [map_add, AddMonoidHom.mem_ker.mp z.1.property, zero_add, r.recover]
    refine Prod.ext (Subtype.ext ?_) h
    change z.1.val + r.lift z.2 - r.lift (r.out (z.1.val + r.lift z.2)) = z.1.val
    rw [h, add_sub_cancel_right]
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (map_add r.out _ _)
    change x + y - r.lift (r.out (x + y)) =
      (x - r.lift (r.out x)) + (y - r.lift (r.out y))
    rw [map_add, map_add, add_sub_add_comm]

/-- A binary summand can be absorbed in X exactly when it can be
absorbed in the subspace represented by U. -/
theorem absorb_iff (r : Representatives X U) (h : ∀ c : W, c + c = 0) :
    Nonempty ((X × W) ≃+ X) ↔ Nonempty ((U × W) ≃+ U) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(r.pair (identity h)).transport r e⟩
  · rintro ⟨e⟩
    exact ⟨(r.split.prodCongr (AddEquiv.refl W)).trans
      (AddEquiv.prodAssoc.trans
      (((AddEquiv.refl _).prodCongr e).trans r.split.symm))⟩

end Representatives

/-- Over the prime field an additive isomorphism is already linear. -/
theorem rank_test (U W : Type) [AddCommGroup U] [AddCommGroup W]
    [Module (ZMod 2) U] [Module (ZMod 2) W] :
    Nonempty ((U × W) ≃+ U) ↔
    Module.rank (ZMod 2) U + Module.rank (ZMod 2) W = Module.rank (ZMod 2) U := by
  rw [← show Module.rank (ZMod 2) (U × W) =
        Module.rank (ZMod 2) U + Module.rank (ZMod 2) W by
        rw [rank_prod, Cardinal.lift_id, Cardinal.lift_id]]
  constructor
  · rintro ⟨e⟩
    exact (e.toLinearEquiv (ZMod.map_smul (n:=2) e)).rank_eq
  · intro h
    exact ⟨(LinearEquiv.ofRankEq _ _ h).toAddEquiv⟩

theorem rank_copies (n : ℕ) :
    Module.rank (ZMod 2) (Fin n → V A) = (n : Cardinal) * Module.rank (ZMod 2) (V A) := by
  rw [rank_pi, Cardinal.sum_const, Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_id]

theorem rank_absorb {n : ℕ} (hn : n ≠ 0) (v c : Cardinal) (hc : c ≠ 0) :
    (n : Cardinal) * v + c = (n : Cardinal) * v ↔ ℵ₀ ≤ v ∧ c ≤ v := by
  have small : (n : Cardinal) < ℵ₀ := Cardinal.natCast_lt_aleph0
  have nonzero : (n : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Cardinal.add_eq_left_iff, or_iff_left hc, max_le_iff]
  constructor
  · rintro ⟨hinf, h⟩
    have hv : ℵ₀ ≤ v := le_of_not_gt fun hv => (Cardinal.mul_lt_aleph0 small hv).not_ge hinf
    rw [Cardinal.mul_eq_right hv (small.le.trans hv) nonzero] at h
    exact ⟨hv,h⟩
  · rintro ⟨hv,h⟩
    rw [Cardinal.mul_eq_right hv (small.le.trans hv) nonzero]
    exact ⟨hv,h⟩

/-- For any positive finite number of copies, a nonzero extra summand
is invisible up to abstract isomorphism exactly in the stated case. -/
theorem criterion {n : ℕ} (hn : n ≠ 0) :
    (Nonempty (((Fin n → A) × C A) ≃+ (Fin n → A)) ∧ Nontrivial (C A)) ↔ Condition A := by
  obtain ⟨r⟩ := representatives A
  rw [(r.copies n).absorb_iff (killed A), rank_test, rank_copies]
  have h (hC : Nontrivial (C A)) : Module.rank (ZMod 2) (C A) ≠ 0 :=
    (rank_pos_iff_nontrivial.mpr hC).ne'
  constructor
  · rintro ⟨eq,hC⟩
    exact ⟨hC, (rank_absorb hn _ _ (h hC)).mp eq⟩
  · rintro ⟨hC,hv⟩
    exact ⟨(rank_absorb hn _ _ (h hC)).mpr hv,hC⟩

#print axioms in_image
#print axioms representatives
#print axioms Representatives.absorb_iff
#print axioms rank_absorb
#print axioms criterion
end BinaryPart
