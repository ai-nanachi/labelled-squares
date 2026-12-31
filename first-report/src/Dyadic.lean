/- Dyadic integration for a locally additive two-point function.
   The function need not itself be continuous. Its sum is exactly
   stable once successive samples lie in a common small set. -/
import Mathlib.Topology.Path
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Dyadic

def l (t : I) : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def r (t : I) : I := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
@[simp] theorem left : l 0=0 := Subtype.ext (by change (0:ℝ)/2=0;norm_num)
@[simp] theorem right : r 1=1 := Subtype.ext (by change ((1:ℝ)+1)/2=1;norm_num)
theorem middle : l 1=r 0 := Subtype.ext (by change (1:ℝ)/2=(0+1)/2;norm_num)

theorem dist_l (x y : I) : dist (l x) (l y) = dist x y * (1/2) := by
  rw [Subtype.dist_eq,Subtype.dist_eq x y,Real.dist_eq,Real.dist_eq]
  change |(x:ℝ)/2-(y:ℝ)/2|=_
  rw [← sub_div,abs_div]
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem dist_r (x y : I) : dist (r x) (r y) = dist x y * (1/2) := by
  rw [Subtype.dist_eq,Subtype.dist_eq x y,Real.dist_eq,Real.dist_eq]
  change |((x:ℝ)+1)/2-((y:ℝ)+1)/2|=_
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div]
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem diameter (x y : I) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {A : Type} [AddCommGroup A]

def Local (f : X → X → A) :=
  ∀ c x y z, dist c x < 1/2 → dist c y < 1/2 → dist c z < 1/2 →
    f x z=f x y + f y z

def Fine (p : Y → X) (n : ℕ) :=
  ∀ x y, dist x y ≤ (1/2:ℝ)^n → dist (p x) (p y)<1/2

theorem can_sample [CompactSpace Y] {p : Y → X} (h : Continuous p) :
    ∃ n, Fine p n := by
  obtain ⟨δ,hd,g⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ)<1)
  exact ⟨n,fun _ _ e => g (lt_of_le_of_lt e hn)⟩

theorem Fine.succ {p : Y → X} {n : ℕ} (h : Fine p n) : Fine p (n+1) := by
  intro x y a
  apply h
  rw [pow_succ] at a
  have : 0 ≤ (1/2:ℝ)^n := pow_nonneg (by norm_num) _
  linarith

theorem Fine.half {p : I → X} {n : ℕ} (h : Fine p (n+1)) {j : I → I}
    (m : ∀ x y, dist (j x) (j y) = dist x y * (1/2)) : Fine (p ∘ j) n := by
  intro x y e
  apply h
  rw [m,pow_succ]; exact mul_le_mul_of_nonneg_right e (by norm_num)

def sample (f : X → X → A) (p : I → X) : ℕ → A
  | 0 => f (p 0) (p 1)
  | n+1 => sample f (p ∘ l) n + sample f (p ∘ r) n

variable {f : X → X → A} {p : I → X} {n : ℕ}

theorem agrees (h : Local f) (g : Fine p n) : sample f p (n+1)=sample f p n := by
  induction n generalizing p with
  | zero =>
    simp only [sample,Function.comp_apply,left,right,middle]
    have u (t : I) := g 0 t (by simpa only [pow_zero] using diameter 0 t)
    exact (h (p 0) _ _ _ (u 0) (u (r 0)) (u 1)).symm
  | succ n ih =>
    exact congrArg₂ (· + ·) (ih (g.half dist_l)) (ih (g.half dist_r))

theorem stabilizes (h : Local f) (g : Fine p n) {m : ℕ} (a : n≤m) :
    sample f p m=sample f p n := by
  induction m,a using Nat.le_induction with
  | base => rfl
  | succ m e ih =>
    have k : Fine p m := by
      clear ih
      induction m,e using Nat.le_induction with
      | base => exact g
      | succ _ _ hyp => exact hyp.succ
    exact (agrees h k).trans ih

open scoped Classical in
def total (f : X → X → A) (p : I → X) : A :=
  if t : ∃ n, Fine p n then sample f p t.choose else 0

theorem compute (h : Local f) (g : Fine p n) : total f p=sample f p n := by
  have e : ∃ n, Fine p n := ⟨n,g⟩
  rw [total,dite_eq_left e]
  rcases le_total n e.choose with a|a
  · exact stabilizes h g a
  · exact (stabilizes h e.choose_spec a).symm

theorem split (h : Local f) (c : Continuous p) :
    total f p=total f (p ∘ l)+total f (p ∘ r) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h g.succ,sample,compute h (g.succ.half dist_l),compute h (g.succ.half dist_r)]

theorem endpoints (h : Local f) (c : Continuous p)
    (e : ∀ s t u, f (p s) (p u)=f (p s) (p t)+f (p t) (p u)) :
    total f p=f (p 0) (p 1) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h g]
  clear c g
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [sample,ih (p:=p ∘ l) (fun s t u => e _ _ _),
       ih (p:=p ∘ r) (fun s t u => e _ _ _)]
    simp only [Function.comp_apply,left,right,middle]
    exact (e 0 (r 0) 1).symm

theorem const (h : Local f) (x : X) : total f (fun _ => x)=0 := by
  have d : dist x x < 1/2 := by simp
  have e := h x x x x d d d
  rw [endpoints h continuous_const (fun _ _ _ => e)]
  exact add_left_cancel (show f x x + f x x = f x x + 0 by rw [add_zero];exact e.symm)

#print axioms endpoints
end LabelledSquare.Dyadic
