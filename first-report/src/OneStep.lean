/- Comparison on one actual slide. Every rounded sample on the
   segment is a corner of the carrier at the midpoint. -/
import LocalFlat
import Perimeter

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Measurement
open FourByFour FourByFour.Signal LabelledSquare.Motion LabelledSquare.Corners
open LabelledSquare.Dyadic

variable {n : ℕ} {p q : Sites n} {s t : FourByFour.Board} {a b : ℕ}

def increment (x y : DF n) : Value := Corners.link (nearest x) (nearest y)

theorem local_rule : Local (increment (n:=n)) :=
  fun _ _ _ _ x y z => triangle (near x) (near y) (near z)

theorem snap_mono : Monotone snapDigit := by
  intro x y e
  unfold snapDigit
  split_ifs <;> first | decide | linarith

theorem fixed_digit {k : ℕ} (e : k≤3) : snapDigit k = k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num [snapDigit]

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

theorem half_box {i j : ℕ} (hi : i≤3) (hj : j≤3) (l : i ≤ j + 1) (u : j ≤ i + 1) (r : I) :
    |(snapDigit (between i j r):ℝ) - between i j mid|<1 := by
  have le := snap_mono (le_between (min_le_left i j) (min_le_right i j) r)
  have ge := snap_mono (between_le (le_max_left i j) (le_max_right i j) r)
  rw [fixed_digit (min_le_of_left_le hi)] at le
  rw [fixed_digit (max_le hi hj)] at ge
  let m := snapDigit (between i j r)
  have l' : 2*m < i+j+2 := by unfold m;omega
  have u' : i+j < 2*m+2 := by unfold m;omega
  have e : 2*(m:ℝ) < (i:ℝ)+j+2 := by exact_mod_cast l'
  have g : (i:ℝ)+j < 2*(m:ℝ)+2 := by exact_mod_cast u'
  change |(m:ℝ) - ((1-1/2)*(i:ℝ)+(1/2)*(j:ℝ))|<1
  rw [abs_lt];constructor <;> linarith

def drift (e : Envelope p q) (r : I) : DF n :=
  ⟨straight p q r,e.grid (fun _ _ => r)⟩

theorem drift_cont (e : Envelope p q) : Continuous (drift e) :=
  (straight p q).continuous.subtype_mk _

theorem drift_start {e : Envelope p q} (h : OnBoard p s) : drift e 0=home h :=
  Subtype.ext (straight p q).source

theorem drift_end {e : Envelope p q} (h : OnBoard q t) : drift e 1=home h :=
  Subtype.ext (straight p q).target

theorem unit_change (adj : adjacent a b=true) (x : ℕ) (j : Fin 2) :
    digit x j ≤ digit (jump (a,b) x) j + 1 ∧ digit (jump (a,b) x) j ≤ digit x j + 1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  simp only [digit,jump,beq_iff_eq];split_ifs <;> omega

theorem in_cell (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) (r : I) :
    let e := h.edge adj hb
    At (drift e mid) (nearest (drift e r)) := by
  intro e d
  obtain ⟨i,j⟩ := d
  have c := unit_change adj (p i) j
  exact half_box (digit_le (e.lo i) j) (digit_le (e.hi i) j) c.1 c.2 r

theorem direction (adj : adjacent a b=true) : ∃ j : Fin 2,
    ∀ d : Fin 2, d≠j → digit a d=digit b d := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  by_cases e : a/4=b/4
  · exact ⟨0,fun d hd => by simp [digit,hd,e]⟩
  · refine ⟨1,fun d hd => ?_⟩
    rw [show d=0 by omega];simp [digit];omega

theorem one_axis (h : OnBoard p s) (adj : adjacent a b=true) {i : Fin n} (u : p i=a) :
    ∃ d : D n, Box.Off d (encoded p) (encoded (after p (a,b))) ∧
        one d (encoded p) (encoded (after p (a,b)))=[(a,b)] := by
  obtain ⟨j,eq⟩ := direction adj
  refine ⟨(i,j),?_,?_⟩
  · rintro ⟨k,d⟩ ne
    by_cases v : k=i
    · subst k
      have ds : d≠j := fun e => ne (by rw [e])
      simpa [encoded,after,jump,u] using eq d ds
    · have ns : p k ≠ a := u ▸ h.inj.ne v
      simp [encoded,after,jump,ns]
  · simp [one,num_encoded,after,jump,u]

theorem congr_fee {s' t' : FourByFour.Board} {u v : List Move}
    (e : s=s') (f : t=t') (g : u=v) (m : play s u=some t) (l : play s' v=some t') :
    fee m=fee l := by subst s';subst t';subst v;rfl

theorem step_total (h : OnBoard p s) (full : List.ofFn p=s)
    (adj : adjacent a b=true) (ha : a∈s) (hb : b∉s)
    (l' : play s [(a,b)]=some t) :
    total increment (drift (h.edge adj hb)) = fee l' := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show a∈List.ofFn p by rwa [full])
  obtain ⟨d,off,move⟩ := one_axis h adj hi
  let e := h.edge adj hb
  have sn : Corners.list (encoded p)=s := by rw [Corners.list,num_encoded,full]
  have en : Corners.list (encoded (after p (a,b)))=t := by
    rw [Corners.list,num_encoded,← Winding.play_traces l',← full,List.map_ofFn]
    rfl
  have b₀ : nearest (drift e 0)=encoded p := by rw [drift_start h,nearest_layout h]
  have b₁ : nearest (drift e 1)=encoded (after p (a,b)) := by
    rw [drift_end (h.next adj hb),nearest_layout (h.next adj hb)]
  have all := in_cell h adj hb
  have v₀ : At (drift e mid) (encoded p) := b₀ ▸ all 0
  have v₁ : At (drift e mid) (encoded (after p (a,b))) := b₁ ▸ all 1
  rw [Dyadic.endpoints local_rule (drift_cont e)
    (fun x y z => triangle (all x) (all y) (all z)),increment,b₀,b₁]
  have legal : play (Corners.list (encoded p)) (one d (encoded p) (encoded (after p (a,b)))) =
      some (Corners.list (encoded (after p (a,b)))) := by rw [sn,en,move];exact l'
  rw [single v₀ v₁ off legal]
  exact congr_fee sn en move legal l'

#print axioms step_total
end LabelledSquare.Measurement
