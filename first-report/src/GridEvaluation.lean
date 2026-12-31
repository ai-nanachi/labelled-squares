/- The dyadic sum with the full abelian-loop values on every
   labelled walk, and the induced singular morphism on the grid. -/
import GridCost
import Detected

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
