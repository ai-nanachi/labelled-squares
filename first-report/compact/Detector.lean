import Moves
noncomputable section

/- Original file ReadStep.lean -/
section FileReadStep
/- Evaluating one actual grid slide in the presented group. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip

def admitN (n : Nat) := n=12 ∨ n=13
variable {n a b x y : Nat} {s t : Board}

theorem model (hn : admitN n) : Model (book n) (lens (book n) (decode n)) := by
  rcases hn with rfl|rfl
  · exact record12
  · exact record13
def detector (hn : admitN n) := (book n).eval (model hn)

def rise (n : Nat) (s t : Board) (a b : Nat) : (book n).Group :=
  (book n).sym (number n (a/4) (rank s a) (rank t b))
def record (n : Nat) (s t : Board) (a b : Nat) : (book n).Group :=
  if index a<index b then rise n s t a b else (rise n t s b a)⁻¹

theorem stay (i p : Nat) : Trace.hop i p p=1 := by
  rw [Trace.hop,dite_eq_left (Nat.le_refl _)]
  apply Trace.ext
  · intro j; change rankMove p p j=j; unfold rankMove;repeat' first | split | omega
  · intro j k;change Trace.cross i p p j k=0
    unfold Trace.cross;repeat' first | split | rfl | omega

theorem realize (g : Across s t a b) (z : index a<index b) (hn : admitN n)
    (len : s.length=n) :
    (detector hn).f (rise n s t a b)=Trace.hop (a/4) (rank s a) (rank t b) := by
  subst n
  by_cases e : rank s a = rank t b
  · rw [rise,e,number,ite_eq_left rfl,(book s.length).model.zero,Hom.unit,stay]
  have f := g.rankInfo z hn e
  change ((book s.length).eval (model hn)).f ((book s.length).sym (Across.token s t a b))=_
  rw [Catalogue.symbol,lens,ite_eq_left f.1,f.2];rfl

theorem directStep (g : Across s t a b) (z : index a < index b)
    (hn : admitN n) (len : s.length=n) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    let t0 := (detector hn).f (rise n s t a b)
    t0.step (rank s x)=rank t (jump (a,b) x) ∧
    t0.step (rank s y)=rank t (jump (a,b) y) ∧
    t0.charge (rank s x) (rank s y)=direct x y (jump (a,b) x) (jump (a,b) y) := by
  have i := g.rankSwap z hx
  have j := g.rankSwap z hy
  have gh := g.valid
  have d := projected g.step z (gh.1.on _ hx) (gh.1.on _ hy)
    (fun h => gh.2.2.1 (h ▸ hx)) (fun h => gh.2.2.1 (h ▸ hy)) ne
  dsimp only
  rw [realize g z hn len,Trace.hop,dite_eq_left (g.bounds z).2.1]
  refine ⟨i.2.2,j.2.2,?_⟩
  change Trace.cross _ _ _ (rank s x) (rank s y)=_
  rw [← d.1];simp only [front,Trace.cross,i.1,i.2.1,j.1,j.2.1]

theorem step (g : Across s t a b) (hn : admitN n) (len : s.length=n)
    (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    let t0 := (detector hn).f (record n s t a b)
    t0.step (rank s x)=rank t (jump (a,b) x) ∧
    t0.step (rank s y)=rank t (jump (a,b) y) ∧
    t0.charge (rank s x) (rank s y)=direct x y (jump (a,b) x) (jump (a,b) y) := by
  dsimp only
  unfold record
  split
  · rename_i e; exact directStep g e hn len hx hy ne
  · rename_i h
    have z : index b < index a := by
      have g' := g.valid
      have e : index a≠index b := fun f => g'.2.2.1
        (show b∈s by rw [← inject (g'.1.on _ g'.2.1) g'.2.2.2 f]; exact g'.2.1)
      omega
    have h1 := g.moves hx
    have h2 := g.moves hy
    have h3 := g.injective hx hy ne
    have r := g.reverse.valid
    have p := directStep g.reverse z hn (g.eqSize.symm.trans len) h1 h2 h3
    have u := (projected g.reverse.step z (r.1.on _ h1) (r.1.on _ h2)
      (fun e => r.2.2.1 (e ▸ h1)) (fun e => r.2.2.1 (e ▸ h2)) h3).2
    have a' : x≠b := fun e => g.valid.2.2.1 (e ▸ hx)
    have b' : y≠b := fun e => g.valid.2.2.1 (e ▸ hy)
    dsimp only at p
    rw [swapped a',swapped b'] at p u
    rw [Hom.inv,Trace.step_inv,Trace.step_inv,Trace.weight_inv,← p.1,← p.2.1,
      Trace.before,Trace.before,p.2.2]
    exact ⟨rfl,rfl,u.symm⟩
end FourByFour.Motion
end FileReadStep

/- Original file Exterior.lean -/
section FileExterior
/- Transport on the eleven spectator ranks, reconstructed from six
   pairs of actual faces. No transitivity hypothesis is needed. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Assembly
variable {G H : Type} [Grp G] [Grp H]

theorem stitch {a b c d e f : G} (ha : a*c=e*b) (hd : d*c=e*f) :
    (a*d⁻¹)*e=e*(b*f⁻¹) := by
  apply rc (a:=f)
  rw [assoc,assoc,← hd,← assoc d⁻¹,linv,left,assoc e,assoc b,linv,right,ha]

theorem pass {x y a b : G} (h : y*a=a*x) (k : y*b=b*x) : Comm x (a⁻¹*b) := by
  apply lc (a:=a)
  rw [← assoc,← h,assoc,← assoc a,rinv,left,k,← assoc,← assoc a,rinv,left]

def outside : List W := [[11],[-22,18],[-22,27,22],[-22,28,22],[-22,30,22]]
def shifted (t : Nat → G) := t 9*(t 4)⁻¹

theorem zeroT (t : Nat → G) : stripT t=t 8*(t 3)⁻¹ := by
  change t 8*((t 3)⁻¹*1) = _
  rw [right]

namespace Squares
variable {t : Nat → G}

theorem s11 (h : Squares t) : Comm (stripT t) (t 11) := by
  rw [zeroT]
  exact stitch (h.atBoard 65423 1 2 8 7 11 8 (by decide +kernel))
    (h.atBoard 65423 0 2 3 7 11 3 (by decide +kernel))

theorem s22 (h : Squares t) : shifted t*t 22=t 22*stripT t := by
  rw [zeroT]
  exact stitch (h.atBoard 64463 1 6 9 17 22 8 (by decide +kernel))
    (h.atBoard 64463 0 6 4 17 22 3 (by decide +kernel))

theorem s18 (h : Squares t) : shifted t*t 18=t 18*stripT t := by
  rw [zeroT]
  exact stitch (h.atBoard 63439 1 7 9 14 18 8 (by decide +kernel))
    (h.atBoard 63439 0 7 4 14 18 3 (by decide +kernel))

theorem s27 (h : Squares t) : Comm (shifted t) (t 27) := by
  exact stitch (h.atBoard 61391 1 8 9 27 27 9 (by decide +kernel))
    (h.atBoard 61391 0 8 4 27 27 4 (by decide +kernel))

theorem s28 (h : Squares t) : Comm (shifted t) (t 28) := by
  exact stitch (h.atBoard 57295 1 9 9 28 28 9 (by decide +kernel))
    (h.atBoard 57295 0 9 4 28 28 4 (by decide +kernel))

theorem s30 (h : Squares t) : Comm (shifted t) (t 30) := by
  exact stitch (h.atBoard 49103 1 10 9 30 30 9 (by decide +kernel))
    (h.atBoard 49103 0 10 4 30 30 4 (by decide +kernel))

theorem around (h : Squares t) {e : G} (r : Comm (shifted t) e) :
    Comm (stripT t) ((t 22)⁻¹*(e*t 22)) := by
  apply pass h.s22
  rw [← assoc,r,assoc,h.s22,← assoc]

theorem block (h : Squares t) (w : W) (hw : w ∈ outside) :
    Comm (stripT t) (read t w) := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp only [Words.read,right]
  · exact h.s11
  · exact pass h.s22 h.s18
  · exact h.around h.s27
  · exact h.around h.s28
  · exact h.around h.s30

def allowed := outside ++ outside.map bar
theorem many (h : Squares t) (p : List W) (hp : ∀ w ∈ p, w ∈ allowed) :
    Comm (stripT t) (read t p.flatten) := by
  induction p with
  | nil => exact (right _).trans (left _).symm
  | cons w p ih =>
    rw [List.flatten_cons,read_app]
    refine Comm.pair ?_ (ih fun w' e => hp w' (List.mem_cons_of_mem _ e))
    rcases List.mem_append.mp (hp w (List.mem_cons_self ..)) with hw | hw
    · exact h.block w hw
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      rw [read_bar]; exact (h.block _ hu).inv

def routes : List (List W) := [
  [[-22,-27,22],[-18,22],[-11],[-22,-27,22],[-18,22],[-11]],
  [[-22,-27,22],[-22,18],[-22,-27,22],[-18,22],[11],[-18,22]],
  [[-22,28,22],[-22,-27,22],[-22,-27,22],[-18,22]],
  [],
  [[-22,-27,22],[-22,18]],
  [[-22,-27,22],[-18,22],[-22,-27,22],[-22,18]],
  [[-22,-27,22],[-22,-27,22]],
  [[-22,-27,22],[-22,-27,22],[-22,-27,22]],
  [[-22,27,22],[-22,27,22],[-22,27,22]],
  [[-22,27,22],[-22,27,22]]]

def route (i : Nat) := routes[i-3]?.getD []
def spec (i : Nat) :=
  let p := route i
  p.all (fun b => allowed.contains b) &&
  p.flatten.all (fun j => decide (1≤j.natAbs ∧ j.natAbs≤37)) &&
  actWord p.flatten 6 == i && actWord p.flatten 7 == i+1

set_option maxHeartbeats 800000 in
theorem checked : (List.range 10).all (fun i => spec (i+3))=true := by decide +kernel
end Squares

structure Geometry (G : Type) [Grp G] where
  t : Nat → G
  p : Action G
  generate : ∀ a, Reach t (alphabet 37) a
  off : ∀ g i, i=0 ∨ 13<i → p.act g i=i
  signed : ∀ i : Int, 1≤i.natAbs → i.natAbs≤37 → ∀ k, p.act (letter t i) k = moveRank i k
  cells : Squares t

namespace Geometry
variable (a : Geometry G)
theorem read_act {w : W} (hw : w.all (fun i => decide (1≤i.natAbs ∧ i.natAbs≤37))=true)
    (l : Nat) : a.p.act (read a.t w) l = actWord w l := by
  induction w generalizing l with
  | nil => exact a.p.unit l
  | cons i v ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    rw [Words.read,a.p.comp,a.signed i hw.1.1 hw.1.2,ih hw.2]
    rfl

theorem exterior (i : Nat) (hi : 3≤i) (he : i<13) :
    ∃ g, Comm (stripT a.t) g ∧ a.p.act g 6=i ∧ a.p.act g 7=i+1 := by
  have h := List.all_eq_true.mp Squares.checked (i-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at h
  simp only [Squares.spec,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨read a.t (Squares.route i).flatten,a.cells.many _ ?_,?_,?_⟩
  · intro w hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.1.1 _ hw)
  · rw [a.read_act h.1.1.2];exact h.1.2
  · rw [a.read_act h.1.1.2];exact h.2

def input : Input G :=
  ⟨a.t,a.p,a.generate,a.off,a.signed,a.cells.topSq,a.cells.bottomSq,a.cells.bridge,
    a.cells.remote,a.exterior⟩

theorem thirteen (r : Result.Reading a.input.chart H)
    (hb : r.sign.bit (r.take a.input.other)=false)
    (hz : r.sign.bit (r.take a.input.mark)=true) (w : Result.Pair → Int) (c : Bool) :
    ∃ x, (r.wind x=w ∧ r.sign.bit x=c) ∧ ∀ y, r.wind y=w → r.sign.bit y=c → y=x :=
  a.input.exact_result r hb hz w c

#print axioms thirteen
end Geometry
end FourByFour.Full
end FileExterior

/- Original file More.lean -/
section FileMore
/- Realization of the rank chart for the thirteen-tile presentation. -/
namespace FourByFour.Book.More
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Full
open FourByFour.Assembly

theorem active {i : Nat} (a : 1≤i) (b : i≤37) : i ∈ keys13 := by
  change i∈alphabet 37
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩
def head (i : Nat) : Nat × Nat := positions[i-1]?.getD (0,0)
theorem regular {i : Nat} (a : 1≤i) (b : i≤37) :
    1≤(head i).1 ∧ (head i).1<(head i).2 ∧ (head i).2≤13 := by
  have h : keys13.all (fun j => decide (1≤(head j).1 ∧
      (head j).1<(head j).2 ∧ (head j).2≤13))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (active a b))

theorem letterAct (i : Int) (lo : 1≤i.natAbs) (hi : i.natAbs≤37) (k : Nat) :
    (coordinates t13).act (letter book13.sym i) k = moveRank i k := by
  have bound := regular lo hi
  change (t13.f (letter book13.sym i)).step k=_
  have h := s13 (active lo hi)
  have hn : i≠0 := by omega
  unfold moveRank letter
  change (t13.f _).step k = (if i=0 then k else if i<0 then
    Trace.undoStep (head i.natAbs).1 (head i.natAbs).2 k
    else rankMove (head i.natAbs).1 (head i.natAbs).2 k)
  rw [ite_eq_right hn,ite_eq_right hn]
  let a := head i.natAbs
  change t13.f _ = Trace.hop ((a.1+a.2-1)/8) a.1 a.2 at h
  rw [Trace.hop,dite_eq_left (Nat.le_of_lt bound.2.1)] at h
  split
  · rw [t13.inv,Trace.step_inv,h]
  · rw [h]

theorem off (g : book13.Group) (i : Nat) (out : i=0 ∨ 13<i) :
    (coordinates t13).act g i=i := by
  obtain ⟨w,r,rfl⟩ := book13.reaches g
  induction w with
  | nil => exact (coordinates t13).unit _
  | cons x w ih =>
    have k : x.natAbs∈alphabet 37 := r x (List.mem_cons_self ..)
    obtain ⟨n,hn,he⟩ := List.mem_map.mp k
    have hi := List.mem_range.mp hn
    have la : 1≤x.natAbs := by omega
    have lb : x.natAbs≤37 := by omega
    rw [Words.read,Action.comp,letterAct x la lb]
    have fix : moveRank x i=i := by
      have ⟨a,b,c⟩ := regular la lb
      change (if x=0 then i else if x<0 then Trace.undoStep (head x.natAbs).1 (head x.natAbs).2 i
        else rankMove (head x.natAbs).1 (head x.natAbs).2 i)=i
      unfold Trace.undoStep rankMove
      repeat' first | split | rfl | omega
    rw [fix]
    exact ih (fun k h => r k (List.mem_cons_of_mem _ h))

theorem boardLaws : Squares book13.sym := by
  intro m i j e
  simp only [live,Bool.and_eq_true] at e
  simp only [book13.clear]
  exact book13.model.square e.2

def realization : Geometry book13.Group :=
  ⟨book13.sym,coordinates t13,book13.reaches,off,letterAct,boardLaws⟩
def board := realization.input
abbrev Lattice := Ab.Group (coordinates t13)

theorem small_back {a : Trace} {n : Nat} (h : Trace.Small a n) : Trace.Small a⁻¹ n := by
  have stay (i : Nat) (e : n<i) : a.back i=i := by
    have u := a.before i
    rw [h.1 i e] at u;exact u
  constructor
  · exact stay
  · intro i j e
    rw [Trace.weight_inv,h.2 _ _ (by
      rcases e with e|e
      · left;rw [stay i e];exact e
      · right;rw [stay j e]; exact e),Int.neg_zero]

def target : Trace := ⟨id,id,
  fun i j => if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then -1 else 0,fun _ => rfl,fun _ => rfl⟩

theorem loopImage : t13.f board.exchange=target := by
  have c : board.t0=book13.sym 8*(book13.sym 3)⁻¹ := zeroT book13.sym
  rw [Input.exchange,c,t13.prod,t13.prod,t13.inv,s13 (by decide +kernel),s13 (by decide +kernel)]
  apply Trace.same_sound 5
  · have e := (Trace.local_hop 0 2 5 5 (by decide)).mul
      (small_back (Trace.local_hop 0 1 5 5 (by decide)))
    exact e.mul e
  · refine ⟨fun _ _ => rfl,?_⟩
    intro i j h
    change (if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then -1 else 0 : Int)=0
    rw [ite_eq_right (by omega)]
  · decide +kernel

def wind (x : Lattice) (a : Result.Pair) := -observe t13 x a.i a.j

theorem iff_back (g : book13.Group) (i j : Nat) :
    (t13.f g).back i=j ↔ i=board.p.act g j := by
  change _ ↔ i=(t13.f g).step j
  constructor
  · intro e; rw [← e,Trace.after]
  · intro e; rw [e,Trace.before]

theorem calibrated (g : book13.Group) (a : Result.Pair)
    (h : board.p.act g 1=a.i) (k : board.p.act g 2=a.j) (b : Result.Pair) :
    wind (Ab.take (coordinates t13) (conjug g board.exchange)) b=delta a b := by
  have hx : Pure (coordinates t13) board.exchange := board.chart.pure_loop
  rw [wind,value _ (hx.shift _),transported _ _ _ hx,loopImage]
  simp only [target,iff_back,h,k]
  have he : (b.i=a.i ∧ b.j=a.j ∨ b.i=a.j ∧ b.j=a.i) ↔ a=b := by
    have ha := a.lt;have hb := b.lt
    constructor
    · rintro (⟨u,v⟩|⟨u,v⟩)
      · cases a;cases b;simp only at u v; congr <;> omega
      · omega
    · rintro rfl; exact Or.inl ⟨rfl,rfl⟩
  simp only [he,delta];split <;> rfl

end FourByFour.Book.More
end FileMore

/- Original file Ray.lean -/
section FileRay
/- For an arbitrary legal labelled path of either size, both the
   permutation and the integral winding calculation agree with the
   positions of the actual centres. No list of sample loops is used. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp

variable {s t : Board} {n x y : Nat} {w : List Move}

def product (n : Nat) (s : Board) : List Move → (book n).Group
  | [] => 1
  | (a,b)::w =>
    let t := s.map (jump (a,b))
    record n s t a b * product n t w

theorem evaluate (hn : admitN n) (gs : Good s) (sz : s.length=n)
    (hw : play s w=some t) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    let g := (detector hn).f (product n s w)
    g.step (rank s x)=rank t (trace x w) ∧ g.step (rank s y)=rank t (trace y w) ∧
    g.charge (rank s x) (rank s y) + turns x y w =
      level (trace x w) (trace y w)-level x y := by
  induction w generalizing s x y with
  | nil =>
    simp only [play,Option.some.injEq] at hw
    subst t
    dsimp only
    rw [product,Hom.unit,trace_nil,trace_nil,turns,Int.sub_self]
    exact ⟨rfl,rfl,rfl⟩
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    rw [play] at hw
    split at hw
    · rename_i e
      simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at e
      have hb : b∉s := fun h => Bool.false_ne_true (e.2.symm.trans (List.contains_iff_mem.mpr h))
      have p := link gs e.1.1 e.1.2 hb
      have h := step p hn sz hx hy ne
      have f := ih p.reverse.valid.1 (p.eqSize.symm.trans sz) hw (p.moves hx) (p.moves hy)
        (p.injective hx hy ne)
      dsimp only at h f ⊢
      rw [product,Hom.prod,Trace.step_prod,Trace.step_prod,Trace.weight_prod,h.1,h.2.1,
        h.2.2,trace_cons,trace_cons,turns_cons]
      refine ⟨f.1,f.2.1,?_⟩
      unfold direct;omega
    · contradiction

theorem fixed {s : Board} (h : play s w=some s) (x : Nat) (hx : x∈s) : trace x w=x := by
  have he : s.map (fun j => trace j w)=s.map id := by
    rw [List.map_id];exact Spin.play_map h
  exact List.map_eq_map_iff.mp he _ hx

theorem inOrder (gs : Good s) : (s.map (rank s)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ gs.different
  intro a b ha hb ne
  have u : index a≠index b := fun h => ne (inject (gs.on _ ha) (gs.on _ hb) h)
  rcases Nat.lt_or_gt_of_ne u with h|h
  · exact Nat.ne_of_lt (strict ha h)
  · exact Ne.symm (Nat.ne_of_lt (strict hb h))

theorem covers (gs : Good s) (i : Nat) (lo : 1≤i) (hi : i≤s.length) : ∃ x∈s, rank s x=i := by
  apply List.mem_map.mp
  apply Classical.byContradiction
  intro h
  have u : (i::s.map (rank s)).Nodup := List.nodup_cons.mpr ⟨h,inOrder gs⟩
  have v : i::s.map (rank s) ⊆ List.range' 1 s.length := by
    intro y hy
    apply List.mem_range'.mpr
    rcases List.mem_cons.mp hy with rfl|e
    · exact ⟨y-1,by omega,by omega⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e
      have l := lowRank hz
      exact ⟨rank s z-1,by omega,by omega⟩
  have k := u.length_le_of_subset v
  rw [List.length_cons,List.length_map,List.length_range'] at k;omega

theorem pure_path (hn : admitN n) (gs : Good s) (sz : s.length=n)
    (hw : play s w=some s) : Pure (coordinates (detector hn)) (product n s w) := by
  intro i
  by_cases he : i=0 ∨ n<i
  · rcases hn with rfl|rfl
    · exact Dozen.board.fixes_other he
    · exact More.off _ _ he
  obtain ⟨a,ha,rfl⟩ := covers gs i (by omega) (by omega)
  have sz' : 2≤n := by rcases hn with rfl | rfl <;> decide
  obtain ⟨b,hb,q⟩ := covers gs (if rank s a=1 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
  have ne : a≠b := by intro e;subst b;split at q <;> omega
  have r := (evaluate hn gs sz hw ha hb ne).1
  rw [fixed hw _ ha] at r
  exact r

theorem winding (hn : admitN n) (gs : Good s) (sz : s.length=n)
    (hw : play s w=some s) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    observe (detector hn) (Ab.take _ (product n s w)) (rank s x) (rank s y) =
      -turns x y w := by
  rw [Book.value _ (pure_path hn gs sz hw)]
  have r := (evaluate hn gs sz hw hx hy ne).2.2
  rw [fixed hw _ hx,fixed hw _ hy] at r;omega

#print axioms pure_path
#print axioms winding
end FourByFour.Motion
end FileRay
