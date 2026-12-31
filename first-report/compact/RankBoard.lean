import VectorTest
noncomputable section

/- Original file Dozen.lean -/
section FileDozen
/- Applying the twelve-tile argument to the actual finite presentation. -/
namespace FourByFour.Book.Dozen
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words

def arc (a : Arc) := book12.sym a.code

theorem localArc : Local arc where
  straight := by
    intro g i l r _
    have e : (⟨g,i,l,[],r⟩:Arc).code=0 := by simp [Arc.code,Arc.q,filled]
    rw [arc,e,book12.model.zero]
  swap0 := by
    intros; simp [arc,Arc.code,Arc.q,Arc.p,filled,List.count_cons,List.count_append,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  swap1 := by
    intros; simp [arc,Arc.code,Arc.q,Arc.p,filled,List.count_cons,List.count_append,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  swap2 := by intros;rfl
  narrow := by intros; simp [arc,Arc.code,Arc.q,Arc.p,filled,List.count_append]

theorem squareArc : Diamonds arc := by
  intro m i j h
  simp only [disjoint,Bool.and_eq_true] at h
  exact book12.model.square h.2

theorem listed {a : Arc} (h : Ok a) (ne : a.p ≠ a.q) : a.code∈keys12 := by
  have pos : ∀ i ∈ posCodes, i∈keys12 := by
    have w : posCodes.all (fun i => keys12.contains i) = true := by decide +kernel
    simp only [List.all_eq_true,List.contains_iff_mem] at w;exact w
  have neg : ∀ i ∈ negCodes, i∈keys12 := by
    have w : negCodes.all (fun i => keys12.contains i) = true := by decide +kernel
    simp only [List.all_eq_true,List.contains_iff_mem] at w;exact w
  rcases cases_code h with hz|hp|hm
  · have := capacity h; unfold Arc.code at hz; rw [ite_eq_right ne] at hz;omega
  · exact pos _ hp
  · exact neg _ hm

theorem act : Acts (coordinates t12) arc := by
  intro a h k
  obtain ⟨hg,hp,hpq,hq,_,_,_⟩ := capacity h
  by_cases e : a.p=a.q
  · rw [localArc.idle h e,Action.unit,e]; unfold rankMove;split <;> repeat' first | split | omega
  change (t12.f (book12.sym a.code)).step k=_
  rw [s12 (listed h e),Arc.code,ite_eq_right e]
  rw [show (a.g*256+a.p*16+a.q)/256=a.g by omega,
      show (a.g*256+a.p*16+a.q)/16%16=a.p by omega,
      show (a.g*256+a.p*16+a.q)%16=a.q by omega]
  rw [Trace.hop,dite_eq_left hpq]

def reps : List (Nat × Nat) := [
  (65340,2),(32700,2),(32606,1),(16350,1),(16239,0),(8175,0),(32573,2),(16317,2),(16223,1),(8159,1),(16191,2),(8127,2),(63473,7),(64371,6),(62451,7),(30707,7),(64823,5),(63863,6),(31607,6),(29687,7),(14327,7),(64575,5),(32063,5),(31103,6),(15231,6),(13311,7),(6143,7),(31871,5),(15743,5),(14847,6),(7167,6),(15615,5),(7679,5),(61215,8),(56895,9),(28479,8),(48255,10),(24191,9),(12159,8),(15615,10),(7935,9),(4095,8),(6143,9),(4095,9),(4095,10)]
theorem represented : keys12=reps.map (fun d => tag d.1 d.2) ∧
    reps.all (fun d => checked d.1 d.2)=true := by decide +kernel

theorem generate (x : book12.Group) : Made arc x := by
  obtain ⟨w,r,rfl⟩ := book12.reaches x
  induction w with
  | nil => exact .empty
  | cons i w ih =>
    rw [Words.read]
    refine Made.mul ?_ (ih (fun j h => r j (List.mem_cons_of_mem _ h)))
    have he : i.natAbs∈keys12 := r _ (List.mem_cons_self ..)
    rw [represented.1] at he
    obtain ⟨d,hd,hq⟩ := List.mem_map.mp he
    have m : Made arc (book12.sym i.natAbs) := by
      rw [← hq];exact Made.down (check_ok (List.all_eq_true.mp represented.2 _ hd))
    unfold letter; split
    · exact .empty
    · split
      · exact .inv m
      · exact m

def board : BoardGroup book12.Group := ⟨arc,coordinates t12,localArc,squareArc,act,generate⟩
abbrev Lattice := Ab.Group (coordinates t12)
def wind (x : Lattice) (a : Pair) := observe t12 x a.i a.j

theorem loopValue (i j : Nat) : (t12.f board.loop).charge i j =
    if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then 1 else 0 := by
  have a : board.corner = book12.sym 18 := by rfl
  rw [BoardGroup.loop,a,t12.prod,s12 (by decide +kernel)]
  change Trace.cross 0 1 2 i j + Trace.cross 0 1 2 (rankMove 1 2 i) (rankMove 1 2 j)=_
  unfold Trace.cross rankMove
  simp only [show (0:Nat)≠1 by decide,ite_false]
  repeat' first | split | rfl | omega

theorem iff_pos (g : book12.Group) (i j : Nat) :
    (t12.f g).back i=j ↔ i=board.pos.act g j := by
  change _ ↔ i=(t12.f g).step j
  constructor
  · intro e; rw [← e,Trace.after]
  · intro e; rw [e,Trace.before]

theorem calibrated (g : book12.Group) (a : Pair) (h : board.pos.act g 1=a.i)
    (k : board.pos.act g 2=a.j) (b : Pair) :
    wind (Ab.take _ (conjug g board.loop)) b=delta a b := by
  have hx : Pure (coordinates t12) board.loop := board.pure_loop
  rw [wind,value _ (hx.shift _),transported _ _ _ hx,loopValue]
  simp only [iff_pos,h,k]
  have he : (b.i=a.i ∧ b.j=a.j ∨ b.i=a.j ∧ b.j=a.i) ↔ a=b := by
    have ha := a.lt;have hb := b.lt
    constructor
    · rintro (⟨u,v⟩|⟨u,v⟩)
      · cases a; cases b; simp only at u v;congr <;> omega
      · omega
    · rintro rfl; exact Or.inl ⟨rfl,rfl⟩
  simp only [he,delta]

noncomputable def readings : Reading board Lattice :=
  ⟨Ab.take _,wind,Ab.comm _,Ab.onto _,Ab.combine _,fun _ _ _ => observe_prod ..,calibrated⟩

theorem twelve (w : Pair → Int) : ∃ x, wind x=w ∧ ∀ y, wind y=w → y=x := readings.twelve w

#print axioms twelve
end FourByFour.Book.Dozen
end FileDozen

/- Original file Spectators.lean -/
section FileSpectators
/- Realise all spectator swaps by conjugating a single odd one,
   and certify the two signs used to distinguish the sheets. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
open FourByFour.Assembly FourByFour.Strip.Normal
variable {G : Type} [Grp G]

theorem shift_adjacent (p : Action G) (g y : G) {a b : Nat}
    (h : ∀ i, p.act y i=swapAt a i)
    (u : p.act g a=b) (v : p.act g (a+1)=b+1) (k : Nat) :
    p.act (conjug g y) k = swapAt b k := by
  rw [conjug,p.comp,p.comp,h]
  have h₁ : p.act g⁻¹ k = a ↔ k=b := by
    constructor
    · intro t; rw [← p.redo g k,t,u]
    · intro t; rw [t,← u,p.undo]
  have h₂ : p.act g⁻¹ k = a+1 ↔ k=b+1 := by
    constructor
    · intro t; rw [← p.redo g k,t,v]
    · intro t; rw [t,← v,p.undo]
  unfold swapAt
  simp only [h₁,h₂]
  split
  · exact v
  · split
    · exact u
    · exact p.redo _ _

theorem comm_conjug {a x y : G} (h : Comm a x) (g : Comm a y) :
    Comm a (conjug x y) := (h.inv.pair g).pair h

namespace Input
variable (a : Input G)

theorem find_lift (i : Nat) (lo : 3≤i) (hi : i<13) :
    ∃ x, Comm a.exchange x ∧ ∀ k, a.p.act x k=swapAt i k := by
  obtain ⟨g,hg,h1,h2⟩ := a.outer i lo hi
  have c : Comm a.exchange g := hg.leftPair hg
  exact ⟨conjug g a.alt, comm_conjug c a.alt_comm,
    shift_adjacent a.p g a.alt a.alt_action h1 h2⟩

noncomputable def swap (i : Nat) :=
  if h : 3≤i ∧ i<13 then Classical.choose (a.find_lift i h.1 h.2) else a.raw i

noncomputable def chart : Action13 G where
  pos := a.p
  step := a.swap
  corner := a.t0
  corner_perm := a.t0_action
  adjacent := by
    intro i lo hi
    rw [swap]
    split
    · rename_i h
      exact (Classical.choose_spec (a.find_lift i h.1 h.2)).2
    · exact a.raw_action i lo hi
  outside := a.off
  spectator := by
    intro i lo hi
    rw [swap,dite_eq_left (And.intro lo hi)]
    exact (Classical.choose_spec (a.find_lift i lo hi)).1

theorem pmark : Pure a.p a.mark := by
  intro i
  have he : a.p.act (a.raw 6*a.raw 8) i = a.p.act (a.raw 8*a.raw 6) i := by
    rw [a.p.comp,a.p.comp,a.raw_action 6 (by decide) (by decide),
       a.raw_action 8 (by decide) (by decide),a.raw_action 8 (by decide) (by decide),
       a.raw_action 6 (by decide) (by decide)]
    exact far_swaps (by decide : 6+1<8) i
  rw [mark,a.p.comp,a.p.comp,he,a.p.comp,a.p.undo,a.p.undo]

theorem pother : Pure a.p a.other := by
  have h (i : Nat) : a.p.act (read (bottom a.t) T) i = swapAt 5 i := by
    change a.p.act (read a.t [23,-18]) i = swapAt 5 i
    exact a.checked_perm (w:=[23,-18]) (i:=5) (by decide) (by decide) (by decide +kernel) i
  intro i
  rw [other,X,read_app,a.p.comp,h,h,swap_swap]

theorem top_exchange : read (top a.t) X = a.exchange := read_app .. 

end Input

namespace Signal
open FourByFour.Assembly.Result
variable {H : Type} [Grp H] {a : Input G} (r : Result.Reading a.chart H)

theorem killed {g : G} (h : Normal a.exchange g) : r.sign.bit (r.take g) = false := by
  obtain ⟨y,hy,_⟩ := r.span_from_normal h
  exact hy ▸ y.property

theorem descends {x y : G} (hx : Pure a.p x) (hy : Pure a.p y)
    (e : π a.exchange x=π a.exchange y) : r.sign.bit (r.take x)=r.sign.bit (r.take y) := by
  have hn : Normal a.exchange (x*y⁻¹) := by
    apply Normal.get
    change π a.exchange x * (π a.exchange y)⁻¹=1
    rw [e,rinv]
  have h := killed r hn
  rw [r.combine _ _ hx hy.inv,r.inverse hy,r.sign.mul, r.sign.inverse] at h
  cases h₁ : r.sign.bit (r.take x) <;> cases h₂ : r.sign.bit (r.take y) <;> simp_all

end Signal
end FourByFour.Full
end FileSpectators

/- Original file RawLifts.lean -/
section FileRawLifts
/- Converting the 37 raw letters to the two strips. All the very distant
   commutations follow from fifteen individual disjoint pairs. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
open FourByFour.Assembly FourByFour.Strip.Normal
variable {G : Type} [Grp G]

theorem read_q (z : G) (f : Nat → G) (w : W) :
    read (π z ∘ f) w = π z (read f w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Words.read,Words.read,ih]
    unfold letter
    split
    · rfl
    · split <;> rfl

theorem grid_q (z : G) {f : Nat → G} (h : gridLaw f) : gridLaw (π z ∘ f) := by
  intro m i j hmem ok
  unfold known
  rw [read_q, show read f (square m i j) = 1 from h m i j hmem ok]; rfl

theorem mem_q {f : Nat → G} (z : G) {x : G} (h : Mem f x) : Mem (π z ∘ f) (π z x) := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw,read_q z f w⟩

theorem member_index {f t : Nat → G} {A : Names}
    (hf : ∀ i, f i=t (A[i-1]?.getD 0)) (len : A.length=22)
    {i : Nat} (hi : i∈A) : Mem f (t i) := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hi
  have ha : j+1∈alphabet 22 :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have m : Mem f (f (j+1)) := Reach.of_mem ha (by omega)
  rw [hf, Nat.add_sub_cancel, List.getElem?_eq_getElem hj] at m
  simpa only [Option.getD_some,h] using m

def uses (l : Names) (w : W) : Bool := w.all fun j => l.contains j.natAbs

theorem mem_by (f t : Nat → G) {A : Names}
    (h : ∀ i, i∈A → Mem f (t i)) {w : W} (hw : uses A w=true) : Mem f (read t w) := by
  induction w with
  | nil => exact Reach.unit
  | cons i v ih =>
    rw [uses,List.all_cons,Bool.and_eq_true] at hw
    have z := h _ (List.contains_iff_mem.mp hw.1)
    rw [Words.read]
    apply Reach.mul _ (ih hw.2)
    unfold letter
    split
    · exact Reach.unit
    · split
      · exact Reach.inv z
      · exact z

theorem comm_letter {t : Nat → G} {x : G} {i : Int} (h : Comm x (t i.natAbs)) :
    Comm x (letter t i) := by
  unfold letter
  split
  · unfold Comm; rw [left,right]
  · split
    · exact h.inv
    · exact h

theorem comm_word {t : Nat → G} {x : G} {A : Names}
    (h : ∀ i ∈ A, Comm x (t i)) {w : W} (hw : uses A w=true) : Comm x (read t w) := by
  induction w with
  | nil => rw [Words.read]; unfold Comm; rw [left,right]
  | cons i v ih =>
    rw [uses,List.all_cons,Bool.and_eq_true] at hw
    rw [Words.read]
    exact (comm_letter (h _ (List.contains_iff_mem.mp hw.1))).pair (ih hw.2)

theorem ranges {w : Nat → Bool} {m n : Nat}
    (h : (List.range (n-m)).all (fun j => w (m+j))=true) {i : Nat}
    (lo : m≤i) (hi : i<n) : w i=true := by
  have t := List.all_eq_true.mp h (i-m) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at t

namespace Input
variable (a : Input G)
theorem topOne (i : Nat) (h : i∈topLetters) : Mem (top a.t) (a.t i) :=
  member_index (fun _ => rfl) (by decide +kernel) h
theorem bottomOne (i : Nat) (h : i∈bottomLetters) : Mem (bottom a.t) (a.t i) :=
  member_index (fun _ => rfl) (by decide +kernel) h

theorem liftedTop (i : Nat) (lo : 0<i) (hi : i<9) : Mem (top a.t) (a.raw i) :=
  mem_by _ _ a.topOne (w:=lifts i)
    (ranges (w:=fun j => uses topLetters (lifts j)) (by decide +kernel) (m:=1) (n:=9) lo hi)

theorem liftedBottom (i : Nat) (lo : 4<i) (hi : i<13) : Mem (bottom a.t) (a.raw i) :=
  mem_by _ _ a.bottomOne (w:=lifts i)
    (ranges (w:=fun j => uses bottomLetters (lifts j)) (by decide +kernel) (m:=5) (n:=13) lo hi)

theorem other_in_top : Mem (top a.t) a.other := by
  change Mem (top a.t) (read a.t [23,-18,23,-18])
  exact mem_by _ _ a.topOne (by decide +kernel)

theorem mark_both : Mem (top a.t) a.mark ∧ Mem (bottom a.t) a.mark := by
  have h (w : Nat → G) (x : Mem w (a.raw 6)) (y : Mem w (a.raw 8)) : Mem w a.mark :=
    Reach.mul (Reach.mul (Reach.mul x y) (Reach.inv x)) (Reach.inv y)
  exact ⟨h _ (a.liftedTop _ (by decide) (by decide)) (a.liftedTop _ (by decide) (by decide)),
    h _ (a.liftedBottom _ (by decide) (by decide)) (a.liftedBottom _ (by decide) (by decide))⟩

theorem distant (i j : Nat) (hi : 1≤i) (li : i≤4) (hj : 9≤j) (hh : j<13) :
    Comm (a.raw i) (a.raw j*a.raw 7) := by
  have t : uses [3,7,8,10,11] (lifts i) = true :=
    ranges (m:=1) (n:=5) (w:=fun l => uses [3,7,8,10,11] (lifts l))
      (by decide +kernel) hi (by omega)
  have u : uses [27,28,30] (reduce (lifts j++lifts 7)) = true :=
    ranges (m:=9) (n:=13) (w:=fun l => uses [27,28,30] (reduce (lifts l++lifts 7)))
      (by decide +kernel) hj hh
  unfold raw
  rw [← read_app,← read_reduce a.t (lifts j++lifts 7)]
  apply comm_word _ u
  intro l hl
  exact (comm_word (fun k hk => (a.remote k hk l hl).flip) t).flip

end Input
end FourByFour.Full
end FileRawLifts

/- Original file FullRank.lean -/
section FileFullRank
/- Assembly checked on a 37-letter rank chart. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Nine
open FourByFour.Assembly FourByFour.Strip.Normal
variable {G H : Type} [Grp G] [Grp H]

namespace Input
variable (a : Input G)

theorem joined_one {i : Nat} (hi : i∈alphabet 37) :
    Joined (top a.t) (bottom a.t) (a.t i) := by
  have ha : (alphabet 37).all (fun k =>
      topLetters.contains k || bottomLetters.contains k || k==15)=true := by decide +kernel
  have hh := List.all_eq_true.mp ha _ hi
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at hh
  rcases hh with (l|r)|rfl
  · exact .first (a.topOne _ l)
  · exact .second (a.bottomOne _ r)
  · have eq : a.t 15 = (a.t 11)⁻¹*(a.t 19*a.t 10) := by rw [← a.bridge,← assoc,linv,left]
    rw [eq]
    exact .mul (.inv (.first (a.topOne 11 (by decide))))
      (.mul (.second (a.bottomOne 19 (by decide))) (.first (a.topOne 10 (by decide))))

theorem total (x : G) : Joined (top a.t) (bottom a.t) x := by
  obtain ⟨w,h,rfl⟩ := a.generate x
  have e : Joined (top a.t) (bottom a.t) 1 := .first Reach.unit
  induction w with
  | nil => exact e
  | cons i w ih =>
    rw [Words.read]
    apply Joined.mul _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    have hh := a.joined_one (h i (List.mem_cons_self ..))
    unfold letter
    split
    · exact e
    · split
      · exact hh.inv
      · exact hh

theorem onto (x : Q a.exchange) :
    Joined (π a.exchange ∘ top a.t) (π a.exchange ∘ bottom a.t) x := by
  refine Quotient.inductionOn x ?_
  intro g
  change Joined _ _ (π a.exchange g)
  induction a.total g with
  | first h => exact .first (mem_q _ h)
  | second h => exact .second (mem_q _ h)
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ ih => exact ih.inv

variable (r : Result.Reading a.chart H)

theorem lower_neq (hb : r.sign.bit (r.take a.other)=false)
    (hz : r.sign.bit (r.take a.mark)=true) :
    read (π a.exchange ∘ bottom a.t) X ≠ π a.exchange a.mark := by
  rw [read_q]
  intro h
  have e := Signal.descends r a.pother a.pmark h
  rw [hb,hz] at e; contradiction

theorem nonzero (hz : r.sign.bit (r.take a.mark)=true) : π a.exchange a.mark ≠ 1 := by
  intro e
  have h := Signal.killed r (Normal.get e)
  rw [hz] at h; contradiction

theorem upperRail (hz : π a.exchange a.mark ≠ 1) :
    Rail (quotientAct a.chart.pos a.chart.pure_loop) (π a.chart.loop ∘ a.raw)
      (π a.chart.loop ∘ top a.t) (π a.chart.loop a.mark) 0 := by
  refine ⟨by decide,a.raw_action,fun i l h => mem_q _ (a.liftedTop i l h),
    grid_q _ a.topSq,?_,mem_q _ a.mark_both.1,a.pmark,hz⟩
  unfold known
  exact (read_q a.chart.loop (top a.t) X).trans ((congrArg (π a.chart.loop) a.top_exchange).trans (kill a.chart.loop))

theorem basicBands (hb : read (π a.exchange ∘ bottom a.t) X ≠ π a.exchange a.mark)
    (hz : π a.exchange a.mark ≠ 1) :
    Patch (quotientAct a.chart.pos a.chart.pure_loop) (π a.chart.loop ∘ a.raw)
      (π a.chart.loop ∘ top a.t) (π a.chart.loop ∘ bottom a.t) (π a.chart.loop a.mark) := by
  refine ⟨a.upperRail hz, grid_q _ a.bottomSq, fun i l h => mem_q _ (a.liftedBottom i l h),
    mem_q _ a.mark_both.2,?_,?_,hb,?_,a.onto⟩
  · rw [read_q]; exact mem_q _ a.other_in_top
  · rw [read_q]; exact a.pother
  · intro i j lo hi low high
    exact congrArg (π a.chart.loop) (a.distant i j lo hi low high)

theorem bands (hb : r.sign.bit (r.take a.other)=false) (hz : r.sign.bit (r.take a.mark)=true) :
    Patch (quotientAct a.chart.pos a.chart.pure_loop) (π a.chart.loop ∘ a.raw)
      (π a.chart.loop ∘ top a.t) (π a.chart.loop ∘ bottom a.t) (π a.chart.loop a.mark) := by
  exact a.basicBands (a.lower_neq r hb hz) (a.nonzero r hz)

theorem exact_result (hb : r.sign.bit (r.take a.other)=false)
    (hz : r.sign.bit (r.take a.mark)=true) (w : Result.Pair → Int) (c : Bool) :
    ∃ x, (r.wind x=w ∧ r.sign.bit x=c) ∧ ∀ y, r.wind y=w → r.sign.bit y=c → y=x :=
  r.exact_thirteen (a.bands r hb hz) a.pmark hz w c

#print axioms exact_result
end Input
end FourByFour.Full
end FileFullRank

/- Original file BoardThirteen.lean -/
section FileBoardThirteen
/- The full thirteen-tile rank conditions. The only cell laws used here
   are squares formed by two physical disjoint descents. -/
namespace FourByFour.Full
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G]

def rankAt (m i : Nat) := 1 + (snake.takeWhile (· != i)).countP m.testBit
def id13 (m i : Nat) :=
  let p := rankAt m i
  let q := rankAt (slide m i) (i+4)
  if p=q then 0 else 1+positions.idxOf (p,q)

def arc13 (m i : Nat) : Bool := vertical m i && id13 m i ≤ 37
def live (m i j : Nat) :=
  m<65536 && snake.countP m.testBit == 13 && i != j && i+4 != j && j+4 != i &&
  arc13 m i && arc13 m j && arc13 (slide m i) j && arc13 (slide m j) i &&
  Book.book13.licenses (id13 m i,id13 (slide m i) j,id13 m j,id13 (slide m j) i)
def check13 (m i j a b c d : Nat) := live m i j &&
  id13 m i == a && id13 (slide m i) j == b && id13 m j == c && id13 (slide m j) i == d

def Squares (t : Nat → G) := ∀ m i j, live m i j=true →
  entry t (id13 m i)*entry t (id13 (slide m i) j) =
  entry t (id13 m j)*entry t (id13 (slide m j) i)

theorem Squares.atBoard {t : Nat → G} (h : Squares t) (m i j a b c d : Nat)
    (r : check13 m i j a b c d = true) :
    entry t a*entry t b=entry t c*entry t d := by
  simp only [check13,Bool.and_eq_true,beq_iff_eq] at r
  obtain ⟨⟨⟨⟨q,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := r
  exact h m i j q

theorem Squares.bridge {t : Nat → G} (h : Squares t) : t 11*t 15=t 19*t 10 :=
  h.atBoard 30655 2 7 11 15 19 10 (by decide +kernel)

theorem Squares.remote {t : Nat → G} (h : Squares t) :
    ∀ i∈([3,7,8,10,11] : Names), ∀ j∈([27,28,30] : Names), Comm (t i) (t j) := by
  intro i hi j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · exact h.atBoard 61406 1 8 3 27 27 3 (by decide +kernel)
  · exact h.atBoard 57310 1 9 3 28 28 3 (by decide +kernel)
  · exact h.atBoard 49118 1 10 3 30 30 3 (by decide +kernel)
  · exact h.atBoard 61373 2 8 7 27 27 7 (by decide +kernel)
  · exact h.atBoard 57277 2 9 7 28 28 7 (by decide +kernel)
  · exact h.atBoard 49085 2 10 7 30 30 7 (by decide +kernel)
  · exact h.atBoard 61279 1 8 8 27 27 8 (by decide +kernel)
  · exact h.atBoard 57183 1 9 8 28 28 8 (by decide +kernel)
  · exact h.atBoard 48991 1 10 8 30 30 8 (by decide +kernel)
  · exact h.atBoard 61247 2 8 10 27 27 10 (by decide +kernel)
  · exact h.atBoard 57151 2 9 10 28 28 10 (by decide +kernel)
  · exact h.atBoard 48959 2 10 10 30 30 10 (by decide +kernel)
  · exact h.atBoard 61343 2 8 11 27 27 11 (by decide +kernel)
  · exact h.atBoard 57247 2 9 11 28 28 11 (by decide +kernel)
  · exact h.atBoard 49055 2 10 11 30 30 11 (by decide +kernel)

def words13 (m i j : Nat) : W :=
  [↑(id13 m i),↑(id13 (slide m i) j),-(↑(id13 (slide m j) i) : Int),
     -(↑(id13 m j) : Int)].filter (· != 0)

theorem elide (t : Nat → G) (w : W) :
    read t (w.filter (· != 0))=read t w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a=0
    · subst a; simp only [List.filter_cons, bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
      rw [Words.read,show letter t 0 = 1 from rfl,left]
    · have ht : (a != 0) = true := bne_iff_ne.mpr h
      rw [List.filter_cons,ite_eq_left ht,Words.read,Words.read,ih]

theorem el (t : Nat → G) (i : Nat) : letter t i=entry t i := by
  unfold letter entry
  simp only [Int.natAbs_natCast]
  split <;> repeat' first | split | rfl | omega

theorem Squares.word {t : Nat → G} (h : Squares t) {m i j : Nat} (q : live m i j = true) :
    known t (words13 m i j) := by
  unfold known words13
  rw [elide]
  simp only [Words.read,letter_neg,el,right]
  rw [← assoc,h m i j q,← rev,rinv]

def refLetter (L : Names) (i : Int) : Int :=
  if i=0 then 0 else if i<0 then -(L[i.natAbs-1]?.getD 0 : Int)
                          else (↑(L[i.natAbs-1]?.getD 0) : Int)
def tableOK (L : Names) (w : W) := w.all fun i => decide (0<L[i.natAbs-1]?.getD 0)

def pulled (L : Names) (t : Nat → G) (i : Nat) := t (L[i-1]?.getD 0)

theorem read_rank_map (t : Nat → G) (L : Names) (w : W) (h : tableOK L w=true) :
    read (pulled L t) w=read t (w.map (refLetter L)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [tableOK,List.all_cons,Bool.and_eq_true] at h
    have hp := of_decide_eq_true h.1
    have he : letter (pulled L t) i = letter t (refLetter L i) := by
      unfold refLetter
      split
      · rename_i e; subst i; rfl
      · rename_i hne
        have hc : entry t (L[i.natAbs-1]?.getD 0) = pulled L t i.natAbs :=
          ite_eq_right (Nat.ne_of_gt hp)
        split
        · rename_i hn; rw [letter_neg,el,hc];unfold letter;rw [ite_eq_right hne,ite_eq_left hn]
        · rename_i hn; rw [el,hc]; unfold letter;rw [ite_eq_right hne,ite_eq_right hn]
    rw [List.map_cons,Words.read,Words.read,he,ih h.2]

def transfer (L : Names) (M : Nat → Nat) (I : Nat → Nat) (d : Nat × Nat × Nat) :=
  let (m,i,j) := d
  live (M m) (I i) (I j) && tableOK L (Nine.square m i j) &&
  ((Nine.square m i j).map (refLetter L) == words13 (M m) (I i) (I j))

theorem embed {t : Nat → G} (h : Squares t) (L : Names) (M I : Nat → Nat)
    (check : Nine.tests.all (transfer L M I) = true) : Nine.gridLaw (pulled L t) := by
  intro m i j ht _
  have v := List.all_eq_true.mp check _ ht
  simp only [transfer,Bool.and_eq_true,beq_iff_eq] at v
  unfold known
  rw [read_rank_map _ L _ v.1.2,v.2]; exact h.word v.1.1

def mirror (i : Nat) := 4+(i^^^3)
def lowMask (m : Nat) :=
  (List.range 12).foldl (fun s i => if m.testBit i then s+2^(mirror i) else s) 15

set_option maxHeartbeats 800000
theorem Squares.topSq {t : Nat → G} (h : Squares t) : Nine.gridLaw (top t) :=
  embed h topLetters (·+61440) id (by decide +kernel)
theorem Squares.bottomSq {t : Nat → G} (h : Squares t) : Nine.gridLaw (bottom t) :=
  embed h bottomLetters lowMask mirror (by decide +kernel)

end FourByFour.Full
end FileBoardThirteen
