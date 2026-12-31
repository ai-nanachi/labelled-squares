import AllShapes
import LowerData

/- BoardAction.lean -/
section FileBoardAction
/- A Euclidean symmetry of the four by four board acts on the
   square space. It fixes the integral element of order two because
   this is the only nonzero element annihilated by doubling. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Motion LabelledSquare.Reading LabelledSquare.Classification
open FourByFour.Compression
variable {n : Nat} {o : Origin 13} {s t : FourByFour.Board} {w : Script}
variable (g : Bool)

theorem site_inj : Function.Injective (isoSite g) :=
  (show Function.LeftInverse (isoSite g) (isoSite g) from invSite g).injective

theorem edge_image {i j : Nat} (a : adjacent i j=true) :
    adjacent (isoSite g i) (isoSite g j)=true := by
  have u := Spin.adj_data a
  have t := List.all_eq_true.mp (List.all_eq_true.mp (gridAction g) i
    (List.mem_range.mpr u.1)) j (List.mem_range.mpr u.2.1)
  simpa [a] using t

theorem moving {m : Move} (i : Nat) :
    jump (remap (isoSite g) m) (isoSite g i)=isoSite g (jump m i) := by
  simp only [remap,jump,beq_iff_eq,(site_inj g).eq_iff]
  split <;> rfl

theorem transport_run (e : play s w=some t) :
    play (s.map (isoSite g)) (ren (isoSite g) w) = some (t.map (isoSite g)) := by
  induction w generalizing s with
  | nil =>
    have h : s=t := Option.some.inj e
    subst t;rfl
  | cons m w ih =>
    obtain ⟨ad,a,b,v⟩ := Spin.play_cons e
    have x : isoSite g m.1 ∈ s.map (isoSite g) := List.mem_map_of_mem a
    have y : isoSite g m.2 ∉ s.map (isoSite g) :=
      fun z => b ((List.mem_map_of_injective (site_inj g)).mp z)
    change play _ (remap (isoSite g) m::ren (isoSite g) w)=_
    rw [play,ite_eq_left]
    · have d : (s.map (isoSite g)).map (jump (remap (isoSite g) m))=
          (s.map (jump m)).map (isoSite g) := by
        rw [List.map_map,List.map_map];exact List.map_congr_left (fun i _ => moving g i)
      rw [d];exact ih v
    · simp [remap,edge_image g ad,x,y]

def changeBoard (b : Origin n) : Origin n :=
  ⟨b.home.map (isoSite g),
    ⟨b.good.different.map (site_inj g),by
      intro _ h;obtain ⟨i,j,rfl⟩ := List.mem_map.mp h
      exact site16 g (b.good.on _ j)⟩,by rw [List.length_map,b.size]⟩

theorem gaps_image (b : Origin n) :
    gaps (changeBoard g b).home=isoSet g (gaps b.home) := by
  apply List.filter_congr
  intro i hi
  have u : i∈b.home.map (isoSite g) ↔ isoSite g i∈b.home := by
    constructor
    · intro q;obtain ⟨x,j,rfl⟩ := List.mem_map.mp q
      rwa [invSite]
    · intro a;exact List.mem_map.mpr ⟨_,a,invSite g i⟩
  apply Bool.eq_iff_iff.mpr
  simp [changeBoard,gaps,u,site16 g (List.mem_range.mp hi)]

theorem seats_image (b : Origin n) : seats (changeBoard g b).home (changeBoard g b).size =
    isoSite g ∘ seats b.home b.size := by
  apply seats_eq
  rw [← List.map_ofFn,seats_list];rfl

def onPoint (p : Point) (d : Fin 2) : ℝ :=
  if g then if d=0 then 3-p 0 else p 1 else if d=0 then p 1 else p 0

theorem invol_p (p : Point) : onPoint g (onPoint g p)=p := by
  funext i
  fin_cases i <;> cases g <;> simp [onPoint]

theorem image_tiles {p : LabelledSquare.Board n} (a : Tiles p) :
    Tiles (onPoint g ∘ p) := by
  obtain ⟨fits,sep⟩ := (actual _).mp a
  apply (actual _).mpr
  constructor
  · intro i d
    have f := fits i 0;have f' := fits i 1
    cases g <;> fin_cases d <;> simp [onPoint] <;> constructor <;> linarith
  · intro i j ne
    obtain ⟨k,t⟩ := sep i j ne
    cases g
    · fin_cases k
      · exact ⟨1,by simpa [onPoint] using t⟩
      · exact ⟨0,by simpa [onPoint] using t⟩
    · refine ⟨k,?_⟩
      fin_cases k <;> simp [onPoint] at t ⊢
      · rcases t with t|t
        · right;linarith
        · left;linarith
      · exact t

def onSquares (n : Nat) : TopCat.of (Squares n) ⟶ TopCat.of (Squares n) :=
  TopCat.ofHom ⟨fun p => ⟨onPoint g ∘ p.val,image_tiles g p.property⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    apply continuous_pi; intro d
    have f : Continuous (fun p : Squares n => p.val) := continuous_subtypeVal
    have f0 := continuous_pi_iff.mp (continuous_pi_iff.mp f i) 0
    have f1 := continuous_pi_iff.mp (continuous_pi_iff.mp f i) 1
    cases g <;> fin_cases d <;> simp [onPoint] <;> first | exact f0 | exact f1 | exact continuous_const.sub f0⟩

theorem invol_s (n : Nat) : onSquares g n ≫ onSquares g n=𝟙 _ := by
  ext x i d
  exact congrFun (invol_p g (x.val i)) d

theorem unique_double (x : SquareH 13) (h : x+x=0) (k : x≠0) :
    x=obstruction (1:ℤ) := by
  apply ((exact_thirteen.2.2.2 x).mp ?_).resolve_left k
  change centreH 13 x=0
  let b := Shortest.start13
  have t := congrArg (read13 b) (congrArg (centreH 13) h)
  rw [map_add,map_zero,map_add,map_zero] at t
  apply inject13 b
  rw [map_zero]
  funext j
  have u := congrFun t j
  simp only [Pi.add_apply,Pi.zero_apply] at u ⊢
  omega

theorem fixes :
    (integral 1).map (onSquares g 13) (obstruction (1:ℤ))=obstruction (1:ℤ) := by
  let f := (integral 1).map (onSquares g 13)
  have hf : f ≫ f=𝟙 _ := by unfold f;rw [←Functor.map_comp,invol_s,(integral 1).map_id]
  apply unique_double
  · change f.hom _+f.hom _=0
    rw [←map_add,exact_thirteen.2.2.1,map_zero]
  · intro z
    apply exact_thirteen.2.1
    have j := congrArg (fun v : SquareH 13 ⟶ SquareH 13 => v (obstruction (1:ℤ))) hf.symm
    refine j.trans ?_
    change f.hom (f.hom (obstruction (1:ℤ)))=0
    change f.hom (obstruction (1:ℤ))=0 at z
    rw [z,map_zero]

#print axioms fixes
end FourByFour.Schedule
end
end FileBoardAction

/- SpatialWords.lean -/
section FileSpatialWords
/- Transport of a particular slide representative under a reflection.
   The equality is proved for the two continuously parametrized loops. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Motion LabelledSquare.Reading LabelledSquare.Classification
open FourByFour.Compression
variable {n : Nat} {o : Origin 13} {s t : FourByFour.Board} {w : Script}
variable (g : Bool)

theorem iso_digit {x : Nat} (h : x<16) :
    (digit (isoSite true x) 0 : ℝ) = 3-digit x 0 ∧
    digit (isoSite true x) 1 = digit x 1 ∧
    digit (isoSite false x) 0 = digit x 1 ∧
    digit (isoSite false x) 1 = digit x 0 := by
  have u : (List.range 16).all (fun y =>
      digit (isoSite true y) 0 + digit y 0 == 3 &&
      digit (isoSite true y) 1 == digit y 1 &&
      digit (isoSite false y) 0 == digit y 1 &&
      digit (isoSite false y) 1 == digit y 0)=true := by decide +kernel
  have v := List.all_eq_true.mp u x (List.mem_range.mpr h)
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨?_,v.1.1.2,v.1.2,v.2⟩
  rw [eq_sub_iff_add_eq]
  exact_mod_cast v.1.1.1

theorem isoPoint {x : Nat} (h : x<16) (d : Fin 2) :
    onPoint g (fun j => digit x j) d = digit (isoSite g x) d := by
  have v := iso_digit h
  cases g <;> fin_cases d <;> simp only [onPoint] <;>
    first | exact v.1.symm | exact (congrArg Nat.cast v.2.1).symm |
      exact (congrArg Nat.cast v.2.2.1).symm | exact (congrArg Nat.cast v.2.2.2).symm

theorem isoSegment {x y : Nat} (h : x<16) (h' : y<16) (d : Fin 2) (r : I) :
    onPoint g (fun j => between (digit x j) (digit y j) r) d =
      between (digit (isoSite g x) d) (digit (isoSite g y) d) r := by
  unfold between
  rw [←isoPoint g h,←isoPoint g h']
  cases g <;> fin_cases d <;> simp [onPoint]
  ring

theorem isoStraight {p q : Sites n} (h : ∀ i, p i<16) (k : ∀ i, q i<16) (r : I) :
    onPoint g ∘ straight p q r = straight (isoSite g ∘ p) (isoSite g ∘ q) r := by
  funext i j
  exact isoSegment g (h i) (k i) j r

theorem isoPath {p : Sites n} (h : ∀ i, p i<16) (z : Spin.Legal w) (r : I) :
    onPoint g ∘ motion p w r = motion (isoSite g ∘ p) (ren (isoSite g) w) r := by
  induction w generalizing p r with
  | nil =>
    funext i j
    exact isoPoint g (h i) j
  | cons m w ih =>
    have f : after (isoSite g ∘ p) (remap (isoSite g) m) = isoSite g ∘ after p m :=
      funext (fun i => moving g (p i))
    have a : ∀ i, after p m i<16 := by
      intro i
      simp only [after,jump]
      split
      · exact (Spin.adj_data (z m (List.mem_cons_self ..))).2.1
      · exact h i
    unfold ren
    rw [List.map_cons]
    change onPoint g ∘ ((straight p (after p m)).trans (motion (after p m) w)) r =
      ((straight (isoSite g ∘ p) (after (isoSite g ∘ p) (remap (isoSite g) m))).trans
       (motion (after (isoSite g ∘ p) (remap (isoSite g) m)) (ren (isoSite g) w))) r
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rw [f];exact isoStraight g h a _
    · rw [f];exact ih a z.tail _

theorem image_closed (b : Origin n) (e : play b.home w=some b.home) :
    play (changeBoard g b).home (ren (isoSite g) w)=some (changeBoard g b).home :=
  transport_run g e

theorem mapped_class (b : Origin n) (e : play b.home w=some b.home) :
    liftClass b e ≫ (integral 1).map (onSquares g n) =
      liftClass (changeBoard g b) (image_closed g b e) := by
  let c := gridLoop (onBoard b.good b.size) e
  let k := changeBoard g b
  let d := gridLoop (onBoard k.good k.size) (image_closed g b e)
  have z : (intoSquares n ≫ onSquares g n).hom.comp c.toContinuousMap =
      (intoSquares n).hom.comp d.toContinuousMap := by
    apply ContinuousMap.ext
    intro r
    apply Subtype.ext
    change onPoint g ∘ motion (seats b.home b.size) w r =
      motion (seats k.home k.size) (ren (isoSite g) w) r
    rw [show seats k.home k.size=isoSite g ∘ seats b.home b.size from seats_image g b]
    exact isoPath g (onBoard b.good b.size).bound (Spin.play_legal e) _
  rw [liftClass,liftClass,Category.assoc,← Functor.map_comp]
  have u := Singular.push_loop (X:=TopCat.of (DF n)) c.toContinuousMap
    (c.source.trans c.target.symm) (intoSquares n ≫ onSquares g n)
  have v := Singular.push_loop (X:=TopCat.of (DF n)) d.toContinuousMap
    (d.source.trans d.target.symm) (intoSquares n)
  refine u.trans (Eq.trans ?_ v.symm)
  apply (cancel_mono ((Singular.K (TopCat.of (Squares n))).homologyι 1)).mp
  rw [Singular.loop_rep,Singular.loop_rep,z]

theorem isometric (x : Hits o n) : Hits (changeBoard g o) n := by
  obtain ⟨p,e,l,h⟩ := x
  refine ⟨_,image_closed g o e,by simpa [ren] using l,?_⟩
  rw [← mapped_class]
  change (integral 1).map (onSquares g 13) (liftClass o e (1:ℤ))=_
  rw [h];exact fixes g

theorem compositions (op : List Bool) (h : Hits o n) :
    ∃ b : Origin 13, gaps b.home=applyKeys op (gaps o.home) ∧ Hits b n := by
  induction op generalizing o with
  | nil => exact ⟨o,rfl,h⟩
  | cons x q ih =>
    obtain ⟨b,e,g₀⟩ := ih (isometric x h)
    rw [gaps_image] at e
    exact ⟨b,e,g₀⟩

#print axioms mapped_class
#print axioms isometric
end FourByFour.Schedule
end
end FileSpatialWords

/- NineRoots.lean -/
section FileNineRoots
/- Reduce the universal sharpness assertion to nine named triples.
   This module separately proves both implications of the reduction.
   It does not assume the unresolved nine inequalities as facts. -/

namespace FourByFour.Schedule
open FourByFour.Compression
variable {v : Board} {p : Script} {s : List Bool} {n : Nat}

def Lower (v : Board) (k : Nat) : Prop :=
  ∀ o : Origin 13, gaps o.home=v → ∀ n, Hits o n → k≤n

def Nine : Prop := ∀ j∈summits, Lower j (proposal j)

theorem ascend (a : succeeds (v,p,s)=true) (h : Nine) : Lower v (proposal v) := by
  intro o e n hn
  cases p₀ : play v (p.map Prod.swap) with
  | none => simp [succeeds,p₀] at a
  | some u =>
    simp only [succeeds,p₀,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at a
    subst v
    obtain ⟨b,go,f⟩ := travel (dual_start o) p₀
    have x : Hits b (n+2*(undo p).length) := detour (undo_play go) hn
    obtain ⟨c,hc,y⟩ := compositions s x
    rw [f] at hc
    have r := h _ a.1 c hc _ y
    simp only [undo,List.length_map,List.length_reverse] at r
    have t := a.2.trans r
    omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem climb_census : climbs.map Prod.fst=triples := by decide +kernel

theorem sharp_of_nine (z : Nine) (o : Origin 13) :
    IsLeast {n : Nat | Hits o n} (proposal (gaps o.home)) := by
  refine ⟨(all_boards o).1,?_⟩
  have t : gaps o.home∈climbs.map Prod.fst := climb_census.symm ▸ holes_count o
  obtain ⟨⟨v,p,s⟩,k,r⟩ := List.mem_map.mp t
  change v=gaps o.home at r
  subst v
  exact fun _ y => ascend (List.all_eq_true.mp all_climbs _ k) z o rfl _ y

theorem nine_iff : Nine ↔ ∀ o : Origin 13,
    IsLeast {n : Nat | Hits o n} (proposal (gaps o.home)) := by
  refine ⟨sharp_of_nine,?_⟩
  intro z j _ o h n u
  rw [←h]
  exact (z o).2 u

theorem which_nine : Nine ↔
    Lower [0,1,2] 12 ∧ Lower [0,1,3] 12 ∧ Lower [0,1,4] 12 ∧
    Lower [0,1,15] 16 ∧ Lower [0,2,5] 12 ∧ Lower [0,2,6] 12 ∧
    Lower [0,3,12] 18 ∧ Lower [0,5,15] 16 ∧ Lower [0,6,15] 16 := by
  simp only [Nine,summits,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  rfl

theorem test_one_order {k : Nat} (o : Origin 13) (x : gaps o.home=v)
    (h : ∀ m, Hits o m → k≤m) : Lower v k := by
  intro b hb n hn
  exact h _ (hits_transfer (perm_gaps b o (hb.trans x.symm)) hn)

#print axioms which_nine
#print axioms nine_iff
end FourByFour.Schedule
end FileNineRoots

/- LabelFields.lean -/
section FileLabelFields
/- Matching the packed search to motion with fixed labels. -/

namespace FourByFour.Fence
open Schedule Compression
variable {o : Origin 13} {s t u v : Board} {seed h i j k b : Nat} {p q w : Script}

theorem begin_at (g : gaps s=v) (a : initOK v seed h=true) :
    Encoded s s [] seed seed h := by
  subst v
  have mem {j} (hj : j<16) : (gaps s).contains j=true ↔ j∉s := by
    simp [gaps,hj]
  refine ⟨?_,?_,fun _ _ _ _ => rfl⟩
  · intro j hj
    have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a _ (List.mem_range.mpr hj))).1
    rw [eq_of_beq t];exact mem hj
  · intro j hj e k hk
    have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a _ (List.mem_range.mpr hj))).2
    have m := (mem hj).mpr e
    rw [m,Bool.not_true,Bool.false_or,beq_iff_eq] at t
    have d := congrArg (fun y : Nat => y.testBit k) t
    change (((seed >>> (4*j)) &&& 15)).testBit k=(0:Nat).testBit k at d
    rw [Nat.testBit_and,Nat.testBit_shiftRight,show (15:Nat)=2^4-1 by rfl,
        Nat.testBit_two_pow_sub_one,decide_eq_true hk,Bool.and_true,Nat.zero_testBit] at d
    exact d

theorem next_tags {m : Move} (e : play s p=some t) (a : Encoded s t p seed b h)
    (adm : adjacent m.1 m.2=true) (t₀ : m.1∈t) (f₀ : m.2∉t) :
    Encoded s (t.map (jump m)) (p++[m]) seed
      (goTiles b (index m)) (goHoles h (index m)) := by
  obtain ⟨x,y⟩ := m
  obtain ⟨_,ax,ay⟩ := index_data (m:=(x,y)) adm
  have hxy : x≠y := by intro l;exact f₀ (l ▸ t₀)
  have low := Spin.adj_data adm
  dsimp only at ax ay
  constructor
  · intro j hj
    rw [goHoles,Nat.testBit_xor,Nat.testBit_xor,oneBit,oneBit,ax,ay,after_iff t₀]
    by_cases u : x=j
    · subst j
      have v : h.testBit x=false := Bool.eq_false_iff.mpr (fun c => (a.holes _ hj).mp c t₀)
      simp [v,hxy,hxy.symm]
    by_cases v : y=j
    · subst j
      have r := (a.holes _ hj).mpr f₀
      simp [u,r,hxy.symm]
    simp [u,v,Ne.symm u,Ne.symm v,a.holes _ hj]
  · intro j hj off k hk
    rw [after_iff t₀,not_or] at off
    rw [update_bit _ _ _ hk,ax,ay]
    by_cases g : j=x
    · subst j;simp [hxy]
    have n : j∉t := fun v => off.2 ⟨g,v⟩
    simp [off.1,g,a.empty _ hj n k hk]
  · intro i hi k hk
    have m := trace_mem e hi
    have c : trace i p≠y := fun t' => f₀ (t' ▸ m)
    rw [trace_app]
    change bit _ (jump (x,y) (trace i p)) k=_
    rw [update_bit _ _ _ hk,ax,ay]
    have v := a.labels i hi k hk
    by_cases g : trace i p=x
    · rw [g] at v
      simp [jump,g,hxy.symm,a.empty y low.2.1 f₀ k hk,v]
    simp [jump,g,c,v]

theorem end_code {b' h' : Nat} (a : Encoded s t p seed b h) (a' : Encoded s t q seed b' h')
    (e : play s p=some t) (f : play s q=some t) : b%2^64=b'%2^64 := by
  apply joint_digits
  intro j hj k hk
  by_cases u : j∈t
  · have r := Spin.play_map e
    have g := List.map_eq_map_iff.mp (r.trans (Spin.play_map f).symm)
    rw [←r] at u
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
    exact (a.labels i hi k hk).trans (by rw [g i hi];exact (a'.labels i hi k hk).symm)
  · rw [a.empty j hj u k hk,a'.empty j hj u k hk]

variable {F : Nat → Nat → Script → Bool}

theorem complete (e : play s p=some t) (f : play t q=some u)
    (m : Encoded s t p seed b h) (hz : q.length≤k)
    (a : admissible (p++q)) {d : Nat} (d0 : opening p.reverse d)
    (test : search F k b h d p.reverse=true) :
    ∃ B H, Encoded s u (p++q) seed B H ∧ F (k-q.length) B (p++q).reverse=true := by
  induction q generalizing p k t b h d with
  | nil =>
    have w : t=u := Option.some.inj f
    subst u
    rw [List.append_nil,List.length_nil,Nat.sub_zero]
    refine ⟨b,h,m,?_⟩
    cases k with
    | zero => exact test
    | succ k => exact (Bool.and_eq_true_iff.mp test).1
  | cons x q ih =>
    cases k with
    | zero => simp at hz
    | succ k =>
      have rr := Spin.play_cons f
      obtain ⟨ad,y,z,g⟩ := rr
      have j : step (index x)=x := recovers ad
      have b₁ := Spin.adj_data ad
      have h₁ : h.testBit x.1=false :=
        Bool.eq_false_iff.mpr (fun i => (m.holes _ b₁.1).mp i y)
      have want := step_included (m:=x) ad h₁ ((m.holes _ b₁.2.1).mpr z)
      have use := d0 _ (index_data ad).1 (by rw [j];exact a p x q rfl)
      rw [search,Bool.and_eq_true] at test
      have y' := selected test.2 (i:=index x) (by rw [Nat.testBit_and,want,use];rfl)
      have ex : play t [x]=some (t.map (jump x)) := by rw [play,ite_eq_left];rfl;simp [ad,y,z]
      have eq := (Spin.play_append e _).trans ex
      have clean := update_open d0 (index_data ad).1
      rw [j] at y' clean
      rw [show x::p.reverse=(p++[x]).reverse by simp] at y' clean
      rw [show p++x::q=(p++[x])++q by simp] at a ⊢
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih eq g (next_tags e m ad y z) (by simpa using hz) a clean y'

#print axioms complete
end FourByFour.Fence
end FileLabelFields

/- BestPath.lean -/
section FileBestPath
/- Minimization on half paths. The cost is the signed sum of the
   actual singular edges modulo boundaries. Both reordering a square
   and deleting a backtrack preserve that sum and the labelled endpoint. -/

noncomputable section
namespace FourByFour.Fence
open Schedule Compression Compression.Cells LabelledSquare.Realize LabelledSquare.Hull
variable {s t u : Board} {m a : Move} {p q l r w : Script}

def weight : Script → Nat
  | [] => 0
  | i::v => ordinal i*256^v.length+weight v

theorem wt_append (p q : Script) :
    weight (p++q)=weight p * 256^q.length+weight q := by
  induction p with
  | nil => simp [weight]
  | cons a t ih =>
    rw [List.cons_append,weight,List.length_append,Nat.pow_add,ih,weight,
      Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem wt_bound (e : Spin.Legal p) : weight p < 256^p.length := by
  induction p with
  | nil => decide
  | cons a p ih =>
    have l := Spin.adj_data (e a (List.mem_cons_self ..))
    have b : ordinal a < 256 := by unfold ordinal;omega
    rw [List.length_cons,Nat.pow_succ',weight]
    have v := Nat.mul_le_mul_right (256^p.length) b
    have k := ih e.tail
    rw [Nat.succ_mul] at v
    omega

theorem cheaper (ad : ordinal m < ordinal a) (e : Spin.Legal q)
    (len : q.length=p.length) : weight (m::q)<weight (a::p) := by
  have k := wt_bound e
  have v := Nat.mul_le_mul_right (256^q.length) ad
  rw [Nat.succ_mul] at v
  rw [weight,weight,←len];omega

def Best (s t : Board) (p : Script) :=
  ∀ q : Script, play s q=some t → count 13 s p=count 13 s q →
    p.length≤q.length ∧ (p.length=q.length → weight p≤weight q)

theorem choose_best (e : play s p=some t) :
    ∃ q, play s q=some t ∧ count 13 s p=count 13 s q ∧ Best s t q ∧ q.length≤p.length := by
  classical
  let c := count 13 s p
  let A := fun n => ∃ q : Script, play s q=some t ∧ c=count 13 s q ∧ q.length=n
  have y : ∃ n, A n := ⟨_,p,e,rfl,rfl⟩
  let n := Nat.find y
  let B := fun k => ∃ q : Script, play s q=some t ∧ c=count 13 s q ∧ q.length=n ∧ weight q=k
  have z : ∃ k, B k := by
    obtain ⟨a,g,b,r⟩ := Nat.find_spec y
    exact ⟨_,a,g,b,r,rfl⟩
  obtain ⟨q,g,k,d,f⟩ := Nat.find_spec z
  refine ⟨q,g,k,?_,d.symm ▸ Nat.find_min' y ⟨p,e,rfl,rfl⟩⟩
  intro r h a
  rw [d,f]
  exact ⟨Nat.find_min' y ⟨r,h,k.trans a,rfl⟩,
    fun u => Nat.find_min' z ⟨r,h,k.trans a,u.symm,rfl⟩⟩

theorem Best.tail (n : Best s t (l++p)) (e : play s l=some u) : Best u t p := by
  intro q h a
  have r := n (l++q) ((Spin.play_append e q).trans h) (by
    rw [count_add _ e,count_add _ e,a])
  rw [List.length_append,List.length_append,wt_append,wt_append] at r
  refine ⟨by omega,fun eq => ?_⟩
  rw [eq] at r
  exact Nat.le_of_add_le_add_left (r.2 rfl)

theorem exchange (g : Motion.Good s) (sz : s.length=13)
    (e : play s (a::m::w)=some t) (indep : apart a m=true) :
    play s (m::a::w)=some t ∧ count 13 s (a::m::w)=count 13 s (m::a::w) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨x,y⟩ := m
  obtain ⟨l,d⟩ := unstep g sz e
  obtain ⟨v,z⟩ := unstep l.valid l.size' d
  simp only [apart,Bool.and_eq_true,bne_iff_ne] at indep
  obtain ⟨⟨⟨ac,af⟩,bc⟩,bf⟩ := indep
  have q := l.reverse.survives v bc af
  rw [l.undo] at q
  have k := q.survives l ac.symm bf.symm
  have align := l.twoWays q ac
  have eq := price_square (code_valid g sz) (code_valid l.valid l.size')
    (code_valid q.valid q.size') (code_valid v.valid v.size')
    (next_play l) (next_play v) (next_play q) (by rw [align];exact next_play k)
  constructor
  · rw [runStep q,runStep k,←align,z]
  · rw [cost_cons,cost_cons,←add_assoc,eq,align,cost_cons,cost_cons,add_assoc]

theorem bubble (g : Motion.Good s) (sz : s.length=13)
    (e : play s (p++m::q)=some t) (dis : ∀ a∈p, apart a m=true) :
    play s (m::(p++q))=some t ∧ count 13 s (p++m::q)=count 13 s (m::(p++q)) := by
  induction p generalizing s with
  | nil => exact ⟨e,rfl⟩
  | cons a p ih =>
    obtain ⟨i,j⟩ := a
    obtain ⟨l,r⟩ := unstep g sz e
    obtain ⟨v,k⟩ := ih l.valid l.size' r (fun _ u => dis _ (List.mem_cons_of_mem _ u))
    obtain ⟨h,w⟩ := exchange g sz (by rw [runStep l];exact v) (dis _ (List.mem_cons_self ..))
    refine ⟨h,?_⟩
    rw [List.cons_append,cost_cons,k]
    exact (cost_cons s i j _).symm.trans w

#print axioms choose_best
#print axioms bubble
end FourByFour.Fence
end
end FileBestPath

/- CleanPaths.lean -/
section FileCleanPaths
/- A lexicographically least shortest representative in a fixed
   relative class cannot have an independent inversion or a cancellable
   reversal. This argument preserves the actual starting board. -/
namespace FourByFour.Fence
open Schedule Compression LabelledSquare.Realize
variable {s t : Board} {m a : Move} {p q l r w : Script}

theorem blocked (h : may m p=false) :
    ∃ l a u, p.reverse=l++a::u ∧ (∀ z∈u, apart z m=true) ∧
      (m=opposite a ∨ (apart a m=true ∧ ordinal m < ordinal a)) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rw [may] at h
    by_cases r : apart a m=true
    · by_cases d : ordinal m < ordinal a
      · exact ⟨p.reverse,a,[],List.reverse_cons,by simp,.inr ⟨r,d⟩⟩
      have b : may m p=false := by simpa [r,Nat.le_of_not_gt d] using h
      obtain ⟨l,z,u,q,k,g⟩ := ih b
      refine ⟨l,z,u++[a],by simp [q],?_,g⟩
      intro i hi
      rcases List.mem_append.mp hi with j|j
      · exact k _ j
      · rwa [List.mem_singleton.mp j]
    · refine ⟨p.reverse,a,[],List.reverse_cons,by simp,.inl ?_⟩
      simpa [r] using h

theorem flip {a m : Move} (h : apart a (opposite m)=true) : apart m a=true := by
  simp only [apart,opposite,Bool.and_eq_true,bne_iff_ne] at h ⊢
  exact ⟨⟨⟨h.1.1.2.symm,h.2.symm⟩,h.1.1.1.symm⟩,h.1.2.symm⟩

theorem skip_back (dis : ∀ z∈p, apart z (opposite a)=true) :
    back a (p++opposite a::q)=true := by
  induction p with
  | nil => simp [back]
  | cons m p ih =>
    have b := flip (dis m (List.mem_cons_self ..))
    have r := ih (fun z h => dis z (List.mem_cons_of_mem _ h))
    simp [back,b,r]

theorem best_normal (g : Motion.Good s) (sz : s.length=13)
    (e : play s w=some t) (a : Best s t w) : admissible w := by
  intro p m q l
  by_contra! bad
  obtain ⟨u,j,r,f,d,k⟩ := blocked (by simpa using bad : may m p.reverse=false)
  rw [List.reverse_reverse] at f
  subst w;subst p
  rw [List.append_assoc,List.cons_append] at e a
  obtain ⟨v,h,ok⟩ := splitPlay e
  have b := a.tail h
  obtain ⟨g',sz'⟩ := runEnd g sz h
  rcases k with rfl|⟨x,z⟩
  · obtain ⟨y,l',k',eq⟩ := shorten g' sz' ok (skip_back d)
    have y' := (b y l' eq).1
    rw [List.length_cons] at y'
    omega
  · have indep : ∀ i∈j::r, apart i m=true := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|j'
      · exact x
      · exact d _ j'
    obtain ⟨f,k⟩ := bubble g' sz' (p:=j::r) (m:=m) (q:=q) ok indep
    have u := (b _ f k).2 (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
    exact (cheaper (p:=r++m::q) z (Spin.play_legal f).tail
      (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])).not_ge u

#print axioms best_normal
end FourByFour.Fence
end FileCleanPaths

/- Bisect.lean -/
section FileBisect
/- Any failure of a proposed lower bound supplies two normalized
   paths of equal length to one ordered endpoint. We allow arbitrary
   label orders and remember the base point in the minimality test. -/

noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open Schedule Compression Compression.Cells
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Motion LabelledSquare.Realize LabelledSquare.Reading
variable {s t : FourByFour.Board} {p q w z l r : Script} {n : Nat} {o : Origin 13}

structure Bad (o : Origin 13) (w : Script) : Prop where
  loop : play o.home w=some o.home
  witness : liftClass o loop (1:ℤ)=obstruction (1:ℤ)

theorem Bad.hits (b : Bad o w) : Hits o w.length :=
  ⟨w,b.loop,rfl,b.witness⟩

theorem Bad.same (b : Bad o w) (e : play o.home z=some o.home)
    (k : Realize.count 13 o.home w=Realize.count 13 o.home z) : Bad o z := by
  have u : Reading.classOf o b.loop = Reading.classOf o e := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) _).trans
      (k.trans (in_chains (onBoard o.good o.size) (seats_list _ _) e).symm)
  refine ⟨e,Eq.trans ?_ b.witness⟩
  rw [liftClass,liftClass,u]

theorem undo_twice (w : Script) : undo (undo w)=w := by
  simp [undo,List.map_reverse,Function.comp_def]

theorem undo_size (w : Script) : (undo w).length=w.length := by simp [undo]

theorem undo_sum (g : FourByFour.Motion.Good s) (sz : s.length=13) (e : play s w=some t) :
    Realize.count 13 t (undo w) = -Realize.count 13 s w := by
  have route : Route 13 s t w := ⟨g,sz,_,List.Perm.refl _,e⟩
  have c : Realize.count 13 s (w++undo w)=0 :=
    (respects (defSame (Deform.roundTrip route))).trans (by simp [sum,traceLine])
  rw [count_add 13 e] at c
  exact (neg_eq_of_add_eq_zero_right c).symm

theorem halve (b : Bad o (p++undo q)) (a : play o.home p=some t) (c : play o.home q=some t)
    (h : play o.home l=some t) (k : play o.home r=some t)
    (i : Realize.count 13 o.home p=Realize.count 13 o.home l)
    (j : Realize.count 13 o.home q=Realize.count 13 o.home r) : Bad o (l++undo r) := by
  apply b.same ((Spin.play_append h _).trans (undo_play k))
  rw [count_add 13 a,count_add 13 h,undo_sum o.good o.size c,
    undo_sum o.good o.size k,i,j]

structure Tight (o : Origin 13) (p q : Script) : Prop where
  same_length : p.length=q.length
  endpoint : ∃ t, play o.home p=some t ∧ play o.home q=some t
  bad : Bad o (p++undo q)
  optimal : ∀ k, Hits o k → 2*p.length≤k
  left : admissible p
  right : admissible q

theorem bisect (b : Bad o w) (l : w.length=2*n)
    (small : ∀ k, Hits o k → 2*n ≤ k) : ∃ p q, Tight o p q ∧ p.length=n := by
  let a := w.take n
  let c := undo (w.drop n)
  have e : w=a++undo c := by simp [a,c,undo_twice]
  have la : a.length=n := by simp only [a,List.length_take];omega
  have lc : c.length=n := by rw [show c=undo (w.drop n) from rfl,undo_size,List.length_drop];omega
  have z : Bad o (a++undo c) := e ▸ b
  obtain ⟨t,x,y⟩ := splitPlay z.loop
  have k : play o.home c=some t := by simpa only [undo_twice] using undo_play y
  obtain ⟨p,u,i,v,r⟩ := choose_best x
  obtain ⟨q,h,j,m,s⟩ := choose_best k
  have good := halve z x k u h i j
  have d := small _ good.hits
  rw [List.length_append,undo_size] at d
  have lp : p.length=n := by omega
  exact ⟨p,q,⟨by omega,⟨t,u,h⟩,good,by rw [lp];exact small,
    best_normal o.good o.size u v,best_normal o.good o.size h m⟩,lp⟩

theorem obstruction_pair (x : Hits o n) :
    ∃ p q, Tight o p q ∧ 4≤p.length ∧ 2*p.length≤n := by
  classical
  have a : ∃ k, Hits o k := ⟨_,x⟩
  have m := Nat.find_spec a
  have d := lower_even m
  have v := Nat.find_min' a x
  obtain ⟨w,e,l,h⟩ := m
  obtain ⟨p,q,u,b⟩ := bisect (n:=Nat.find a / 2) (o:=o) (w:=w) ⟨e,h⟩
    (by omega) (fun _ z => by have := Nat.find_min' a z;omega)
  exact ⟨p,q,u,by omega,by omega⟩

theorem Tight.noDeletion (a : Tight o p q) {m : Move}
    (e : p++undo q=l++m::r) (z : back m r=true) : False := by
  have j : Bad o (l++m::r) := e ▸ a.bad
  obtain ⟨t,u,v⟩ := splitPlay j.loop
  obtain ⟨g,sz⟩ := runEnd o.good o.size u
  obtain ⟨w,k,h,b⟩ := shorten g sz v z
  have y : Bad o (l++w) := j.same ((Spin.play_append u w).trans k)
    (by rw [count_add _ u,count_add _ u,b])
  have r₁ := a.optimal _ y.hits
  have r₂ := congrArg List.length e
  have r₃ := a.same_length
  rw [List.length_append] at r₁
  rw [List.length_append,undo_size,List.length_append,List.length_cons] at r₂
  omega

#print axioms obstruction_pair
end FourByFour.Fence
end
end FileBisect

/- SharedEnd.lean -/
section FileSharedEnd
/- A common exposed last slide on the two halves would cancel.
   The intervening moves may come in different orders. -/

namespace FourByFour.Fence
open Compression Schedule
variable {s t : Board} {a m : Move} {p q r : Script} {o : Origin 13}

theorem extract (e : exposed m p=true) :
    ∃ u v, p=u++m::v ∧ ∀ z∈u, apart (opposite m) z=true := by
  induction p with
  | nil => contradiction
  | cons x q ih =>
    rw [exposed,back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at e
    rcases e with h|⟨a,b⟩
    · have t : x=m := h
      subst x
      exact ⟨[],q,rfl,by simp⟩
    obtain ⟨u,v,h,k⟩ := ih b
    refine ⟨x::u,v,by rw [h];rfl,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|j
    · exact a
    · exact k _ j

theorem across (d : ∀ z∈p, apart m z=true) (e : back m q=true) :
    back m (p++q)=true := by
  induction p with
  | nil => exact e
  | cons j p ih =>
    have h := ih (fun _ u => d _ (List.mem_cons_of_mem _ u))
    rw [List.cons_append,back,d _ (List.mem_cons_self ..),h]
    simp

theorem Tight.noShared (z : Tight o p q)
    (x : exposed m p.reverse=true) (y : exposed m q.reverse=true) : False := by
  obtain ⟨a,b,h,c⟩ := extract x
  obtain ⟨u,v,k,t⟩ := extract y
  have e : p++undo q = b.reverse ++ m::(a.reverse ++ (u.map Prod.swap ++
      opposite m :: v.map Prod.swap)) := by
    have f := congrArg List.reverse h
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at f
    rw [undo,k,f]
    simp only [List.append_assoc,List.singleton_append,List.map_append,List.map_cons]
    rfl
  refine z.noDeletion e (across ?_ (across ?_ ?_))
  · intro l d
    have r := c l (List.mem_reverse.mp d)
    obtain ⟨i,j⟩ := l
    exact flipApart r
  · intro i hi
    obtain ⟨j,jh,rfl⟩ := List.mem_map.mp hi
    have g := t j jh
    simp only [apart,opposite,Bool.and_eq_true] at g ⊢
    exact ⟨⟨⟨g.2,g.1.2⟩,g.1.1.2⟩,g.1.1.1⟩
  · simp [back]

theorem distinct_pair (z : Tight o p q) : p.reverse ≠ q.reverse := by
  intro h
  obtain rfl := List.reverse_injective h
  have b := z.bad
  obtain ⟨t,l,_⟩ := z.endpoint
  have flat : Bad o [] :=
    b.same rfl (by
      rw [LabelledSquare.Realize.count_add _ l,undo_sum o.good o.size l,add_neg_cancel]
      simp [LabelledSquare.Realize.count,LabelledSquare.Realize.sum,Cells.traceLine])
  have r := (lower_even flat.hits).1
  contradiction

#print axioms Tight.noShared
end FourByFour.Fence
end FileSharedEnd

/- TestSign.lean -/
section FileTestSign
/- Necessity, not only sufficiency, of the negative scalar test. -/
noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open FourByFour.Spin FourByFour.Schedule FourByFour.Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Classification
open LabelledSquare.Singular

variable {w : Script} {o : Origin 13}

theorem Bad.grid (h : Bad o w) : Reading.classOf o h.loop=Thirteen.inGrid := by
  have y : liftClass o h.loop=Statement.obstruction := by
    apply sub_eq_zero.mp
    apply Crossing.on_one
    change liftClass o h.loop (1:ℤ)-Statement.obstruction (1:ℤ)=0
    exact sub_eq_zero.mpr h.witness
  have j := inclusion_H1 13
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) y
  change liftClass o h.loop ≫ _ = Statement.obstruction ≫ _ at g
  rw [liftClass,intoSquares,Functor.map_comp,Statement.obstruction,Thirteen.inSquares,
    Category.assoc,Category.assoc,Category.assoc,←Functor.map_comp (integral 1) (toSquares 13),
    roundtrip,(integral 1).map_id,Category.comp_id,Category.comp_id] at g
  exact g

theorem Bad.fee (h : Bad o w) : Signal.fee h.loop=Signal.measure (u:=path) legal_closed := by
  let q := gridLoop (onBoard o.good o.size) h.loop
  have z : evalOne (Signal.fee h.loop)=evalOne (Signal.measure (u:=path) legal_closed) := by
    have b := evaluates (X:=DF 13) Measurement.local_rule q.toContinuousMap
        (q.source.trans q.target.symm)
    have t := evaluates (X:=DF 13) Measurement.local_rule Thirteen.tilesLoop.toContinuousMap
        (Thirteen.tilesLoop.source.trans Thirteen.tilesLoop.target.symm)
    have k := congrArg (fun a : R ⟶ HomGrid 13 =>
      a ≫ pairing (X:=DF 13) Measurement.local_rule) h.grid
    refine Eq.trans ?_ (Eq.trans (b.symm.trans (k.trans t)) ?_)
    · exact congrArg evalOne (Measurement.walk_total (onBoard o.good o.size)
        (seats_list _ _) h.loop).symm
    · exact congrArg evalOne Thirteen.value_witness
  exact (eval_one _).symm.trans ((congrArg (fun a : R ⟶ AddCommGrpCat.of Signal.Value =>
    a (1:ℤ)) z).trans (eval_one _))

theorem marker_commutes {a : Script} (p : Spin.Legal a) (y : Spin.V) :
    cube path (spin a y)=spin a (cube path y) := by
  have c : Slots (path++path++path) 4 5 6 := by
    unfold Slots;decide +kernel
  have e : Closed path := legal_closed
  have t := central ((e.append e).append e) c p y
  simp only [spin_app] at t
  exact t

theorem Bad.negative (h : Bad o w) (y : Spin.V) : cube w y 0= -y 0 := by
  have z := h.fee
  have r : Signal.Reach o.home := by
    by_contra a
    unfold Signal.fee at z
    rw [dite_eq_right a] at z
    exact Signal.detected z.symm
  rw [Signal.fee_here r r h.loop] at z
  let a := Signal.access r
  have good : Spin.Legal a := play_legal (Signal.access_ok r)
  have narrow : Spin.Legal (undo a) := play_legal (undo_play (Signal.access_ok r))
  have d := congrArg (fun t : Signal.Value => t.act (spin (undo a) y)) z
  change cube (a++w++undo a) (spin (undo a) y)=cube path (spin (undo a) y) at d
  rw [marker_commutes narrow] at d
  have u := congrArg (spin a) d
  simp only [cube,spin_app,forth good.proper] at u
  rw [show cube w y=cube path y from u]
  exact detect y

theorem Bad.not_neutral (h : Bad o w) (a : neutral w=true) : False := by
  let y : Spin.V := fun _ => Tri.p
  have r := dot_pull (w++w++w) [(0,false)] y
  rw [eq_of_beq a,spin_app,spin_app] at r
  change y 0+Tri.z=(cube w y 0)+Tri.z at r
  rw [h.negative] at r
  exact (by decide : Tri.p+Tri.z≠(-Tri.p)+Tri.z) r

#print axioms Bad.not_neutral
end FourByFour.Fence
end
end FileTestSign

/- Trim.lean -/
section FileTrim
/- Reducing a comparison cycle. The intermediate start is allowed to
   move. Each successful elementary rewrite preserves the obstruction. -/
noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open Schedule Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Realize
variable {o : Origin 13} {p q w : Script} {m : Move}

theorem delete_pair {s t : FourByFour.Board} (g : FourByFour.Motion.Good s) (sz : s.length=13)
    (e : play s (m::q)=some t) (b : Schedule.back m q=true) :
    play s (cutBack m q)=some t ∧
    Realize.count 13 s (m::q)=Realize.count 13 s (cutBack m q) := by
  induction q generalizing s with
  | nil => contradiction
  | cons a r ih =>
    rw [cutBack]
    split
    · rename_i h
      subst a
      obtain ⟨x,y⟩ := m
      obtain ⟨l,u⟩ := unstep g sz e
      obtain ⟨_,v⟩ := unstep l.valid l.size' u
      change play (go (go s x y) y x) r=some t at v
      rw [l.undo] at v
      refine ⟨v,?_⟩
      rw [opposite,cost_cons,cost_cons,l.undo,←add_assoc,
          LabelledSquare.Hull.price_cancel (code_valid g sz) (code_valid l.valid l.size')
            (next_play l),zero_add]
    · rename_i k
      rw [Schedule.back,Bool.or_eq_true,beq_iff_eq] at b
      obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp (b.resolve_left k)
      obtain ⟨h,c⟩ := exchange g sz e d
      obtain ⟨x,y⟩ := a
      obtain ⟨v,r'⟩ := unstep g sz h
      obtain ⟨j,f⟩ := ih v.valid v.size' r' z
      refine ⟨(runStep v _).trans j,?_⟩
      rw [c,cost_cons,f,cost_cons]

def Marked (w : Script) := ∃ o : Origin 13, Bad o w

theorem Marked.cut (h : Marked (p++q)) : Marked (q++p) := by
  obtain ⟨a,z⟩ := h
  obtain ⟨r,u,v⟩ := splitPlay z.loop
  obtain ⟨g,k⟩ := runEnd a.good a.size u
  let b : Origin 13 := ⟨r,g,k⟩
  have y : play b.home (q++p)=some b.home := (Spin.play_append v p).trans u
  have co : Reading.classOf b y=Reading.classOf a z.loop := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    refine (in_chains (onBoard b.good b.size) (seats_list _ _) y).trans
      (Eq.trans ?_ (in_chains (onBoard a.good a.size) (seats_list _ _) z.loop).symm)
    change Realize.count 13 r (q++p)=Realize.count 13 a.home (p++q)
    rw [Realize.count_add 13 v,Realize.count_add 13 u,add_comm]
  refine ⟨b,y,Eq.trans ?_ z.witness⟩
  rw [liftClass,liftClass,co]

theorem Bad.rev (z : Bad o w) : Bad o (undo w) := by
  have y := undo_play z.loop
  have co : Reading.classOf o y = -Reading.classOf o z.loop := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Preadditive.neg_comp]
    refine (in_chains (onBoard o.good o.size) (seats_list _ _) y).trans ?_
    exact (undo_sum o.good o.size z.loop).trans
      (congrArg Neg.neg (in_chains (onBoard o.good o.size) (seats_list _ _) z.loop).symm)
  have a : liftClass o y= -liftClass o z.loop := by
    rw [liftClass,liftClass,co,Preadditive.neg_comp]
  have d : liftClass o y (1:ℤ)= -liftClass o z.loop (1:ℤ) := by rw [a];rfl
  refine ⟨y,?_⟩
  rw [d,z.witness]
  exact neg_eq_of_add_eq_zero_right exact_thirteen.2.2.1

theorem Marked.flip (z : Marked w) (g : Bool) :
    Marked (ren (isoSite g) w) := by
  obtain ⟨a,b⟩ := z
  refine ⟨changeBoard g a,image_closed g a b.loop,?_⟩
  rw [← mapped_class]
  change (integral 1).map (onSquares g 13) (liftClass a b.loop (1:ℤ))=_
  rw [b.witness];exact fixes g

theorem Marked.roll (z : Marked w) (i : Nat) : Marked (Fence.roll w i) :=
  Marked.cut (by rw [List.take_append_drop];exact z)

theorem Marked.prune (z : Marked w) : Marked (Fence.prune w) := by
  cases w with
  | nil => exact z
  | cons m w =>
    rw [Fence.prune]
    split
    · rename_i k
      obtain ⟨a,h⟩ := z
      obtain ⟨l,r⟩ := delete_pair a.good a.size h.loop k
      exact ⟨a,h.same l r⟩
    · exact z

theorem Marked.thin (h : Marked w) (q : List Nat) : Marked (Fence.thin w q) := by
  induction q generalizing w with
  | nil => exact h
  | cons i q ih => exact ih (h.roll i).prune

theorem Marked.act (h : Marked w) (q : List Bool) : Marked (Fence.act w q) := by
  induction q generalizing w with
  | nil => exact h
  | cons i q ih => exact ih (h.flip i)

#print axioms Marked.thin
end FourByFour.Fence
end
end FileTrim

/- TicketSound.lean -/
section FileTicketSound
/- The selector does not have to be one-to-one. Every listed
   alternative at a shared entry is checked against every other one. -/
namespace FourByFour.Fence
open Schedule Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
variable {p q w : Script} {v : FourByFour.Board} {o : Origin 13}
variable {models : List Script} {b : Bucket}

theorem Bad.zero (x : Bad o w) {i j : Nat}
    (a : i∈o.home) (k : j∈o.home) (d : i≠j) : turns i j w=0 :=
  noTurn o x.loop ((exact_thirteen.2.2.2 _).mpr (.inr x.witness)) a k d

theorem Reason.valid {z : Reason} (u : gaps o.home=v) (good : models.all neutral=true)
    (a : z.test v models p q=true) (x : Bad o (loopAt p q)) : False := by
  cases z with
  | ray i j =>
    subst v
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at a
    obtain ⟨⟨⟨⟨⟨li,lj⟩,ne⟩,hi⟩,hj⟩,nz⟩ := a
    apply nz
    exact x.zero (by simpa [gaps,li] using hi) (by simpa [gaps,lj] using hj) ne
  | short l =>
    have e : Marked (loopAt p q) := ⟨o,x⟩
    obtain ⟨_,h⟩ := e.thin l
    exact (not_lt_of_ge (lower_even h.hits).1) (of_decide_eq_true a)
  | model l ops r n =>
    have e : Marked (loopAt p q) := ⟨o,x⟩
    have y : Marked (if r then undo (thin (loopAt p q) l) else thin (loopAt p q) l) := by
      split
      · obtain ⟨c,h⟩ := e.thin l; exact ⟨c,h.rev⟩
      · exact e.thin l
    obtain ⟨_,h⟩ := (y.roll n).act ops
    exact h.not_neutral (List.all_eq_true.mp good _ (List.contains_iff_mem.mp a))

theorem one_valid {reasons : List Reason}
    (u : gaps o.home=v) (good : models.all neutral=true) (ok : oneRow v models p b reasons=true)
    (k : hasWord q b=true) (x : Bad o (loopAt p q)) : False := by
  induction b generalizing reasons with
  | nil => contradiction
  | cons z b ih =>
    obtain ⟨r,_⟩ := z
    cases reasons with
    | nil => contradiction
    | cons a t =>
      rw [oneRow,Bool.and_eq_true] at ok
      change ((r==q) || hasWord q b)=true at k
      rcases Bool.or_eq_true_iff.mp k with eq|k
      · obtain rfl := eq_of_beq eq
        exact Reason.valid u good ok.1 x
      · exact ih ok.2 k

theorem opposite_loop : undo (loopAt p q)=loopAt q p := by
  simp [loopAt,undo,List.map_reverse,Function.comp_def]

theorem paired (u : gaps o.home=v) (good : models.all neutral=true) (ok : cert v models b=true)
    (a : hasWord p b=true) (c : hasWord q b=true) (d : p≠q)
    (x : Bad o (loopAt p q)) : False := by
  induction b with
  | nil => contradiction
  | cons z b ih =>
    obtain ⟨r,t⟩ := z
    rw [cert,Bool.and_eq_true] at ok
    change ((r==p) || hasWord p b)=true at a
    change ((r==q) || hasWord q b)=true at c
    rcases Bool.or_eq_true_iff.mp a with e|a
    · obtain rfl := eq_of_beq e
      exact one_valid u good ok.1 ((Bool.or_eq_true_iff.mp c).resolve_left
        (fun h => d (eq_of_beq h))) x
    rcases Bool.or_eq_true_iff.mp c with e|c
    · obtain rfl := eq_of_beq e
      exact one_valid u good ok.1 a (opposite_loop ▸ x.rev)
    · exact ih ok.2 a c

def readyPage (v : FourByFour.Board) (models : List Script) (sheet : Sheet) :=
  sheet.exceptions.all (cert v models)

theorem sheet_excludes {sheet : Sheet} {y z : Nat}
    (u : gaps o.home=v) (good : models.all neutral=true) (ok : readyPage v models sheet=true)
    (h : Tight o p q) (c : y%2^64=z%2^64)
    (a : sheet.inspect y p.reverse=true) (b : sheet.inspect z q.reverse=true) : False := by
  unfold Sheet.inspect at a b
  rw [c] at a
  dsimp only at a b
  split at a
  · rename_i t
    rw [ite_eq_left t] at b
    exact h.noShared a b
  · rename_i t
    rw [ite_eq_right t] at b
    have e : cert v models (sheet.exceptions[sheet.pick (z%2^64)-64]?.getD [])=true := by
      cases k : sheet.exceptions[sheet.pick (z%2^64)-64]? with
      | none => rfl
      | some r => exact List.all_eq_true.mp ok _ (List.mem_of_getElem? k)
    apply paired u good e a b (distinct_pair h)
    simp only [loopAt,List.reverse_reverse]
    exact h.bad

#print axioms sheet_excludes
end FourByFour.Fence
end FileTicketSound

/- FenceSound.lean -/
section FileFenceSound
/- A kernel-checkable lower bound for a whole vacancy triple. -/
namespace FourByFour.Fence
open Schedule Compression

theorem lower {v : Board} {limit seed h : Nat} {models : List Script} {pages : List Sheet}
    (outside : v∉keys) (valid : initOK v seed h=true)
    (good : models.all neutral=true)
    (ready : pages.all (readyPage v models)=true)
    (closed : search (gate limit pages) limit seed h allMask []=true) :
    Lower v (2*(limit+1)) := by
  intro o u n h₀
  by_contra! short
  obtain ⟨p,q,z,_,small⟩ := obstruction_pair h₀
  have le : p.length≤limit := by omega
  have qe := z.same_length
  have not8 := outside_ten (o:=o) (by rw [u];exact outside) z.bad.hits
  rw [List.length_append,undo_size] at not8
  have lim : 5+(limit-p.length)≤limit := by omega
  obtain ⟨t,a,b⟩ := z.endpoint
  have init := begin_at u valid
  have start : play o.home []=some o.home := rfl
  obtain ⟨x,X,l,c⟩ := complete start a init le (by simpa using z.left) all_open closed
  obtain ⟨y,Y,r,d⟩ := complete start b init (by omega) (by simpa using z.right) all_open closed
  rw [gate,ite_eq_left lim] at c
  rw [gate,←qe,ite_eq_left lim] at d
  cases eq : pages[limit-p.length]? with
  | none => rw [eq] at c;contradiction
  | some j =>
    rw [eq] at c d
    exact sheet_excludes u good (List.all_eq_true.mp ready _ (List.mem_of_getElem? eq))
      z (end_code l r a b) c d

#print axioms lower
end FourByFour.Fence
end FileFenceSound

/- FiveBounds.lean -/
section FileFiveBounds
/- Lift the small exhaustive computations to actual singular homology. -/

namespace FourByFour.Fence
open Schedule

theorem bound0 : Lower [0,1,2] 12 :=
  lower (limit:=R0.depth) (seed:=R0.seed) (h:=R0.holes) (pages:=R0.pages)
    R0.outside R0.actual models_pass R0.buckets R0.stops

theorem bound1 : Lower [0,1,3] 12 :=
  lower (limit:=R1.depth) (seed:=R1.seed) (h:=R1.holes) (pages:=R1.pages)
    R1.outside R1.actual models_pass R1.buckets R1.stops

theorem bound2 : Lower [0,1,4] 12 :=
  lower (limit:=R2.depth) (seed:=R2.seed) (h:=R2.holes) (pages:=R2.pages)
    R2.outside R2.actual models_pass R2.buckets R2.stops

theorem bound4 : Lower [0,2,5] 12 :=
  lower (limit:=R4.depth) (seed:=R4.seed) (h:=R4.holes) (pages:=R4.pages)
    R4.outside R4.actual models_pass R4.buckets R4.stops

theorem bound5 : Lower [0,2,6] 12 :=
  lower (limit:=R5.depth) (seed:=R5.seed) (h:=R5.holes) (pages:=R5.pages)
    R5.outside R5.actual models_pass R5.buckets R5.stops

#print axioms bound5
end FourByFour.Fence
end FileFiveBounds

/- AllNine.lean -/
section FileAllNine
/- Lift the small exhaustive computations to actual singular homology. -/

namespace FourByFour.Fence
open Schedule

theorem bound3 : Lower [0,1,15] 16 :=
  lower (limit:=R3.depth) (seed:=R3.seed) (h:=R3.holes) (pages:=R3.pages)
    R3.outside R3.actual models_pass R3.buckets R3.stops

theorem bound6 : Lower [0,3,12] 18 :=
  lower (limit:=R6.depth) (seed:=R6.seed) (h:=R6.holes) (pages:=R6.pages)
    R6.outside R6.actual models_pass R6.buckets R6.stops

theorem bound7 : Lower [0,5,15] 16 :=
  lower (limit:=R7.depth) (seed:=R7.seed) (h:=R7.holes) (pages:=R7.pages)
    R7.outside R7.actual models_pass R7.buckets R7.stops

theorem bound8 : Lower [0,6,15] 16 :=
  lower (limit:=R8.depth) (seed:=R8.seed) (h:=R8.holes) (pages:=R8.pages)
    R8.outside R8.actual models_pass R8.buckets R8.stops

theorem all_nine : Nine := which_nine.mpr
  ⟨bound0,bound1,bound2,bound3,bound4,bound5,bound6,bound7,bound8⟩

#print axioms all_nine
end FourByFour.Fence
end FileAllNine

/- DistanceTheorem.lean -/
section FileDistanceTheorem
/- The exact minimum at each ordered starting board. No certificates
   or search parameters appear in the statement about homology. -/

noncomputable section
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open Compression
open FourByFour

/-- The length counts unit slides by individual squares. -/
def NonzeroKernel (o : Origin 13) (k : Nat) : Prop :=
  ∃ (w : List Move) (e : play o.home w=some o.home),
    w.length=k ∧ liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem least_at (o : Origin 13) :
    IsLeast {k : Nat | NonzeroKernel o k} (proposal (gaps o.home)) := by
  have h := sharp_of_nine Fence.all_nine o
  exact ⟨hits_iff.mp h.1,fun _ p => h.2 (hits_iff.mpr p)⟩

def StartsAt (v : Board) (k : Nat) : Prop :=
  ∃ o : Origin 13, gaps o.home=v ∧ IsLeast {n | NonzeroKernel o n} k

theorem starts_iff (v : Board) (k : Nat) :
    StartsAt v k ↔ v∈triples ∧ proposal v=k := by
  constructor
  · rintro ⟨o,rfl,h⟩
    exact ⟨holes_count o,(least_at o).unique h⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨o,rfl⟩ := triple_is_real q
    exact ⟨o,rfl,least_at o⟩

def census (k : Nat) := Nat.card {v // StartsAt v k}

theorem census_eq (k : Nat) : census k=population k :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun v => starts_iff v k))

theorem distribution :
    [census 8, census 10, census 12, census 14, census 16, census 18] =
      [40,144,216,116,40,4] := by
  simp only [census_eq]
  exact bound_profile

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

theorem worst : IsLeast {upper : Nat | ∀ o : Origin 13,
    ∃ k≤upper, NonzeroKernel o k} 18 := by
  constructor
  · intro o
    exact ⟨_,(all_boards o).2,(least_at o).1⟩
  · intro r hr
    obtain ⟨o,e⟩ := triple_is_real (v:=[0,3,12]) (by decide +kernel)
    obtain ⟨k,z,t⟩ := hr o
    have a := (least_at o).2 t
    rw [e] at a
    exact le_trans a z

theorem corners_only (o : Origin 13) :
    IsLeast {k | NonzeroKernel o k} 18 ↔
      gaps o.home ∈ [[0,3,12],[0,3,15],[0,12,15],[3,12,15]] := by
  have h : triples.all (fun v => (proposal v==18) ==
      ([[0,3,12],[0,3,15],[0,12,15],[3,12,15]] : List Board).contains v)=true := by
    decide +kernel
  have c := eq_of_beq (List.all_eq_true.mp h _ (holes_count o))
  rw [← List.contains_iff_mem,←c,beq_iff_eq]
  exact ⟨fun x => (least_at o).unique x,fun e => e ▸ least_at o⟩

#print axioms least_at
#print axioms distribution
#print axioms worst
#print axioms corners_only
end FourByFour.Schedule
end
end FileDistanceTheorem

/- ClosedForm.lean -/
section FileClosedForm
/- A closed formula for the minimum. Its inputs are the labelled
   board and four interior sites. No search table or path data appear
   in the two geometric tests. -/

namespace FourByFour.Schedule
open FourByFour.Compression

def alongSide (v : Board) (a b : Nat) (w : Board) : Bool :=
  v.contains a && v.contains b && w.any v.contains

/-- Both corners of one side are vacant. The third vacancy lies between
    them or just inside, at distance one from an intervening site. -/
def shortSide (v : Board) : Bool :=
  alongSide v 0 3 [1,2,5,6] || alongSide v 0 12 [4,8,5,9] ||
  alongSide v 3 15 [7,11,6,10] || alongSide v 12 15 [13,14,9,10]

def slideNumber (v : Board) : Nat := if shortSide v then 12 else 8+2*cost v

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem side_cases : triples.all (fun v =>
    (shortSide v == exceptional.contains v) && (!shortSide v || cost v == 3))=true :=
  by decide +kernel

theorem side_info {v : Board} (m : v ∈ triples) :
    shortSide v = exceptional.contains v ∧ (shortSide v = true → cost v=3) := by
  have q := Bool.and_eq_true_iff.mp (List.all_eq_true.mp side_cases _ m)
  exact ⟨eq_of_beq q.1,fun h => by simpa [h] using q.2⟩

theorem closed_formula (o : Origin 13) :
    IsLeast {k | NonzeroKernel o k} (slideNumber (gaps o.home)) := by
  unfold slideNumber
  rw [(side_info (holes_count o)).1]
  exact least_at o

theorem side_saving (o : Origin 13) :
    slideNumber (gaps o.home) + (if shortSide (gaps o.home) then 2 else 0)
      = 8+2*cost (gaps o.home) := by
  unfold slideNumber
  split
  · rename_i h; rw [(side_info (holes_count o)).2 h]
  · rfl

#print axioms closed_formula
#print axioms side_saving
end FourByFour.Schedule
end FileClosedForm
