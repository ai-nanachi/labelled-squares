/- Each individual template admitted by the placement test is realized
   in singular homology. The certificate carries a path to its starting
   occupancy. Changing access paths only conjugates the Clifford word. -/
import KernelWord
import TestOrbit

noncomputable section
namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Realize LabelledSquare.Reading LabelledSquare.Motion
open CategoryTheory
variable {w : Script} {s : FourByFour.Board}

theorem signs (g : Spin.pull (w++w++w) [(0,false)]=[(0,true)])
    (x : Spin.V) : Spin.cube w x 0= -x 0 := by
  have h := Spin.dot_pull (w++w++w) [(0,false)] x
  rw [g,Spin.spin_app,Spin.spin_app] at h
  change (-x 0) + Spin.Tri.z = (Spin.cube w x 0) + Spin.Tri.z at h
  have iz (a : Spin.Tri) : a + Spin.Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem records_fee (r : Signal.Reach s) (e : play s w=some s)
    (g : Spin.pull (w++w++w) [(0,false)]=[(0,true)]) : Signal.fee e ≠ 0 := by
  erw [Signal.fee_here r r e]
  intro zero
  let a := Signal.access r
  let y : Spin.V := fun _ => Spin.Tri.p
  have good := (Spin.play_legal (Signal.access_ok r)).proper
  have d := congrArg (fun t : Signal.Value => t.act (Spin.spin (undo a) y)) zero
  change Spin.cube (a++w++undo a) (Spin.spin (undo a) y)=Spin.spin (undo a) y at d
  have u := congrArg (Spin.spin a) d
  have gd : Spin.Proper a := good
  simp only [Spin.cube,Spin.spin_app,Spin.forth gd] at u
  have ev := signs g y
  rw [show Spin.cube w y=y from u] at ev
  exact (by decide : Spin.Tri.p ≠ -Spin.Tri.p) ev

theorem records_nonzero (o : Origin 13) (e : play o.home w=some o.home)
    (v : Signal.fee e ≠ 0) : liftClass o e (1:ℤ) ≠ 0 := by
  have lives : Reading.classOf o e ≠ 0 := by
    let p := gridLoop (onBoard o.good o.size) e
    refine Singular.nontrivial (X:=DF 13) Measurement.local_rule p.toContinuousMap
      (p.source.trans p.target.symm) ?_
    intro z
    exact v ((Measurement.walk_total (onBoard o.good o.size) (seats_list _ _) e).symm.trans z)
  have := inclusion_H1 13
  intro h
  apply lives
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) (Crossing.on_one h)
  change liftClass o e ≫ _ = 0 ≫ _ at g
  rw [liftClass,intoSquares,Functor.map_comp,Category.assoc,Category.assoc,
    ← Functor.map_comp,roundtrip,(integral 1).map_id,Category.comp_id,Limits.zero_comp] at g
  rw [g,Limits.zero_comp]

theorem silent_zero (o : Origin 13) (e : play o.home w=some o.home)
    (h : silent o.home w=true) : centreH 13 (liftClass o e (1:ℤ))=0 := by
  apply inject13 o
  rw [map_zero]
  funext k
  have p := onBoard o.good o.size
  have d := Projection.distinct o k.lo k.lt k.hi
  refine (winding_loop o e d).trans ?_
  have u := List.all_eq_true.mp (List.all_eq_true.mp h _
    (p.mem (label o k.i k.lo (k.lt.le.trans k.hi)))) _
    (p.mem (label o k.j (k.lo.trans k.lt.le) k.hi))
  exact eq_of_beq ((Bool.or_eq_true _ _).mp u |>.resolve_left
    (fun j => p.inj.ne d (eq_of_beq j)))

/-- Cyclic reparametrization preserves the actual homology class. -/
theorem KernelWord.rot {p q : Script} (h : KernelWord (p++q)) : KernelWord (q++p) := by
  obtain ⟨len,o,z,nz,hz⟩ := h
  obtain ⟨r,u,v⟩ := splitPlay z
  obtain ⟨g,k⟩ := runEnd o.good o.size u
  let b : Origin 13 := ⟨r,g,k⟩
  have y : play b.home (q++p)=some b.home := (Spin.play_append v p).trans u
  have co : Reading.classOf b y = Reading.classOf o z := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    refine (in_chains (onBoard b.good b.size) (seats_list _ _) y).trans
      (Eq.trans ?_ (in_chains (onBoard o.good o.size) (seats_list _ _) z).symm)
    change Realize.count 13 r (q++p)=Realize.count 13 o.home (p++q)
    rw [Realize.count_add 13 v,Realize.count_add 13 u,add_comm]
  have a : liftClass b y=liftClass o z := by rw [liftClass,liftClass,co]
  refine ⟨by simpa [List.length_append,Nat.add_comm] using len,b,y,?_⟩
  rw [a];exact ⟨nz,hz⟩

/-- The reverse word represents the negative cycle. -/
theorem KernelWord.rev (h : KernelWord w) : KernelWord (undo w) := by
  obtain ⟨len,o,z,nz,hz⟩ := h
  have y := undo_play z
  have route : Route 13 o.home o.home w := ⟨o.good,o.size,_,List.Perm.refl _,z⟩
  have c : Realize.count 13 o.home (w++undo w)=0 := by
    exact (respects (Cells.defSame (Deform.roundTrip route))).trans (by simp [sum,Cells.traceLine])
  rw [Realize.count_add 13 z] at c
  have co : Reading.classOf o y = -Reading.classOf o z := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Preadditive.neg_comp]
    refine (in_chains (onBoard o.good o.size) (seats_list _ _) y).trans ?_
    exact (neg_eq_of_add_eq_zero_right c).symm.trans
      (congrArg Neg.neg (in_chains (onBoard o.good o.size) (seats_list _ _) z).symm)
  have a : liftClass o y= -liftClass o z := by rw [liftClass,liftClass,co,Preadditive.neg_comp]
  have d : liftClass o y (1:ℤ)= -liftClass o z (1:ℤ) := by rw [a];rfl
  refine ⟨by simp [undo,len],o,y,?_⟩
  rw [d,neg_ne_zero,map_neg,hz,neg_zero];exact ⟨nz,rfl⟩

theorem orbit_sound {v : Script} (h : KernelWord v) (t : w∈times v) : KernelWord w := by
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp t
  have z : KernelWord (v.drop i ++ v.take i) :=
    KernelWord.rot (by rw [List.take_append_drop];exact h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl
  · exact z
  · exact z.rev

theorem enough (proof : records.all audit=true) (h : w∈family) : KernelWord w := by
  obtain ⟨⟨v,a⟩,e,tick⟩ := List.mem_flatMap.mp h
  refine orbit_sound (v:=v) ?_ tick
  have t := List.all_eq_true.mp proof _ e
  cases ok : play start a with
  | none => simp [audit,ok] at t
  | some s =>
    simp only [audit,ok,Bool.and_eq_true,beq_iff_eq] at t
    obtain ⟨⟨⟨n,l⟩,q⟩,g⟩ := t
    obtain ⟨u,z⟩ := runEnd Shortest.start13.good Shortest.start13.size ok
    let o : Origin 13 := ⟨s,u,z⟩
    have r : Signal.Reach s := ⟨a,ok⟩
    exact ⟨n,o,l,records_nonzero o l (records_fee r l g),silent_zero o l q⟩

#print axioms enough
end FourByFour.Schedule
