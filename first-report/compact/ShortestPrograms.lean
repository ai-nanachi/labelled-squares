import Distances

/- ToCross.lean -/
section FileToCross
/- Distance from a labelled board to the set of eight-slide starts.
   The two detour savings in the final formula come from a genuine
   shorter circuit, even after optimizing the approach to a cross. -/
namespace FourByFour.Schedule

open Compression FourByFour.Motion
variable {a b c : Nat} {o r : Origin 13} {v : Board} {p : Script}

theorem hop (e : adjacent a b=true) (c : Nat) :
    street a c-1 ≤ street b c-1+1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  unfold street
  omega

theorem adjust (e : adjacent a b=true) (n : v.Nodup) (c : Nat) :
    toStar v c ≤ toStar (go v a b) c + 1 := by
  induction v with
  | nil => simp [go,toStar]
  | cons i v ih =>
    obtain ⟨out,f⟩ := List.nodup_cons.mp n
    by_cases u : i=a
    · subst i
      have k : v.map (jump (a,b))=v := by
        have z : v.map (jump (a,b))=v.map id :=
          List.map_congr_left (fun x h => stays b (a:=a) (x:=x) (fun eq => out (eq ▸ h)))
        exact z.trans (List.map_id _)
      simp only [go,List.map_cons,sw,k,toStar,List.sum_cons]
      have h := hop e c
      omega
    · have h := ih f
      simp only [go,List.map_cons,stays b u,toStar,List.sum_cons] at h ⊢
      omega

theorem holes_ok (s : Board) : Motion.Good (gaps s) :=
  ⟨List.nodup_range.filter _,fun _ h => List.mem_range.mp (List.mem_filter.mp h).1⟩

theorem row_hop (m : Legal 13 o.home a b) (c : Nat) :
    toStar (gaps o.home) c ≤ toStar (gaps (go o.home a b)) c + 1 := by
  have g := holes_ok o.home
  obtain ⟨ha,hb,_⟩ := Spin.adj_data m.edge
  have j := (dual_start o b hb).mpr m.intoHole
  have i : a∉gaps o.home := fun h => (dual_start o a ha).mp h m.fromSite
  have k : Legal (gaps o.home).length (gaps o.home) b a :=
    ⟨g,rfl,adj_back m.edge,j,i⟩
  have t := next_dual (dual_start o) j m.fromSite m.edge
  have q : (go (gaps o.home) b a).Perm (gaps (go o.home a b)) := by
    have f := holes_ok (go o.home a b)
    apply (List.perm_ext_iff_of_nodup k.valid.different f.different).mpr
    intro x
    by_cases l : x<16
    · exact (t x l).trans (dual_start ⟨_,m.valid,m.size'⟩ x l).symm
    · exact iff_of_false (fun h => l (k.valid.on _ h)) (fun h => l (f.on _ h))
  have eq : toStar (go (gaps o.home) b a) c=toStar (gaps (go o.home a b)) c :=
    (q.map _).sum_eq
  rw [←eq]
  exact adjust k.edge g.different c

theorem path_cost (e : play o.home p=some r.home) (c : Nat) :
    toStar (gaps o.home) c ≤ toStar (gaps r.home) c + p.length := by
  induction p generalizing o with
  | nil =>
    rw [show o.home=r.home from Option.some.inj e];simp
  | cons m q ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨k,t⟩ := unstep o.good o.size e
    have h := ih (o:=⟨_,k.valid,k.size'⟩) t
    have x := row_hop (o:=o) k c
    change toStar (gaps (go o.home a b)) c ≤ _ at h
    rw [List.length_cons]
    omega

/-- The length of an actual path to a board admitting a shortest
    nonzero kernel word of eight slides. -/
def Access (o : Origin 13) (k : Nat) : Prop :=
  ∃ (r : Origin 13) (p : Script), play o.home p=some r.home ∧
    p.length=k ∧ NonzeroKernel r 8

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
theorem cross_zero : keys.all (fun v =>
    [5,6,9,10].any (fun i => toStar v i == 0))=true := by decide +kernel

theorem access_lower {k : Nat} (h : Access o k) :
    cost (gaps o.home) ≤ k := by
  obtain ⟨r,p,t,rfl,u⟩ := h
  have y := hits_iff.mpr u
  by_cases e : shortSide (gaps o.home) = true
  · obtain ⟨c,m,j⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp cross_zero _ (exists_eight.mp y))
    have z := path_cost t c
    rw [eq_of_beq j,zero_add] at z
    have n : (gaps o.home)∉tips := by
      intro q
      have test : tips.all (fun v => !shortSide v)=true := by decide +kernel
      have no := List.all_eq_true.mp test _ q
      simp [e] at no
    rw [cost,ite_eq_right (fun e => n (List.contains_iff_mem.mp e))]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> omega
  · have z := (closed_formula o).2 (hits_iff.mp (detour t y))
    rw [show slideNumber (gaps o.home)=8+2*cost (gaps o.home) from ite_eq_right e] at z
    change 8 + 2*cost (gaps o.home) ≤ 8+2*p.length at z
    omega

def sidePaths : List Plan := [
  ([0,1,3],[(2,3),(6,2),(4,0)]),
  ([0,2,3],[(7,3),(1,0),(5,1)]),
  ([0,3,5],[(4,0),(2,3),(1,2)]),
  ([0,3,6],[(4,0),(2,3),(1,2)]),
  ([0,4,12],[(8,12),(9,8),(1,0)]),
  ([0,5,12],[(8,12),(4,8),(1,0)]),
  ([0,8,12],[(13,12),(1,0),(5,1)]),
  ([0,9,12],[(8,12),(4,8),(1,0)]),
  ([3,6,15],[(11,15),(7,11),(2,3)]),
  ([3,7,15],[(11,15),(10,11),(2,3)]),
  ([3,10,15],[(11,15),(7,11),(2,3)]),
  ([3,11,15],[(14,15),(2,3),(6,2)]),
  ([9,12,15],[(11,15),(10,11),(8,12)]),
  ([10,12,15],[(14,15),(13,14),(8,12)]),
  ([12,13,15],[(11,15),(10,11),(8,12)]),
  ([12,14,15],[(11,15),(8,12),(9,8)])]

def leads (x : Plan) : Bool :=
  match play x.1 (x.2.map Prod.swap) with
  | none => false
  | some u => keys.contains (vacancyList u) && x.2.length==cost x.1

theorem side_paths : sidePaths.map Prod.fst=exceptional ∧ sidePaths.all leads=true :=
  by decide +kernel

theorem menu_lengths :
    menus.all (fun x => exceptional.contains x.1 || x.2.length==cost x.1)=true :=
  by decide +kernel

theorem main_paths : menus.all (fun x => exceptional.contains x.1 || leads x)=true := by
  apply List.all_eq_true.mpr
  rintro ⟨v,p⟩ a
  have r := List.all_eq_true.mp ready _ a
  have l := List.all_eq_true.mp menu_lengths _ a
  change (exceptional.contains v || leads (v,p))=true
  by_cases h : exceptional.contains v=true
  · exact Bool.or_eq_true_iff.mpr (.inl h)
  have e : p.length=cost v :=
    eq_of_beq ((Bool.or_eq_true_iff.mp l).resolve_left h)
  have t : proposal v=8+2*p.length := by rw [proposal,ite_eq_right h,e]
  cases b : play v (p.map Prod.swap) with
  | none => simp [fits,b] at r
  | some u =>
    simp only [fits,b,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at r
    rcases r.1 with ⟨g,_⟩|⟨_,q⟩
    · simp only [leads,b,vacancyList,g,e,beq_self_eq_true,Bool.and_self,Bool.or_true]
    · omega

theorem access_upper (o : Origin 13) : Access o (cost (gaps o.home)) := by
  have path : ∃ p, leads (gaps o.home,p)=true := by
    by_cases c : gaps o.home ∈ exceptional
    · rw [←side_paths.1] at c
      obtain ⟨⟨v,p⟩,a,h⟩ := List.mem_map.mp c
      have t := List.all_eq_true.mp side_paths.2 _ a
      change v=gaps o.home at h
      exact ⟨p,h ▸ t⟩
    · have u : gaps o.home ∈ menus.map Prod.fst := plan_census.symm ▸ holes_count o
      obtain ⟨⟨v,p⟩,a,h⟩ := List.mem_map.mp u
      change v=gaps o.home at h
      subst v
      have t := List.all_eq_true.mp main_paths _ a
      exact ⟨p,(Bool.or_eq_true_iff.mp t).resolve_left
        (fun m => c (List.contains_iff_mem.mp m))⟩
  obtain ⟨p,f⟩ := path
  cases e : play (gaps o.home) (p.map Prod.swap) with
  | none => simp [leads,e] at f
  | some v =>
    simp only [leads,e,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at f
    obtain ⟨r,h,k⟩ := travel (dual_start o) e
    exact ⟨r,p,h,f.2,hits_iff.mp (exists_eight.mpr (k.symm ▸ f.1))⟩

theorem access_distance (o : Origin 13) :
    IsLeast {k | Access o k} (cost (gaps o.home)) :=
  ⟨access_upper o,fun _ q => access_lower q⟩

#print axioms access_distance
end FourByFour.Schedule
end FileToCross

/- SolverTable.lean -/
section FileSolverTable
/- A solver that depends only on the three vacancies. Here the
   complementary set is in increasing order. All pairs are tested
   with their actual starting sites as the anchor. -/

namespace FourByFour.Schedule
open LabelledSquare.Motion

def turns8 : List Plan := [
  ([1,4,5],[(6,5),(5,1),(9,5),(5,4),(1,5),(5,6),(4,5),(5,9)]),
  ([1,4,6],[(5,1),(9,5),(5,4),(1,5),(5,6),(4,5),(5,9),(6,5)]),
  ([1,4,9],[(5,1),(6,5),(5,9),(1,5),(5,4),(9,5),(5,6),(4,5)]),
  ([1,5,6],[(4,5),(5,1),(9,5),(5,6),(1,5),(5,4),(6,5),(5,9)]),
  ([1,5,9],[(4,5),(5,1),(6,5),(5,9),(1,5),(5,4),(9,5),(5,6)]),
  ([1,6,9],[(5,1),(4,5),(5,9),(1,5),(5,6),(9,5),(5,4),(6,5)]),
  ([2,5,6],[(7,6),(6,2),(10,6),(6,5),(2,6),(6,7),(5,6),(6,10)]),
  ([2,5,7],[(6,2),(10,6),(6,5),(2,6),(6,7),(5,6),(6,10),(7,6)]),
  ([2,5,10],[(6,2),(7,6),(6,10),(2,6),(6,5),(10,6),(6,7),(5,6)]),
  ([2,6,7],[(5,6),(6,2),(10,6),(6,7),(2,6),(6,5),(7,6),(6,10)]),
  ([2,6,10],[(5,6),(6,2),(7,6),(6,10),(2,6),(6,5),(10,6),(6,7)]),
  ([2,7,10],[(6,2),(5,6),(6,10),(2,6),(6,7),(10,6),(6,5),(7,6)]),
  ([4,5,6],[(1,5),(5,4),(9,5),(5,6),(4,5),(5,1),(6,5),(5,9)]),
  ([4,5,9],[(1,5),(5,4),(6,5),(5,9),(4,5),(5,1),(9,5),(5,6)]),
  ([4,6,9],[(5,4),(1,5),(5,6),(4,5),(5,9),(6,5),(5,1),(9,5)]),
  ([5,6,7],[(2,6),(6,5),(10,6),(6,7),(5,6),(6,2),(7,6),(6,10)]),
  ([5,6,9],[(1,5),(5,6),(4,5),(5,9),(6,5),(5,1),(9,5),(5,4)]),
  ([5,6,10],[(2,6),(6,5),(7,6),(6,10),(5,6),(6,2),(10,6),(6,7)]),
  ([5,7,10],[(6,5),(2,6),(6,7),(5,6),(6,10),(7,6),(6,2),(10,6)]),
  ([5,8,9],[(10,9),(9,5),(13,9),(9,8),(5,9),(9,10),(8,9),(9,13)]),
  ([5,8,10],[(9,5),(13,9),(9,8),(5,9),(9,10),(8,9),(9,13),(10,9)]),
  ([5,8,13],[(9,5),(10,9),(9,13),(5,9),(9,8),(13,9),(9,10),(8,9)]),
  ([5,9,10],[(8,9),(9,5),(13,9),(9,10),(5,9),(9,8),(10,9),(9,13)]),
  ([5,9,13],[(8,9),(9,5),(10,9),(9,13),(5,9),(9,8),(13,9),(9,10)]),
  ([5,10,13],[(9,5),(8,9),(9,13),(5,9),(9,10),(13,9),(9,8),(10,9)]),
  ([6,7,10],[(2,6),(6,7),(5,6),(6,10),(7,6),(6,2),(10,6),(6,5)]),
  ([6,9,10],[(11,10),(10,6),(14,10),(10,9),(6,10),(10,11),(9,10),(10,14)]),
  ([6,9,11],[(10,6),(14,10),(10,9),(6,10),(10,11),(9,10),(10,14),(11,10)]),
  ([6,9,14],[(10,6),(11,10),(10,14),(6,10),(10,9),(14,10),(10,11),(9,10)]),
  ([6,10,11],[(9,10),(10,6),(14,10),(10,11),(6,10),(10,9),(11,10),(10,14)]),
  ([6,10,14],[(9,10),(10,6),(11,10),(10,14),(6,10),(10,9),(14,10),(10,11)]),
  ([6,11,14],[(10,6),(9,10),(10,14),(6,10),(10,11),(14,10),(10,9),(11,10)]),
  ([8,9,10],[(5,9),(9,8),(13,9),(9,10),(8,9),(9,5),(10,9),(9,13)]),
  ([8,9,13],[(5,9),(9,8),(10,9),(9,13),(8,9),(9,5),(13,9),(9,10)]),
  ([8,10,13],[(9,8),(5,9),(9,10),(8,9),(9,13),(10,9),(9,5),(13,9)]),
  ([9,10,11],[(6,10),(10,9),(14,10),(10,11),(9,10),(10,6),(11,10),(10,14)]),
  ([9,10,13],[(5,9),(9,10),(8,9),(9,13),(10,9),(9,5),(13,9),(9,8)]),
  ([9,10,14],[(6,10),(10,9),(11,10),(10,14),(9,10),(10,6),(14,10),(10,11)]),
  ([9,11,14],[(10,9),(6,10),(10,11),(9,10),(10,14),(11,10),(10,6),(14,10)]),
  ([10,11,14],[(6,10),(10,11),(9,10),(10,14),(11,10),(10,6),(14,10),(10,9)])]

def turns12 : List Plan := routes12.map fun t => (t.1,t.2.2)
def endings : List Plan := turns8 ++ turns12

def chosen (v : Board) := endings.find? fun e => e.1==v

def touched (v : Board) (w : Script) := (gaps v).filter (w.map Prod.fst).contains

/-- Against a fixed tile the one-site coordinate bounds suffice.
    Only pairs of moving labels need an explicit choice of axis. -/
def together (v : Board) (w : Script) :=
  let u := touched v w
  u.all (fun i => limited 0 i i w && limited 1 i i w) &&
    (pairs u).all (fun t => pass digit w t.1 t.2)

def through (p : Script) (y : Plan) := p ++ y.2 ++ undo p

def output (x : Plan) : Option Script :=
  (play x.1 (x.2.map Prod.swap)).bind fun u =>
    (chosen (vacancyList u)).map fun y => through x.2 y

/-- The input is the increasing list of vacant sites. A malformed
    input returns none. -/
def solve (v : Board) : Option Script :=
  (menus.find? (fun x => x.1==v)).bind output

def aligned (x : Plan) : Bool :=
  match output x with
  | none => false
  | some w => w.length==slideNumber x.1 && together x.1 w

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
theorem every_turn : turns8.all (fun x => required x.2==x.1 && family.contains x.2)=true :=
  by decide +kernel

theorem aligned0 : menu0.all aligned=true := by decide +kernel
theorem aligned1 : menu1.all aligned=true := by decide +kernel
theorem aligned2 : menu2.all aligned=true := by decide +kernel
theorem aligned3 : menu3.all aligned=true := by decide +kernel
theorem aligned4 : menu4.all aligned=true := by decide +kernel
theorem aligned5 : menu5.all aligned=true := by decide +kernel
theorem aligned6 : menu6.all aligned=true := by decide +kernel
theorem aligned7 : menu7.all aligned=true := by decide +kernel
theorem aligned8 : menu8.all aligned=true := by decide +kernel
theorem aligned9 : menu9.all aligned=true := by decide +kernel

theorem aligned_all : menus.all aligned=true := by
  simp only [menus,List.all_append,
    aligned0,aligned1,aligned2,aligned3,aligned4,
    aligned5,aligned6,aligned7,aligned8,aligned9,Bool.and_self]

#print axioms aligned_all

end FourByFour.Schedule
end FileSolverTable

/- RealSolver.lean -/
section FileRealSolver
/- Executable shortest words and a based contraction in the plane
   for every ordered board. The same program is used for every
   permutation of the labels. -/

noncomputable section
namespace FourByFour.Schedule
open Compression
open LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open LabelledSquare.Projection LabelledSquare.Statement LabelledSquare.Classification
open CategoryTheory

variable {o r : Origin 13} {w : Script} {x y : Plan}

def Represents (o : Origin 13) (w : Script) : Prop :=
  ∃ e : play o.home w=some o.home, liftClass o e (1:ℤ)=obstruction (1:ℤ)

theorem identity_transfer (b : gaps o.home=gaps r.home) (h : Represents o w) :
    Represents r w := by
  obtain ⟨ρ,rfl⟩ := same_seats o r (perm_gaps o r b)
  obtain ⟨e,m⟩ := h
  have u : Rename.onX ρ (liftClass o e (1:ℤ))=
      liftClass (Rename.rotated ρ o) (Rename.closes ρ o e) (1:ℤ) :=
    congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) (Rename.with_squares ρ o e)
  exact ⟨Rename.closes ρ o e,by rw [←u,m,Rename.fixed_class]⟩

theorem realizes_end (m : y ∈ endings) (h : y.1=gaps o.home) :
    Represents o y.2 := by
  rcases List.mem_append.mp m with a|a
  · obtain ⟨e,w⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp every_turn _ a)
    obtain ⟨_,c,d,k⟩ := (match_board o y.2).mp
      (List.mem_filter.mpr ⟨List.contains_iff_mem.mp w, beq_iff_eq.mpr ((eq_of_beq e).trans h)⟩)
    exact ⟨c,((exact_thirteen.2.2.2 _).mp k).resolve_left d⟩
  · obtain ⟨⟨v,p,q⟩,a₁,rfl⟩ := List.mem_map.mp a
    have j := List.all_eq_true.mp check12 _ a₁
    cases e : play start p with
    | none => simp [verify12,e] at j
    | some s =>
      simp only [verify12,e,Bool.and_eq_true,beq_iff_eq] at j
      obtain ⟨⟨⟨⟨g,_⟩,c⟩,f⟩,k⟩ := j
      obtain ⟨b,z⟩ := runEnd Shortest.start13.good Shortest.start13.size e
      let r : Origin 13 := ⟨s,b,z⟩
      have t : Signal.Reach s := ⟨p,e⟩
      have u : Represents r q := ⟨c,((exact_thirteen.2.2.2 _).mp
        (silent_zero r c f)).resolve_left (records_nonzero r c (records_fee t c k))⟩
      exact identity_transfer (g.trans h) u

theorem realizes_plan (m : x.1=gaps o.home) (e : output x=some w) : Represents o w := by
  obtain ⟨v,p⟩ := x
  change v=gaps o.home at m
  subst v
  cases g : play (gaps o.home) (p.map Prod.swap) with
  | none => simp [output,g] at e
  | some u =>
    cases k : chosen (vacancyList u) with
    | none => simp [output,g,k] at e
    | some y =>
      simp only [output,g,k,Option.bind_some,Option.map_some,Option.some.injEq] at e
      obtain ⟨b,i,j⟩ := travel (dual_start o) g
      unfold chosen at k
      have c₀ := List.find?_some k
      have h : y.1=gaps b.home := (eq_of_beq c₀).trans j.symm
      obtain ⟨s,l⟩ := realizes_end (List.mem_of_find?_eq_some k) h
      subst w
      unfold through
      exact ⟨outward i s,by rw [transport_class i s];exact l⟩

theorem solver_domain (v : FourByFour.Board) : (solve v).isSome=true ↔ v∈triples := by
  unfold solve
  rw [← plan_census]
  cases m : menus.find? (fun x => x.1==v) with
  | none =>
    simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro h
    obtain ⟨x,a,q⟩ := List.mem_map.mp h
    exact (List.find?_eq_none.mp m) _ a (beq_iff_eq.mpr q)
  | some x =>
    have a := List.mem_of_find?_eq_some m
    have c₀ := List.find?_some m
    have q := eq_of_beq c₀
    have g := List.all_eq_true.mp aligned_all _ a
    cases k : output x with
    | none => simp [aligned,k] at g
    | some w => exact iff_of_true (by simp [k]) (List.mem_map.mpr ⟨x,a,q⟩)

theorem solver_spec (o : Origin 13) (s : solve (gaps o.home)=some w) :
    Represents o w ∧ w.length=slideNumber (gaps o.home) ∧ together (gaps o.home) w=true := by
  unfold solve at s
  cases m : menus.find? (fun x => x.1==gaps o.home) with
  | none => simp [m] at s
  | some x =>
    rw [m] at s
    change output x=some w at s
    have c₀ := List.find?_some m
    have t := eq_of_beq c₀
    have k := List.all_eq_true.mp aligned_all _ (List.mem_of_find?_eq_some m)
    simp only [aligned,s,Bool.and_eq_true,beq_iff_eq] at k
    exact ⟨realizes_plan t s, by rw [←t];exact k⟩

theorem within_one {v : FourByFour.Board} {x : Nat} (k : together v w=true)
    (j : x∈gaps v) (d : Fin 2) : limited d x x w=true := by
  by_cases p : x∈w.map Prod.fst
  · have l : x∈touched v w := List.mem_filter.mpr ⟨j,List.contains_iff_mem.mpr p⟩
    have b := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).1 _ l)
    fin_cases d
    · exact b.1
    · exact b.2
  · exact still p

theorem by_axis {x y : Nat} {d : Fin 2} (h : digit x d < digit y d)
    (b : weak d x y w=true) : pass digit w x y=true := by
  have c : certified digit w x y d=true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,b⟩
  apply Bool.or_eq_true_iff.mpr
  left
  fin_cases d
  · exact Bool.or_eq_true_iff.mpr (.inl c)
  · exact Bool.or_eq_true_iff.mpr (.inr c)

theorem pass_swap {x y : Nat} (b : pass digit w y x=true) :
    pass digit w x y=true := by simpa only [pass,Bool.or_comm] using b

theorem fixed_side {v : FourByFour.Board} {x y : Nat} (k : together v w=true)
    (j : x∈gaps v) (n : y∉w.map Prod.fst) (ne : x≠y) :
    pass digit w x y=true := by
  obtain ⟨d,b⟩ : ∃ d, digit x d≠digit y d := by
    by_contra! e
    have f := e 0
    have g := e 1
    simp [digit] at f g
    omega
  rcases lt_or_gt_of_ne b with e|e
  · exact by_axis e (right_fixed n (within_one k j d) e)
  · exact pass_swap (by_axis e (left_fixed n (within_one k j d) e))

theorem all_pairs {v : FourByFour.Board} {x y : Nat} (k : together v w=true)
    (i : x∈gaps v) (j : y∈gaps v) (ne : x≠y) : pass digit w x y=true := by
  by_cases a : x∈w.map Prod.fst
  · by_cases b : y∈w.map Prod.fst
    · have u : x∈touched v w := List.mem_filter.mpr ⟨i,List.contains_iff_mem.mpr a⟩
      have t : y∈touched v w := List.mem_filter.mpr ⟨j,List.contains_iff_mem.mpr b⟩
      have s : (touched v w).Pairwise (· < ·) := (List.pairwise_lt_range.filter _).filter _
      have l := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2
      rcases lt_or_gt_of_ne ne with g|g
      · exact l _ (includesPair s u t g)
      · exact pass_swap (l _ (includesPair s t u g))
    · exact fixed_side k i b ne
  · exact pass_swap (fixed_side k j a ne.symm)

theorem preserves_pairs (o : Origin 13) (e : play o.home w=some o.home)
    (k : together (gaps o.home) w=true) :
    Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) := by
  let s := seats o.home o.size
  have a := onBoard o.good o.size
  have j (i : Fin 13) : s i ∈ gaps (gaps o.home) := by
    have l := a.mem i
    have d : s i<16 := a.bound i
    simp [gaps,d,show s i∈o.home from l]
  have ok (i h : Fin 13) (ne : i≠h) : pass digit w (s i) (s h)=true :=
    all_pairs k (j i) (j h) (a.inj.ne ne)
  have raise (i h : Fin 13) (z : Chamber.Before (anchor digit s) (pointLoop a e) i h) :
      Chamber.Before (gridCentres 13 (home a)).val (pointLoop a e) i h := by
    obtain ⟨d,u,q⟩ := z
    exact ⟨d,add_lt_add_left u (1/2),q⟩
  intro i h t
  exact ((chamber a e ok) i h t).imp (raise i h) (raise h i)

/-- At every labelled starting board the solver gives a shortest
    possible integral obstruction. Its point loop contracts by
    straight interpolation back to its original base point. -/
theorem optimal_linear (o : Origin 13) :
    ∃ (w : Script) (e : play o.home w=some o.home),
      solve (gaps o.home)=some w ∧
      liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0 ∧
      IsLeast {k | NonzeroKernel o k} w.length ∧
      Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
        (pointLoop (onBoard o.good o.size) e) ∧
      (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp ((solver_domain _).mpr (holes_count o))
  obtain ⟨⟨e,t⟩,u,b⟩ := solver_spec o h
  have z := preserves_pairs o e b
  exact ⟨w,e,h,by rw [t];exact exact_thirteen.2.1,(exact_thirteen.2.2.2 _).mpr (.inr t),
    u.symm ▸ closed_formula o,z,⟨Chamber.linear_filling z⟩⟩

#print axioms solver_domain
#print axioms optimal_linear
end FourByFour.Schedule
end
end FileRealSolver

/- OneSite.lean -/
section FileOneSite
/- A metric guarantee on the entire motion, including the interiors of
   all slide segments. Motion of each square is measured relative to
   its own starting position. -/

noncomputable section
namespace FourByFour.Schedule
open Compression LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open LabelledSquare.Projection LabelledSquare.Statement
open scoped unitInterval

variable {n : Nat} {p : Sites n} {x : Nat} {i : Fin n} {d : Fin 2} {w : Script}

theorem front_limit (h : limited d x (p i) w=true) :
    digit x d ≤ digit (p i) d+1 ∧ digit (p i) d ≤ digit x d+1 := by
  cases w <;> simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at h
  · exact h
  · exact h.1

theorem local_track (h : limited d x (p i) w=true) (t : I) :
    |motion p w t i d - digit x d| ≤ 1 := by
  have a := front_limit (p:=p) (i:=i) h
  rw [abs_sub_le_iff]
  induction w generalizing p t with
  | nil =>
    change (digit (p i) d:ℝ)-(digit x d:ℝ) ≤ 1 ∧
           (digit x d:ℝ)-(digit (p i) d:ℝ) ≤ 1
    rw [sub_le_iff_le_add',sub_le_iff_le_add']
    exact_mod_cast And.intro a.2 a.1
  | cons m w ih =>
    have l : limited d x (after p m i) w=true :=
      (Bool.and_eq_true_iff.mp h).2
    have b := front_limit (p:=after p m) (i:=i) l
    change ((straight p (after p m)).trans (motion (after p m) w)) t i d -
        (digit x d:ℝ) ≤ 1 ∧ (digit x d:ℝ) -
        ((straight p (after p m)).trans (motion (after p m) w)) t i d ≤ 1
    rw [Path.trans_apply]
    split
    · have k (u : I) :
          straight p (after p m) u i d - (digit x d:ℝ) ≤ 1 ∧
          (digit x d:ℝ) - straight p (after p m) u i d ≤ 1 := by
        have j := le_between (Nat.sub_le_iff_le_add.mpr a.1)
          (Nat.sub_le_iff_le_add.mpr b.1) u
        have e : (digit x d:ℝ) ≤ ((digit x d-1:ℕ):ℝ)+1 := by
          exact_mod_cast (show digit x d ≤ digit x d-1+1 by omega)
        have r := between_le a.2 b.2 u
        rw [Nat.cast_add,Nat.cast_one] at r
        rw [sub_le_iff_le_add',sub_le_iff_le_add']
        exact ⟨r,le_trans e (add_le_add_left j 1)⟩
      exact k _
    · exact ih l _ b

def Bounded (o : Origin 13) {w : Script} (e : play o.home w=some o.home) (r : ℝ) : Prop :=
  ∀ (t : I) (i : Fin 13) (d : Fin 2),
    |((pointLoop (onBoard o.good o.size) e) t).val i d -
      (gridCentres 13 (home (onBoard o.good o.size))).val i d| ≤ r

theorem unit_bound (o : Origin 13) (s : solve (gaps o.home)=some w)
    (e : play o.home w=some o.home) : Bounded o e 1 := by
  intro t j c
  let u := seats o.home o.size
  have a := onBoard o.good o.size
  have m : u j∈gaps (gaps o.home) := by
    simp [gaps,show u j<16 from a.bound j,show u j∈o.home from a.mem j]
  have l := within_one (solver_spec o s).2.2 m c
  change |motion u w t j c + 1/2 - ((digit (u j) c:ℝ)+1/2)| ≤ 1
  rw [add_sub_add_right_eq_sub]
  exact local_track (p:=u) (i:=j) l t

theorem first_peak {a b : Nat} (z : adjacent a b=true) :
    ∃ d : Fin 2, |(digit b d:ℝ) - digit a d| = 1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  have u : ∃ d : Fin 2, digit a d + 1 = digit b d ∨ digit b d + 1 = digit a d := by
    by_cases h : a/4=b/4
    · refine ⟨0,?_⟩; simp [digit];omega
    · refine ⟨1,?_⟩; simp [digit];omega
  obtain ⟨j,h|h⟩ := u
  · exact ⟨j,by rw [←h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]⟩
  · exact ⟨j,by rw [abs_sub_comm,←h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]⟩

theorem first_slide (o : Origin 13) {r : ℝ} (e : play o.home w=some o.home)
    (h : 0<w.length) (u : Bounded o e r) : 1 ≤ r := by
  cases w with
  | nil => simp at h
  | cons m w =>
    obtain ⟨adj,g,_⟩ := Spin.play_cons e
    obtain ⟨d,c⟩ := first_peak adj
    let v := seats o.home o.size
    have a : m.1 ∈ List.ofFn v := by rw [show List.ofFn v=o.home from seats_list _ _]; exact g
    obtain ⟨i,f⟩ := List.mem_ofFn.mp a
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    have at_mid : motion v (m::w) t=layout (after v m) := by
      change ((straight v (after v m)).trans (motion (after v m) w)) t = _
      rw [Path.trans_apply,dite_eq_left (show (t:ℝ)≤1/2 from le_rfl)]
      convert (straight v (after v m)).target using 2
      exact Subtype.ext (by change (2:ℝ)*(1/2)=1; norm_num)
    have z := u t i d
    change |motion v (m::w) t i d+1/2 - ((digit (v i) d:ℝ)+1/2)| ≤ r at z
    rw [add_sub_add_right_eq_sub,at_mid] at z
    simpa only [layout,after,f,jump,beq_self_eq_true,ite_true,c] using z

theorem optimal_size (o : Origin 13) (s : solve (gaps o.home)=some w)
    (e : play o.home w=some o.home) : IsLeast {r : ℝ | Bounded o e r} 1 := by
  refine ⟨unit_bound o s e,fun _ c => first_slide o e ?_ c⟩
  rw [(solver_spec o s).2.1]
  unfold slideNumber
  split <;> omega

/-- The optimum, the based contraction, and the exact displacement
    radius all hold for the very same executable witness. -/
theorem all_guarantees (o : Origin 13) :
    ∃ (u : Script) (e : play o.home u=some o.home),
      solve (gaps o.home)=some u ∧
      u.length=slideNumber (gaps o.home) ∧
      liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0 ∧
      IsLeast {k | NonzeroKernel o k} u.length ∧
      IsLeast {r : ℝ | Bounded o e r} 1 ∧
      Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
        (pointLoop (onBoard o.good o.size) e) ∧
      (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) := by
  obtain ⟨u,e,s,a,b,c,d,f⟩ := optimal_linear o
  exact ⟨u,e,s,(solver_spec o s).2.1,a,b,c,optimal_size o s e,d,f⟩

#print axioms all_guarantees

#print axioms unit_bound
#print axioms optimal_size
end FourByFour.Schedule
end
end FileOneSite
