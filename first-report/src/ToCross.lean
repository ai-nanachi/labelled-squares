/- Distance from a labelled board to the set of eight-slide starts.
   The two detour savings in the final formula come from a genuine
   shorter circuit, even after optimizing the approach to a cross. -/
import ClosedForm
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
