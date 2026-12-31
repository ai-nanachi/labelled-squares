import GridCensus
import Crossings
import Obstruction
noncomputable section

/- Original file SiteOrder.lean -/
section FileSiteOrder
/- Counting occupied sites before a given snake index. Board retains
   the original label order. Ranks are 1-based and independent of the
   order in which the board list is written. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book

structure Good (s : Board) : Prop where
  different : s.Nodup
  on : ∀ z∈s, z<16

theorem Good.perm {s t : Board} (g : Good s) (e : s.Perm t) : Good t :=
  ⟨e.nodup_iff.mp g.different,fun _ hz => g.on _ (e.mem_iff.mpr hz)⟩

theorem indices :
    (List.range 16).all (fun i => index i<16 && index (index i)==i)=true := by decide +kernel
theorem idx {x : Nat} (h : x<16) : index x<16 ∧ index (index x)=x := by
  have a := List.all_eq_true.mp indices x (List.mem_range.mpr h)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a;exact a
theorem inject {x y : Nat} (a : x<16) (b : y<16) (e : index x=index y) : x=y :=
  (idx a).2.symm.trans ((congrArg index e).trans (idx b).2)
def count (s : Board) (a : Nat) := s.countP (fun z => decide (index z<a))
def rank (s : Board) (a : Nat) := 1 + count s (index a)

theorem count_perm {s t : Board} (u : s.Perm t) (j : Nat) : count s j=count t j :=
  u.countP_eq _
theorem rank_perm {s t : Board} (u : s.Perm t) (j : Nat) : rank s j=rank t j :=
  congrArg (1+·) (count_perm u _)

theorem tally (x : Nat) (s : Board) (a : Nat) :
    count (x::s) a=count s a + if index x<a then 1 else 0 := by
  simp only [count,List.countP_cons,decide_eq_true_eq]
theorem atFront (x : Nat) (s : Board) : rank (x::s) x=rank s x := by
  rw [rank,tally,ite_eq_right (Nat.lt_irrefl _)];rfl

theorem monotone (s : Board) {a b : Nat} (e : a≤b) : count s a≤count s b := by
  apply List.countP_mono_left
  intro x _ h;exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) e)

theorem strict {s : Board} {x y : Nat} (h : x∈s) (e : index x < index y) :
    rank s x<rank s y := by
  have p := List.perm_cons_erase h
  rw [rank_perm p,rank_perm p,atFront,rank,rank,tally x _ (index y),ite_eq_left e]
  have t := monotone (s.erase x) (Nat.le_of_lt e)
  omega

def between (a b z : Nat) : Bool := a≤index z && index z<b
theorem capacity_table :
    (List.range 17).all (fun a => (List.range 17).all fun b =>
      ((List.range 16).filter (between a b)).length == b-a) = true := by decide +kernel

theorem separation {s : Board} (g : Good s) {a b : Nat} (l : a≤b) (h : b≤16) :
    count s b ≤ count s a + (b-a) := by
  have c : count s b=count s a + (s.filter (between a b)).length := by
    clear g
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [tally,tally,ih,List.filter_cons]
      simp only [between,Bool.and_eq_true,decide_eq_true_eq]
      repeat' first | omega | rw [List.length_cons] | split
  have t := List.all_eq_true.mp (List.all_eq_true.mp capacity_table a
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
  have k : (s.filter (between a b)).length ≤ ((List.range 16).filter (between a b)).length := by
    apply (List.filter_sublist.nodup g.different).length_le_of_subset
    intro x hx
    have p := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (g.on _ p.1),p.2⟩
  rw [eq_of_beq t] at k;omega

theorem extremes {s : Board} (h : Good s) {x : Nat} (e : x<16) :
    rank s x≤1+index x ∧ s.length+index x≤15+rank s x := by
  have u : count s 16=s.length :=
    List.countP_eq_length.mpr (fun z hz => decide_eq_true (idx (h.on _ hz)).1)
  have v : count s 0=0 :=
    List.countP_eq_zero.mpr (fun z _ he => Nat.not_lt_zero _ (of_decide_eq_true he))
  have a := (idx e).1
  have b := separation h (Nat.zero_le (index x)) (by omega)
  have c := separation h (show index x≤16 by omega) (by omega)
  unfold rank;omega

theorem lowRank {s : Board} {x : Nat} (h : x∈s) : 1 ≤ rank s x ∧ rank s x≤s.length := by
  have a := List.perm_cons_erase h
  have hh : count (s.erase x) (index x) ≤ (s.erase x).length := List.countP_le_length
  rw [rank_perm a,atFront,rank,a.length_eq,List.length_cons];omega

end FourByFour.Motion
end FileSiteOrder

/- Original file Potential.lean -/
section FilePotential
/- An explicit coboundary between the signed snake crossing and the
   physical ray crossing on an ordered pair of sites. -/
namespace FourByFour.Motion
open FourByFour.Census

def level (x y : Nat) : Int :=
  if x/4>y/4 ∨ (x/4=y/4 ∧ x/4%2=1 ∧ x%4<y%4) then 1 else 0

def inside (a x b : Nat) := index a<index x ∧ index x<index b
instance (a x b : Nat) : Decidable (inside a x b) := by unfold inside; infer_instance

def front (a b x y : Nat) : Int :=
  if a/4=1 then (if y=a ∧ inside a x b then -1 else 0)
  else (if x=a ∧ inside a y b then 1 else 0)

def direct (x y u v : Nat) := level u v-level x y-cross x y u v

def compareOne (a b z : Nat) : Bool :=
  if adjacent a b=true ∧ index a<index b ∧ z≠a ∧ z≠b then
    front a b a z == direct a z b z &&
    front a b z a == direct z a z b &&
    direct b z a z == -direct a z b z &&
    direct z b z a == -direct z a z b
  else true

def ranksOk (a b : Nat) : Bool :=
  if adjacent a b=true ∧ index a<index b then
    decide (index b=index a+1 ∨ (a/4≤2 ∧ index a+index b=8*(a/4)+7 ∧ index b≤index a+7))
  else true

theorem pair_test : (List.range 16).all (fun a => (List.range 16).all (fun b =>
    ranksOk a b && (List.range 16).all (compareOne a b)))=true := by decide +kernel

theorem shape {a b : Nat} (e : adjacent a b=true) (ord : index a < index b) :
    index b=index a+1 ∨ (a/4≤2 ∧ index a+index b=8*(a/4)+7 ∧ index b≤index a+7) := by
  have h := e
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := List.all_eq_true.mp (List.all_eq_true.mp pair_test a (List.mem_range.mpr h.1.1))
    b (List.mem_range.mpr h.1.2)
  rw [Bool.and_eq_true,ranksOk,ite_eq_left (And.intro e ord)] at t
  exact of_decide_eq_true t.1

theorem single {a b z : Nat} (e : adjacent a b=true) (ord : index a < index b)
    (hz : z<16) (u : z≠a) (w : z≠b) :
    front a b a z=direct a z b z ∧ front a b z a=direct z a z b ∧
    direct b z a z= -direct a z b z ∧ direct z b z a= -direct z a z b := by
  have h := e
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := List.all_eq_true.mp (List.all_eq_true.mp pair_test a (List.mem_range.mpr h.1.1))
    b (List.mem_range.mpr h.1.2)
  rw [Bool.and_eq_true] at t
  have t' := List.all_eq_true.mp t.2 z (List.mem_range.mpr hz)
  simp only [compareOne,ite_eq_left (show adjacent a b=true ∧ index a<index b ∧ z≠a ∧ z≠b
    from ⟨e,ord,u,w⟩),Bool.and_eq_true,beq_iff_eq] at t'
  exact ⟨t'.1.1.1,t'.1.1.2,t'.1.2,t'.2⟩

theorem stationary (x y : Nat) : direct x y x y=0 := by
  unfold direct cross
  repeat' first | omega | split

theorem projected {a b x y : Nat} (e : adjacent a b=true) (ord : index a < index b)
    (hx : x<16) (hy : y<16) (u : x≠b) (w : y≠b) (k : x≠y) :
    front a b x y=direct x y (jump (a,b) x) (jump (a,b) y) ∧
    direct (jump (a,b) x) (jump (a,b) y) x y= -direct x y (jump (a,b) x) (jump (a,b) y) := by
  by_cases xa : x=a
  · subst x
    have h := single e ord hy (Ne.symm k) w
    simp only [jump,beq_iff_eq,ite_true,ite_eq_right (Ne.symm k)]; exact ⟨h.1,h.2.2.1⟩
  by_cases ya : y=a
  · subst y
    have h := single e ord hx xa u
    simp only [jump,beq_iff_eq,ite_true,ite_eq_right xa];exact ⟨h.2.1,h.2.2.2⟩
  simp [jump,xa,ya,stationary,front]

#print axioms projected
end FourByFour.Motion
end FilePotential

/- Original file Mobile.lean -/
section FileMobile
/- The two orders of a single displacement. The list c contains all
   spectators, independent of how they are ordered in the input. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip

structure Across (s t : Board) (a b : Nat) : Prop where
  step : adjacent a b=true
  remainder : ∃ c : Board, s.Perm (a::c) ∧ t.Perm (b::c) ∧ Good (a::b::c)

theorem sw (a b : Nat) : jump (a,b) a=b := by simp [jump]
theorem stays {a x : Nat} (b : Nat) (h : x≠a) : jump (a,b) x=x := by simp [jump,h]
theorem swapped {a b x : Nat} (hx : x≠b) : jump (b,a) (jump (a,b) x)=x := by
  by_cases e : x=a
  · subst x; rw [sw,sw]
  · rw [stays b e,stays a hx]

theorem link {s : Board} (h : Good s) {a b : Nat}
    (e : adjacent a b=true) (ha : a∈s) (hb : b∉s) :
    Across s (s.map (jump (a,b))) a b := by
  have m := List.perm_cons_erase ha
  let c := s.erase a
  have b' : b<16 := by
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at e;exact e.1.2
  have y := h.perm m
  have l := List.nodup_cons.mp y.different
  have z : b∉a::c := fun h' => hb (m.mem_iff.mpr h')
  simp only [List.mem_cons,not_or] at z
  have g : Good (a::b::c) := by
    constructor
    · rw [List.nodup_cons,List.nodup_cons]
      exact ⟨by simp [Ne.symm z.1,l.1,c],z.2,l.2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.on _ ha
      rcases List.mem_cons.mp hx with rfl|hx
      · exact b'
      · exact y.on _ (List.mem_cons_of_mem _ hx)
  refine ⟨e,c,m,?_,g⟩
  have fix : c.map (jump (a,b))=c := by
    have ne : a∉c := l.1
    have t : c.map (jump (a,b))=c.map id := List.map_congr_left
      (fun _ hx => stays b (fun he => ne (he ▸ hx)))
    rw [t,List.map_id]
  have eq := m.map (jump (a,b))
  change (s.map _).Perm ((a::c).map _) at eq
  rw [List.map_cons,sw,fix] at eq; exact eq

namespace Across
variable {s t : Board} {a b : Nat}
theorem reverse (h : Across s t a b) : Across t s b a := by
  obtain ⟨e,c,f,k,u⟩ := h
  exact ⟨adj_back e,c,k,f,u.perm (List.Perm.swap _ _ _)⟩
theorem valid (h : Across s t a b) : Good s ∧ a∈s ∧ b∉s ∧ b<16 := by
  obtain ⟨_,c,f,_,u⟩ := h
  have r := List.nodup_cons.mp u.different
  have p := List.nodup_cons.mp r.2
  have e : a≠b ∧ a∉c := by simpa using r.1
  have g : Good (a::c) :=
    ⟨List.nodup_cons.mpr ⟨e.2,p.2⟩,fun x hx => u.on _ (by simp at hx ⊢;exact hx.imp_right Or.inr)⟩
  refine ⟨g.perm f.symm,f.mem_iff.mpr (List.mem_cons_self ..),?_,
    u.on _ (by simp)⟩
  intro h'; have j := f.mem_iff.mp h'
  rcases List.mem_cons.mp j with s|m
  · exact e.1 s.symm
  · exact p.1 m
theorem eqSize (h : Across s t a b) : s.length=t.length := by
  obtain ⟨_,c,u,v,_⟩ := h
  rw [u.length_eq,v.length_eq,List.length_cons,List.length_cons]
theorem moves (h : Across s t a b) {x : Nat} (hx : x∈s) : jump (a,b) x∈t := by
  have hgood := h.valid.1
  obtain ⟨_,c,u,v,_⟩ := h
  apply v.mem_iff.mpr
  rcases List.mem_cons.mp (u.mem_iff.mp hx) with rfl|xc
  · rw [sw];exact List.mem_cons_self ..
  have r : x≠a := fun e => (List.nodup_cons.mp
    ((hgood.perm u).different)).1 (e ▸ xc)
  rw [stays b r]; exact List.mem_cons_of_mem _ xc

theorem injective (h : Across s t a b) {x y : Nat}
    (hx : x∈s) (hy : y∈s) (he : x≠y) : jump (a,b) x≠jump (a,b) y := by
  intro z
  have l := congrArg (jump (b,a)) z
  rw [swapped (show x≠b from fun e => h.valid.2.2.1 (e ▸ hx)),
    swapped (show y≠b from fun e => h.valid.2.2.1 (e ▸ hy))] at l
  exact he l
end Across
end FourByFour.Motion
end FileMobile

/- Original file MobileRanks.lean -/
section FileMobileRanks
/- For a forward slide, occupancy bounds force its exact generator
   to be present, even when the ranks are computed directly from the
   labelled input positions. -/
namespace FourByFour.Motion
open FourByFour.Census FourByFour.Book FourByFour.Strip
namespace Across
variable {s t : Board} {a b : Nat}

theorem fullframe (h : Across s t a b) (z : index a<index b) :
    ∃ r, Good r ∧ r.length=s.length+1 ∧
      rank r a=rank s a ∧ rank r b=rank t b+1 := by
  obtain ⟨_,c,u,v,e⟩ := h
  refine ⟨a::b::c,e,?_,?_,?_⟩
  · rw [u.length_eq];rfl
  · rw [rank_perm u,atFront,atFront,rank,rank,tally,ite_eq_right (by omega),Nat.add_zero]
  · rw [rank_perm v,atFront,rank,rank,tally,tally,ite_eq_left z,ite_eq_right (Nat.lt_irrefl _)]
    omega

theorem bounds (h : Across s t a b) (z : index a<index b) :
    1≤rank s a ∧ rank s a≤rank t b ∧ rank t b≤s.length ∧
    (rank s a=rank t b ∨
      (a/4≤2 ∧ rank t b-rank s a≤6 ∧ 8*(a/4)+2*s.length≤rank s a+rank t b+22 ∧
        rank s a+rank t b≤8*(a/4)+8)) := by
  obtain ⟨r,g,e,u,v⟩ := h.fullframe z
  have ha := h.valid.1.on a h.valid.2.1
  have hb := h.valid.2.2.2
  have b' := (idx hb).1
  have low := lowRank h.valid.2.1
  have top := lowRank h.reverse.valid.2.1
  have size := h.eqSize
  have st : rank s a≤rank t b := by
    obtain ⟨_,c,U,V,_⟩ := h
    rw [rank_perm U,rank_perm V,atFront,atFront,rank,rank]
    exact Nat.add_le_add_left (monotone c (Nat.le_of_lt z)) 1
  have m : rank r b ≤ rank r a+(index b-index a) := by
    have k := separation g (Nat.le_of_lt z) (by omega)
    unfold rank;omega
  have x := extremes g ha
  have y := extremes g hb
  have w := shape h.step z
  omega

def token (s t : Board) (a b : Nat) := number s.length (a/4) (rank s a) (rank t b)

theorem rankInfo (h : Across s t a b) (z : index a<index b)
    (n : s.length=12 ∨ s.length=13) (ne : rank s a≠rank t b) :
    token s t a b ∈ (book s.length).keys ∧
      decode s.length (token s t a b)=(a/4,rank s a,rank t b) := by
  obtain ⟨A,B,C,u⟩ := h.bounds z
  obtain ⟨i,j,k,l⟩ := u.resolve_left ne
  have v := inventory
  simp only [List.all_eq_true,List.mem_range] at v
  have hn : s.length ∈ [12,13] := by simp [n]
  have e := v _ hn (a/4) (by omega) (rank s a) (by omega) (rank t b) (by omega)
  have fit : fitsHere s.length (a/4) (rank s a) (rank t b)=true := by
    simp only [fitsHere,Bool.and_eq_true]
    repeat' first | apply And.intro | apply decide_eq_true | omega
  rw [fit,Bool.not_true,Bool.false_or] at e
  simp only [registered,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at e
  exact ⟨e.1.2,e.2⟩

theorem before_iff {x y : Nat} (v : Good s) (hx : x∈s) (hy : y∈s) :
    rank s x<rank s y ↔ index x<index y := by
  refine ⟨?_,strict hx⟩
  intro h
  by_cases e : index x=index y
  · rw [inject (v.on _ hx) (v.on _ hy) e] at h;omega
  by_cases lt : index x<index y
  · exact lt
  have k := strict hy (show index y < index x by omega);omega

theorem rankSwap (h : Across s t a b) (z : index a < index b) {x : Nat} (hx : x∈s) :
    (rank s x=rank s a ↔ x=a) ∧
    (rank s a<rank s x ∧ rank s x≤rank t b ↔ inside a x b) ∧
    rankMove (rank s a) (rank t b) (rank s x)=rank t (jump (a,b) x) := by
  by_cases k : x=a
  · subst x; rw [sw];simp [inside,rankMove]
  have u := (before_iff h.valid.1 h.valid.2.1 hx)
  have v := h.moves hx
  rw [stays b k] at v ⊢
  have e := before_iff h.reverse.valid.1 v h.reverse.valid.2.1
  have e' := before_iff h.reverse.valid.1 h.reverse.valid.2.1 v
  have hne : index x≠index a := fun w => k (inject (h.valid.1.on _ hx) h.reverse.valid.2.2.2 w)
  have hne' : index x≠index b := fun w => h.valid.2.2.1
    ((inject (h.valid.1.on _ hx) h.valid.2.2.2 w) ▸ hx)
  have q := before_iff h.valid.1 hx h.valid.2.1
  obtain ⟨_,c,f,g,_⟩ := h
  have x1 := rank_perm f x
  have x2 := rank_perm g x
  have ef : rank s x = rank c x + if index a<index x then 1 else 0 := by
    rw [x1,rank,tally,rank,Nat.add_assoc]
  have eg : rank t x = rank c x + if index b<index x then 1 else 0 := by
    rw [x2,rank,tally,rank,Nat.add_assoc]
  unfold inside rankMove
  split at ef <;> split at eg <;> repeat' first | omega | apply And.intro | split
end Across
end FourByFour.Motion
end FileMobileRanks
