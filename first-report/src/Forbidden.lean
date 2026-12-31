/- Geometric exclusion of odd triangles and of two distinct sites
   sharing three neighbours. These tests act on abstract labels only. -/
import Credits

namespace FourByFour.Schedule
variable {s : Board} {p q w : Script} {m : Move} {f : Nat → Nat} {i j k : Nat}

theorem flip_adj {a b : Nat} (h : adjacent a b=true) : adjacent b a=true := by
  simp [adjacent] at h ⊢
  omega

def common (a b : Nat) := (List.range 16).filter fun i => adjacent a i && adjacent b i

def localCheck (a b : Nat) :=
  (a==b || (common a b).length≤2) &&
    (!adjacent a b || (common a b).isEmpty)

set_option maxHeartbeats 4000000 in
theorem geometry : (List.range 16).all
    (fun a => (List.range 16).all (localCheck a))=true := by decide +kernel

theorem neighbour (hf : Function.Injective f) (h : Spin.Legal w)
    (t : k∈neighbours (ren f w) (f i)) : ∃ j, f j=k ∧ adjacent i j=true := by
  rw [neighbours,distinct_mem,List.mem_filterMap] at t
  obtain ⟨m,u,z⟩ := t
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u
  simp only [remap,beq_iff_eq,hf.eq_iff] at z
  have ad := h a ha
  split at z
  · rename_i e
    subst i
    exact ⟨a.2,Option.some.inj z,ad⟩
  · split at z
    · rename_i e
      subst i;exact ⟨a.1,Option.some.inj z,flip_adj ad⟩
    · contradiction

theorem physical (hf : Function.Injective f) (h : Spin.Legal w)
    (hi : i<16) (hj : j<16) : clashes (ren f w) (f i) (f j)=false := by
  by_cases ij : i=j
  · subst j;simp [clashes]
  have t := List.all_eq_true.mp (List.all_eq_true.mp geometry _ (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [localCheck,beq_eq_false_iff_ne.mpr ij,Bool.false_or,Bool.and_eq_true,
     decide_eq_true_eq,Bool.or_eq_true] at t
  let v := (neighbours (ren f w) (f i)).filter
    (fun x => (neighbours (ren f w) (f j)).contains x)
  have u : v ⊆ (common i j).map f := by
    intro l hl
    obtain ⟨k,e,ad⟩ := neighbour hf h (List.mem_filter.mp hl).1
    obtain ⟨k',e',ad'⟩ := neighbour hf h
      (List.contains_iff_mem.mp (List.mem_filter.mp hl).2)
    have same := hf (e.trans e'.symm)
    subst k'
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr
      (Spin.adj_data ad).2.1,Bool.and_eq_true_iff.mpr ⟨ad,ad'⟩⟩,e⟩
  have d : v.Nodup := (distinct_nodup _).filter _
  have r := d.length_le_of_subset u
  rw [List.length_map] at r
  have small := r.trans t.1
  have eq : (neighbours (ren f w) (f i)).contains (f j)=false ∨ v.isEmpty=true := by
    by_cases e : f j∈neighbours (ren f w) (f i)
    · obtain ⟨l,g,ad⟩ := neighbour hf h e
      have k := hf g
      subst l
      have empty : (common i j).isEmpty = true := t.2.resolve_left (by simp [ad])
      have y : common i j=[] := List.isEmpty_iff.mp empty
      rw [y] at r
      right
      simp at r;exact List.isEmpty_iff.mpr r
    · exact .inl (by simpa using e)
  unfold clashes
  rw [ite_eq_right (hf.ne ij)]
  change (_ && !v.isEmpty || decide (2<v.length))=false
  have y : decide (2<v.length)=false := decide_eq_false (Nat.not_lt.mpr small)
  rw [y,Bool.or_false]
  rcases eq with eq|eq
  · rw [eq,Bool.false_and]
  · rw [eq];simp

theorem incarnate (hf : Function.Injective f) (h : Spin.Legal w) :
    inadmissible (ren f w)=false := by
  have r {j} (t : j∈distinct ((ren f w).map Prod.fst)) : ∃ i, i<16 ∧ f i=j := by
    rw [distinct_mem,fst_map] at t
    obtain ⟨i,k,e⟩ := List.mem_map.mp t
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp k
    exact ⟨_,(Spin.adj_data (h _ hx)).1,e⟩
  unfold inadmissible
  apply List.any_eq_false.mpr
  intro a ha bad
  obtain ⟨b,hb,v⟩ := List.any_eq_true.mp bad
  obtain ⟨i,u,rfl⟩ := r ha
  obtain ⟨j,t,rfl⟩ := r hb
  exact Bool.false_ne_true ((physical hf h u t).symm.trans v)

#print axioms incarnate
end FourByFour.Schedule
