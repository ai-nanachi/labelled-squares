/- A closed named-tile path permutes the three holes cyclically.
   No enumeration of the unbounded space of loops is used. -/
import Transport
namespace FourByFour.Spin

def triple (a b c : Nat) (x : V) := f a (f b (f c x))
theorem triple_eq (x : V) : triple 4 5 6 x = prod holeStart x := by
  change -e 4 (e 5 (-e 6 x)) = e 4 (e 5 (e 6 x))
  rw [e_neg,e_neg,vnn]

theorem neg_swap {a b : Nat} (h : a ≠ b) (x : V) : f a (f b x) = -f b (f a x) := by
  simp only [f,e_pick, vflip]
  rw [anti h, vneg, Bool.xor_comm]

theorem triple_bad_1 (x : V) : triple 4 6 5 x = -triple 4 5 6 x := by
  unfold triple
  rw [neg_swap (a:=6) (b:=5) (by decide), (f_add 4).2]
theorem triple_bad_2 (x : V) : triple 5 4 6 x = -triple 4 5 6 x :=
  neg_swap (by decide : 5 ≠ 4) (f 6 x)
theorem triple_bad_3 (x : V) : triple 6 5 4 x = -triple 4 5 6 x := by
  unfold triple
  rw [neg_swap (a:=6) (b:=5) (by decide), neg_swap (a:=6) (b:=4) (by decide),
    (f_add 5).2,vnn,neg_swap (a:=5) (b:=4) (by decide)]

theorem nonneg : ¬ ∀ x, triple 4 5 6 x = -triple 4 5 6 x := by
  intro h
  have eq := h (fun _ => Tri.p)
  rw [triple_eq, ← (prod_lin holeStart).2] at eq
  have hh := congrFun (prod_inj _ eq) 0
  exact (by decide : Tri.p ≠ -Tri.p) hh

def Slots (w : List Move) (i j k : Nat) : Prop :=
  dest w 4 = i ∧ dest w 5 = j ∧ dest w 6 = k

theorem slots_all {w : List Move} (hw : Closed w) :
    (Slots w 4 5 6 ∨ Slots w 5 6 4 ∨ Slots w 6 4 5) ∨
    (Slots w 4 6 5 ∨ Slots w 5 4 6 ∨ Slots w 6 5 4) := by
  have a := dest_mem hw (show 4 ∈ holeStart by decide)
  have b := dest_mem hw (show 5 ∈ holeStart by decide)
  have c := dest_mem hw (show 6 ∈ holeStart by decide)
  have ab := hole_inj hw (by decide) (by decide) (by decide : 4 ≠ 5)
  have ac := hole_inj hw (by decide) (by decide) (by decide : 4 ≠ 6)
  have bc := hole_inj hw (by decide) (by decide) (by decide : 5 ≠ 6)
  unfold Slots
  suffices check : ∀ i j k : Nat, i ∈ holeStart → j ∈ holeStart → k ∈ holeStart →
      i ≠ j → i ≠ k → j ≠ k →
      ((i = 4 ∧ j = 5 ∧ k = 6) ∨ (i = 5 ∧ j = 6 ∧ k = 4) ∨ (i = 6 ∧ j = 4 ∧ k = 5)) ∨
      ((i = 4 ∧ j = 6 ∧ k = 5) ∨ (i = 5 ∧ j = 4 ∧ k = 6) ∨ (i = 6 ∧ j = 5 ∧ k = 4)) by
    exact check _ _ _ a b c ab ac bc
  intro i j k hi hj hk
  simp [holeStart] at hi hj hk
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> decide

theorem cyclic {w : List Move} (hw : Closed w) :
    Slots w 4 5 6 ∨ Slots w 5 6 4 ∨ Slots w 6 4 5 := by
  rcases slots_all hw with h|h
  · exact h
  exfalso
  apply nonneg
  intro x
  have key (z : V) :
      triple 4 5 6 (spin w z) = triple (dest w 4) (dest w 5) (dest w 6) (spin w z) := by
    rw [triple_eq, ← vol_holes hw, ← triple_eq]
    unfold triple
    rw [carried hw (by decide : 4 ∈ holeStart),
        carried hw (by decide : 5 ∈ holeStart),carried hw (by decide : 6 ∈ holeStart)]
  have t := key (spin (undo w) x)
  rw [forth (play_legal hw).proper] at t
  refine t.trans ?_
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c]
  · exact triple_bad_1 x
  · exact triple_bad_2 x
  · exact triple_bad_3 x

theorem play_append {s t : Board} {u : List Move} (hu : play s u = some t) (v : List Move) :
    play s (u++v) = play t v := by
  induction u generalizing s with
  | nil => simp [play] at hu; subst t; rfl
  | cons m u ih =>
    rw [play] at hu
    rw [List.cons_append, play]
    split at hu
    · rename_i a
      rw [ite_eq_left a]
      exact ih hu
    · contradiction
theorem Closed.append {u v : List Move} (hu : Closed u) (hv : Closed v) : Closed (u++v) :=
  (play_append hu v).trans hv
theorem dest_append (u v : List Move) (i : Nat) : dest (u++v) i = dest v (dest u i) := by
  simp only [dest,trace,List.map_append,List.foldl_append]

theorem fixed_all {u : List Move} (hu : Closed u) (hs : Slots u 4 5 6)
    {i : Nat} (hi : i < 16) (x : V) : spin u (e i x) = e i (spin u x) := by
  by_cases h : i ∈ start
  · exact fixed hu h x
  have hg : i ∈ holeStart := by simp [start] at h; simp [holeStart]; omega
  have he : dest u i = i := by
    obtain ⟨a,b,c⟩ := hs
    simp [holeStart] at hg
    rcases hg with rfl|rfl|rfl <;> assumption
  have hh := carried hu hg x
  rw [he] at hh
  unfold f at hh
  rw [(spin_lin _).pick] at hh
  cases hc : color i with
  | false => rw [hc] at hh; exact hh
  | true =>
    rw [hc] at hh
    change -_ = -_ at hh
    simpa only [vnn] using congrArg (fun y : V => -y) hh

theorem central {u v : List Move} (hu : Closed u) (hs : Slots u 4 5 6)
    (hv : Legal v) (x : V) : spin u (spin v x) = spin v (spin u x) := by
  induction v generalizing x with
  | nil => rfl
  | cons m v ih =>
    obtain ⟨ha,hb,_⟩ := adj_data (hv m (List.mem_cons_self ..))
    rw [spin_cons, spin_cons m v (spin u x), ih hv.tail]
    simp only [move,slide,r,(spin_lin u).pick,(spin_lin u).1,fixed_all hu hs ha,fixed_all hu hs hb]

theorem cancel_spin {u : List Move} (hu : Proper u) {x y : V} (h : spin u x = spin u y) :
    x = y := by simpa only [back hu] using congrArg (spin (undo u)) h

theorem combine {u v : List Move} (hu : Closed u) (hv : Closed v) (hu' : ¬ Slots u 4 5 6)
    (hv' : ¬ Slots v 4 5 6) : Slots (v++u) 4 5 6 ∨ Slots ((v++u)++u) 4 5 6 := by
  rcases (cyclic hu).resolve_left hu' with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases (cyclic hv).resolve_left hv' with ⟨d,f',g⟩|⟨d,f',g⟩ <;>
    simp only [Slots,dest_append,d,f',g,a,b,c] <;> simp

/-- The full, unbounded family of closed paths acts by commuting operators. -/
theorem pure_comm {u v : List Move} (hu : Closed u) (hv : Closed v) (x : V) :
    spin u (spin v x) = spin v (spin u x) := by
  by_cases hu' : Slots u 4 5 6
  · exact central hu hu' (play_legal hv) x
  by_cases hv' : Slots v 4 5 6
  · exact (central hv hv' (play_legal hu) x).symm
  rcases combine hu hv hu' hv' with h|h
  · apply cancel_spin (play_legal hu).proper
    have t := (central (hv.append hu) h (play_legal hu) x).symm
    simpa only [spin_app] using t
  · apply cancel_spin (play_legal hu).proper
    apply cancel_spin (play_legal hu).proper
    have t := (central ((hv.append hu).append hu) h (play_legal hu) x).symm
    simpa only [spin_app] using t

#print axioms pure_comm
end FourByFour.Spin
