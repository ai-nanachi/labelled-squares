/- Transport of individual axes, including the checkerboard signs of the holes. -/
import Volume
namespace FourByFour.Spin

theorem play_map {w : List Move} {s t : Board} (hw : play s w = some t) :
    s.map (fun i => trace i w) = t := by
  induction w generalizing s with
  | nil =>
    simp [play] at hw
    subst t
    exact List.map_id _
  | cons m w ih =>
    have r := ih (play_cons hw).2.2.2
    rw [List.map_map] at r
    exact r

theorem tiled {s t : Board} {w : List Move} (hw : play s w = some t)
    {i : Nat} (hi : i ∈ s) (x : V) : spin w (e i x) = e (trace i w) (spin w x) := by
  induction w generalizing i s x with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨_,_,hb,hh⟩ := play_cons hw
    have hj : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    change spin w (slide m.1 m.2 (e i x)) =
      e (trace (jump m i) w) (spin w (slide m.1 m.2 x))
    rw [← ih hh hj]
    by_cases h : m.1=i
    · subst i; rw [slide_src]; simp [jump]
    · have g : m.2 ≠ i := by intro he; exact hb (he.symm ▸ hi)
      rw [slide_else h g]; simp [jump, Ne.symm h]

theorem fixed {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ start) (x : V) :
    spin w (e i x) = e i (spin w x) := by
  have h : start.map (fun k => trace k w) = start.map id := by
    rw [List.map_id]; exact play_map hw
  have ht : trace i w = i := List.map_eq_map_iff.mp h i hi
  rw [tiled hw hi,ht]

def color (i : Nat) : Bool := (i%4+i/4)%2 == 1
def f (i : Nat) (x : V) : V := pick (color i) (e i x)
theorem f_add (i : Nat) : Linear (f i) := by
  constructor
  · intro a b; simp only [f,e_add,vpass]
  · intro a; simp only [f,e_neg,vneg]

def dest (w : List Move) (i : Nat) := trace i (w.map Prod.swap)

theorem free_step {a b i : Nat} {s : Board}
    (ha : a ∈ s) (hb : b ∉ s) (hi : i ∉ s) : jump (b,a) i ∉ s.map (jump (a,b)) := by
  have hg : i ≠ a := fun h => hi (h.symm ▸ ha)
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  intro h
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h
  simp only [jump,beq_iff_eq] at he
  split at he <;> split at he <;> grind

theorem free_slide {a b i : Nat} (h : adjacent a b = true) (hi : a ≠ i) (x : V) :
    slide a b (f i x) = f (jump (b,a) i) (slide a b x) := by
  obtain ⟨_,_,hab,hc⟩ := adj_data h
  unfold f
  rw [(slin a b).pick]
  by_cases hbi : b=i
  · subst i
    have he : color a = !color b := by
      unfold color
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      simp only [Ne,beq_iff_eq]
      omega
    rw [slide_dst hab,vneg,show jump (b,a) b = a by simp [jump],he, vtoggle]
  · rw [slide_else hi hbi]
    simp [jump,Ne.symm hbi]

theorem free_path {s t : Board} {w : List Move} (hw : play s w = some t)
    {i : Nat} (hi : i ∉ s) (hi' : i < 16) :
    dest w i ∉ t ∧ dest w i < 16 ∧
    (∀ x, spin w (f i x) = f (dest w i) (spin w x)) := by
  induction w generalizing s i with
  | nil => simp [play] at hw; subst t; exact ⟨hi,hi',fun _ => rfl⟩
  | cons m w ih =>
    obtain ⟨a,b,c,d⟩ := play_cons hw
    have hi₁ : m.1 ≠ i := fun h => hi (h ▸ b)
    have hi₂ : jump (m.2,m.1) i < 16 := by
      unfold jump
      split
      · exact (adj_data a).1
      · exact hi'
    obtain ⟨l,u,tr⟩ := ih d (free_step b c hi) hi₂
    refine ⟨l,u,fun x => ?_⟩
    rw [spin_cons,move,free_slide a hi₁,tr]
    rfl

theorem dest_mem {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ holeStart) :
    dest w i ∈ holeStart := by
  have h0 : i ∉ start ∧ i < 16 := by
    simp [holeStart] at hi
    rcases hi with rfl|rfl|rfl <;> decide
  obtain ⟨ha,hb,_⟩ := free_path hw h0.1 h0.2
  simp [holeStart]
  simp [start] at ha
  omega

theorem hole_inj {s t : Board} {w : List Move} (hw : play s w = some t)
    {i j : Nat} (hi : i ∉ s) (hj : j ∉ s) (hd : i ≠ j) : dest w i ≠ dest w j := by
  induction w generalizing s i j with
  | nil => exact hd
  | cons m w ih =>
    obtain ⟨_,a,b,r⟩ := play_cons hw
    apply ih r (free_step a b hi) (free_step a b hj)
    have h1 : m.1 ≠ i := fun h => hi (h ▸ a)
    have h2 : m.1 ≠ j := fun h => hj (h ▸ a)
    simp only [jump, beq_iff_eq]
    split <;> split <;> grind

theorem carried {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ holeStart) (x : V) :
    spin w (f i x) = f (dest w i) (spin w x) := by
  have h0 : i ∉ start ∧ i < 16 := by
    simp [holeStart] at hi; rcases hi with rfl|rfl|rfl <;> decide
  exact (free_path hw h0.1 h0.2).2.2 x

end FourByFour.Spin
