/- Volume and the transport of named tiles and unnamed holes. -/
import Slides
namespace FourByFour.Spin

def prod : Board → Op
  | [] => id
  | i::l => e i ∘ prod l

theorem prod_lin (l : Board) : Linear (prod l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cons i l ih =>
    exact Linear.compose (f := e i) (g := prod l) ⟨e_add i,e_neg i⟩ ih

theorem prod_app (l t : Board) (x : V) : prod (l++t) x = prod l (prod t x) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (e i) ih

theorem prod_inj (l : Board) {x y : V} (h : prod l x = prod l y) : x = y := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    apply ih
    change e i (prod l x) = e i (prod l y) at h
    simpa only [ee] using congrArg (e i) h

def parity (i : Nat) : Board → Bool
  | [] => false
  | j::l => (j != i) ^^ parity i l

theorem through (l : Board) (i : Nat) (x : V) :
    prod l (e i x) = pick (parity i l) (e i (prod l x)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [prod, Function.comp_apply,parity,ih,e_pick]
    by_cases h : j = i
    · subst j; simp only [bne_self_eq_false, Bool.false_xor]
    · rw [anti h]
      cases parity i l <;> simp [pick] <;> simp [h]

def sites := start ++ holeStart

theorem parity_all : (List.range 16).all (fun i => parity i sites) = true := by decide +kernel
theorem site_neg {i : Nat} (hi : i < 16) (x : V) : prod sites (e i x) = -e i (prod sites x) := by
  rw [through, List.all_eq_true.mp parity_all i (List.mem_range.mpr hi)]
  rfl

theorem vol_slide {a b : Nat} (ha : a < 16) (hb : b < 16) (x : V) :
    slide a b (prod sites x) = prod sites (slide a b x) := by
  unfold slide r
  rw [(prod_lin sites).pick, (prod_lin sites).1, site_neg hb, site_neg ha, e_neg, vnn]

def Legal (w : List Move) := ∀ m ∈ w, adjacent m.1 m.2 = true
theorem adj_data {a b : Nat} (h : adjacent a b = true) :
    a < 16 ∧ b < 16 ∧ a ≠ b ∧ (a%4+a/4)%2 ≠ (b%4+b/4)%2 := by
  simp [adjacent] at h
  omega

theorem Legal.proper {w : List Move} (hw : Legal w) : Proper w :=
  fun _ hm => (adj_data (hw _ hm)).2.2.1
theorem Legal.tail {m : Move} {w : List Move} (hw : Legal (m::w)) : Legal w :=
  fun _ hm => hw _ (List.mem_cons_of_mem _ hm)
theorem vol_path {w : List Move} (hw : Legal w) (x : V) :
    spin w (prod sites x) = prod sites (spin w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨ha,hb,_⟩ := adj_data (hw m (List.mem_cons_self ..))
    rw [spin_cons,move,vol_slide ha hb, ih hw.tail]
    rfl

theorem play_cons {s t : Board} {m : Move} {w : List Move}
    (hw : play s (m::w) = some t) :
    adjacent m.1 m.2 = true ∧ m.1 ∈ s ∧ m.2 ∉ s ∧ play (s.map (jump m)) w = some t := by
  rw [play] at hw
  split at hw
  · rename_i h
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff] at h
    exact ⟨h.1.1,h.1.2,fun hx => h.2 (List.contains_iff_mem.mpr hx),hw⟩
  · contradiction

theorem play_legal {s t : Board} {w : List Move} (hw : play s w = some t) : Legal w := by
  induction w generalizing s with
  | nil => exact fun _ h => False.elim (by simp at h)
  | cons m w ih =>
    obtain ⟨a,_,_,b⟩ := play_cons hw
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact a
    · exact ih b _ hu

theorem prod_slide (s : Board) {a b : Nat} (hb : b ∉ s) (x : V) :
    slide a b (prod s x) = prod (s.map (jump (a,b))) (slide a b x) := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hb
    simp only [prod,Function.comp_apply,List.map_cons]
    by_cases hi : a=i
    · subst a
      rw [slide_src, ih hb.2]
      simp [jump]
    · rw [slide_else hi hb.1, ih hb.2]
      simp [jump, Ne.symm hi]

theorem prod_play {s t : Board} {w : List Move} (hw : play s w = some t) (x : V) :
    spin w (prod s x) = prod t (spin w x) := by
  induction w generalizing s x with
  | nil => simp [play] at hw; subst t; rfl
  | cons m w ih =>
    obtain ⟨_,_,b,r⟩ := play_cons hw
    rw [spin_cons, move, prod_slide s b, ih r]
    rfl

def Closed (w : List Move) : Prop := play start w = some start

theorem vol_holes {w : List Move} (hw : Closed w) (x : V) :
    spin w (prod holeStart x) = prod holeStart (spin w x) := by
  have h := vol_path (play_legal hw) x
  unfold sites at h
  rw [prod_app,prod_app, prod_play hw] at h
  exact prod_inj start h

end FourByFour.Spin
