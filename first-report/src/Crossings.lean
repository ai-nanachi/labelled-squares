/- Elementary lemmas for transporting a loop and its crossing counts. -/
import Cyclic
namespace FourByFour
open Spin

theorem adj_back {a b : Nat} (h : adjacent a b = true) : adjacent b a = true := by
  simp [adjacent] at *
  omega

@[simp] theorem trace_nil (x : Nat) : trace x [] = x := rfl
theorem trace_cons (x : Nat) (m : Move) (w : List Move) : trace x (m::w) = trace (jump m x) w := rfl
theorem trace_app (i : Nat) (u v : List Move) : trace i (u++v) = trace (trace i u) v :=
  List.foldl_append

theorem turns_cons (x y : Nat) (m : Move) (w : List Move) :
    turns x y (m::w) = cross x y (jump m x) (jump m y) + turns (jump m x) (jump m y) w := rfl
theorem turns_app (x y : Nat) (u v : List Move) :
    turns x y (u++v) = turns x y u + turns (trace x u) (trace y u) v := by
  induction u generalizing x y with
  | nil => simp [turns]
  | cons m u ih => rw [List.cons_append,turns_cons,turns_cons,ih,trace_cons,trace_cons,Int.add_assoc]

theorem closed_trace {w : List Move} (h : Closed w) {i : Nat} (hi : i ∈ start) :
    trace i w = i := by
  have he : start.map (fun j => trace j w) = start.map id := by
    rw [List.map_id]; exact play_map h
  exact List.map_eq_map_iff.mp he i hi
theorem trace_mem {w : List Move} {s t : Board} (h : play s w = some t)
    {i : Nat} (hi : i ∈ s) : trace i w ∈ t := by
  rw [← play_map h]
  exact List.mem_map_of_mem (f:= fun j => trace j w) hi

theorem jump_back {i : Nat} {m : Move} (hi : i ≠ m.2) : jump m.swap (jump m i) = i := by
  simp [jump]
  split <;> simp_all

theorem undo_cons (m : Move) (w : List Move) : undo (m::w) = undo w ++ [m.swap] := by simp [undo]

theorem trace_back {w : List Move} {s t : Board} (h : play s w = some t) {i : Nat} (hi : i ∈ s) :
    trace (trace i w) (undo w) = i := by
  induction w generalizing s i with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨_,_,hn,ht⟩ := play_cons h
    have hj : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    rw [undo_cons,trace_app,trace_cons i m,ih ht hj]
    exact jump_back (fun he => hn (he ▸ hi))

theorem trace_inj {w : List Move} {s t : Board} (h : play s w = some t)
    {i j : Nat} (hi : i ∈ s) (hj : j ∈ s) (he : trace i w = trace j w) : i = j := by
  rw [← trace_back h hi, he, trace_back h hj]

theorem undo_play {w : List Move} {s t : Board} (h : play s w = some t) :
    play t (undo w) = some s := by
  induction w generalizing s with
  | nil => simp [play] at h; subst t; rfl
  | cons m w ih =>
    obtain ⟨a,b,c,f⟩ := play_cons h
    have hd := (adj_data a).2.2.1
    have hab : m.2 ∈ s.map (jump m) := List.mem_map.mpr ⟨m.1,b,by simp [jump]⟩
    have hba : m.1 ∉ s.map (jump m) := by
      intro hh
      obtain ⟨i,_,he⟩ := List.mem_map.mp hh
      simp [jump] at he
      split at he <;> grind
    have hr : (s.map (jump m)).map (jump m.swap) = s := by
      rw [List.map_map]
      apply Eq.trans _ (List.map_id s)
      apply List.map_eq_map_iff.mpr
      exact fun i hi => jump_back (fun he => c (he ▸ hi))
    rw [undo_cons,play_append (ih f),play]
    apply (ite_eq_left (by
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff]
      exact ⟨⟨adj_back a,hab⟩,fun hg => hba (List.contains_iff_mem.mp hg)⟩)).trans
    rw [hr]; rfl

theorem cross_reverse {a b : Nat} (h : adjacent a b = true) (x y : Nat) :
    cross (jump (a,b) x) (jump (a,b) y) x y = -cross x y (jump (a,b) x) (jump (a,b) y) := by
  by_cases hrow : a/4 = b/4
  · have eq (k : Nat) : (jump (a,b) k)/4 = k/4 := by
      simp only [jump,beq_iff_eq]
      split <;> omega
    simp only [cross,eq]
    repeat' first | split | omega
  · have col : a%4 = b%4 := by simp [adjacent] at h; omega
    have eq (k : Nat) : (jump (a,b) k)%4 = k%4 := by
      simp only [jump,beq_iff_eq]
      split <;> omega
    simp only [cross,eq]
    repeat' first | split | omega

theorem turns_back {w : List Move} {s t : Board} (h : play s w = some t)
    {i j : Nat} (hi : i ∈ s) (hj : j ∈ s) :
    turns (trace i w) (trace j w) (undo w) = -turns i j w := by
  induction w generalizing s i j with
  | nil => simp [undo,turns]
  | cons m w ih =>
    obtain ⟨ha,_,hn,ht⟩ := play_cons h
    have hx : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    have hy : jump m j ∈ s.map (jump m) := List.mem_map_of_mem hj
    rw [undo_cons,turns_app,trace_cons,trace_cons,trace_back ht hx,trace_back ht hy,
      ih ht hx hy,turns_cons,turns_cons,turns,jump_back (fun he => hn (he ▸ hi)),jump_back (fun he => hn (he ▸ hj))]
    have hr : cross (jump m i) (jump m j) i j = -cross i j (jump m i) (jump m j) :=
      cross_reverse ha i j
    rw [hr]
    omega

end FourByFour
