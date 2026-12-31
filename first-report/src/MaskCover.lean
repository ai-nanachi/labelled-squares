/- The masks used by the normal search are entirely checked tables.
   No injectivity of the directory or assumption on its distribution
   will be needed. -/
import TreeMoves
namespace FourByFour.Fence
open Schedule

variable {h i j t d : Nat} {m : Move}

theorem index_data (a : adjacent m.1 m.2=true) :
    index m<64 ∧ src (index m)=m.1 ∧ dst (index m)=m.2 := by
  have v : (List.range 16).all fun x => (List.range 16).all fun y =>
      !adjacent x y || (index (x,y)<64 && step (index (x,y))==(x,y)) := by
    decide +kernel
  have k : m.1<16 ∧ m.2<16 := by
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at a;exact a.1
  have g := List.all_eq_true.mp (List.all_eq_true.mp v m.1 (List.mem_range.mpr k.1))
    m.2 (List.mem_range.mpr k.2)
  simpa only [a,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,step,Prod.mk.injEq] using g

theorem recovers (a : adjacent m.1 m.2=true) : step (index m)=m :=
  Prod.ext (index_data a).2.1 (index_data a).2.2

theorem oneBit (a k : Nat) : (1 <<< a : Nat).testBit k = decide (a=k) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

theorem selected {f : Nat → Bool} (r : traverse f t h=true) (p : h.testBit i=true) :
    f i=true := by
  induction t generalizing h with
  | zero =>
    rw [traverse,beq_iff_eq] at r
    simp [r] at p
  | succ t ih =>
    by_cases k : h=0
    · simp [k] at p
    rw [traverse,ite_eq_right k,Bool.and_eq_true] at r
    by_cases a : h.log2=i
    · exact a ▸ r.1
    exact ih r.2 (by rw [Nat.testBit_xor,oneBit,decide_eq_false a,p];rfl)

theorem east_mask (a : i<16) (b : i%4<3) : (0x7777:Nat).testBit i=true := by
  have c : (List.range 16).all (fun j => (j%4≥3 || (0x7777:Nat).testBit j)) := by
    decide +kernel
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp c i (List.mem_range.mpr a))).resolve_left
    (fun h => (Nat.not_le.mpr b) (of_decide_eq_true h))

theorem west_mask (a : i<16) (b : 0<i%4) : (0xEEEE:Nat).testBit i=true := by
  have c : (List.range 16).all (fun j => (j%4==0 || (0xEEEE:Nat).testBit j)) := by
    decide +kernel
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp c i (List.mem_range.mpr a))).resolve_left
    (fun h => (Nat.ne_of_gt b) (eq_of_beq h))

theorem step_included (e : adjacent m.1 m.2=true)
    (a : h.testBit m.1=false) (b : h.testBit m.2=true) :
    (shifts h).testBit (index m)=true := by
  obtain ⟨x,y⟩ := m
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq] at e
  simp only at a b
  have c : (65535:Nat).testBit x=true := by
    have z : (List.range 16).all (65535:Nat).testBit := by decide +kernel
    exact List.all_eq_true.mp z _ (List.mem_range.mpr e.1.1)
  have u : (h ^^^ 65535).testBit x=true := by rw [Nat.testBit_xor,a,c];rfl
  rw [shifts,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,
    Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  obtain ⟨⟨i,j⟩,v⟩ := e
  rcases v with (⟨t,p|p⟩|p)|p
  · left;right
    have z : index (x,y)=x+32 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+32-32=x by omega,
      Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      show 1+x=y by omega,b,east_mask i (by omega),u]
    simp
  · left;left;right
    have z : index (x,y)=x+16 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+16-16=x by omega,
      Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft,
      show x-1=y by omega,b,west_mask i (by omega),u]
    simp [show x≥1 by omega]
  · right
    have z : index (x,y)=x+48 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+48-48=x by omega,
      Nat.testBit_and,Nat.testBit_shiftRight,show 4+x=y by omega,b,u]
    simp
  · left;left;left
    have z : index (x,y)=x := by simp [index,p]
    rw [z,Nat.testBit_and,Nat.testBit_shiftLeft,show x-4=y by omega,b,u]
    simp [show x≥4 by omega]
end FourByFour.Fence
