/- Split large finite tests at an initial prefix. A failed fan-out
   check leaves the node intact and obliges the caller to check it. -/
import Tickets
namespace FourByFour.Fence
open Schedule

structure Node where
  left : Nat
  b : Nat
  h : Nat
  d : Nat
  path : Script
  deriving DecidableEq

def Node.children (x : Node) := shifts x.h &&& x.d

def Node.stepTo (x : Node) (i : Nat) : Node :=
  ⟨x.left-1,goTiles x.b i,goHoles x.h i,enable x.d i,step i::x.path⟩

def indices : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n =>
    if n=0 then [] else
    let i := n.log2
    i :: indices k (n ^^^ (1 <<< i))

def openNodes (limit : Nat) : Nat → Node → List Node
  | 0,x => [x]
  | k+1,x =>
    if x.left=0 ∨ x.left+5≤limit then [x] else
    if traverse (fun _ => true) 12 x.children then
      (indices 12 x.children).flatMap fun i => openNodes limit k (x.stepTo i)
    else [x]

def passes (limit : Nat) (d : List Sheet) (x : Node) :=
  search (gate limit d) x.left x.b x.h x.d x.path

theorem traverse_all {h k : Nat} {f : Nat → Bool}
    (t : traverse (fun _ => true) k h=true)
    (a : ∀ i∈indices k h, f i=true) : traverse f k h=true := by
  induction k generalizing h with
  | zero => exact t
  | succ k ih =>
    by_cases e : h=0
    · simp [traverse,e]
    rw [traverse,ite_eq_right e,Bool.and_eq_true] at t ⊢
    rw [indices,ite_eq_right e] at a
    exact ⟨a _ (List.mem_cons_self ..),ih t.2 (fun i u => a _ (List.mem_cons_of_mem _ u))⟩

theorem join_front {limit k : Nat} {d : List Sheet} {x : Node}
    (a : (openNodes limit k x).all (passes limit d)=true) : passes limit d x=true := by
  induction k generalizing x with
  | zero => exact List.all_eq_true.mp a _ (List.mem_cons_self ..)
  | succ k ih =>
    rw [openNodes] at a
    split at a
    · exact List.all_eq_true.mp a _ (List.mem_cons_self ..)
    rename_i hi
    split at a
    · rename_i full
      obtain ⟨l,b,h,g,w⟩ := x
      cases l with
      | zero => exact (hi (.inl rfl)).elim
      | succ l =>
        have r : ¬ 5+(l+1)≤limit := fun e => hi (.inr ((Nat.add_comm 5 (l+1)) ▸ e))
        change search _ (l+1) b h g w=true
        rw [search,gate,ite_eq_right r,Bool.true_and]
        apply traverse_all full
        intro i e
        apply ih (x:=(Node.mk (l+1) b h g w).stepTo i)
        exact List.all_eq_true.mpr (fun z u =>
          List.all_eq_true.mp a _ (List.mem_flatMap.mpr ⟨i,e,u⟩))
    · exact List.all_eq_true.mp a _ (List.mem_cons_self ..)

theorem all_true {α : Type} {x : α} {xs : List α} {f : α → Bool}
    (a : f x=true) (b : xs.all f=true) : (x::xs).all f=true :=
  Bool.and_eq_true_iff.mpr ⟨a,b⟩

#print axioms join_front
end FourByFour.Fence
