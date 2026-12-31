/- Four bits per occupied site. For equal physical endpoints the
   stored numbers agree, even if two different starting tags coincide. -/
import NormalMask

namespace FourByFour.Fence
open Schedule
variable {i j n k b h a : Nat}

def bit (b i k : Nat) := b.testBit (4*i+k)

theorem window (b i j n : Nat) (hk : k<4) :
    ((((b >>> (4*i)) &&& 15) <<< (4*j))).testBit (4*n+k) =
      (decide (n=j) && bit b i k) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    show (15:Nat)=2^4-1 by rfl,Nat.testBit_two_pow_sub_one]
  rcases Nat.lt_trichotomy n j with lt|eq|gt
  · rw [decide_eq_false (show ¬4*n+k≥4*j by omega),decide_eq_false (Nat.ne_of_lt lt)]
    rfl
  · subst n
    rw [show 4*j+k-4*j=k by omega,decide_eq_true hk,
        decide_eq_true (show 4*j+k≥4*j by omega)]
    simp [bit]
  · rw [decide_eq_false (show ¬4*n+k-4*j<4 by omega),decide_eq_false (Nat.ne_of_gt gt)]
    simp

theorem update_bit (b i j : Nat) (hk : k<4) :
    bit (goTiles b i) j k = ((bit b j k ^^ (decide (j=src i) && bit b (src i) k)) ||
      (decide (j=dst i) && bit b (src i) k)) := by
  unfold goTiles bit
  rw [Nat.testBit_or,Nat.testBit_xor,window _ _ _ _ hk,window _ _ _ _ hk]
  rfl

structure Encoded (s t : Board) (p : Script) (seed b h : Nat) : Prop where
  holes : ∀ j, j<16 → (h.testBit j=true ↔ j∉t)
  empty : ∀ j, j<16 → j∉t → ∀ k, k<4 → bit b j k=false
  labels : ∀ a∈s, ∀ k, k<4 → bit b (trace a p) k = bit seed a k

def initOK (v : Board) (seed h : Nat) :=
  (List.range 16).all fun j => ((h.testBit j)==v.contains j) &&
    (!(v.contains j) || ((seed >>> (4*j)) &&& 15)==0)

theorem joint_digits {b' : Nat}
    (e : ∀ j, j<16 → ∀ k, k<4 → bit b j k=bit b' j k) :
    b%2^64=b'%2^64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : j<64
  · have r := e (j/4) (by omega) (j%4) (by omega)
    unfold bit at r
    rw [Nat.div_add_mod] at r
    rw [r]
  · rw [decide_eq_false l];rfl

end FourByFour.Fence
