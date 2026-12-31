import PairGluing
import SignedChain

noncomputable section
namespace FourByFour.Signed.Data
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G] (f : Nat → G)

def s : Nat → G
  | 1 => f 8 * (f 3)⁻¹
  | 2 => f 6
  | 3 => f 10
  | 4 => (f 10)⁻¹ * f 11
  | 5 => f 15 * (f 18)⁻¹
  | 6 => f 18
  | 7 => f 21
  | 8 => (f 21)⁻¹ * f 22
  | _ => 1

def z := f 7 * f 7 * f 7

variable {f}

theorem eq0 (h : Facts f db 671) :
    s f 1 * s f 1 = 1 := by
  have e := Splice.extract h [8,-3,8,-3] [] 45 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq1 (h : Facts f db 671) :
    s f 1 * s f 2 * s f 1 = s f 2 * s f 1 * s f 2 := by
  have e := Splice.extract h [8,-3,6,8,-3] [6,8,-3,6] 270 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq2 (h : Facts f db 671) :
    s f 1 * s f 3 * s f 1 = s f 3 * z f := by
  have e := Splice.extract h [8,-3,10,8,-3] [10,7,7,7] 277 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq3 (h : Facts f db 671) :
    s f 1 * s f 4 * s f 1 = s f 4 * z f := by
  have e := Splice.extract h [8,-3,-10,11,8,-3] [-10,11,7,7,7] 284 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq4 (h : Facts f db 671) :
    s f 1 * s f 5 * s f 1 = s f 5 * z f := by
  have e := Splice.extract h [8,-3,15,-18,8,-3] [15,-18,7,7,7] 316 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq5 (h : Facts f db 671) :
    s f 1 * s f 6 * s f 1 = s f 6 * z f := by
  have e := Splice.extract h [8,-3,18,8,-3] [18,7,7,7] 349 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq6 (h : Facts f db 671) :
    s f 1 * s f 7 * s f 1 = s f 7 * z f := by
  have e := Splice.extract h [8,-3,21,8,-3] [21,7,7,7] 429 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq7 (h : Facts f db 671) :
    s f 1 * s f 8 * s f 1 = s f 8 * z f := by
  have e := Splice.extract h [8,-3,-21,22,8,-3] [-21,22,7,7,7] 450 12 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq8 (h : Facts f db 671) :
    s f 2 * s f 2 = 1 := by
  have e := Splice.extract h [6,6] [] 237 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq9 (h : Facts f db 671) :
    s f 2 * s f 3 * s f 2 = s f 3 * s f 2 * s f 3 := by
  have e := Splice.extract h [6,10,6] [10,6,10] 462 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq10 (h : Facts f db 671) :
    s f 2 * s f 4 * s f 2 = s f 4 * z f := by
  have e := Splice.extract h [6,-10,11,6] [-10,11,7,7,7] 465 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq11 (h : Facts f db 671) :
    s f 2 * s f 5 * s f 2 = s f 5 * z f := by
  have e := Splice.extract h [6,15,-18,6] [15,-18,7,7,7] 473 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq12 (h : Facts f db 671) :
    s f 2 * s f 6 * s f 2 = s f 6 * z f := by
  have e := Splice.extract h [6,18,6] [18,7,7,7] 471 9 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq13 (h : Facts f db 671) :
    s f 2 * s f 7 * s f 2 = s f 7 * z f := by
  have e := Splice.extract h [6,21,6] [21,7,7,7] 474 9 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq14 (h : Facts f db 671) :
    s f 2 * s f 8 * s f 2 = s f 8 * z f := by
  have e := Splice.extract h [6,-21,22,6] [-21,22,7,7,7] 487 17 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq15 (h : Facts f db 671) :
    s f 3 * s f 3 = 1 := by
  have e := Splice.extract h [10,10] [] 153 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq16 (h : Facts f db 671) :
    s f 3 * s f 4 * s f 3 * z f = s f 4 * s f 3 * s f 4 := by
  have e := Splice.extract h [10,-10,11,10,7,7,7] [-10,11,10,-10,11] 491 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq17 (h : Facts f db 671) :
    s f 3 * s f 5 * s f 3 = s f 5 * z f := by
  have e := Splice.extract h [10,15,-18,10] [15,-18,7,7,7] 571 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq18 (h : Facts f db 671) :
    s f 3 * s f 6 * s f 3 = s f 6 * z f := by
  have e := Splice.extract h [10,18,10] [18,7,7,7] 500 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq19 (h : Facts f db 671) :
    s f 3 * s f 7 * s f 3 = s f 7 * z f := by
  have e := Splice.extract h [10,21,10] [21,7,7,7] 505 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq20 (h : Facts f db 671) :
    s f 3 * s f 8 * s f 3 = s f 8 * z f := by
  have e := Splice.extract h [10,-21,22,10] [-21,22,7,7,7] 580 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq21 (h : Facts f db 671) :
    s f 4 * s f 4 = 1 := by
  have e := Splice.extract h [-10,11,-10,11] [] 245 0 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq22 (h : Facts f db 671) :
    s f 4 * s f 5 * s f 4 * z f = s f 5 * s f 4 * s f 5 := by
  have e := Splice.extract h [-10,11,15,-18,-10,11,7,7,7] [15,-18,-10,11,15,-18] 603 13 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq23 (h : Facts f db 671) :
    s f 4 * s f 6 * s f 4 = s f 6 * z f := by
  have e := Splice.extract h [-10,11,18,-10,11] [18,7,7,7] 618 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq24 (h : Facts f db 671) :
    s f 4 * s f 7 * s f 4 = s f 7 * z f := by
  have e := Splice.extract h [-10,11,21,-10,11] [21,7,7,7] 620 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq25 (h : Facts f db 671) :
    s f 4 * s f 8 * s f 4 = s f 8 * z f := by
  have e := Splice.extract h [-10,11,-21,22,-10,11] [-21,22,7,7,7] 624 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq26 (h : Facts f db 671) :
    s f 5 * s f 5 = 1 := by
  have e := Splice.extract h [15,-18,15,-18] [] 492 3 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq27 (h : Facts f db 671) :
    s f 5 * s f 6 * s f 5 * z f = s f 6 * s f 5 * s f 6 := by
  have e := Splice.extract h [15,-18,18,15,-18,7,7,7] [18,15,-18,18] 522 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq28 (h : Facts f db 671) :
    s f 5 * s f 7 * s f 5 = s f 7 * z f := by
  have e := Splice.extract h [15,-18,21,15,-18] [21,7,7,7] 626 8 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq29 (h : Facts f db 671) :
    s f 5 * s f 8 * s f 5 = s f 8 * z f := by
  have e := Splice.extract h [15,-18,-21,22,15,-18] [-21,22,7,7,7] 636 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq30 (h : Facts f db 671) :
    s f 6 * s f 6 = 1 := by
  have e := Splice.extract h [18,18] [] 67 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq31 (h : Facts f db 671) :
    s f 6 * s f 7 * s f 6 = s f 7 * s f 6 * s f 7 := by
  have e := Splice.extract h [18,21,18] [21,18,21] 649 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq32 (h : Facts f db 671) :
    s f 6 * s f 8 * s f 6 = s f 8 * z f := by
  have e := Splice.extract h [18,-21,22,18] [-21,22,7,7,7] 653 10 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq33 (h : Facts f db 671) :
    s f 7 * s f 7 = 1 := by
  have e := Splice.extract h [21,21] [] 72 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq34 (h : Facts f db 671) :
    s f 7 * s f 8 * s f 7 * z f = s f 8 * s f 7 * s f 8 := by
  have e := Splice.extract h [21,-21,22,21,7,7,7] [-21,22,21,-21,22] 656 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq35 (h : Facts f db 671) :
    s f 8 * s f 8 = 1 := by
  have e := Splice.extract h [-21,22,-21,22] [] 114 0 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq36 (h : Facts f db 671) :
    z f * z f = 1 := by
  have e := Splice.extract h [7,7,7,7,7,7] [] 658 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq37 (h : Facts f db 671) :
    f 1 * z f = s f 1 * f 6 := by
  have e := Splice.extract h [1,7,7,7] [8,-3,6] 659 13 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq38 (h : Facts f db 671) :
    f 2 * z f = f 1 * s f 3 := by
  have e := Splice.extract h [2,7,7,7] [1,10] 275 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq39 (h : Facts f db 671) :
    f 3 * z f = f 2 * s f 4 := by
  have e := Splice.extract h [3,7,7,7] [2,-10,11] 608 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq40 (h : Facts f db 671) :
    f 4 = f 3 * s f 5 := by
  have e := Splice.extract h [4] [3,15,-18] 329 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq41 (h : Facts f db 671) :
    f 5 = f 4 * s f 6 := by
  have e := Splice.extract h [5] [4,18] 69 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq42 (h : Facts f db 671) :
    f 7 * z f = f 6 * s f 3 := by
  have e := Splice.extract h [7,7,7,7] [6,10] 657 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq43 (h : Facts f db 671) :
    f 8 = f 7 * s f 4 := by
  have e := Splice.extract h [8] [7,-10,11] 226 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq44 (h : Facts f db 671) :
    f 9 = f 8 * s f 5 := by
  have e := Splice.extract h [9] [8,15,-18] 539 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq45 (f : Nat → G) :
    f 11 = f 10 * s f 4 := by
  have e := same f (u:=[11]) (v:=[10,-10,11]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq46 (h : Facts f db 671) :
    f 12 = s f 3 * f 14 := by
  have e := Splice.extract h [12] [10,14] 433 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq47 (h : Facts f db 671) :
    f 13 = s f 4 * f 16 := by
  have e := Splice.extract h [13] [-10,11,16] 660 1 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq48 (h : Facts f db 671) :
    f 14 * z f = f 13 * s f 8 := by
  have e := Splice.extract h [14,7,7,7] [13,-21,22] 664 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq49 (f : Nat → G) :
    f 15 = s f 5 * f 18 := by
  have e := same f (u:=[15]) (v:=[15,-18,18]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq50 (h : Facts f db 671) :
    f 16 * z f = f 15 * s f 7 := by
  have e := Splice.extract h [16,7,7,7] [15,21] 669 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq51 (h : Facts f db 671) :
    f 17 * z f = f 16 * s f 8 := by
  have e := Splice.extract h [17,7,7,7] [16,-21,22] 670 7 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq52 (h : Facts f db 671) :
    f 19 * z f = f 18 * s f 7 := by
  have e := Splice.extract h [19,7,7,7] [18,21] 671 5 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq53 (h : Facts f db 671) :
    f 20 = f 19 * s f 8 := by
  have e := Splice.extract h [20] [19,-21,22] 544 2 [] (by decide +kernel)
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem eq54 (f : Nat → G) :
    f 22 = f 21 * s f 8 := by
  have e := same f (u:=[22]) (v:=[21,-21,22]) rfl
  simpa only [Words.read, right, ←assoc, s, z] using! e

theorem laws (h : Facts f db 671) : Signs 9 (s f) (z f) := by
  refine ⟨eq36 h,?_,?_,?_⟩
  · intro i lo hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact eq0 h
    · exact eq8 h
    · exact eq15 h
    · exact eq21 h
    · exact eq26 h
    · exact eq30 h
    · exact eq33 h
    · exact eq35 h
  · intro i lo hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (eq1 h)
    · exact .inl (eq9 h)
    · exact .inr (eq16 h)
    · exact .inr (eq22 h)
    · exact .inr (eq27 h)
    · exact .inl (eq31 h)
    · exact .inr (eq34 h)
  · intro i j lo gap hi
    have e : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · have w : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl
      · exact eq2 h
      · exact eq3 h
      · exact eq4 h
      · exact eq5 h
      · exact eq6 h
      · exact eq7 h
    · have w : j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl|rfl
      · exact eq10 h
      · exact eq11 h
      · exact eq12 h
      · exact eq13 h
      · exact eq14 h
    · have w : j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl|rfl
      · exact eq17 h
      · exact eq18 h
      · exact eq19 h
      · exact eq20 h
    · have w : j=6 ∨ j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl|rfl
      · exact eq23 h
      · exact eq24 h
      · exact eq25 h
    · have w : j=7 ∨ j=8 := by omega
      rcases w with rfl|rfl
      · exact eq28 h
      · exact eq29 h
    · have w : j=8 := by omega
      rcases w with rfl
      · exact eq32 h

theorem generates (h : Facts f db 671) (i : Nat) (hi : i∈alphabet 22) :
    Span 9 (s f) (z f) (f i) := by
  let P := Span 9 (s f) (z f)
  have remove {x y : G} (e : x * z f=y) (hy : P y) : P x := by
    rw [←e] at hy
    have t := Span.mul hy (Span.extra (n:=9) (s:=s f) (z:=z f))
    rwa [assoc,eq36 h,right] at t
  have s1 : P (s f 1) := .step 1 (by decide) (by decide)
  have s2 : P (s f 2) := .step 2 (by decide) (by decide)
  have s3 : P (s f 3) := .step 3 (by decide) (by decide)
  have s4 : P (s f 4) := .step 4 (by decide) (by decide)
  have s5 : P (s f 5) := .step 5 (by decide) (by decide)
  have s6 : P (s f 6) := .step 6 (by decide) (by decide)
  have s7 : P (s f 7) := .step 7 (by decide) (by decide)
  have s8 : P (s f 8) := .step 8 (by decide) (by decide)
  have g6 : P (f 6) := s2
  have g1 : P (f 1) := remove (eq37 h) (Span.mul s1 g6)
  have g2 : P (f 2) := remove (eq38 h) (Span.mul g1 s3)
  have g3 : P (f 3) := remove (eq39 h) (Span.mul g2 s4)
  have g4 : P (f 4) := by rw [eq40 h]; exact Span.mul g3 s5
  have g5 : P (f 5) := by rw [eq41 h]; exact Span.mul g4 s6
  have g7 : P (f 7) := remove (eq42 h) (Span.mul g6 s3)
  have g8 : P (f 8) := by rw [eq43 h]; exact Span.mul g7 s4
  have g9 : P (f 9) := by rw [eq44 h]; exact Span.mul g8 s5
  have g10 : P (f 10) := s3
  have g11 : P (f 11) := by rw [eq45 f]; exact Span.mul g10 s4
  have g18 : P (f 18) := s6
  have g15 : P (f 15) := by rw [eq49 f]; exact Span.mul s5 g18
  have g16 : P (f 16) := remove (eq50 h) (Span.mul g15 s7)
  have g13 : P (f 13) := by rw [eq47 h]; exact Span.mul s4 g16
  have g14 : P (f 14) := remove (eq48 h) (Span.mul g13 s8)
  have g12 : P (f 12) := by rw [eq46 h]; exact Span.mul s3 g14
  have g17 : P (f 17) := remove (eq51 h) (Span.mul g16 s8)
  have g19 : P (f 19) := remove (eq52 h) (Span.mul g18 s7)
  have g20 : P (f 20) := by rw [eq53 h]; exact Span.mul g19 s8
  have g21 : P (f 21) := s7
  have g22 : P (f 22) := by rw [eq54 f]; exact Span.mul g21 s8
  change i∈[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20
  · exact g21
  · exact g22

theorem bound (h : Facts f db 45) : Bound f (alphabet 22) 725760 :=
  bound_words (laws (finish h)) (by decide) (generates (finish h))

#print axioms bound
end FourByFour.Signed.Data
