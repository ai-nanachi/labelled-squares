import GroupResult
noncomputable section
/- Three interval identities certify the winding equations for
   every number of ranks. They also cover the zero-length moves. -/

namespace FourByFour.Book.Trace
open FourByFour.Strip
variable {g h p q r s i j : Nat}

theorem effect (l : p≤q) (g i : Nat) : (hop g p q).step i=rankMove p q i := by
  rw [hop,dite_eq_left l]

theorem bill (l : p≤q) (g i j : Nat) : (hop g p q).charge i j=cross g p q i j := by
  rw [hop,dite_eq_left l]

theorem empty (g p : Nat) : hop g p p=1 := by
  refine (show hop g p p=hop 0 p p from ?_).trans (fixed p)
  apply ext
  · intro i;rw [effect (Nat.le_refl _),effect (Nat.le_refl _)]
  · intro i j;rw [bill (Nat.le_refl _),bill (Nat.le_refl _)]
    unfold cross;repeat' first | split | omega

/-- Pulling back the mover and the crossed interval separately
    suffices to transport either sign of a hop. -/
theorem pull {u v : Nat} (g : Nat) (f : Nat → Nat)
    (one : ∀ k, f k=u ↔ k=p)
    (side : ∀ k, u<f k ∧ f k≤v ↔ p<k ∧ k≤q) (i j : Nat) :
    cross g u v (f i) (f j)=cross g p q i j := by
  simp only [cross,one,side]

theorem splitMove (l : p≤q) (u : q<r) (v : r≤s) (i : Nat) :
    rankMove r s (rankMove p q i)=rankMove p q (rankMove r s i) := by
  unfold rankMove
  by_cases e : i≤q <;> repeat' first | omega | split

theorem nestedMove (u : p<r) (v : r≤s) (w : s≤q) (i : Nat) :
    rankMove (r-1) (s-1) (rankMove p q i)=rankMove p q (rankMove r s i) := by
  unfold rankMove
  repeat' first | omega | split

theorem interleavedMove (u : p<r) (v : r≤q) (w : q≤s) (i : Nat) :
    rankMove (r-1) s (rankMove p q i)=rankMove p (q-1) (rankMove r s i) := by
  unfold rankMove
  repeat' first | omega | split

theorem apart (l : p≤q) (u : q<r) (v : r≤s) (g h : Nat) :
    hop g p q * hop h r s = hop h r s * hop g p q := by
  apply ext
  · intro i
    simp only [step_prod,effect l,effect v]
    exact splitMove l u v _
  · intro i j
    simp only [weight_prod,effect l,effect v,bill l,bill v]
    have a : ∀ k, rankMove p q k=r ↔ k=r := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have b : ∀ k, r<rankMove p q k ∧ rankMove p q k≤s ↔ r<k ∧ k≤s := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have c : ∀ k, rankMove r s k=p ↔ k=p := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have d : ∀ k, p<rankMove r s k ∧ rankMove r s k≤q ↔ p<k ∧ k≤q := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    rw [pull h _ a b,pull g _ c d,Int.add_comm]

theorem nested (u : p<r) (v : r≤s) (w : s≤q) (g h : Nat) :
    hop g p q * hop h (r-1) (s-1) = hop h r s * hop g p q := by
  have l : p≤q := by omega
  have t : r-1≤s-1 := by omega
  apply ext
  · intro i
    simp only [step_prod,effect l,effect v,effect t]
    exact nestedMove u v w _
  · intro i j
    simp only [weight_prod,effect l,effect v,bill l,bill v,bill t]
    have a : ∀ k, rankMove p q k=r-1 ↔ k=r := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have b : ∀ k, r-1<rankMove p q k ∧ rankMove p q k≤s-1 ↔ r<k ∧ k≤s := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have c : ∀ k, rankMove r s k=p ↔ k=p := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have d : ∀ k, p<rankMove r s k ∧ rankMove r s k≤q ↔ p<k ∧ k≤q := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    rw [pull h _ a b,pull g _ c d,Int.add_comm]

/-- When the intervals interleave, the two movers meet in one
    order only. Opposite types give cancelling contributions. -/
theorem crossBalance (u : p<r) (v : r≤q) (i j s : Nat) (a : Int) :
    (if i=p ∧ p<j ∧ j≤q then a else 0) +
    (if j=r ∧ (i=p ∨ r<i ∧ i≤s) then -a else 0) =
    (if j=r ∧ r<i ∧ i≤s then -a else 0) +
    (if i=p ∧ p<j ∧ j≤q ∧ j≠r then a else 0) := by
  by_cases x : i=p
  · subst i
    by_cases y : j=r
    · subst j;simp [u,v,Nat.not_lt_of_le (Nat.le_of_lt u),Int.add_right_neg]
    · simp [y]
  · simp [x]

theorem interleaved (u : p<r) (v : r≤q) (w : q≤s) (e : g=1 ↔ h≠1) :
    hop g p q * hop h (r-1) s = hop h r s * hop g p (q-1) := by
  have l : p≤q := by omega
  have m : p≤q-1 := by omega
  have t : r-1≤s := by omega
  have t' : r≤s := by omega
  apply ext
  · intro i
    simp only [step_prod,effect l,effect m,effect t,effect t']
    exact interleavedMove u v w _
  · intro i j
    simp only [weight_prod,effect l,effect t',bill l,bill m,bill t,bill t']
    have a : ∀ k, rankMove p q k=r-1 ↔ k=r := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have b : ∀ k, r-1<rankMove p q k ∧ rankMove p q k≤s ↔ k=p ∨ r<k ∧ k≤s := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have c : ∀ k, rankMove r s k=p ↔ k=p := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    have d : ∀ k, p<rankMove r s k ∧ rankMove r s k≤q-1 ↔ p<k ∧ k≤q ∧ k≠r := by
      intro k;unfold rankMove;split <;> repeat' first | split | omega
    by_cases z : g=1
    · have x := e.mp z
      simp only [cross,ite_eq_left z,ite_eq_right x,a,b,c,d]
      exact crossBalance u v j i s (-1)
    · have x : h=1 := by omega
      simp only [cross,ite_eq_right z,ite_eq_left x,a,b,c,d]
      exact crossBalance u v i j s 1

#print axioms apart
#print axioms nested
#print axioms interleaved
end FourByFour.Book.Trace

/- Original file WindChart.lean -/
section FileWindChart
/- Verifying the crossed integral coordinates on each presentation.
   The finite tests cover their entire support. -/
namespace FourByFour.Book
open FourByFour.Strip FourByFour.Strip.Grp
abbrev Jump := Nat × Nat × Nat

def shape12 (i : Nat) : Jump := (i/256,i/16%16,i%16)
def shape13 (i : Nat) : Jump :=
  let (p,q) := Full.positions[i-1]?.getD (0,0)
  ((p+q-1)/8,p,q)
def tracing (a : Jump) := Trace.hop a.1 a.2.1 a.2.2
def lens (s : Catalogue) (J : Nat → Jump) (i : Nat) :=
  if i ∈ s.keys then tracing (J i) else 1

/- An inactive code may denote any length-zero interval.
   Reversal of the equation is allowed. Every active symbol is
   checked against its actual rank triple. -/
def hasHop (s : Catalogue) (J : Nat → Jump) (k g p q : Nat) : Bool :=
  if k ∈ s.keys then J k == (g,p,q) else p==q

theorem hasHop_sound {s : Catalogue} {J : Nat → Jump} {k g p q : Nat}
    (h : hasHop s J k g p q=true) : lens s J k=Trace.hop g p q := by
  unfold lens hasHop at *
  split at h <;> rename_i v
  · rw [ite_eq_left v,eq_of_beq h];rfl
  · rw [ite_eq_right v,eq_of_beq h,Trace.empty]

def template (f : Nat → Nat → Nat → Nat → Bool) (a b c d g p q h r t : Nat) :=
  decide (p≤q ∧ p<r ∧ r≤t) && f a g p q && f c h r t &&
    ((decide (q<r) && f b h r t && f d g p q) ||
     (decide (t≤q) && f b h (r-1) (t-1) && f d g p q) ||
     (decide (r≤q ∧ q≤t ∧ (g=1 ↔ h≠1)) && f b h (r-1) t && f d g p (q-1)))

theorem template_sound {s : Catalogue} {J : Nat → Jump} {a b c d g p q h r t : Nat}
    (v : template (hasHop s J) a b c d g p q h r t=true) :
    lens s J a*lens s J b=lens s J c*lens s J d := by
  simp only [template,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨l,u,w⟩,ha⟩,hc⟩,z⟩ := v
  rw [hasHop_sound ha,hasHop_sound hc]
  rcases z with (⟨⟨e,y⟩,k⟩|⟨⟨e,y⟩,k⟩)|⟨⟨⟨e,x,j⟩,y⟩,k⟩
  · rw [hasHop_sound y,hasHop_sound k]
    exact Trace.apart l e w g h
  · rw [hasHop_sound y,hasHop_sound k]
    exact Trace.nested u w e g h
  · rw [hasHop_sound y,hasHop_sound k]
    exact Trace.interleaved u e x j

def forward (s : Catalogue) (J : Nat → Jump) (a b c d : Nat) :=
  let x := J a
  let y := if c=0 then ((J b).1,x.2.2,x.2.2) else J c
  template (hasHop s J) a b c d x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

theorem forward_sound {s : Catalogue} {J : Nat → Jump} {a b c d : Nat}
    (v : forward s J a b c d=true) :
    lens s J a*lens s J b=lens s J c*lens s J d := by
  unfold forward at v
  exact template_sound v

def localTest (s : Catalogue) (J : Nat → Jump) (c : Cell) :=
  forward s J c.1 c.2.1 c.2.2.1 c.2.2.2 || forward s J c.2.2.1 c.2.2.2 c.1 c.2.1

theorem coordinate_model (s : Catalogue) (J : Nat → Jump) (nz : 0∉s.keys)
    (h : s.rows.all (localTest s J)=true) : Model s (lens s J) := by
  refine ⟨ite_eq_right nz,fun _ h => ite_eq_right h,?_⟩
  rintro ⟨a,b,c,d⟩ mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ mem) with v|v
  · exact forward_sound v
  · exact (forward_sound v).symm

set_option maxHeartbeats 2000000
theorem matches12 : cells12.all (localTest book12 shape12)=true := by decide +kernel
theorem matches13 : cells13.all (localTest book13 shape13)=true := by decide +kernel

theorem record12 : Model book12 (lens book12 shape12) :=
  coordinate_model _ _ (by decide +kernel) matches12
theorem record13 : Model book13 (lens book13 shape13) :=
  coordinate_model _ _ (by decide +kernel) matches13

def t12 := book12.eval record12
def t13 := book13.eval record13
theorem s12 {i : Nat} (h : i∈keys12) :
    t12.f (book12.sym i) = Trace.hop (i/256) (i/16%16) (i%16) :=
  (book12.symbol record12 i).trans (ite_eq_left h)
theorem s13 {i : Nat} (h : i∈keys13) :
    t13.f (book13.sym i) = tracing (shape13 i) :=
  (book13.symbol record13 i).trans (ite_eq_left h)
#print axioms record12
#print axioms record13
end FourByFour.Book
end FileWindChart
