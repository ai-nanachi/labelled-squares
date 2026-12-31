/- Unit edges in an integer product. A genuine four-cycle with two
   distinct diagonals is a coordinate square. Every mixed corner is
   one of its four vertices. -/
import BoxCost

namespace LabelledSquare.Box
variable {D : Type} {x y z r : Vtx D} {a b : D}

def Next (x y : Vtx D) :=
  ∃ d, Off d x y ∧ (x d + 1 = y d ∨ y d + 1 = x d)
def Tight (x y : Vtx D) :=
  ∀ d, x d ≤ y d + 1 ∧ y d ≤ x d + 1
def Mixed (x z w : Vtx D) :=
  ∀ d, w d = x d ∨ w d = z d

theorem Next.tight (h : Next x y) : Tight x y := by
  obtain ⟨a,g,k⟩ := h
  intro i
  by_cases e : i=a
  · subst i;omega
  have := g i e;omega

theorem Next.symm (h : Next x y) : Next y x := by
  obtain ⟨a,g,k⟩ := h
  exact ⟨a,g.symm,k.symm⟩

theorem Off.dims {c : D} (h : Off a x y) (g : Off b y z)
    (e : x c≠z c) : c=a ∨ c=b := by
  by_contra k;rw [not_or] at k
  exact e ((h c k.1).trans (g c k.2))

theorem axes [DecidableEq D] (p : Next x y) (q : Next y z) (u : Next x r) (v : Next r z)
    (e : x≠z) (f : y≠r) :
    ∃ a b, a≠b ∧ Off a x y ∧ Off b y z ∧ Off b x r ∧ Off a r z := by
  have ur := u.tight
  have vr := v.tight
  obtain ⟨a,ga,sa⟩ := p
  obtain ⟨b,gb,sb⟩ := q
  obtain ⟨c,gc,_⟩ := u
  obtain ⟨d,gd,_⟩ := v
  by_cases ab : a=b
  · subst b
    have diff : x a≠z a := fun k => e ((ga.trans gb).eq k)
    have := ur a;have := vr a
    have ca : a=c := by
      by_contra k
      have := gc a k
      omega
    subst c
    exact (f ((ga.symm.trans gc).eq (by omega))).elim
  have l : x a≠z a := by have := gb a ab;omega
  have k : x b≠z b := by have := ga b (Ne.symm ab);omega
  rcases gc.dims gd l with ac|ad <;> rcases gc.dims gd k with bc|bd
  · exact (ab (ac.trans bc.symm)).elim
  · subst c;subst d
    exact (f ((ga.symm.trans gc).eq ((gb a ab).trans (gd a ab).symm))).elim
  · subst c;subst d;exact ⟨a,b,ab,ga,gb,gc,gd⟩
  · exact (ab (ad.trans bd.symm)).elim

theorem quad [DecidableEq D] (p : Next x y) (q : Next y z) (u : Next x r) (v : Next r z)
    (e : x≠z) (f : y≠r) :
    Tight x z ∧ Mixed x z y ∧ Mixed x z r ∧
      ∀ w, Mixed x z w → w=x ∨ w=y ∨ w=r ∨ w=z := by
  obtain ⟨a,b,ab,h,g,j,k⟩ := axes p q u v e f
  have ba := Ne.symm ab
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    by_cases m : d=a
    · subst d; rw [← g a ab];exact p.tight a
    · rw [h d m];exact q.tight d
  · intro d
    by_cases m : d=a
    · subst d;exact Or.inr (g a ab)
    · exact Or.inl (h d m).symm
  · intro d
    by_cases m : d=b
    · subst d;exact Or.inr (k b ba)
    · exact Or.inl (j d m).symm
  intro w t
  have out (d : D) (a' : d≠a) (b' : d≠b) : w d=x d := by
    rw [h d a',g d b']
    exact (t d).elim (fun m => m.trans ((h d a').trans (g d b'))) id
  rcases t a with ca|ca <;> rcases t b with cb|cb
  · left
    funext d
    by_cases da : d=a
    · subst d;exact ca
    by_cases db : d=b
    · subst d;exact cb
    exact out d da db
  · right;right;left
    funext d
    by_cases da : d=a
    · subst d;exact ca.trans (j a ab)
    by_cases db : d=b
    · subst d;exact cb.trans (k b ba).symm
    exact (out d da db).trans (j d db)
  · right;left
    funext d
    by_cases da : d=a
    · subst d;exact ca.trans (g a ab).symm
    by_cases db : d=b
    · subst d;exact cb.trans (h b ba)
    exact (out d da db).trans (h d da)
  · right;right;right
    funext d
    by_cases da : d=a
    · subst d;exact ca
    by_cases db : d=b
    · subst d;exact cb
    exact (out d da db).trans ((h d da).trans (g d db))

end LabelledSquare.Box
