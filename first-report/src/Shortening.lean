/- A shortest nonzero homology class admits no cancellation, even
   across a run of independent moves or at a rotated cutting point. -/
import Forbidden

namespace FourByFour.Schedule
open FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Realize LabelledSquare.Hull

variable {w p q : Script} {m : Move} {t s : Board} {a b c d : Nat}

theorem splitPlay (e : play s (p++q)=some t) :
    ∃ r, play s p=some r ∧ play r q=some t := by
  induction p generalizing s with
  | nil => exact ⟨s,rfl,e⟩
  | cons m p ih =>
    obtain ⟨u,v,z,j⟩ := Spin.play_cons e
    obtain ⟨r,h,k⟩ := ih j
    refine ⟨r,?_,k⟩
    rw [play,ite_eq_left];exact h
    simp [u,v,z]

theorem cost_cons (s : Board) (a b : Nat) (w : Script) :
    count 13 s ((a,b)::w) = price (code 13 s) (code 13 (go s a b)) +
      count 13 (go s a b) w := by
  simp only [count,sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]

theorem shorten (g : Motion.Good s) (sz : s.length=13)
    (e : play s (m::w)=some t) (k : back m w=true) :
    ∃ q, play s q=some t ∧ q.length+2=w.length+1 ∧ count 13 s (m::w)=count 13 s q := by
  obtain ⟨a,b⟩ := m
  induction w generalizing s with
  | nil => contradiction
  | cons u w ih =>
    obtain ⟨l,d⟩ := unstep g sz e
    obtain ⟨c,f⟩ := u
    obtain ⟨v,z⟩ := unstep l.valid l.size' d
    rw [back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at k
    rcases k with h|⟨indep,k⟩
    · simp only [opposite,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [l.undo] at z
      refine ⟨w,z,rfl,?_⟩
      rw [cost_cons,cost_cons,l.undo,←add_assoc,
        price_cancel (code_valid g sz) (code_valid l.valid l.size') (next_play l),zero_add]
    · simp only [apart,Bool.and_eq_true,bne_iff_ne] at indep
      obtain ⟨⟨⟨ac,af⟩,bc⟩,bf⟩ := indep
      have j := l.reverse.survives v bc af
      rw [l.undo] at j
      have h := j.survives l ac.symm bf.symm
      have align := l.twoWays j ac
      have u : play (go s c f) ((a,b)::w)=some t := by
        rw [runStep h,←align,z]
      obtain ⟨r,y,num,ok⟩ := ih j.valid j.size' u k
      refine ⟨(c,f)::r,by rw [runStep j,y],by simp;omega,?_⟩
      have eq := price_square (code_valid g sz) (code_valid l.valid l.size')
        (code_valid j.valid j.size') (code_valid v.valid v.size')
        (next_play l) (next_play v) (next_play j) (by rw [align];exact next_play h)
      rw [cost_cons,cost_cons,←add_assoc,eq,add_assoc,align,cost_cons,←ok,cost_cons]

structure Essential (s : Board) (w : Script) : Prop where
  good : Motion.Good s
  size : s.length=13
  eight : w.length=8
  loop : play s w=some s
  nz : count 13 s w ≠ 0

theorem Essential.rotate (h : Essential s (p++q)) : ∃ t, Essential t (q++p) := by
  obtain ⟨r,u,v⟩ := splitPlay h.loop
  obtain ⟨g,sz⟩ := runEnd h.good h.size u
  refine ⟨r,g,sz,?_,(Spin.play_append v p).trans u,?_⟩
  · simpa [List.length_append,Nat.add_comm] using h.eight
  · rw [count_add 13 v,add_comm,←count_add 13 u]
    exact h.nz

theorem Essential.front (h : Essential s (m::w)) : back m w=false := by
  by_contra! bad
  obtain ⟨r,q,v,e⟩ := shorten h.good h.size h.loop (by simpa using bad)
  have l := h.eight
  rw [List.length_cons] at l
  exact h.nz (e.trans (LabelledSquare.Shortest.short_sum h.good h.size q (by omega)))

theorem Essential.cyclic (h : Essential s w) : loopCut w=false := by
  rw [loopCut,List.any_eq_false]
  intro i _
  have u : Essential s (w.take i ++ w.drop i) := by rw [List.take_append_drop];exact h
  obtain ⟨r,g⟩ := Essential.rotate (p:=w.take i) (q:=w.drop i) u
  generalize w.drop i ++ w.take i=z at g ⊢
  cases z with
  | nil => simp [cut]
  | cons m w => simp [cut,g.front]

theorem flipApart (h : apart m (a,b)=true) : apart (opposite m) (a,b)=true := by
  simp only [apart,opposite,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.2,h.2⟩,h.1.1.1⟩,h.1.1.2⟩

theorem backwards (r : Script) (h : back m q=true) (e : back (opposite m) r=true) :
    ∃ u v, q.reverse++r=u++opposite m::v ∧ back (opposite m) v=true := by
  induction q generalizing r with
  | nil => contradiction
  | cons a q ih =>
    rw [back,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
    rcases h with eq|⟨j,k⟩
    · subst a;exact ⟨q.reverse,r,by simp,e⟩
    have t : back (opposite m) (a::r)=true := by
      obtain ⟨i,d⟩ := a
      rw [back,Bool.or_eq_true]
      exact .inr (Bool.and_eq_true_iff.mpr ⟨flipApart j,e⟩)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::r) k t

theorem Essential.clear (h : Essential s w) : Clear w := by
  intro l m r z
  by_contra! bad
  have k : back (opposite m) (m::r)=true := by
    obtain ⟨a,b⟩ := m
    simp [back,opposite]
  obtain ⟨u,v,j,g⟩ := backwards (m::r) (by simpa using bad : back m l.reverse=true) k
  rw [List.reverse_reverse] at j
  rw [z,j] at h
  obtain ⟨_,t⟩ := h.rotate
  have q : back (opposite m) (v++u)=false := t.front
  have more (m : Move) (l : Script) (a : back m l=true) : back m (l++u)=true := by
    induction l with
    | nil => contradiction
    | cons b l ih =>
      rw [back,Bool.or_eq_true,Bool.and_eq_true] at a
      rw [List.cons_append,back,Bool.or_eq_true,Bool.and_eq_true]
      exact a.imp_right fun c => ⟨c.1,ih c.2⟩
  exact Bool.false_ne_true (q.symm.trans (more _ _ g))

end FourByFour.Schedule
