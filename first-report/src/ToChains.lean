/- The value of one directed edge in actual singular chains modulo
   singular boundaries. The three cellular relations hold without any
   enumeration of the boards. -/
import CommonCell

noncomputable section
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Corners LabelledSquare.Hull LabelledSquare.Motion
open Reading Box
variable {n a b c d : ℕ} {s t : FourByFour.Board} {p : Sites n}
  {x y : V n} {m : D n} {w : List Move}

def code (n : ℕ) (s : FourByFour.Board) : V n :=
  if e : s.length=n then encoded (seats s e) else fun _ => 0

theorem code_of (full : List.ofFn p = s) : code n s = encoded p := by
  have h : s.length=n := by rw [← full,List.length_ofFn]
  rw [code,dite_eq_left h,seats_eq full h]

theorem code_list (h : s.length=n) : Corners.list (code n s) = s := by
  rw [code_of (seats_list s h),Corners.list,num_encoded,seats_list]

theorem code_valid (g : FourByFour.Motion.Good s) (h : s.length=n) :
    Valid (code n s) := by
  rw [code_of (seats_list s h)]
  have e := onBoard g h
  refine ⟨fun a => digit_le (e.bound a.1) a.2,?_⟩
  rw [num_encoded]
  exact e.inj

theorem at_code {q : DF n} (h : At q x) : code n (Corners.list x) = x := by
  rw [Corners.list,code_of (p:=num x) rfl]
  funext a
  obtain ⟨i,d⟩ := a
  have u := h.bound (i,0)
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    simp [encoded,digit,num] <;> omega

theorem next_play (l : Legal n s a b) : Next (code n s) (code n (go s a b)) := by
  let p := seats s l.size
  have h : OnBoard p s := onBoard l.board l.size
  have f : List.ofFn p=s := seats_list s l.size
  have g : List.ofFn (after p (a,b))=go s a b := by
    rw [go,← f,List.map_ofFn];rfl
  obtain ⟨i,e⟩ := List.mem_ofFn.mp (show a∈List.ofFn p by rw [f];exact l.fromSite)
  obtain ⟨d,k,m⟩ := Measurement.one_axis h l.edge e
  rw [code_of f,code_of g]
  have ne : encoded p≠encoded (after p (a,b)) := by
    intro eq
    have u := congrArg num eq
    rw [num_encoded,num_encoded] at u
    have v := congrFun u i
    simp [after,jump,e] at v
    exact (Spin.adj_data l.edge).2.2.1 v
  have u := Measurement.in_cell h l.edge l.intoHole
  have u₀ := u 0
  have u₁ := u 1
  dsimp only at u₀ u₁
  have x₀ : nearest (Measurement.drift (h.edge l.edge l.intoHole) 0) = encoded p := by
    rw [Measurement.drift_start h,nearest_layout h]
  have x₁ : nearest (Measurement.drift (h.edge l.edge l.intoHole) 1) = encoded (after p (a,b)) := by
    rw [Measurement.drift_end (h.next l.edge l.intoHole),nearest_layout (h.next l.edge l.intoHole)]
  rw [x₀] at u₀
  rw [x₁] at u₁
  have de : encoded p d≠encoded (after p (a,b)) d := fun z => ne (k.eq z)
  have := u₀.close u₁ d
  have := u₁.close u₀ d
  exact ⟨d,k,by omega⟩

def token (n : ℕ) (d : Dart) : Chain.Target (DF n) := price (code n d.src) (code n d.dst)
def sum (n : ℕ) (u : Line) : Chain.Target (DF n) := (u.map (token n)).sum
def count (n : ℕ) (s : FourByFour.Board) (w : List Move) := sum n (traceLine s w)

theorem sum_append (u v : Line) : sum n (u++v) = sum n u + sum n v := by
  simp [sum]

theorem count_add (n : ℕ) (e : play s w=some t) (u : List Move) :
    count n s (w++u)=count n s w+count n t u := by
  rw [count,walkSum e,sum_append];rfl

theorem two (l : Legal n s a b) (k : Legal n (go s a b) c d)
    {u v j i : ℕ} (q : Legal n s u v) (g : Legal n (go s u v) j i)
    (same : go (go s a b) c d=go (go s u v) j i) :
    count n s [(a,b),(c,d)]=count n s [(u,v),(j,i)] := by
  have v₁ := code_valid l.board l.size
  have v₂ := code_valid k.board k.size
  have v₃ := code_valid g.board g.size
  have v₄ := code_valid k.valid k.size'
  have e := next_play g
  rw [← same] at e
  have u' := price_square v₁ v₂ v₃ v₄ (next_play l) (next_play k) (next_play q) e
  simp only [count,sum,traceLine,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,token,Dart.dst,← same]
  exact u'

theorem respects {u v : Line} (e : Same n u v) : sum n u=sum n v := by
  induction e with
  | reorder p => exact (p.map (token n)).sum_eq
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add _ _ i j => rw [sum_append,sum_append,i,j]
  | cancel l =>
    simp only [sum,traceLine,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,token,Dart.dst,l.undo]
    exact price_cancel (code_valid l.board l.size) (code_valid l.valid l.size') (next_play l)
  | square p q h k =>
    exact two p (p.survives q h k) q (q.survives p h.symm k.symm) (p.twoWays q h)
  | tile p q h k =>
    obtain ⟨a,b,g⟩ := FourByFour.Compression.corner p q h k
    exact two p a q b g

#print axioms respects
end LabelledSquare.Realize
