/- Minimization on half paths. The cost is the signed sum of the
   actual singular edges modulo boundaries. Both reordering a square
   and deleting a backtrack preserve that sum and the labelled endpoint. -/
import LabelFields

noncomputable section
namespace FourByFour.Fence
open Schedule Compression Compression.Cells LabelledSquare.Realize LabelledSquare.Hull
variable {s t u : Board} {m a : Move} {p q l r w : Script}

def weight : Script → Nat
  | [] => 0
  | i::v => ordinal i*256^v.length+weight v

theorem wt_append (p q : Script) :
    weight (p++q)=weight p * 256^q.length+weight q := by
  induction p with
  | nil => simp [weight]
  | cons a t ih =>
    rw [List.cons_append,weight,List.length_append,Nat.pow_add,ih,weight,
      Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem wt_bound (e : Spin.Legal p) : weight p < 256^p.length := by
  induction p with
  | nil => decide
  | cons a p ih =>
    have l := Spin.adj_data (e a (List.mem_cons_self ..))
    have b : ordinal a < 256 := by unfold ordinal;omega
    rw [List.length_cons,Nat.pow_succ',weight]
    have v := Nat.mul_le_mul_right (256^p.length) b
    have k := ih e.tail
    rw [Nat.succ_mul] at v
    omega

theorem cheaper (ad : ordinal m < ordinal a) (e : Spin.Legal q)
    (len : q.length=p.length) : weight (m::q)<weight (a::p) := by
  have k := wt_bound e
  have v := Nat.mul_le_mul_right (256^q.length) ad
  rw [Nat.succ_mul] at v
  rw [weight,weight,←len];omega

def Best (s t : Board) (p : Script) :=
  ∀ q : Script, play s q=some t → count 13 s p=count 13 s q →
    p.length≤q.length ∧ (p.length=q.length → weight p≤weight q)

theorem choose_best (e : play s p=some t) :
    ∃ q, play s q=some t ∧ count 13 s p=count 13 s q ∧ Best s t q ∧ q.length≤p.length := by
  classical
  let c := count 13 s p
  let A := fun n => ∃ q : Script, play s q=some t ∧ c=count 13 s q ∧ q.length=n
  have y : ∃ n, A n := ⟨_,p,e,rfl,rfl⟩
  let n := Nat.find y
  let B := fun k => ∃ q : Script, play s q=some t ∧ c=count 13 s q ∧ q.length=n ∧ weight q=k
  have z : ∃ k, B k := by
    obtain ⟨a,g,b,r⟩ := Nat.find_spec y
    exact ⟨_,a,g,b,r,rfl⟩
  obtain ⟨q,g,k,d,f⟩ := Nat.find_spec z
  refine ⟨q,g,k,?_,d.symm ▸ Nat.find_min' y ⟨p,e,rfl,rfl⟩⟩
  intro r h a
  rw [d,f]
  exact ⟨Nat.find_min' y ⟨r,h,k.trans a,rfl⟩,
    fun u => Nat.find_min' z ⟨r,h,k.trans a,u.symm,rfl⟩⟩

theorem Best.tail (n : Best s t (l++p)) (e : play s l=some u) : Best u t p := by
  intro q h a
  have r := n (l++q) ((Spin.play_append e q).trans h) (by
    rw [count_add _ e,count_add _ e,a])
  rw [List.length_append,List.length_append,wt_append,wt_append] at r
  refine ⟨by omega,fun eq => ?_⟩
  rw [eq] at r
  exact Nat.le_of_add_le_add_left (r.2 rfl)

theorem exchange (g : Motion.Good s) (sz : s.length=13)
    (e : play s (a::m::w)=some t) (indep : apart a m=true) :
    play s (m::a::w)=some t ∧ count 13 s (a::m::w)=count 13 s (m::a::w) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨x,y⟩ := m
  obtain ⟨l,d⟩ := unstep g sz e
  obtain ⟨v,z⟩ := unstep l.valid l.size' d
  simp only [apart,Bool.and_eq_true,bne_iff_ne] at indep
  obtain ⟨⟨⟨ac,af⟩,bc⟩,bf⟩ := indep
  have q := l.reverse.survives v bc af
  rw [l.undo] at q
  have k := q.survives l ac.symm bf.symm
  have align := l.twoWays q ac
  have eq := price_square (code_valid g sz) (code_valid l.valid l.size')
    (code_valid q.valid q.size') (code_valid v.valid v.size')
    (next_play l) (next_play v) (next_play q) (by rw [align];exact next_play k)
  constructor
  · rw [runStep q,runStep k,←align,z]
  · rw [cost_cons,cost_cons,←add_assoc,eq,align,cost_cons,cost_cons,add_assoc]

theorem bubble (g : Motion.Good s) (sz : s.length=13)
    (e : play s (p++m::q)=some t) (dis : ∀ a∈p, apart a m=true) :
    play s (m::(p++q))=some t ∧ count 13 s (p++m::q)=count 13 s (m::(p++q)) := by
  induction p generalizing s with
  | nil => exact ⟨e,rfl⟩
  | cons a p ih =>
    obtain ⟨i,j⟩ := a
    obtain ⟨l,r⟩ := unstep g sz e
    obtain ⟨v,k⟩ := ih l.valid l.size' r (fun _ u => dis _ (List.mem_cons_of_mem _ u))
    obtain ⟨h,w⟩ := exchange g sz (by rw [runStep l];exact v) (dis _ (List.mem_cons_self ..))
    refine ⟨h,?_⟩
    rw [List.cons_append,cost_cons,k]
    exact (cost_cons s i j _).symm.trans w

#print axioms choose_best
#print axioms bubble
end FourByFour.Fence
