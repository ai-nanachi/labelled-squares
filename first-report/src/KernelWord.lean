/- The finite test in Embedding is connected to the actual homology
   class, including the initial occupied labels of a nonzero winding. -/
import Embedding

namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open LabelledSquare.Realize LabelledSquare.Reading LabelledSquare.Motion
open CategoryTheory
variable {w : Script} {s t : FourByFour.Board} {a b c d i : Nat}

theorem entered (e : play s w=some t) (h : atStart i w=true) : i∈s := by
  induction w generalizing s with
  | nil => contradiction
  | cons m w ih =>
    obtain ⟨_,u,_,k⟩ := Spin.play_cons e
    rw [atStart,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at h
    rcases h with rfl|⟨j,h⟩
    · exact u
    obtain ⟨x,k,r⟩ := List.mem_map.mp (ih k h)
    rw [jump] at r
    split at r
    · contradiction
    · exact r ▸ k

theorem lap_closed (e : play s [(a,b),(b,c),(c,d),(d,a)]=some t) :
    t=s := by
  obtain ⟨_,_,hb,g⟩ := Spin.play_cons e
  obtain ⟨_,_,hc,k⟩ := Spin.play_cons g
  obtain ⟨_,_,hd,_⟩ := Spin.play_cons k
  rw [←Spin.play_map e]
  refine Eq.trans ?_ (List.map_id s)
  apply List.map_congr_left
  intro i hi
  by_cases h : i=a
  · subst i;simp [trace,jump]
  have ib : i≠b := fun hi' => hb (hi' ▸ hi)
  have mem : i∈s.map (jump (a,b)) := List.mem_map.mpr ⟨i,hi,by simp [jump,h]⟩
  have ic : i≠c := fun u => hc (u ▸ mem)
  have mem' : i∈(s.map (jump (a,b))).map (jump (b,c)) :=
    List.mem_map.mpr ⟨i,mem,by simp [jump,ib]⟩
  have id' : i≠d := fun v => hd (v ▸ mem')
  simp [trace,jump,h,ib,ic,id']

theorem noLap (h : Essential s w) : ¬Double w := by
  rintro ⟨u,v,j,k,rfl⟩
  let p := [(u,v),(v,j),(j,k),(k,u)]
  have e : play s (p++p)=some s := h.loop
  obtain ⟨t,g,_⟩ := splitPlay e
  have t0 := lap_closed g
  subst t
  have a := Shortest.short_sum h.good h.size g (by change 4<8;decide)
  apply h.nz
  change Realize.count 13 s (p++p)=0
  rw [Realize.count_add 13 g,a,zero_add]

def KernelWord (w : Script) : Prop :=
  w.length=8 ∧ ∃ (o : Origin 13) (e : play o.home w=some o.home),
    liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem genuine (o : Origin 13) (e : play o.home w=some o.home) (len : w.length=8)
    (hx : liftClass o e (1:ℤ)≠0) : Essential o.home w := by
  refine ⟨o.good,o.size,len,e,?_⟩
  intro h
  have r : Shortest.grid (onBoard o.good o.size) e=0 := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Limits.zero_comp]
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) e).trans h
  apply hx
  rw [Shortest.actual,Shortest.classOf,r,Limits.zero_comp]
  rfl

theorem noTurn (o : Origin 13) (e : play o.home w=some o.home)
    (k : centreH 13 (liftClass o e (1:ℤ))=0)
    {i j : Nat} (hi : i∈o.home) (hj : j∈o.home) (ne : i≠j) :
    turns i j w=0 := by
  rw [←seats_list _ o.size] at hi hj
  obtain ⟨a,ha⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hj
  have t : a≠b := by rintro rfl; exact ne (ha.symm.trans hb)
  have u := winding_loop o e t
  rw [ha,hb,k,map_zero] at u
  exact u.symm

theorem vanish_turn (o : Origin 13) (e : play o.home w=some o.home)
    (k : centreH 13 (liftClass o e (1:ℤ))=0) : isTurn w=false := by
  cases w with
  | nil => rfl
  | cons m u =>
    cases u with
    | nil => rfl
    | cons b v =>
      cases v with
      | nil => rfl
      | cons c r =>
        by_contra! z
        simp only [isTurn,Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne] at z
        exact z.2 (noTurn o e k (entered e z.1.1.2) (entered e z.1.2) z.1.1.1)

theorem only_if (k : tree [] 8=true) (fc : allFaces=true) (ac : allArms=true)
    (h : KernelWord w) : w∈family := by
  obtain ⟨n,o,e,t,u⟩ := h
  have a := genuine o e n t
  have b := (alternatives fc ac (cover k a) (Spin.play_legal e)).resolve_left (noLap a)
  rw [accepted,vanish_turn o e u,Bool.false_or] at b
  exact List.contains_iff_mem.mp b

#print axioms only_if
end FourByFour.Schedule
