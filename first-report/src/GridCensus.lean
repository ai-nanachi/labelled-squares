import RankBoard
noncomputable section

/- Original file Census.lean -/
section FileCensus
/- Census independent of bit masks. Vertices 0,...,15 are physical
   sites in row order. U and V are the snake indices of the other
   vacant sites. V=16 is a dummy only in the three-vacancy case. -/
namespace FourByFour.Census
open FourByFour.Book FourByFour.Full FourByFour.Strip

structure SitePair where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  deriving DecidableEq, Repr

def index (i : Nat) := if i/4%2=0 then i else i^^^3
def low (s k : Nat) := if s<k then 1 else 0
def loss (z u v a : Nat) := low z a+low u a+low v a
def number (n g p q : Nat) :=
  if p=q then 0
  else if n=12 then g*256+p*16+q else 1+positions.idxOf (p,q)
def code (n i z u v : Nat) :=
  let a := index i
  let b := index (i+4)
  number n (i/4) (a+1-loss z u v a) (b-loss z u v b)

def free (i j k : Nat) := k != index i && k != index (i+4) && k != index j && k != index (j+4)
def ok (n : Nat) (p : SitePair) : Bool :=
  p.i<p.j && p.j<12 && p.i+4 != p.j && p.u<p.v && free p.i p.j p.u &&
  (if n=12 then p.v<16 && free p.i p.j p.v else p.v==16)

def cell (n : Nat) (p : SitePair) : Cell :=
  (code n p.i (index (p.j+4)) p.u p.v,code n p.j (index p.i) p.u p.v,
   code n p.j (index (p.i+4)) p.u p.v,code n p.i (index p.j) p.u p.v)

def book (n : Nat) := if n=12 then book12 else book13
def easy (r : Cell) :=
  (r.1==r.2.2.1 && r.2.1==r.2.2.2) ||
  (r.1==r.2.2.2 && r.2.1==r.2.2.1 && (r.1==0 || r.2.1==0))


/- The tree is an acceleration witness only. Its leaves must flatten
   to the exact original table. A lookup compares the full tuple
   at the selected leaf. An incorrect split can never certify a
   nonmember, even when multiple keys select the same branch. -/
inductive Directory where
  | leaf (rows : List Cell)
  | branch (k : Nat) (l r : Directory)

def Directory.contents : Directory → List Cell
  | .leaf L => L
  | .branch _ l r => l.contents ++ r.contents

def Directory.seek (c : Cell) : Directory → Bool
  | .leaf L => L.contains c
  | .branch k l r => if c.1 < k then seek c l else seek c r

theorem Directory.sound {c : Cell} {t : Directory} (h : t.seek c=true) :
    c ∈ t.contents := by
  induction t with
  | leaf L => exact List.contains_iff_mem.mp h
  | branch k l r a b =>
    rw [seek] at h
    apply List.mem_append.mpr
    split at h
    · exact .inl (a h)
    · exact .inr (b h)

def index12 : Directory :=
  (.branch 52
    (.branch 23
      (.branch 22
        (.branch 21
          (.branch 20
            (.leaf [(19,18,35,19),(19,296,312,18),(19,326,326,19),(19,620,620,19),(19,635,635,19),(19,650,650,19)])
            (.leaf [(20,18,35,20),(20,19,36,20),(20,35,52,20),(20,296,312,19),(20,311,327,19),(20,312,328,19),(20,620,620,20),(20,635,635,20),(20,650,650,20)]))
          (.leaf [(21,19,36,21),(21,20,37,21),(21,35,52,21),(21,36,53,21),(21,296,312,20),(21,311,327,20),(21,312,328,20),(21,313,329,20),(21,326,342,20),(21,327,343,20),(21,328,344,20),(21,620,620,21),(21,635,635,21),(21,636,636,21),(21,650,650,21),(21,651,651,21),(21,652,652,21),(21,666,666,21),(21,667,667,21)]))
        (.leaf [(22,21,38,22),(22,36,53,22),(22,312,328,21),(22,313,329,21),(22,327,343,21),(22,328,344,21),(22,329,345,21),(22,342,0,21),(22,343,359,21),(22,344,360,21),(22,635,635,22),(22,636,636,22),(22,650,650,22),(22,651,651,22),(22,652,652,22),(22,666,666,22),(22,667,667,22)]))
      (.branch 37
        (.branch 35
          (.leaf [(23,328,344,22),(23,329,345,22),(23,330,346,22),(23,343,359,22),(23,344,360,22),(23,345,361,22),(23,359,0,22),(23,360,376,22),(23,650,650,23),(23,651,651,23),(23,652,652,23),(23,666,666,23),(23,667,667,23),(23,668,668,23),(23,683,683,23),(23,684,684,23)])
          (.branch 36
            (.leaf [(35,296,312,0),(35,326,326,35),(35,620,620,35),(35,635,635,35),(35,650,650,35)])
            (.leaf [(36,35,52,36),(36,296,312,35),(36,311,327,35),(36,312,328,35),(36,313,329,35),(36,342,342,36),(36,343,343,36),(36,620,620,36),(36,635,635,36),(36,636,636,36),(36,650,650,36),(36,651,651,36),(36,652,652,36),(36,666,666,36),(36,667,667,36)])))
        (.branch 38
          (.leaf [(37,36,53,37),(37,312,328,36),(37,313,329,36),(37,327,343,36),(37,328,344,36),(37,329,345,36),(37,620,620,37),(37,635,635,37),(37,636,636,37),(37,650,650,37),(37,651,651,37),(37,652,652,37),(37,666,666,37),(37,667,667,37)])
          (.leaf [(38,328,344,37),(38,329,345,37),(38,330,346,37),(38,343,359,37),(38,344,360,37),(38,345,361,37),(38,635,635,38),(38,636,636,38),(38,650,650,38),(38,651,651,38),(38,652,652,38),(38,666,666,38),(38,667,667,38),(38,668,668,38),(38,683,683,38),(38,684,684,38)]))))
    (.branch 346
      (.branch 328
        (.branch 53
          (.leaf [(52,312,328,0),(52,313,329,0),(52,342,342,52),(52,343,343,52),(52,620,620,52),(52,635,635,52),(52,636,636,52),(52,650,650,52),(52,651,651,52),(52,652,652,52),(52,666,666,52),(52,667,667,52)])
          (.branch 313
            (.leaf [(53,328,344,52),(53,329,345,52),(53,330,346,52),(53,359,359,53),(53,360,360,53),(53,620,620,53),(53,635,635,53),(53,636,636,53),(53,650,650,53),(53,651,651,53),(53,652,652,53),(53,666,666,53),(53,667,667,53),(53,668,668,53),(53,683,683,53),(53,684,684,53)])
            (.leaf [(313,620,636,312),(313,635,651,312),(313,650,666,312)])))
        (.branch 343
          (.branch 330
            (.branch 329
              (.leaf [(328,312,312,311),(328,620,636,327),(328,635,651,327)])
              (.leaf [(329,620,636,328),(329,635,651,328),(329,636,652,328),(329,650,666,328),(329,651,667,328)]))
            (.leaf [(330,636,652,329),(330,651,667,329),(330,652,668,329),(330,666,0,329),(330,667,683,329)]))
          (.branch 345
            (.branch 344
              (.leaf [(343,312,312,326),(343,327,327,326),(343,328,328,326),(343,620,636,342),(343,650,650,343)])
              (.leaf [(344,328,328,327),(344,620,636,343),(344,635,651,343),(344,636,652,343)]))
            (.leaf [(345,329,329,328),(345,620,636,344),(345,635,651,344),(345,636,652,344),(345,650,666,344),(345,651,667,344),(345,652,668,344)]))))
      (.branch 362
        (.branch 360
          (.branch 347
            (.leaf [(346,636,652,345),(346,651,667,345),(346,652,668,345),(346,666,0,345),(346,667,683,345),(346,668,684,345)])
            (.branch 359
              (.leaf [(347,652,668,346),(347,667,683,346),(347,668,684,346),(347,683,0,346),(347,684,700,346)])
              (.leaf [(359,328,328,342),(359,343,343,342),(359,344,344,342),(359,620,636,0),(359,650,650,359)])))
          (.branch 361
            (.leaf [(360,328,328,343),(360,329,329,343),(360,344,344,343),(360,345,345,343),(360,620,636,359),(360,635,651,359),(360,636,652,359),(360,666,666,360),(360,667,667,360)])
            (.leaf [(361,345,345,344),(361,636,652,360),(361,651,667,360),(361,652,668,360)])))
        (.branch 636
          (.branch 377
            (.branch 376
              (.leaf [(362,346,346,345),(362,652,668,361),(362,667,683,361),(362,668,684,361)])
              (.leaf [(376,344,344,359),(376,345,345,359),(376,360,360,359),(376,636,652,0),(376,666,666,376),(376,667,667,376)]))
            (.leaf [(377,345,345,360),(377,346,346,360),(377,361,361,360),(377,652,668,376),(377,683,683,377),(377,684,684,377)]))
          (.branch 667
            (.branch 652
              (.leaf [(636,635,652,636),(636,650,667,636),(651,650,667,651)])
              (.leaf [(652,650,667,652),(652,651,668,652),(652,666,683,652),(652,667,684,652)]))
            (.branch 668
              (.leaf [(667,666,683,667)])
              (.leaf [(668,666,683,668),(668,667,684,668),(668,683,700,668),(684,683,700,684)])))))))

def index13 : Directory :=
  (.branch 11
    (.branch 7
      (.branch 5
        (.branch 4
          (.branch 3
            (.leaf [(2,1,7,2)])
            (.leaf [(3,1,7,3),(3,2,8,3),(3,6,10,3),(3,7,11,3),(3,12,14,2),(3,13,17,2),(3,27,27,3),(3,28,28,3),(3,30,30,3)]))
          (.leaf [(4,3,9,4),(4,7,11,4),(4,12,14,3),(4,13,17,3),(4,14,18,3),(4,16,21,3),(4,17,22,3),(4,27,27,4),(4,28,28,4),(4,30,30,4)]))
        (.leaf [(5,14,18,4),(5,15,19,4),(5,17,22,4),(5,18,23,4),(5,21,0,4),(5,22,25,4),(5,28,28,5),(5,29,29,5),(5,30,30,5),(5,31,31,5),(5,32,32,5),(5,33,33,5),(5,34,34,5)]))
      (.branch 9
        (.branch 8
          (.leaf [(7,6,10,7),(7,12,14,6),(7,16,16,7),(7,27,27,7),(7,28,28,7),(7,30,30,7)])
          (.leaf [(8,7,11,8),(8,12,14,7),(8,13,17,7),(8,14,18,7),(8,27,27,8),(8,28,28,8),(8,30,30,8)]))
        (.branch 10
          (.leaf [(9,14,18,8),(9,15,19,8),(9,17,22,8),(9,18,23,8),(9,27,27,9),(9,28,28,9),(9,29,29,9),(9,30,30,9),(9,31,31,9),(9,32,32,9),(9,33,33,9),(9,34,34,9)])
          (.leaf [(10,12,14,0),(10,16,16,10),(10,27,27,10),(10,28,28,10),(10,30,30,10)]))))
    (.branch 22
      (.branch 18
        (.branch 15
          (.leaf [(11,14,18,10),(11,15,19,10),(11,21,21,11),(11,22,22,11),(11,27,27,11),(11,28,28,11),(11,29,29,11),(11,30,30,11),(11,31,31,11),(11,32,32,11),(11,33,33,11),(11,34,34,11)])
          (.leaf [(15,27,29,14),(15,28,31,14),(15,30,33,14)]))
        (.branch 20
          (.branch 19
            (.leaf [(18,14,14,13),(18,27,29,17),(18,28,31,17)])
            (.leaf [(19,27,29,18),(19,28,31,18),(19,29,32,18),(19,30,33,18),(19,31,34,18)]))
          (.leaf [(20,29,32,19),(20,31,34,19),(20,32,35,19),(20,33,0,19),(20,34,36,19)])))
      (.branch 26
        (.branch 24
          (.branch 23
            (.leaf [(22,14,14,16),(22,17,17,16),(22,18,18,16),(22,27,29,21),(22,30,30,22)])
            (.leaf [(23,18,18,17),(23,27,29,22),(23,28,31,22),(23,29,32,22)]))
          (.branch 25
            (.leaf [(24,19,19,18),(24,29,32,23),(24,31,34,23),(24,32,35,23)])
            (.leaf [(25,18,18,21),(25,22,22,21),(25,27,29,0),(25,30,30,25)])))
        (.branch 31
          (.branch 29
            (.leaf [(26,18,18,22),(26,19,19,22),(26,23,23,22),(26,29,32,25),(26,33,33,26),(26,34,34,26)])
            (.leaf [(29,28,32,29),(29,30,34,29)]))
          (.branch 34
            (.branch 32
              (.leaf [(31,30,34,31)])
              (.leaf [(32,30,34,32),(32,31,35,32),(32,33,36,32),(32,34,37,32)]))
            (.leaf [(34,33,36,34),(35,34,37,35)]))))))


def indexFor (n : Nat) : Directory := if n=12 then index12 else index13

theorem directories (n : Nat) : (indexFor n).contents=(book n).rows := by
  by_cases h : n=12
  · rw [indexFor,book,ite_eq_left h,ite_eq_left h]
    decide +kernel
  · rw [indexFor,book,ite_eq_right h,ite_eq_right h]
    decide +kernel

theorem verified {c : Cell} {n : Nat} (h : (indexFor n).seek c=true) :
    c∈(book n).rows := (directories n) ▸ Directory.sound h

def recorded (n : Nat) (p : SitePair) :=
  !ok n p || easy (cell n p) || ((indexFor n).seek (cell n p))

/- In each gap of the four distinguished sites, slide the spare holes
   to the left, preserving their order. This changes none of the four
   rank codes. No assumption on the ordering of the four sites is used. -/
def endpoints (i j : Nat) := [index i,index (i+4),index j,index (j+4)]
def bands (l : List Nat) := 0 :: l.map Nat.succ
def cutAt (x : Nat) : List Nat → Nat
  | [] => 0
  | a::l => if a<x then max (a+1) (cutAt x l) else cutAt x l

theorem cut_spec (l : List Nat) (x : Nat) :
    cutAt x l ∈ bands l ∧ cutAt x l ≤ x ∧ ∀ k∈l, k<x → k<cutAt x l := by
  induction l with
  | nil => exact ⟨List.mem_cons_self ..,Nat.zero_le _,fun _ h => False.elim (by contradiction)⟩
  | cons a l ih =>
    obtain ⟨h,q,t⟩ := ih
    have ha : cutAt x l∈bands (a::l) := by
      simp only [bands,List.map_cons,List.mem_cons] at h ⊢
      exact h.imp_right Or.inr
    rw [cutAt]
    split
    · refine ⟨?_,by omega,?_⟩
      · by_cases u : a+1≤cutAt x l
        · rw [Nat.max_eq_right u];exact ha
        rw [Nat.max_eq_left (by omega)]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      intro k hk z
      rcases List.mem_cons.mp hk with rfl|e
      · omega
      · have := t _ e z;omega
    · refine ⟨ha,q,?_⟩
      intro k hk z
      rcases List.mem_cons.mp hk with rfl|e
      · omega
      · exact t _ e z

def Twin (i j x y : Nat) :=
  ∀ k∈endpoints i j, low y k=low x k

theorem move_spare {i j x y : Nat} (hx : free i j x=true)
    (le : cutAt x (endpoints i j) ≤ y) (ge : y≤x) : free i j y=true ∧ Twin i j x y := by
  have u : x∉endpoints i j := by
    simp [free,endpoints] at hx ⊢;grind
  have d (k : Nat) (hk : k∈endpoints i j) : y≠k ∧ low y k=low x k := by
    have ne : k≠x := fun e => u (e ▸ hk)
    have t := (cut_spec (endpoints i j) x).2.2 _ hk
    unfold low
    repeat' first | split | constructor | omega
  have v : y∉endpoints i j := fun h => (d y h).1 rfl
  refine ⟨?_,fun k h => (d k h).2⟩
  simp [free,endpoints] at v ⊢;grind

theorem twin_code {i j x y u v z a n : Nat}
    (p : Twin i j x y) (q : Twin i j u v)
    (l : index a∈endpoints i j) (h : index (a+4)∈endpoints i j) :
    code n a z y v=code n a z x u := by
  simp only [code,loss,p _ l,p _ h,q _ l,q _ h]

theorem twin_cell {i j x y u v n : Nat}
    (p : Twin i j x y) (q : Twin i j u v) :
    cell n ⟨i,j,y,v⟩=cell n ⟨i,j,x,u⟩ := by
  have f {z : Nat} : code n i z y v=code n i z x u :=
    twin_code p q (by simp [endpoints]) (by simp [endpoints])
  have g {z : Nat} : code n j z y v=code n j z x u :=
    twin_code p q (by simp [endpoints]) (by simp [endpoints])
  simp only [cell,f,g]

def spareChoices (n i j a : Nat) :=
  if n=12 then (a+1)::bands (endpoints i j) else [16]

theorem representative {n i j u v : Nat} (h : ok n ⟨i,j,u,v⟩=true) :
    ∃ a ∈ bands (endpoints i j), ∃ b ∈ spareChoices n i j a,
      ok n ⟨i,j,a,b⟩=true ∧ cell n ⟨i,j,a,b⟩=cell n ⟨i,j,u,v⟩ := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ij,jl⟩,ne⟩,lt⟩,fu⟩,hv⟩ := h
  let a := cutAt u (endpoints i j)
  have ca := cut_spec (endpoints i j) u
  have au : a≤u := ca.2.1
  have ⟨fa,t⟩ := move_spare fu (Nat.le_refl a) au
  refine ⟨a,ca.1,?_⟩
  by_cases e : n=12
  · rw [ite_eq_left e,Bool.and_eq_true,decide_eq_true_eq] at hv
    let b := max (a+1) (cutAt v (endpoints i j))
    have cb := cut_spec (endpoints i j) v
    have bv : b≤v := by unfold b;omega
    have ab : a<b := by unfold b;omega
    have valid : b∈spareChoices n i j a := by
      rw [spareChoices,ite_eq_left e]
      by_cases g : a+1 ≤ cutAt v (endpoints i j)
      · rw [show b=cutAt v (endpoints i j) from Nat.max_eq_right g]
        exact List.mem_cons_of_mem _ cb.1
      · rw [show b=a+1 from Nat.max_eq_left (by omega)]
        exact List.mem_cons_self ..
    obtain ⟨fb,s⟩ := move_spare hv.2 (Nat.le_max_right _ _) bv
    change free i j b=true at fb
    refine ⟨b,valid,?_,twin_cell t s⟩
    have y : b<16 := by omega
    simp [ok,ij,jl,ne,ab,fa,e,y,fb]
  · rw [ite_eq_right e,beq_iff_eq] at hv
    subst v
    have ab : a<16 := by omega
    refine ⟨16,by simp [spareChoices,e],?_,twin_cell t (fun _ _ => rfl)⟩
    simp [ok,ij,jl,ne,ab,fa,e]

def allAfter (n i j : Nat) := (bands (endpoints i j)).all fun u =>
  (spareChoices n i j u).all fun v => recorded n ⟨i,j,u,v⟩

def doneFrom (i : Nat) := (List.range 12).all (fun j => if i<j ∧ i+4≠j then
  allAfter 12 i j && allAfter 13 i j else true)


set_option maxHeartbeats 1500000
theorem from0 : doneFrom 0=true := by decide +kernel
theorem from1 : doneFrom 1=true := by decide +kernel
theorem from2 : doneFrom 2=true := by decide +kernel
theorem from3 : doneFrom 3=true := by decide +kernel
theorem from4 : doneFrom 4=true := by decide +kernel
theorem from5 : doneFrom 5=true := by decide +kernel
theorem from6 : doneFrom 6=true := by decide +kernel
theorem from7 : doneFrom 7=true := by decide +kernel
theorem from8 : doneFrom 8=true := by decide +kernel
theorem from9 : doneFrom 9=true := by decide +kernel
theorem from10 : doneFrom 10=true := by decide +kernel
theorem all (i : Nat) (h : i<11) : doneFrom i=true := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from0
  · exact from1
  · exact from2
  · exact from3
  · exact from4
  · exact from5
  · exact from6
  · exact from7
  · exact from8
  · exact from9
  · exact from10

theorem forward {n : Nat} (hn : n=12 ∨ n=13) {p : SitePair} (h : ok n p=true) :
    easy (cell n p)=true ∨ cell n p ∈ (book n).rows := by
  obtain ⟨a,b,c,d⟩ := p
  have w := h
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at w
  obtain ⟨⟨⟨⟨⟨ab,be⟩,ne⟩,cd⟩,_⟩,de⟩ := w
  change a<b at ab
  change b<12 at be
  change a+4≠b at ne
  change c<d at cd
  have e := all a (by omega)
  unfold doneFrom at e
  have y := List.all_eq_true.mp e b (List.mem_range.mpr be)
  rw [ite_eq_left (And.intro ab ne),Bool.and_eq_true] at y
  obtain ⟨u,hu,v,hv,g,equal⟩ := representative h
  have ha : allAfter n a b=true := hn.elim (fun h' => h'.symm ▸ y.1) (fun h' => h'.symm ▸ y.2)
  have z := List.all_eq_true.mp (List.all_eq_true.mp ha u hu) v hv
  simp only [recorded,g,Bool.not_true,Bool.false_or,Bool.or_eq_true,equal] at z
  exact z.imp_right verified

#print axioms forward
end FourByFour.Census
end FileCensus

/- Original file EveryCell.lean -/
section FileEveryCell
/- Every tabulated equation is realized. Together with Census.forward,
   this gives an equivalence of theories for arbitrary test groups. -/
namespace FourByFour.Census
open FourByFour.Book FourByFour.Strip FourByFour.Strip.Grp

def actual12 : List SitePair := [
  ⟨1,2,0,3⟩,
  ⟨2,7,0,1⟩,
  ⟨2,5,0,1⟩,
  ⟨2,8,0,1⟩,
  ⟨2,9,0,1⟩,
  ⟨2,10,0,1⟩,
  ⟨0,2,1,3⟩,
  ⟨0,1,2,3⟩,
  ⟨0,2,3,6⟩,
  ⟨1,7,0,2⟩,
  ⟨1,6,0,2⟩,
  ⟨1,7,0,5⟩,
  ⟨1,8,0,2⟩,
  ⟨1,9,0,2⟩,
  ⟨1,10,0,2⟩,
  ⟨0,2,1,8⟩,
  ⟨0,1,2,8⟩,
  ⟨0,2,3,8⟩,
  ⟨0,2,6,8⟩,
  ⟨0,7,1,2⟩,
  ⟨0,6,1,2⟩,
  ⟨1,7,0,7⟩,
  ⟨1,7,0,15⟩,
  ⟨0,5,1,2⟩,
  ⟨1,6,0,7⟩,
  ⟨0,7,5,6⟩,
  ⟨0,8,1,2⟩,
  ⟨0,9,1,2⟩,
  ⟨1,8,0,9⟩,
  ⟨0,10,1,2⟩,
  ⟨1,9,0,10⟩,
  ⟨1,9,0,15⟩,
  ⟨1,10,0,11⟩,
  ⟨1,10,0,15⟩,
  ⟨0,1,8,9⟩,
  ⟨0,2,8,9⟩,
  ⟨0,7,1,8⟩,
  ⟨0,7,1,15⟩,
  ⟨0,6,1,8⟩,
  ⟨0,7,6,8⟩,
  ⟨0,7,6,15⟩,
  ⟨0,5,1,8⟩,
  ⟨0,6,6,8⟩,
  ⟨0,6,6,11⟩,
  ⟨0,9,1,8⟩,
  ⟨0,8,1,9⟩,
  ⟨0,10,1,8⟩,
  ⟨0,9,1,10⟩,
  ⟨0,9,1,15⟩,
  ⟨0,10,1,11⟩,
  ⟨0,10,1,15⟩,
  ⟨0,7,8,9⟩,
  ⟨0,7,8,15⟩,
  ⟨0,7,14,15⟩,
  ⟨0,6,8,9⟩,
  ⟨0,6,8,11⟩,
  ⟨0,6,11,15⟩,
  ⟨0,5,8,10⟩,
  ⟨0,5,10,11⟩,
  ⟨0,10,8,9⟩,
  ⟨0,9,8,10⟩,
  ⟨0,8,9,10⟩,
  ⟨0,10,8,11⟩,
  ⟨0,9,10,11⟩,
  ⟨0,9,10,15⟩,
  ⟨0,10,11,15⟩,
  ⟨0,10,14,15⟩,
  ⟨2,7,0,3⟩,
  ⟨2,5,0,3⟩,
  ⟨2,8,0,3⟩,
  ⟨2,9,0,3⟩,
  ⟨2,10,0,3⟩,
  ⟨1,2,3,7⟩,
  ⟨1,7,2,3⟩,
  ⟨1,6,2,3⟩,
  ⟨2,7,0,7⟩,
  ⟨2,7,0,15⟩,
  ⟨2,5,0,7⟩,
  ⟨2,5,0,10⟩,
  ⟨1,8,2,3⟩,
  ⟨1,9,2,3⟩,
  ⟨2,8,0,9⟩,
  ⟨1,10,2,3⟩,
  ⟨2,9,0,10⟩,
  ⟨2,9,0,15⟩,
  ⟨2,10,0,11⟩,
  ⟨2,10,0,15⟩,
  ⟨1,2,7,8⟩,
  ⟨1,7,2,7⟩,
  ⟨1,7,2,15⟩,
  ⟨1,6,2,7⟩,
  ⟨1,7,5,7⟩,
  ⟨1,7,5,15⟩,
  ⟨1,8,2,7⟩,
  ⟨1,9,2,7⟩,
  ⟨1,8,2,9⟩,
  ⟨1,10,2,7⟩,
  ⟨1,9,2,10⟩,
  ⟨1,9,2,15⟩,
  ⟨1,10,2,11⟩,
  ⟨1,10,2,15⟩,
  ⟨1,7,7,8⟩,
  ⟨1,7,7,15⟩,
  ⟨1,7,14,15⟩,
  ⟨1,6,7,8⟩,
  ⟨1,6,7,11⟩,
  ⟨1,6,11,15⟩,
  ⟨1,9,7,8⟩,
  ⟨1,8,7,9⟩,
  ⟨1,10,7,8⟩,
  ⟨1,9,7,10⟩,
  ⟨1,8,9,10⟩,
  ⟨1,10,7,11⟩,
  ⟨1,9,10,11⟩,
  ⟨1,9,10,15⟩,
  ⟨1,10,11,15⟩,
  ⟨1,10,14,15⟩,
  ⟨2,7,3,7⟩,
  ⟨2,7,3,15⟩,
  ⟨2,5,3,7⟩,
  ⟨2,5,3,10⟩,
  ⟨2,8,3,7⟩,
  ⟨2,9,3,7⟩,
  ⟨2,8,3,9⟩,
  ⟨2,10,3,7⟩,
  ⟨2,9,3,10⟩,
  ⟨2,9,3,15⟩,
  ⟨2,10,3,11⟩,
  ⟨2,10,3,15⟩,
  ⟨2,7,6,7⟩,
  ⟨2,7,7,15⟩,
  ⟨2,7,14,15⟩,
  ⟨2,5,7,10⟩,
  ⟨2,5,10,11⟩,
  ⟨2,8,6,7⟩,
  ⟨2,9,6,7⟩,
  ⟨2,8,7,9⟩,
  ⟨2,10,6,7⟩,
  ⟨2,9,7,10⟩,
  ⟨2,8,9,10⟩,
  ⟨2,10,7,11⟩,
  ⟨2,9,10,11⟩,
  ⟨2,9,10,15⟩,
  ⟨2,10,11,15⟩,
  ⟨2,10,14,15⟩,
  ⟨7,8,0,1⟩,
  ⟨7,9,0,1⟩,
  ⟨7,10,0,1⟩,
  ⟨6,7,0,1⟩,
  ⟨6,8,0,1⟩,
  ⟨6,9,0,1⟩,
  ⟨7,8,0,7⟩,
  ⟨7,9,0,7⟩,
  ⟨7,8,0,9⟩,
  ⟨7,10,0,7⟩,
  ⟨7,9,0,10⟩,
  ⟨7,8,0,14⟩,
  ⟨7,9,0,13⟩,
  ⟨7,9,0,15⟩,
  ⟨7,10,0,12⟩,
  ⟨7,10,0,15⟩,
  ⟨5,7,0,1⟩,
  ⟨5,6,0,1⟩,
  ⟨5,7,0,5⟩,
  ⟨5,8,0,1⟩,
  ⟨5,10,0,1⟩,
  ⟨6,7,0,7⟩,
  ⟨6,8,0,7⟩,
  ⟨6,9,0,7⟩,
  ⟨6,8,0,9⟩,
  ⟨6,7,0,15⟩,
  ⟨7,8,6,7⟩,
  ⟨7,9,6,7⟩,
  ⟨7,8,7,9⟩,
  ⟨7,10,6,7⟩,
  ⟨6,9,0,11⟩,
  ⟨7,8,9,10⟩,
  ⟨7,8,7,14⟩,
  ⟨7,9,7,13⟩,
  ⟨7,9,7,15⟩,
  ⟨7,10,7,12⟩,
  ⟨7,10,7,15⟩,
  ⟨7,9,10,15⟩,
  ⟨7,8,13,14⟩,
  ⟨7,9,12,13⟩,
  ⟨7,9,13,15⟩,
  ⟨7,10,12,15⟩,
  ⟨7,10,14,15⟩,
  ⟨5,7,0,7⟩,
  ⟨5,6,0,7⟩,
  ⟨5,7,5,7⟩,
  ⟨5,8,0,7⟩,
  ⟨5,10,0,7⟩,
  ⟨5,7,0,10⟩,
  ⟨5,7,0,15⟩,
  ⟨6,7,6,7⟩,
  ⟨5,7,5,15⟩,
  ⟨6,8,6,7⟩,
  ⟨6,9,6,7⟩,
  ⟨5,8,0,10⟩,
  ⟨5,10,0,11⟩,
  ⟨5,10,0,15⟩,
  ⟨6,7,7,15⟩,
  ⟨6,8,7,11⟩,
  ⟨6,9,7,11⟩,
  ⟨6,8,9,11⟩,
  ⟨6,7,14,15⟩,
  ⟨6,8,11,14⟩,
  ⟨6,9,11,13⟩,
  ⟨6,9,11,15⟩,
  ⟨5,7,7,10⟩,
  ⟨5,7,7,15⟩,
  ⟨5,6,7,11⟩,
  ⟨5,8,7,10⟩,
  ⟨5,10,7,11⟩,
  ⟨5,10,7,15⟩,
  ⟨5,7,10,15⟩,
  ⟨5,7,14,15⟩,
  ⟨5,6,11,15⟩,
  ⟨5,8,10,11⟩,
  ⟨5,10,11,15⟩,
  ⟨5,10,14,15⟩,
  ⟨8,9,0,1⟩,
  ⟨8,10,0,1⟩,
  ⟨9,10,0,1⟩,
  ⟨8,10,0,9⟩,
  ⟨8,9,0,10⟩,
  ⟨8,10,0,11⟩,
  ⟨8,10,0,14⟩,
  ⟨9,10,0,11⟩,
  ⟨8,10,9,11⟩,
  ⟨8,9,10,11⟩,
  ⟨8,10,11,14⟩,
  ⟨9,10,11,15⟩]

theorem match12 : actual12.all (ok 12)=true ∧ actual12.map (cell 12)=cells12 := by
  decide +kernel

def actual13 : List SitePair := [
  ⟨1,2,0,16⟩,
  ⟨0,2,1,16⟩,
  ⟨0,1,2,16⟩,
  ⟨0,2,3,16⟩,
  ⟨0,2,6,16⟩,
  ⟨1,7,0,16⟩,
  ⟨1,6,0,16⟩,
  ⟨1,8,0,16⟩,
  ⟨1,9,0,16⟩,
  ⟨1,10,0,16⟩,
  ⟨0,1,8,16⟩,
  ⟨0,2,8,16⟩,
  ⟨0,7,1,16⟩,
  ⟨0,6,1,16⟩,
  ⟨0,7,6,16⟩,
  ⟨0,5,1,16⟩,
  ⟨0,6,6,16⟩,
  ⟨0,8,1,16⟩,
  ⟨0,9,1,16⟩,
  ⟨0,10,1,16⟩,
  ⟨0,7,8,16⟩,
  ⟨0,7,15,16⟩,
  ⟨0,6,8,16⟩,
  ⟨0,6,11,16⟩,
  ⟨0,5,8,16⟩,
  ⟨0,5,10,16⟩,
  ⟨0,9,8,16⟩,
  ⟨0,8,9,16⟩,
  ⟨0,10,8,16⟩,
  ⟨0,9,10,16⟩,
  ⟨0,9,15,16⟩,
  ⟨0,10,11,16⟩,
  ⟨0,10,15,16⟩,
  ⟨1,2,3,16⟩,
  ⟨2,7,0,16⟩,
  ⟨2,5,0,16⟩,
  ⟨2,8,0,16⟩,
  ⟨2,9,0,16⟩,
  ⟨2,10,0,16⟩,
  ⟨1,2,7,16⟩,
  ⟨1,7,2,16⟩,
  ⟨1,6,2,16⟩,
  ⟨1,7,5,16⟩,
  ⟨1,8,2,16⟩,
  ⟨1,9,2,16⟩,
  ⟨1,10,2,16⟩,
  ⟨1,7,7,16⟩,
  ⟨1,7,15,16⟩,
  ⟨1,6,7,16⟩,
  ⟨1,6,11,16⟩,
  ⟨1,8,7,16⟩,
  ⟨1,9,7,16⟩,
  ⟨1,8,9,16⟩,
  ⟨1,10,7,16⟩,
  ⟨1,9,10,16⟩,
  ⟨1,9,15,16⟩,
  ⟨1,10,11,16⟩,
  ⟨1,10,15,16⟩,
  ⟨2,7,3,16⟩,
  ⟨2,5,3,16⟩,
  ⟨2,8,3,16⟩,
  ⟨2,9,3,16⟩,
  ⟨2,10,3,16⟩,
  ⟨2,7,7,16⟩,
  ⟨2,7,15,16⟩,
  ⟨2,5,7,16⟩,
  ⟨2,5,10,16⟩,
  ⟨2,8,7,16⟩,
  ⟨2,9,7,16⟩,
  ⟨2,8,9,16⟩,
  ⟨2,10,7,16⟩,
  ⟨2,9,10,16⟩,
  ⟨2,9,15,16⟩,
  ⟨2,10,11,16⟩,
  ⟨2,10,15,16⟩,
  ⟨7,8,0,16⟩,
  ⟨7,9,0,16⟩,
  ⟨7,10,0,16⟩,
  ⟨6,7,0,16⟩,
  ⟨6,8,0,16⟩,
  ⟨6,9,0,16⟩,
  ⟨7,8,7,16⟩,
  ⟨7,9,7,16⟩,
  ⟨7,8,9,16⟩,
  ⟨7,10,7,16⟩,
  ⟨7,9,10,16⟩,
  ⟨7,8,14,16⟩,
  ⟨7,9,13,16⟩,
  ⟨7,9,15,16⟩,
  ⟨7,10,12,16⟩,
  ⟨7,10,15,16⟩,
  ⟨5,7,0,16⟩,
  ⟨5,6,0,16⟩,
  ⟨5,7,5,16⟩,
  ⟨5,8,0,16⟩,
  ⟨5,10,0,16⟩,
  ⟨6,7,7,16⟩,
  ⟨6,8,7,16⟩,
  ⟨6,9,7,16⟩,
  ⟨6,8,9,16⟩,
  ⟨6,7,15,16⟩,
  ⟨6,8,11,16⟩,
  ⟨6,9,11,16⟩,
  ⟨6,9,15,16⟩,
  ⟨5,7,7,16⟩,
  ⟨5,6,7,16⟩,
  ⟨5,8,7,16⟩,
  ⟨5,10,7,16⟩,
  ⟨5,7,10,16⟩,
  ⟨5,7,15,16⟩,
  ⟨5,6,11,16⟩,
  ⟨5,8,10,16⟩,
  ⟨5,10,11,16⟩,
  ⟨5,10,15,16⟩,
  ⟨8,9,0,16⟩,
  ⟨8,10,0,16⟩,
  ⟨9,10,0,16⟩,
  ⟨8,10,9,16⟩,
  ⟨8,9,10,16⟩,
  ⟨8,10,11,16⟩,
  ⟨8,10,14,16⟩,
  ⟨9,10,11,16⟩,
  ⟨9,10,15,16⟩]

theorem match13 : actual13.all (ok 13)=true ∧ actual13.map (cell 13)=cells13 := by
  decide +kernel

theorem backward {n : Nat} (hn : n=12 ∨ n=13) {r : Cell} (hr : r∈(book n).rows) :
    ∃ p : SitePair, ok n p=true ∧ cell n p=r := by
  rcases hn with rfl | rfl
  · change r∈cells12 at hr
    rw [← match12.2] at hr
    obtain ⟨p,hp,h⟩ := List.mem_map.mp hr
    exact ⟨p,List.all_eq_true.mp match12.1 _ hp,h⟩
  · change r∈cells13 at hr
    rw [← match13.2] at hr
    obtain ⟨p,hp,h⟩ := List.mem_map.mp hr
    exact ⟨p,List.all_eq_true.mp match13.1 _ hp,h⟩

variable {G : Type} [Grp G] (f : Nat → G)
theorem tautology {r : Cell} (e : f 0=1) (h : easy r=true) : law f r := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [easy,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  unfold law
  rcases h with ⟨rfl,rfl⟩|⟨⟨rfl,rfl⟩,h|h⟩
  · rfl
  · subst a;dsimp;rw [e,left,right]
  · subst b;dsimp;rw [e,left,right]

theorem equivalence {n : Nat} (hn : n=12 ∨ n=13) (e : f 0=1) :
    (∀ r∈(book n).rows, law f r) ↔ ∀ p, ok n p=true → law f (cell n p) := by
  constructor
  · intro h p hp
    exact (forward hn hp).elim (tautology f e) (h _)
  · intro h r hr
    obtain ⟨p,hp,rfl⟩ := backward hn hr
    exact h _ hp

#print axioms equivalence
end FourByFour.Census
end FileEveryCell

/- Original file Catalogue.lean -/
section FileCatalogue
/- Checking the passage between local slide symbols and the Cartesian
   list of rank labels. Works for both three and four vacancies. -/
namespace FourByFour.Census
open FourByFour.Book FourByFour.Strip
def label (n : Nat) (a : Arc) := number n a.g a.p a.q
def decode (n : Nat) := if n=12 then shape12 else shape13
def fitsHere (n g p q : Nat) : Bool :=
  1≤p && p<q && q≤n && q-p≤6 && 8*g+2*n≤p+q+22 && p+q≤8*g+8
def registered (n g p q : Nat) :=
  let t := number n g p q
  t != 0 && (book n).keys.contains t && (decode n t == (g,p,q))
theorem inventory : [12,13].all (fun n => (List.range 3).all (fun g =>
    (List.range 14).all (fun p => (List.range 14).all (fun q =>
      !fitsHere n g p q || registered n g p q)))) = true := by decide +kernel

variable {n : Nat}
theorem code_valid (hn : n=12 ∨ n=13) {a : Arc}
    (h : Eligible (n-1) a) (e : a.p≠a.q) :
    label n a≠0 ∧ label n a∈(book n).keys ∧ decode n (label n a)=(a.g,a.p,a.q) := by
  have hn' : n∈[12,13] := by simp only [List.mem_cons,List.not_mem_nil,or_false];exact hn
  obtain ⟨g,i,l,m,r,q⟩ := (ok_iff _).mp h
  have l' : filled a.l ≤ a.l.length := List.count_le_length
  have m' : filled a.m ≤ a.m.length := List.count_le_length
  have r' : filled a.r ≤ a.r.length := List.count_le_length
  have fit : fitsHere n a.g a.p a.q = true := by
    simp only [fitsHere,Bool.and_eq_true]
    unfold Arc.q Arc.p at e ⊢
    repeat' first | apply And.intro | apply decide_eq_true | omega
  have h' := inventory
  simp only [List.all_eq_true,List.mem_range] at h'
  have k : a.q<14 ∧ a.p<14 := by unfold Arc.q Arc.p; omega
  have z := h' n hn' a.g (by omega) a.p k.2 a.q k.1
  rw [fit,Bool.not_true,Bool.false_or] at z
  simp only [registered,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,beq_iff_eq] at z
  exact ⟨z.1.1,z.1.2,z.2⟩

def ex13 : List (Nat × Nat) := [
  (65468,2),(65374,1),(32734,1),(32623,0),(16367,0),(65341,2),(32701,2),(32607,1),(16351,1),(32575,2),(16319,2),(63475,7),(64375,6),(62455,7),(30711,7),(64831,5),(63871,6),(31615,6),(29695,7),(14335,7),(64639,5),(32127,5),(31231,6),(15359,6),(31999,5),(15871,5),(61247,8),(56959,9),(28543,8),(48383,10),(24319,9),(12287,8),(15871,10),(8191,9),(20479,9),(8191,10),(36863,10)]

def reps (n : Nat) := if n=12 then Dozen.reps else ex13
def real (n : Nat) (p : Nat × Nat) := vertical p.1 p.2 && occupancy (n-1) (cut p.1 p.2) &&
    piece (cut p.1 p.2) == unpack p.1 && after (cut p.1 p.2) == unpack (slide p.1 p.2)

theorem examples (hn : n=12 ∨ n=13) :
    (book n).keys=(reps n).map (fun d => label n (cut d.1 d.2)) ∧
    (reps n).all (real n)=true ∧ 0 ∉ (book n).keys := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem represented (hn : n=12 ∨ n=13) {j : Nat} (hj : j∈(book n).keys) :
    ∃ a : Arc, Eligible (n-1) a ∧ label n a=j := by
  rw [(examples hn).1] at hj
  obtain ⟨d,hd,v⟩ := List.mem_map.mp hj
  have t := List.all_eq_true.mp (examples hn).2.1 _ hd
  simp only [real,Bool.and_eq_true] at t
  exact ⟨_,t.1.1.2,v⟩

variable {G : Type} [Grp G]

theorem letters (n : Nat) (f : Nat → G) (e : f 0=1) :
    Local (fun a => f (label n a)) (n-1) where
  straight := by intros;simp [label,number,Arc.q,filled,e]
  swap0 := by
    intros; simp [label,Arc.q,Arc.p,filled,List.count_cons,List.count_append,
      Nat.add_comm,Nat.add_left_comm]
  swap1 := by
    intros; simp [label,Arc.q,Arc.p,filled,List.count_cons,List.count_append,
      Nat.add_comm,Nat.add_left_comm]
  swap2 := by intros;rfl
  narrow := by intros;simp [label,Arc.q,Arc.p,filled,List.count_append]

structure Spells (n : Nat) (v : Arc → G) (f : Nat → G) : Prop where
  unit : f 0=1
  outside : ∀ i, i∉(book n).keys → f i=1
  read : ∀ a, Eligible (n-1) a → v a=f (label n a)

theorem uniqueNames (hn : n=12 ∨ n=13) {v : Arc → G} (h : Local v (n-1)) :
    ∃ f, Spells n v f ∧ ∀ g, Spells n v g → g=f := by
  classical
  let rep : Nat → G := fun i => if hi : i∈(book n).keys then
      v (Classical.choose (represented hn hi)) else 1
  have outside : ∀ i, i∉(book n).keys → rep i=1 :=
    fun _ e => dite_eq_right e
  have z := outside 0 (examples hn).2.2
  have p : Spells n v rep := by
    refine ⟨z,outside,?_⟩
    intro a ha
    by_cases eq : a.p=a.q
    · rw [h.idle ha eq,show label n a=0 by simp [label,number,eq],z]
    · have d := code_valid hn ha eq
      obtain ⟨hb,he⟩ := Classical.choose_spec (represented hn d.2.1)
      let b := Classical.choose (represented hn d.2.1)
      change label n b = label n a at he
      have ne : b.p≠b.q := by
        intro e;exact d.1 (he.symm.trans (by simp [label,number,e]))
      have u := (code_valid hn hb ne).2.2
      have uu : (a.g,a.p,a.q)=(b.g,b.p,b.q) := d.2.2.symm.trans
        ((congrArg (decode n) he.symm).trans u)
      simp only [Prod.mk.injEq] at uu
      unfold rep
      rw [dite_eq_left d.2.1]
      exact h.ranks ha hb uu
  refine ⟨rep,p,?_⟩
  intro g q;funext i
  by_cases e : i∈(book n).keys
  · obtain ⟨a,j,rfl⟩ := represented hn e
    exact (q.read _ j).symm.trans (p.read _ j)
  · exact (q.outside i e).trans (outside i e).symm

#print axioms uniqueNames
end FourByFour.Census
end FileCatalogue
