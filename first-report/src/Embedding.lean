/- The 19 abstract patterns left by geometric pruning are one double
   lap, sixteen orderings on four cyclic sites, and two phases of a cross.
   Here we test only the possible embeddings of a face and of a cross. -/
import Bends
import Selection

namespace FourByFour.Schedule
variable {w p : Script} {s : Board} {a b c d e : Nat}

theorem near_iff : b∈near a ↔ adjacent a b=true := by
  rw [near,List.mem_filter]
  exact ⟨And.right,fun t => ⟨List.mem_range.mpr (Spin.adj_data t).2.1,t⟩⟩

def allFaces := (List.range 16).all testFaces
def allArms := (List.range 16).all testArms

theorem checkAround (h : allFaces=true)
    (ab : adjacent a b=true) (bc : adjacent b c=true)
    (cd : adjacent c d=true) (da : adjacent d a=true) (ac : a≠c) (bd : b≠d)
    (t : w∈around a b c d) : isTurn w=true := by
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (Spin.adj_data ab).1)
  have hb := List.all_eq_true.mp ha b (near_iff.mpr ab)
  have hc := List.all_eq_true.mp hb c (near_iff.mpr bc)
  have hd := List.all_eq_true.mp hc d (near_iff.mpr cd)
  simp only [quadOK,da,bne_iff_ne.mpr ac,bne_iff_ne.mpr bd,Bool.and_true,↓reduceIte] at hd
  exact List.all_eq_true.mp hd w t

theorem checkCross (h : allArms=true)
    (ba : adjacent b a=true) (bc : adjacent b c=true)
    (bd : adjacent b d=true) (be : adjacent b e=true)
    (ac : a≠c) (ad : a≠d) (ae : a≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) :
    accepted (fork a b c d e)=true ∧ accepted (startMid (fork a b c d e))=true := by
  have hb := List.all_eq_true.mp h b (List.mem_range.mpr (Spin.adj_data ba).1)
  have ha := List.all_eq_true.mp hb a (near_iff.mpr ba)
  have hc := List.all_eq_true.mp ha c (near_iff.mpr bc)
  have hd := List.all_eq_true.mp hc d (near_iff.mpr bd)
  have he := List.all_eq_true.mp hd e (near_iff.mpr be)
  simpa [crossOK,ac,ad,ae,cd,ce,de] using he

theorem faithful {f : Nat → Nat} (t : w=ren f p)
    (q : a ∈ w.map Prod.fst) : f (Function.invFun f a)=a := by
  rw [t,fst_map] at q
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp q
  exact Function.invFun_eq ⟨j,rfl⟩

theorem different {f : Nat → Nat} (t : w=ren f p)
    (ha : a ∈ w.map Prod.fst) (hb : b ∈ w.map Prod.fst) (ne : a≠b) :
    Function.invFun f a≠Function.invFun f b := by
  intro h
  exact ne ((faithful t ha).symm.trans ((congrArg f h).trans (faithful t hb)))

theorem unrename {f : Nat → Nat} (hf : Function.Injective f) (t : w=ren f p) :
    p=ren (Function.invFun f) w := by
  rw [t,ren,ren,List.map_map]
  have v : remap (Function.invFun f) ∘ remap f=id := by
    funext m
    exact Prod.ext (Function.leftInverse_invFun hf m.1) (Function.leftInverse_invFun hf m.2)
  rw [v,List.map_id]

theorem along {f : Nat → Nat} (l : Spin.Legal (ren f w)) (h : (a,b) ∈ w) :
    adjacent (f a) (f b)=true :=
  l (remap f (a,b)) (List.mem_map_of_mem h)

/-- Double lap is detected by the four sites of the first circuit. -/
def twice (a b c d : Nat) : Script := [(a,b),(b,c),(c,d),(d,a),(a,b),(b,c),(c,d),(d,a)]
def Double (p : Script) := ∃ a b c d, p=twice a b c d

theorem around_info (h : w ∈ around a b c d) :
    (a,b)∈w ∧ (b,c)∈w ∧ (c,d)∈w ∧ (d,a)∈w := by
  simp only [around,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem faceCase {f : Nat → Nat} (fcheck : allFaces=true)
    (t : w=ren f p) (hs : Spin.Legal (ren (Function.invFun f) w))
    (h : w∈around a b c d) (ac : a≠c) (bd : b≠d) :
    isTurn (ren (Function.invFun f) w)=true := by
  obtain ⟨ab,bc,cd,da⟩ := around_info h
  have hu := different t (a:=a) (b:=c)
    (List.mem_map_of_mem ab) (List.mem_map_of_mem cd) ac
  have hv := different t (a:=b) (b:=d)
    (List.mem_map_of_mem bc) (List.mem_map_of_mem da) bd
  exact checkAround fcheck (along hs ab) (along hs bc) (along hs cd) (along hs da) hu hv
    (List.mem_map_of_mem (f:=ren (Function.invFun f)) h)

theorem armCase {f : Nat → Nat} (fcheck : allArms=true)
    (t : w=ren f p) (hs : Spin.Legal (ren (Function.invFun f) w))
    (h : w=fork a b c d e ∨ w=startMid (fork a b c d e))
    (ac : a≠c) (ad : a≠d) (ae : a≠e) (cd : c≠d) (ce : c≠e) (de : d≠e) :
    accepted (ren (Function.invFun f) w)=true := by
  have ha : (a,b)∈w ∧ (c,b)∈w ∧ (d,b)∈w ∧ (e,b)∈w := by
    rcases h with h|h <;> rw [h] <;> simp [fork,startMid]
  obtain ⟨a₁,c₁,d₁,e₁⟩ := ha
  have a₂ : a∈w.map Prod.fst := List.mem_map_of_mem a₁
  have c₂ : c∈w.map Prod.fst := List.mem_map_of_mem c₁
  have d₂ : d∈w.map Prod.fst := List.mem_map_of_mem d₁
  have e₂ : e∈w.map Prod.fst := List.mem_map_of_mem e₁
  have k := checkCross fcheck (flip_adj (along hs a₁)) (flip_adj (along hs c₁))
    (flip_adj (along hs d₁)) (flip_adj (along hs e₁))
    (different t a₂ c₂ ac) (different t a₂ d₂ ad) (different t a₂ e₂ ae)
    (different t c₂ d₂ cd) (different t c₂ e₂ ce) (different t d₂ e₂ de)
  rcases h with h|h
  · rw [h];exact k.1
  · rw [h];exact k.2

def patternTest (w : Script) : Bool :=
  w==twice 0 1 3 5 ||
  (around 0 1 3 4).contains w || (around 0 1 5 2).contains w ||
  (around 0 1 2 3).contains w || w==fork 0 1 3 4 7 || w==startMid (fork 9 0 1 2 5)

theorem pattern_test : patterns.all patternTest=true := by decide +kernel

theorem alternatives (fcheck : allFaces=true) (acheck : allArms=true)
    (t : Templates p) (l : Spin.Legal p) : Double p ∨ accepted p=true := by
  obtain ⟨f,hf,k⟩ := t
  have ep : p=ren (Function.invFun f) (ren f p) := unrename hf rfl
  have u : Spin.Legal (ren (Function.invFun f) (ren f p)) := by rw [←ep];exact l
  have e := List.all_eq_true.mp pattern_test _ k
  simp only [patternTest,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at e
  rcases e with ((((h|h)|h)|h)|h)|h
  · left
    rw [ep,h]
    exact ⟨Function.invFun f 0,Function.invFun f 1,Function.invFun f 3,Function.invFun f 5,rfl⟩
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep,accepted,faceCase fcheck rfl u h (by decide) (by decide),Bool.true_or]
  · right;rw [ep]
    exact armCase acheck rfl u (.inl h) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · right;rw [ep]
    exact armCase acheck rfl u (.inr h) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

#print axioms alternatives
end FourByFour.Schedule
