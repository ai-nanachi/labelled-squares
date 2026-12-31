/- Matching the packed search to motion with fixed labels. -/
import TileFields
import NineRoots

namespace FourByFour.Fence
open Schedule Compression
variable {o : Origin 13} {s t u v : Board} {seed h i j k b : Nat} {p q w : Script}

theorem begin_at (g : gaps s=v) (a : initOK v seed h=true) :
    Encoded s s [] seed seed h := by
  subst v
  have mem {j} (hj : j<16) : (gaps s).contains j=true ↔ j∉s := by
    simp [gaps,hj]
  refine ⟨?_,?_,fun _ _ _ _ => rfl⟩
  · intro j hj
    have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a _ (List.mem_range.mpr hj))).1
    rw [eq_of_beq t];exact mem hj
  · intro j hj e k hk
    have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a _ (List.mem_range.mpr hj))).2
    have m := (mem hj).mpr e
    rw [m,Bool.not_true,Bool.false_or,beq_iff_eq] at t
    have d := congrArg (fun y : Nat => y.testBit k) t
    change (((seed >>> (4*j)) &&& 15)).testBit k=(0:Nat).testBit k at d
    rw [Nat.testBit_and,Nat.testBit_shiftRight,show (15:Nat)=2^4-1 by rfl,
        Nat.testBit_two_pow_sub_one,decide_eq_true hk,Bool.and_true,Nat.zero_testBit] at d
    exact d

theorem next_tags {m : Move} (e : play s p=some t) (a : Encoded s t p seed b h)
    (adm : adjacent m.1 m.2=true) (t₀ : m.1∈t) (f₀ : m.2∉t) :
    Encoded s (t.map (jump m)) (p++[m]) seed
      (goTiles b (index m)) (goHoles h (index m)) := by
  obtain ⟨x,y⟩ := m
  obtain ⟨_,ax,ay⟩ := index_data (m:=(x,y)) adm
  have hxy : x≠y := by intro l;exact f₀ (l ▸ t₀)
  have low := Spin.adj_data adm
  dsimp only at ax ay
  constructor
  · intro j hj
    rw [goHoles,Nat.testBit_xor,Nat.testBit_xor,oneBit,oneBit,ax,ay,after_iff t₀]
    by_cases u : x=j
    · subst j
      have v : h.testBit x=false := Bool.eq_false_iff.mpr (fun c => (a.holes _ hj).mp c t₀)
      simp [v,hxy,hxy.symm]
    by_cases v : y=j
    · subst j
      have r := (a.holes _ hj).mpr f₀
      simp [u,r,hxy.symm]
    simp [u,v,Ne.symm u,Ne.symm v,a.holes _ hj]
  · intro j hj off k hk
    rw [after_iff t₀,not_or] at off
    rw [update_bit _ _ _ hk,ax,ay]
    by_cases g : j=x
    · subst j;simp [hxy]
    have n : j∉t := fun v => off.2 ⟨g,v⟩
    simp [off.1,g,a.empty _ hj n k hk]
  · intro i hi k hk
    have m := trace_mem e hi
    have c : trace i p≠y := fun t' => f₀ (t' ▸ m)
    rw [trace_app]
    change bit _ (jump (x,y) (trace i p)) k=_
    rw [update_bit _ _ _ hk,ax,ay]
    have v := a.labels i hi k hk
    by_cases g : trace i p=x
    · rw [g] at v
      simp [jump,g,hxy.symm,a.empty y low.2.1 f₀ k hk,v]
    simp [jump,g,c,v]

theorem end_code {b' h' : Nat} (a : Encoded s t p seed b h) (a' : Encoded s t q seed b' h')
    (e : play s p=some t) (f : play s q=some t) : b%2^64=b'%2^64 := by
  apply joint_digits
  intro j hj k hk
  by_cases u : j∈t
  · have r := Spin.play_map e
    have g := List.map_eq_map_iff.mp (r.trans (Spin.play_map f).symm)
    rw [←r] at u
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
    exact (a.labels i hi k hk).trans (by rw [g i hi];exact (a'.labels i hi k hk).symm)
  · rw [a.empty j hj u k hk,a'.empty j hj u k hk]

variable {F : Nat → Nat → Script → Bool}

theorem complete (e : play s p=some t) (f : play t q=some u)
    (m : Encoded s t p seed b h) (hz : q.length≤k)
    (a : admissible (p++q)) {d : Nat} (d0 : opening p.reverse d)
    (test : search F k b h d p.reverse=true) :
    ∃ B H, Encoded s u (p++q) seed B H ∧ F (k-q.length) B (p++q).reverse=true := by
  induction q generalizing p k t b h d with
  | nil =>
    have w : t=u := Option.some.inj f
    subst u
    rw [List.append_nil,List.length_nil,Nat.sub_zero]
    refine ⟨b,h,m,?_⟩
    cases k with
    | zero => exact test
    | succ k => exact (Bool.and_eq_true_iff.mp test).1
  | cons x q ih =>
    cases k with
    | zero => simp at hz
    | succ k =>
      have rr := Spin.play_cons f
      obtain ⟨ad,y,z,g⟩ := rr
      have j : step (index x)=x := recovers ad
      have b₁ := Spin.adj_data ad
      have h₁ : h.testBit x.1=false :=
        Bool.eq_false_iff.mpr (fun i => (m.holes _ b₁.1).mp i y)
      have want := step_included (m:=x) ad h₁ ((m.holes _ b₁.2.1).mpr z)
      have use := d0 _ (index_data ad).1 (by rw [j];exact a p x q rfl)
      rw [search,Bool.and_eq_true] at test
      have y' := selected test.2 (i:=index x) (by rw [Nat.testBit_and,want,use];rfl)
      have ex : play t [x]=some (t.map (jump x)) := by rw [play,ite_eq_left];rfl;simp [ad,y,z]
      have eq := (Spin.play_append e _).trans ex
      have clean := update_open d0 (index_data ad).1
      rw [j] at y' clean
      rw [show x::p.reverse=(p++[x]).reverse by simp] at y' clean
      rw [show p++x::q=(p++[x])++q by simp] at a ⊢
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih eq g (next_tags e m ad y z) (by simpa using hz) a clean y'

#print axioms complete
end FourByFour.Fence
