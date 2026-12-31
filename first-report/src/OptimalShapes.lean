/- Exact count at the level of chronological slide words.
   The labels may be chosen independently at the initial position.
   Neither time shift nor reversal is factored out. -/
import RealOrbit
import TreeCert
import FaceCert
import OrbitCert

namespace FourByFour.Schedule

/-- A logical, site-number description which makes no reference to
    stored records, access paths, or program execution. -/
def BentCross (w : Script) : Prop :=
  ∃ b ∈ ([5,6,9,10] : List Nat), ∃ a c d e : Nat,
    adjacent b a=true ∧ adjacent b c=true ∧ adjacent b d=true ∧ adjacent b e=true ∧
    a≠c ∧ a≠d ∧ a≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧
    bent a c=true ∧ bent d e=true ∧
    (w=fork a b c d e ∨ w=startMid (fork a b c d e))

theorem positions_iff (w : Script) : w∈starList ↔ BentCross w := by
  simp only [starList,List.mem_flatMap,near_iff]
  constructor
  · rintro ⟨b,hb,a,ha,c,hc,d,hd,e,he,k⟩
    split at k
    · rename_i j
      simp only [Bool.and_eq_true,bne_iff_ne] at j
      obtain ⟨⟨⟨⟨⟨⟨⟨ac,ad⟩,ae⟩,cd⟩,ce⟩,de⟩,l⟩,r⟩ := j
      exact ⟨b,hb,a,c,d,e,ha,hc,hd,he,ac,ad,ae,cd,ce,de,l,r,by simpa using k⟩
    · contradiction
  · rintro ⟨b,hb,a,c,d,e,ha,hc,hd,he,ac,ad,ae,cd,ce,de,l,r,t⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,e,he,by simpa [ac,ad,ae,cd,ce,de,l,r] using t⟩

theorem kernel_iff (w : Script) : KernelWord w ↔ w∈family :=
  ⟨only_if tree_all faces_test arms_test,enough audit_all⟩

theorem by_position (w : Script) : w∈family ↔ w∈starList :=
  ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp into_positions w h),
   fun h => List.contains_iff_mem.mp (List.all_eq_true.mp from_positions w h)⟩

theorem cross_iff (w : Script) : KernelWord w ↔ BentCross w := by
  rw [kernel_iff,by_position,positions_iff]

theorem exact_shape :
    starList.length=128 ∧ starList.Nodup ∧ ∀ w, KernelWord w ↔ w∈starList :=
  ⟨size_stars,unique_stars,fun w => (kernel_iff w).trans (by_position w)⟩

#print axioms cross_iff
#print axioms exact_shape
end FourByFour.Schedule
