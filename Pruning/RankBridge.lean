import Pruning.Model

namespace Pruning

/-- Every rank in the range of a finite permutation occurs at an input. -/
theorem rank_occurs {n : Nat} (v : Values n) (h : IsPermutation v)
    (k : Nat) (hk : k < n) : ∃ i, v i = k := by
  classical
  let image := (List.finRange n).map v
  have distinct : image.Nodup :=
    (List.nodup_finRange n).map v (fun a b hab heq => hab (h.2 a b heq))
  apply Classical.byContradiction
  intro missing
  have absent : k ∉ image := by
    intro mem
    obtain ⟨i, _, hi⟩ := List.mem_map.mp mem
    exact missing ⟨i, hi⟩
  have distinct' : (k :: image).Nodup := List.nodup_cons.mpr ⟨absent, distinct⟩
  have contained : k :: image ⊆ List.range n := by
    intro a mem
    rcases List.mem_cons.mp mem with rfl | ha
    · exact List.mem_range.mpr hk
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (h.1 i)
  have tooLong := distinct'.length_le_of_subset contained
  simp [image] at tooLong
  omega

theorem ranks_exist (v : Values 93) (h : IsPermutation v) :
    ∃ x y : Fin 93, x ≠ y ∧ v x = 92 ∧ v y = 91 := by
  obtain ⟨x, hx⟩ := rank_occurs v h 92 (by decide)
  obtain ⟨y, hy⟩ := rank_occurs v h 91 (by decide)
  refine ⟨x, y, ?_, hx, hy⟩
  intro eq
  subst y
  omega

end Pruning
