import Pruning.PairCheck
import Pruning.RankBridge
import Pruning.Completion

namespace Pruning.Witness

set_option maxRecDepth 10000

/-- Lift the two-position check to every permutation of the input ranks. -/
theorem liftPairCheck
    (checked : ∀ x y : Fin 93, x ≠ y → CorrectPair x y)
    (v : Values 93) (hp : IsPermutation v) :
    output selector v 92 = 92 ∧ output selector v 91 = 91 ∧ touches 91 selector v ≤ 15 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := ranks_exist v hp
  let s : PairState 93 := ⟨x, y⟩
  have m92 : threshold 92 v = singleMark x := by
    funext i
    have hbound := hp.1 i
    have hiff : 92 ≤ v i ↔ i = x := by
      constructor
      · intro hi
        exact hp.2 i x (by omega)
      · rintro rfl
        omega
    simp [threshold, singleMark, hiff]
  have m91 : threshold 91 v = twoMarks x y := by
    funext i
    have hbound := hp.1 i
    have hiff : 91 ≤ v i ↔ i = x ∨ i = y := by
      constructor
      · intro hi
        have alt : v i = v x ∨ v i = v y := by omega
        exact alt.imp (hp.2 i x) (hp.2 i y)
      · rintro (rfl | rfl) <;> omega
    simp [threshold, twoMarks, hiff]
  obtain ⟨t, u, k⟩ := pairRun_correct selector s hxy
  have h := checked x y hxy
  change (pairRun selector s).1.top = 92 ∧ (pairRun selector s).1.second = 91 ∧
    (pairRun selector s).2 ≤ 15 at h
  obtain ⟨ht, hu, hk⟩ := h
  have out92 : threshold 92 (output selector v) = singleMark 92 := by
    rw [threshold_output, m92]
    exact t.trans (congrArg singleMark ht)
  have out91 : threshold 91 (output selector v) = twoMarks 92 91 := by
    rw [threshold_output, m91]
    exact u.trans (by rw [ht, hu])
  have bound := (Completion.output_perm selector v hp).1 92
  have t92 := congrFun out92 92
  have t91 := congrFun out92 91
  have u91 := congrFun out91 91
  simp [threshold, singleMark, twoMarks] at t92 t91 u91
  refine ⟨by omega, by omega, ?_⟩
  rw [touches_eq_markedTouches, m91]
  exact k.symm ▸ hk

end Pruning.Witness
