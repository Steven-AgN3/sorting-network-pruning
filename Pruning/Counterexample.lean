import Pruning.Selector
import Pruning.Correctness
import Pruning.TreeBound
import Pruning.OrderTransfer

namespace Pruning

open Witness

/-- The concrete 93-input sorting network, including the sorting suffix. -/
def sorter93 : Network 93 := selector ++ Completion.sortPrefix 93 91 (by decide)

theorem sorter93_correct :
    Sorts sorter93 ∧ ∀ v, IsPermutation v → touches 91 sorter93 v = touches 91 selector v := by
  apply Completion.complete_fixed
  intro v hp i hi
  obtain ⟨ht, hu, _⟩ := liftPairCheck allPairs v hp
  have b := i.isLt
  have eq : i.val = 91 ∨ i.val = 92 := by omega
  rcases eq with a | a
  · have e : i = 91 := Fin.ext a
    exact (congrArg (output selector v) e).trans (hu.trans a.symm)
  · have e : i = 92 := Fin.ext a
    exact (congrArg (output selector v) e).trans (ht.trans a.symm)

theorem sorter93_budget (v : Values 93) (hp : IsPermutation v) :
    touches 91 sorter93 v ≤ 15 := by
  rw [sorter93_correct.2 v hp]
  exact (liftPairCheck allPairs v hp).2.2

theorem sorter93_attains : ∃ v : Values 93, IsPermutation v ∧ touches 91 sorter93 v = 15 := by
  let v : Values 93 := fun i => 92 - i.val
  have perm : IsPermutation v := by
    constructor
    · intro i
      dsimp [v]
      omega
    · intro i j h
      apply Fin.ext
      dsimp [v] at h
      have := i.isLt
      have := j.isLt
      omega
  have initial : threshold 91 v = twoMarks (0 : Fin 93) 1 := by
    funext i
    have iff : 91 ≤ v i ↔ i = 0 ∨ i = 1 := by
      simp only [v, Fin.ext_iff]
      change 91 ≤ 92 - i.val ↔ i.val = 0 ∨ i.val = 1
      omega
    simp [threshold, twoMarks, iff]
  have actual : (pairRun selector ⟨0, 1⟩).2 = 15 := by decide +kernel
  refine ⟨v, perm, ?_⟩
  rw [sorter93_correct.2 v perm, touches_eq_markedTouches, initial]
  exact (pairRun_correct selector ⟨0, 1⟩ (by decide)).2.2.trans actual

/-- Equation (12) of the 1972 chapter fails for a full 93-input sorter. -/
theorem not_vanVoorhisBound : ¬ VanVoorhisBound := by
  intro claim
  obtain ⟨v, t, hp, leaves, small⟩ := claim 93 (by decide) sorter93 sorter93_correct.1
  have ht := tree93_weight_gt t leaves
  have cost := sorter93_budget v hp
  change t.weight ≤ 2 ^ touches 91 sorter93 v at small
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) cost
  change 2 ^ touches 91 sorter93 v ≤ 32768 at cap
  omega

end Pruning
