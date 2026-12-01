import Pruning.Batch0
import Pruning.Batch1
import Pruning.Batch2

namespace Pruning.Witness

theorem allPairs (x y : Fin 93) (h : x ≠ y) : CorrectPair x y := by
  by_cases a : x.val < 31
  · exact batch0 ⟨x.val, a⟩ y h
  by_cases b : x.val < 62
  · let u : Fin 31 := ⟨x.val - 31, by omega⟩
    have eq : (⟨u.val + 31, by omega⟩ : Fin 93) = x := Fin.ext (by dsimp [u]; omega)
    simpa only [eq] using batch1 u y (eq.symm ▸ h)
  · let u : Fin 31 := ⟨x.val - 62, by omega⟩
    have eq : (⟨u.val + 62, by omega⟩ : Fin 93) = x := Fin.ext (by dsimp [u]; omega)
    simpa only [eq] using batch2 u y (eq.symm ▸ h)

end Pruning.Witness
