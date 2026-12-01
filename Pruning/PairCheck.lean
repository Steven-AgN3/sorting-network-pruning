import Pruning.Witness

namespace Pruning.Witness

def CorrectPair (x y : Fin 93) : Prop :=
  let r := pairRun selector ⟨x, y⟩
  r.1.top = 92 ∧ r.1.second = 91 ∧ r.2 ≤ 15

instance (x y : Fin 93) : Decidable (CorrectPair x y) := by
  unfold CorrectPair
  infer_instance

set_option maxRecDepth 200000
set_option maxHeartbeats 0

end Pruning.Witness
