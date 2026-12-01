import Pruning.Model

namespace Pruning

private def sourceWire (g : Gate n) (keep : Bool) (i : Fin n) : Fin n :=
  if keep then i else if i = g.low then g.high else if i = g.high then g.low else i

/-- Execute a comparator by exchanging its endpoints when their values are inverted. -/
def Gate.ordered [LE α] [DecidableLE α] (g : Gate n) (v : Fin n → α) (i : Fin n) : α :=
  v (sourceWire g (decide (v g.low ≤ v g.high)) i)

def orderedOutput [LE α] [DecidableLE α] : Network n → (Fin n → α) → (Fin n → α)
  | [], v => v
  | g :: tail, v => orderedOutput tail (g.ordered v)

private theorem compare_source (g : Gate n) (r : Values n) (i : Fin n) :
    g.compare r i = r (sourceWire g (decide (r g.low ≤ r g.high)) i) := by
  by_cases keep : r g.low ≤ r g.high
  · by_cases a : i = g.low <;> by_cases b : i = g.high <;>
      simp [Gate.compare, sourceWire, keep, a, b, g.distinct.symm,
        Nat.min_eq_left keep, Nat.max_eq_right keep]
  · have rev : r g.high ≤ r g.low := by omega
    by_cases a : i = g.low <;> by_cases b : i = g.high <;>
      simp [Gate.compare, sourceWire, keep, a, b, g.distinct.symm,
        Nat.min_eq_right rev, Nat.max_eq_left rev]

theorem orderedOutput_nat (net : Network n) (v : Values n) :
    orderedOutput net v = output net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g tail ih =>
    have e : g.ordered v = g.compare v := funext (fun i => (compare_source g v i).symm)
    simpa only [orderedOutput, output, e] using ih (g.compare v)

private def Refines [LE α] (r : Values n) (v : Fin n → α) : Prop :=
  ∀ i j, r i ≤ r j → v i ≤ v j

private theorem refine_gate [LE α] [DecidableLE α] [Std.IsLinearOrder α]
    (g : Gate n) (r : Values n) (v : Fin n → α) (h : Refines r v) :
    Refines (g.compare r) (g.ordered v) := by
  let step := sourceWire g (decide (r g.low ≤ r g.high))
  have tagged (i : Fin n) : g.ordered v i = v (step i) := by
    by_cases hr : r g.low ≤ r g.high
    · have hv := h g.low g.high hr
      simp [Gate.ordered, step, hr, hv]
    · by_cases hv : v g.low ≤ v g.high
      · have eq := Std.IsPartialOrder.le_antisymm _ _ hv (h g.high g.low (by omega))
        by_cases a : i = g.low <;> by_cases b : i = g.high <;>
          simp [Gate.ordered, step, sourceWire, hr, a, b, g.distinct.symm, eq]
      · simp [Gate.ordered, step, hr, hv]
  intro i j hij
  rw [tagged, tagged]
  apply h
  simpa only [compare_source, step] using hij

private theorem refine_run [LE α] [DecidableLE α] [Std.IsLinearOrder α]
    (net : Network n) (r : Values n) (v : Fin n → α) (h : Refines r v) :
    Refines (output net r) (orderedOutput net v) := by
  induction net generalizing v r with
  | nil => exact h
  | cons g tail ih => exact ih _ _ (refine_gate g r v h)

private theorem choose_ranks [LE α] [DecidableLE α] [Std.IsLinearOrder α] (v : Fin n → α) :
    ∃ r : Values n, IsPermutation r ∧ Refines r v := by
  let cmp := fun i j : Fin n => decide (v i ≤ v j)
  let rows := (List.finRange n).mergeSort cmp
  have len : rows.length = n := by simp [rows]
  have mem (i : Fin n) : i ∈ rows :=
    List.mem_mergeSort.mpr (List.mem_finRange i)
  have bound (i : Fin n) : rows.idxOf i < rows.length := List.idxOf_lt_length_of_mem (mem i)
  have get (i : Fin n) : rows[rows.idxOf i]'(bound i) = i := List.getElem_idxOf (bound i)
  have inj (i j : Fin n) (e : rows.idxOf i = rows.idxOf j) : i = j := by
    calc i = rows[rows.idxOf i]'(bound i) := (get i).symm
         _ = rows[rows.idxOf j]'(bound j) := by simp only [e]
         _ = j := get j
  have sorted : rows.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · intro i j k a b
      simp only [cmp, decide_eq_true_eq] at *
      exact Std.IsPreorder.le_trans _ _ _ a b
    · intro i j
      simpa [cmp] using Std.IsLinearPreorder.le_total (v i) (v j)
  refine ⟨fun i => rows.idxOf i, ⟨fun i => by simpa [len] using bound i, inj⟩, ?_⟩
  intro i j hij
  change rows.idxOf i ≤ rows.idxOf j at hij
  by_cases e : rows.idxOf i = rows.idxOf j
  · rw [inj i j e]
    exact Std.IsPreorder.le_refl _
  · have pair := sorted.rel_getElem_of_lt (bound i) (bound j) (Nat.lt_of_le_of_ne hij e)
    simpa [cmp, get] using pair

/-- Sorting all rank permutations suffices for arbitrary keys in a decidable linear
order, with repeated values allowed. The gate output uses the same physical wires. -/
theorem sorts_linear_order [LE α] [DecidableLE α] [Std.IsLinearOrder α]
    (net : Network n) (hs : Sorts net) (v : Fin n → α) (i j : Fin n) (hij : i.val ≤ j.val) :
    orderedOutput net v i ≤ orderedOutput net v j := by
  obtain ⟨r, hp, hv⟩ := choose_ranks v
  apply refine_run net r v hv i j
  simpa only [hs r hp] using hij

theorem sorts_nondecreasing (net : Network n) (hs : Sorts net) (v : Values n)
    (i j : Fin n) (hij : i.val ≤ j.val) : output net v i ≤ output net v j := by
  simpa only [orderedOutput_nat] using sorts_linear_order net hs v i j hij

end Pruning
