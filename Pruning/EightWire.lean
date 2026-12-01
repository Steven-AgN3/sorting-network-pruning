import Pruning.Model

namespace Pruning

def markedOutput : Network n → Marks n → Marks n
  | [], m => m
  | g :: rest, m => markedOutput rest (g.mark m)

def twoMarks (x y : Fin n) : Marks n := fun i => decide (i = x ∨ i = y)

def singleMark (x : Fin n) : Marks n := fun i => decide (i = x)

/-- Track the binary ancestry of maximum candidates on each wire.
With only one nonempty input the maximum passes through without branching. -/
def ancestryJoin : Option Tree → Option Tree → Option Tree
  | some l, some r => some (.node l r)
  | none, r => r
  | l, none => l

def ancestry : Network n → (Fin n → Option Tree) → Fin n → Option Tree
  | [], state => state
  | g :: rest, state => ancestry rest fun i =>
      if i = g.high then ancestryJoin (state g.low) (state g.high)
      else if i = g.low then none else state i

namespace EightWire

private def gate (high low : Fin 8) (h : low ≠ high := by decide) : Gate 8 :=
  ⟨low, high, h⟩

def net : Network 8 :=
  [gate 6 7, gate 0 7, gate 1 2, gate 0 1, gate 5 6, gate 4 5, gate 3 4,
   gate 0 3, gate 2 1, gate 6 2, gate 5 4, gate 6 5, gate 3 6]

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem maximumOutput :
    ∀ x i : Fin 8, markedOutput net (singleMark x) i = singleMark 0 i := by decide

theorem topTwoOutput :
    ∀ x y : Fin 8, x ≠ y → ∀ i : Fin 8,
      markedOutput net (twoMarks x y) i = twoMarks 0 3 i := by decide

theorem costAtMostEight :
    ∀ x y : Fin 8, x ≠ y → markedTouches net (twoMarks x y) ≤ 8 := by decide

theorem costAttainsEight :
    ∃ x y : Fin 8, x ≠ y ∧ markedTouches net (twoMarks x y) = 8 := by decide

theorem ancestryWeight :
    ((ancestry net (fun _ => some Tree.leaf) 0).map Tree.weight) = some 272 := by decide

end EightWire
end Pruning
