import Std

namespace Pruning

structure Gate (n : Nat) where
  low : Fin n
  high : Fin n
  distinct : low ≠ high

abbrev Network (n : Nat) := List (Gate n)
abbrev Values (n : Nat) := Fin n → Nat
abbrev Marks (n : Nat) := Fin n → Bool

def Gate.compare (g : Gate n) (v : Values n) (i : Fin n) : Nat :=
  if i = g.low then min (v g.low) (v g.high)
  else if i = g.high then max (v g.low) (v g.high)
  else v i

/-- Each position in the list is one physical gate, even if its endpoints repeat. -/
def output : Network n → Values n → Values n
  | [], v => v
  | g :: rest, v => output rest (g.compare v)

def IsPermutation (v : Values n) : Prop :=
  (∀ i, v i < n) ∧ (∀ i j, v i = v j → i = j)

def Sorts (net : Network n) : Prop :=
  ∀ v, IsPermutation v → ∀ i, output net v i = i.val

def threshold (k : Nat) (v : Values n) : Marks n :=
  fun i => decide (k ≤ v i)

def Gate.mark (g : Gate n) (m : Marks n) (i : Fin n) : Bool :=
  if i = g.low then m g.low && m g.high
  else if i = g.high then m g.low || m g.high
  else m i

def Gate.hit (g : Gate n) (m : Marks n) : Nat :=
  if m g.low || m g.high then 1 else 0

/-- Physical count from a run on ranks, counting each gate at most once. -/
def touches (k : Nat) : Network n → Values n → Nat
  | [], _ => 0
  | g :: rest, v =>
    (if k ≤ v g.low ∨ k ≤ v g.high then 1 else 0) + touches k rest (g.compare v)

def markedTouches : Network n → Marks n → Nat
  | [], _ => 0
  | g :: rest, m => g.hit m + markedTouches rest (g.mark m)

theorem threshold_compare (k : Nat) (g : Gate n) (v : Values n) :
    threshold k (g.compare v) = g.mark (threshold k v) := by
  funext i
  have hmax (x y : Nat) : (k ≤ max x y) ↔ k ≤ x ∨ k ≤ y := by omega
  by_cases a : i = g.low <;> by_cases b : i = g.high <;>
    simp [threshold, Gate.compare, Gate.mark, a, b, Ne.symm g.distinct, Nat.le_min,
      hmax, Bool.decide_and, Bool.decide_or]

theorem touches_eq_markedTouches (net : Network n) (k : Nat) (v : Values n) :
    touches k net v = markedTouches net (threshold k v) := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    simp [touches, markedTouches, ih (g.compare v), threshold_compare, Gate.hit,
      threshold]

inductive Tree
  | leaf
  | node (left right : Tree)
  deriving Repr

def Tree.leaves : Tree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def Tree.height : Tree → Nat
  | .leaf => 0
  | .node l r => max l.height r.height + 1

def Tree.weight : Tree → Nat
  | .leaf => 0
  | .node l r => 2 * (l.weight + r.weight + 2 ^ (l.height + r.height))

/-- Van Voorhis (12), in witness form avoiding logarithms and finite minima.
The two largest ranks in a permutation of 0,...,n-1 are at least n-2. -/
def VanVoorhisBound : Prop :=
  ∀ (n : Nat), 3 ≤ n → ∀ (net : Network n), Sorts net →
    ∃ (v : Values n) (t : Tree),
      IsPermutation v ∧ t.leaves = n ∧ t.weight ≤ 2 ^ touches (n - 2) net v

end Pruning
