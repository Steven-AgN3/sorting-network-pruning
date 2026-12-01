import Pruning.EightWire

namespace Pruning

structure PairState (n : Nat) where
  top : Fin n
  second : Fin n
  deriving DecidableEq, Repr

def Gate.sees (g : Gate n) (i : Fin n) : Bool :=
  i == g.low || i == g.high

def Gate.follow (g : Gate n) (s : PairState n) : PairState n :=
  ⟨if g.sees s.top then g.high else s.top,
   if g.sees s.second then (if g.sees s.top then g.low else g.high) else s.second⟩

def Gate.charge (g : Gate n) (s : PairState n) : Nat :=
  if g.sees s.top || g.sees s.second then 1 else 0

def pairRun : Network n → PairState n → PairState n × Nat
  | [], s => (s, 0)
  | g :: rest, s =>
    let (finish, k) := pairRun rest (g.follow s)
    (finish, g.charge s + k)

private theorem follow_separate (g : Gate n) (s : PairState n) (hd : s.top ≠ s.second) :
    (g.follow s).top ≠ (g.follow s).second := by
  have := g.distinct
  simp only [Gate.follow, Gate.sees, Bool.or_eq_true, beq_iff_eq]
  split <;> split <;> grind

private theorem follow_single (g : Gate n) (s : PairState n) :
    g.mark (singleMark s.top) = singleMark (g.follow s).top := by
  funext i
  have := g.distinct
  simp only [Gate.mark, singleMark, Gate.follow, Gate.sees, Bool.or_eq_true, beq_iff_eq]
  grind

private theorem follow_pair (g : Gate n) (s : PairState n) (hd : s.top ≠ s.second) :
    g.mark (twoMarks s.top s.second) = twoMarks (g.follow s).top (g.follow s).second := by
  funext i
  have := g.distinct
  simp only [Gate.mark, twoMarks, Gate.follow, Gate.sees, Bool.or_eq_true, beq_iff_eq]
  grind

private theorem follow_charge (g : Gate n) (s : PairState n) :
    g.hit (twoMarks s.top s.second) = g.charge s := by
  simp only [Gate.charge, Gate.hit, twoMarks, Gate.sees, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  grind

theorem pairRun_correct (net : Network n) (s : PairState n) (hd : s.top ≠ s.second) :
    markedOutput net (singleMark s.top) = singleMark (pairRun net s).1.top ∧
    markedOutput net (twoMarks s.top s.second) =
      twoMarks (pairRun net s).1.top (pairRun net s).1.second ∧
    markedTouches net (twoMarks s.top s.second) = (pairRun net s).2 := by
  induction net generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons g rest ih =>
    obtain ⟨a, b, c⟩ := ih (g.follow s) (follow_separate g s hd)
    simp only [markedOutput, markedTouches, follow_single g s, follow_pair g s hd,
      follow_charge g s, pairRun, a, b, c, and_self]

theorem threshold_output (k : Nat) (net : Network n) (v : Values n) :
    threshold k (output net v) = markedOutput net (threshold k v) := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => simp [output, markedOutput, ih, threshold_compare]

end Pruning
