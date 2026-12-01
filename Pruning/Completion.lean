import Pruning.Model

namespace Pruning.Completion

theorem output_append (a b : Network n) (v : Values n) :
    output (a ++ b) v = output b (output a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons g a ih => exact ih (g.compare v)

theorem touches_append (a b : Network n) (k : Nat) (v : Values n) :
    touches k (a ++ b) v = touches k a v + touches k b (output a v) := by
  induction a generalizing v with
  | nil => simp [touches, output]
  | cons g a ih => simp [touches, output, ih, Nat.add_assoc]

private def exchange (g : Gate n) (i : Fin n) : Fin n :=
  if i = g.low then g.high else if i = g.high then g.low else i

private theorem exchange_twice (g : Gate n) (i : Fin n) : exchange g (exchange g i) = i := by
  by_cases h : i = g.low
  · subst i; simp [exchange, g.distinct.symm]
  by_cases h' : i = g.high
  · subst i; simp [exchange, g.distinct.symm]
  simp [exchange, h, h']

theorem compare_perm (g : Gate n) (v : Values n) (h : IsPermutation v) :
    IsPermutation (g.compare v) := by
  by_cases hle : v g.low ≤ v g.high
  · have he : g.compare v = v := by
      funext i
      by_cases hl : i = g.low
      · subst i; simp [Gate.compare, Nat.min_eq_left hle]
      by_cases hh : i = g.high
      · subst i; simp [Gate.compare, g.distinct.symm, Nat.max_eq_right hle]
      simp [Gate.compare, hl, hh]
    simpa [he] using h
  · have hle' : v g.high ≤ v g.low := by omega
    have he (i : Fin n) : g.compare v i = v (exchange g i) := by
      by_cases hl : i = g.low
      · subst i; simp [Gate.compare, exchange, Nat.min_eq_right hle']
      by_cases hh : i = g.high
      · subst i; simp [Gate.compare, exchange, g.distinct.symm, Nat.max_eq_left hle']
      simp [Gate.compare, exchange, hl, hh]
    constructor
    · intro i; rw [he]; exact h.1 _
    · intro i j hij
      rw [he, he] at hij
      simpa only [exchange_twice] using congrArg (exchange g) (h.2 _ _ hij)

theorem output_perm (a : Network n) (v : Values n) (h : IsPermutation v) :
    IsPermutation (output a v) := by
  induction a generalizing v with
  | nil => exact h
  | cons g a ih => exact ih _ (compare_perm g v h)

private theorem rank_present (v : Values n) (h : IsPermutation v) (r : Fin n) :
    ∃ i, v i = r.val := by
  apply Classical.byContradiction
  intro absent
  have nd : (List.ofFn v).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [List.getElem_ofFn] at eq
    have same := congrArg Fin.val (h.2 _ _ eq)
    exact (Nat.ne_of_lt hij) same
  have sub : List.ofFn v ⊆ (List.range n).erase r.val := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (List.mem_erase_of_ne (fun eq => absent ⟨i,eq⟩)).mpr (List.mem_range.mpr (h.1 i))
  have len := nd.length_le_of_subset sub
  rw [List.length_erase_of_mem (List.mem_range.mpr r.isLt)] at len
  simp only [List.length_ofFn, List.length_range] at len
  have := r.isLt
  omega

/-- Compare the pivot against the listed lower-numbered channels. -/
private def sweep (p : Fin n) : List (Fin n) → Network n
  | [] => []
  | x :: xs =>
    if h : x.val < p.val then
      ⟨x, p, fun eq => (Nat.ne_of_lt h) (congrArg Fin.val eq)⟩ :: sweep p xs
    else sweep p xs

private theorem sweep_dominates (p : Fin n) (xs : List (Fin n)) (v : Values n) (i : Fin n)
    (h : v i ≤ v p ∨ i ∈ xs ∧ i.val < p.val) :
    output (sweep p xs) v i ≤ output (sweep p xs) v p := by
  induction xs generalizing v with
  | nil => simpa [sweep, output] using h
  | cons x xs ih =>
    by_cases hx : x.val < p.val
    · have ne : x ≠ p := fun eq => (Nat.ne_of_lt hx) (congrArg Fin.val eq)
      simp only [sweep, dite_eq_left hx, output]
      apply ih
      by_cases hi : i = x
      · subst i; left; simp [Gate.compare, ne.symm]; omega
      by_cases hp : i = p
      · subst i; exact Or.inl (Nat.le_refl _)
      rcases h with h | ⟨hm,lt⟩
      · left; simp [Gate.compare, hi, hp, ne.symm]; omega
      · right; exact ⟨(List.mem_cons.mp hm).resolve_left hi, lt⟩
    · simp only [sweep, dite_eq_right hx]
      apply ih
      rcases h with h | ⟨hm,lt⟩
      · exact Or.inl h
      · right
        have ne : i ≠ x := by intro eq; subst i; exact hx lt
        exact ⟨(List.mem_cons.mp hm).resolve_left ne,lt⟩

private def Below (a : Network n) (k : Nat) : Prop :=
  ∀ g ∈ a, g.low.val < k ∧ g.high.val < k

private theorem sweep_below (p : Fin n) (xs : List (Fin n)) : Below (sweep p xs) (p.val+1) := by
  induction xs with
  | nil => simp [sweep, Below]
  | cons x xs ih =>
    by_cases hx : x.val < p.val
    · intro g mem
      simp only [sweep, dite_eq_left hx, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨by dsimp; omega, by dsimp; omega⟩
      · exact ih g mem
    · simpa [sweep, hx] using ih

private theorem unchanged_above (a : Network n) (k : Nat) (hb : Below a k) (v : Values n)
    (i : Fin n) (hi : k ≤ i.val) : output a v i = v i := by
  induction a generalizing v with
  | nil => rfl
  | cons g a ih =>
    have hg := hb g (by simp)
    have hl : i ≠ g.low := by intro eq; subst i; omega
    have hh : i ≠ g.high := by intro eq; subst i; omega
    rw [output, ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))]
    simp [Gate.compare, hl, hh]

private theorem below_cost_zero (a : Network n) (k : Nat) (hb : Below a k) (v : Values n)
    (hv : ∀ i : Fin n, i.val < k → v i < k) : touches k a v = 0 := by
  induction a generalizing v with
  | nil => rfl
  | cons g a ih =>
    have hg := hb g (by simp)
    have hl := hv g.low hg.1
    have hh := hv g.high hg.2
    have hrest : Below a k := fun t ht => hb t (List.mem_cons_of_mem _ ht)
    have hnew (i : Fin n) (hi : i.val < k) : g.compare v i < k := by
      by_cases eql : i = g.low
      · subst i; simp [Gate.compare]; omega
      by_cases eqh : i = g.high
      · subst i; simp [Gate.compare, g.distinct.symm]; omega
      simpa [Gate.compare, eql, eqh] using hv i hi
    have notHit : ¬(k ≤ v g.low ∨ k ≤ v g.high) := by omega
    simp [touches, notHit, ih hrest _ hnew]

/- Sort the first m channels while leaving the suffix completely untouched. -/
def sortPrefix (n : Nat) : (m : Nat) → m ≤ n → Network n
  | 0, _ => []
  | m+1, h =>
    sweep ⟨m, by omega⟩ (List.finRange n) ++ sortPrefix n m (by omega)

private theorem prefix_below (m : Nat) (h : m ≤ n) : Below (sortPrefix n m h) m := by
  induction m with
  | zero => simp [sortPrefix, Below]
  | succ m ih =>
    let p : Fin n := ⟨m, by omega⟩
    intro g hg
    change g ∈ sweep p (List.finRange n) ++ sortPrefix n m _ at hg
    rcases List.mem_append.mp hg with hs | hs
    · exact sweep_below p (List.finRange n) g hs
    · have z := ih (Nat.le_of_succ_le h) g hs
      exact ⟨by omega, by omega⟩

theorem prefix_correct (m : Nat) (h : m ≤ n) (v : Values n) (hp : IsPermutation v)
    (fixed : ∀ i : Fin n, m ≤ i.val → v i = i.val) :
    ∀ i, output (sortPrefix n m h) v i = i.val := by
  induction m generalizing v with
  | zero =>
    intro i
    exact fixed i (Nat.zero_le _)
  | succ m ih =>
    let p : Fin n := ⟨m, by omega⟩
    let step := sweep p (List.finRange n)
    let w := output step v
    have pw : IsPermutation w := output_perm step v hp
    have upper (i : Fin n) (hi : m < i.val) : w i = i.val := by
      have stable := unchanged_above step (m+1) (sweep_below p _) v i hi
      exact stable.trans (fixed i hi)
    have dom (j : Fin n) (hj : j.val ≤ m) : w j ≤ w p := by
      by_cases eq : j = p
      · subst j; exact Nat.le_refl _
      have lt : j.val < p.val := by
        have ne : j.val ≠ m := fun same => eq (Fin.ext same)
        dsimp [p]; omega
      exact sweep_dominates p (List.finRange n) v j (Or.inr ⟨List.mem_finRange j,lt⟩)
    have max_le : w p ≤ m := by
      by_cases le : w p ≤ m
      · exact le
      let j : Fin n := ⟨w p, pw.1 p⟩
      have high : m < j.val := Nat.lt_of_not_ge le
      have same : j = p := pw.2 j p (upper j high)
      have vals := congrArg Fin.val same
      change w p = m at vals
      exact Nat.le_of_eq vals
    obtain ⟨j,hj⟩ := rank_present w pw p
    have small : j.val ≤ m := by
      by_cases le : j.val ≤ m
      · exact le
      have same := upper j (Nat.lt_of_not_ge le)
      dsimp [p] at hj
      omega
    have other := dom j small
    have max_eq : w p = m := by dsimp [p] at hj; omega
    have fixed' (i : Fin n) (hi : m ≤ i.val) : w i = i.val := by
      by_cases eq : i.val = m
      · have same : i = p := Fin.ext eq
        rw [same]
        exact max_eq
      exact upper i (by omega)
    intro i
    change output (step ++ sortPrefix n m _) v i = i.val
    rw [output_append]
    exact ih (Nat.le_of_succ_le h) w pw fixed' i

/-- The specified sweep suffix sorts the whole network and preserves exactly
    the number of visits by ranks k or above in every input permutation. -/
theorem complete_fixed (s : Network n) (k : Nat) (hk : k ≤ n)
    (fixed : ∀ v, IsPermutation v → ∀ i : Fin n, k ≤ i.val → output s v i = i.val) :
    Sorts (s ++ sortPrefix n k hk) ∧ ∀ v, IsPermutation v →
      touches k (s ++ sortPrefix n k hk) v = touches k s v := by
  constructor
  · intro v hv i
    rw [output_append]
    exact prefix_correct k hk (output s v) (output_perm s v hv) (fixed v hv) i
  · intro v hv
    let w := output s v
    have hw := output_perm s v hv
    have low (i : Fin n) (hi : i.val < k) : w i < k := by
      by_cases lt : w i < k
      · exact lt
      let j : Fin n := ⟨w i, hw.1 i⟩
      have hj : k ≤ j.val := Nat.le_of_not_gt lt
      have eq : j = i := hw.2 j i (fixed v hv j hj)
      have impossible := congrArg Fin.val eq
      dsimp [j] at impossible
      omega
    rw [touches_append, below_cost_zero _ k (prefix_below k hk) w low, Nat.add_zero]

theorem finish_selector (s : Network n) (k L : Nat) (hk : k ≤ n)
    (fixed : ∀ v, IsPermutation v → ∀ i : Fin n, k ≤ i.val → output s v i = i.val)
    (budget : ∀ v, IsPermutation v → touches k s v ≤ L) :
    ∃ net : Network n, Sorts net ∧ ∀ v, IsPermutation v → touches k net v ≤ L := by
  obtain ⟨hs,hcost⟩ := complete_fixed s k hk fixed
  exact ⟨s ++ sortPrefix n k hk, hs, fun v hv => (hcost v hv) ▸ budget v hv⟩

/-- Completion interface for the 93-input two-value witness. -/
theorem complete93 (s : Network 93)
    (hsel : ∀ v, IsPermutation v → output s v 92 = 92 ∧ output s v 91 = 91)
    (budget : ∀ v, IsPermutation v → touches 91 s v ≤ 15) :
    ∃ net : Network 93, Sorts net ∧ ∀ v, IsPermutation v → touches 91 net v ≤ 15 := by
  apply finish_selector s 91 15 (by decide) _ budget
  intro v hv i hi
  have hs := hsel v hv
  have bound := i.isLt
  have alt : i.val = 91 ∨ i.val = 92 := by omega
  rcases alt with a | b
  · have eq : i = 91 := Fin.ext a
    exact (congrArg (output s v) eq).trans (hs.2.trans a.symm)
  · have eq : i = 92 := Fin.ext b
    exact (congrArg (output s v) eq).trans (hs.1.trans b.symm)

end Pruning.Completion
