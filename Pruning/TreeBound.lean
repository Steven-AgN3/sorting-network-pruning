import Pruning.Model

namespace Pruning

namespace TreeCertificate

/-- Lower bounds indexed by the number of leaves. The value beyond the
certificate window is unused in the structural induction. -/
private def weights : Array Nat := #[
  0, 0, 2, 8, 16, 36, 52, 80, 96, 168, 200, 256, 288, 392, 424, 480,
  512, 784, 848, 960, 1024, 1232, 1296, 1408, 1472, 1872, 1936, 2048,
  2112, 2320, 2384, 2496, 2560, 3616, 3744, 3968, 4096, 4512, 4640,
  4864, 4992, 5792, 5920, 6144, 6272, 6688, 6816, 7040, 7168, 8736,
  8864, 9088, 9216, 9632, 9760, 9984, 10112, 10912, 11040, 11264,
  11392, 11808, 11936, 12160, 12288, 16448, 16704, 17152, 17408,
  18240, 18496, 18944, 19200, 20800, 21056, 21504, 21760, 22592,
  22848, 23296, 23552, 26688, 26944, 27392, 27648, 28480, 28736,
  29184, 29440, 31040, 31296, 31744, 32000, 32832]

private def w (n : Nat) : Nat := weights[n]?.getD 0

/-- Lower bound on two to the height within the certificate window. -/
private def hcap (n : Nat) : Nat :=
  if n ≤ 1 then 1 else if n ≤ 2 then 2 else if n ≤ 4 then 4
  else if n ≤ 8 then 8 else if n ≤ 16 then 16 else if n ≤ 32 then 32
  else if n ≤ 64 then 64 else 128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem everySplit (a b : Fin 94) :
    hcap (a.val + b.val) ≤ 2 * max (hcap a.val) (hcap b.val) ∧
    w (a.val + b.val) ≤ 2 * (w a.val + w b.val + hcap a.val * hcap b.val) := by
  revert a b
  decide +kernel

/-- Simultaneous structural induction covers every shape, with no hypothesis
of balance or optimality and with both orders of the two children allowed. -/
theorem envelopes (t : Tree) (hn : t.leaves ≤ 93) :
    hcap t.leaves ≤ 2 ^ t.height ∧ w t.leaves ≤ t.weight := by
  induction t with
  | leaf => decide
  | node l r ihl ihr =>
    change l.leaves + r.leaves ≤ 93 at hn
    obtain ⟨lh, lw⟩ := ihl (by omega)
    obtain ⟨rh, rw⟩ := ihr (by omega)
    obtain ⟨ph, pw⟩ := everySplit ⟨l.leaves, by omega⟩ ⟨r.leaves, by omega⟩
    change hcap (l.leaves + r.leaves) ≤ 2 * max (hcap l.leaves) (hcap r.leaves) at ph
    change w (l.leaves + r.leaves) ≤
      2 * (w l.leaves + w r.leaves + hcap l.leaves * hcap r.leaves) at pw
    have pl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have pr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    constructor
    · change hcap (l.leaves + r.leaves) ≤ 2 ^ (max l.height r.height + 1)
      rw [Nat.pow_succ]
      omega
    · change w (l.leaves + r.leaves) ≤
        2 * (l.weight + r.weight + 2 ^ (l.height + r.height))
      rw [Nat.pow_add]
      have pp := Nat.mul_le_mul lh rh
      omega

end TreeCertificate

/-- Every 93-leaf binary tree has Van Voorhis weight at least 32832. -/
theorem tree93_weight_ge (t : Tree) (hn : t.leaves = 93) :
    32832 ≤ t.weight := by
  have h := (TreeCertificate.envelopes t (by omega)).2
  rw [hn] at h
  exact h

theorem tree93_weight_gt (t : Tree) (hn : t.leaves = 93) :
    32768 < t.weight := by
  have h := tree93_weight_ge t hn
  omega

private def perfectTree : Nat → Tree
  | 0 => .leaf
  | h + 1 => let a := perfectTree h; .node a a

/-- A matching witness for the minimum, with root split 32 + 61. -/
theorem tree93_weight_attained : ∃ t : Tree, t.leaves = 93 ∧ t.weight = 32832 := by
  let t3 := Tree.node .leaf (perfectTree 1)
  let t5 := Tree.node (perfectTree 1) t3
  let t13 := Tree.node t5 (perfectTree 3)
  let t29 := Tree.node t13 (perfectTree 4)
  let t61 := Tree.node t29 (perfectTree 5)
  exact ⟨Tree.node (perfectTree 5) t61, by decide +kernel, by decide +kernel⟩

end Pruning
