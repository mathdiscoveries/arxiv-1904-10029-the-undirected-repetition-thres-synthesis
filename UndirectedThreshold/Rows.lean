module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Masks

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

theorem below_of_all {n : ℕ} {f : ℕ → Bool} (ha : allBelow n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allBelow n f && f n) = true at ha
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp ha
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h'
    · exact ih h hlt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
/-- All columns and both orientations, for 99 alphabets and 11 lengths. -/
theorem rows : allBelow 99 (fun i => clearRow (22 + i)) = true := by
  decide +kernel

theorem checked_window {k j n : ℕ} (hk : 22 ≤ k) (hk' : k ≤ 120)
    (hj : j < k - 1) (hn : n ≤ 10) : emptyWindow k j n = true := by
  have h : clearRow (22 + (k - 22)) = true :=
    below_of_all rows (show k - 22 < 99 by omega)
  rw [Nat.add_sub_of_le hk] at h
  unfold clearRow at h
  exact below_of_all (below_of_all h hj) (show n < 11 by omega)

end UndirectedThreshold.Row
end
end

