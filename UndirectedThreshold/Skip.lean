module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Missing

public section
noncomputable section
namespace UndirectedThreshold
namespace Row

set_option maxHeartbeats 1500000 in
theorem previous_two {k : ℕ} (hk : 22 ≤ k) (r j : ℕ)
    (h : j = 0 ∨ (j = 3 ∧ k % 3 = 1)) :
    ∃ l < k - 1, addr k r l = z k (r + 2) j ∧ gap k j (2 * (k - 1) + j - l) := by
  let l := if j = 3 then k - 2 else
    if k % 3 = 0 then k - 4 else if k % 3 = 1 then k - 5 else k - 3
  refine ⟨l, by unfold l; split_ifs <;> omega, ?_, ?_⟩
  · have hl : l % 3 ≠ 1 := by unfold l; split_ifs <;> omega
    rw [addr, ite_eq_right hl]
    apply z_match hk
    rcases h with h | ⟨h, h'⟩
    · have hb : base k l + 2 = base k j := by
        unfold l base mobile
        split_ifs <;> omega
      rw [hb]
    · have hb : base k l + 2 = mobile k := by
        unfold l base mobile
        split_ifs <;> omega
      rw [hb, show base k j = 0 by subst j; rfl]
      simp [Nat.ModEq]
  · left
    unfold l
    split_ifs <;> omega

theorem printed_at {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (r j : ℕ) (hj : j < k - 1) :
    (printed hk sw (r * (k - 1) + j)).val = state k sw (r + 1) (addr k r j) := by
  rw [Nat.add_comm]
  simp only [printed, Nat.add_mul_div_right _ _ (by omega : 0 < k - 1),
    Nat.div_eq_of_lt hj, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

end Row
end UndirectedThreshold
end
end
