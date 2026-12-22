module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Trail

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

/-- Omit six interior columns beginning at c. -/
def trim (c j : ℕ) : ℕ := if j < c then j else j - 6

/-- The entire interval [j-l,j+r] avoids the omitted columns, cyclically. -/
def Safe (k c j l r : ℕ) : Prop :=
  j < k-1 ∧ (j+r < c ∨ c+6+l ≤ j) ∧ c+6+l ≤ j+(k-1) ∧ j+r < k-1+c

theorem choose_cut {k j : ℕ} (hk : 121 ≤ k) (hj : j < k - 1) :
    ∃ c : ℕ, 4 ≤ c ∧ c + 17 ≤ k ∧ Safe k c j 44 21 := by
  by_cases h : j < 54
  · exact ⟨j + 22, by omega, by omega, by unfold Safe; omega⟩
  by_cases h' : j + 21 < k - 1 + 4
  · exact ⟨4, by omega, by omega, by unfold Safe; omega⟩
  exact ⟨24, by omega, by omega, by unfold Safe; omega⟩

theorem less_two_mod (x L : ℕ) (hx : x < 2 * L) :
    x % L = if x < L then x else x - L := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem less_three_mod (x L : ℕ) (hx : x < 3 * L) :
    x % L = if x < L then x else if x < 2*L then x-L else x-2*L := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), less_two_mod _ _ (by omega)]
    split_ifs <;> omega

set_option maxHeartbeats 1800000 in
theorem safe_move {k c j l r x y l' r' : ℕ} (hk : 121 ≤ k)
    (hc : 4 ≤ c) (hc' : c + 17 ≤ k) (hs : Safe k c j l r)
    (hl : j + (k-1) + l' ≤ x + l) (hr : x + r' ≤ j + (k-1) + r)
    (hy : y + j + 6 = x + trim c j)
    (hlb : l ≤ 44) (hrb : r ≤ 21) :
    Safe k c (x % (k-1)) l' r' ∧
    trim c (x % (k-1)) = y % (k-6-1) := by
  unfold Safe at hs ⊢
  unfold trim at hy ⊢
  rw [less_three_mod x _ (by omega), less_three_mod y _ (by split_ifs at hy <;> omega)]
  split_ifs at * <;> omega

set_option maxHeartbeats 1800000 in
theorem trim_gap {k c j g l r : ℕ} (hk : 121 ≤ k) (hc : 4 ≤ c) (hc' : c+17 ≤ k)
    (hs : Safe k c j l r) (hg : gap k j g) :
    gap (k-6) (trim c j) (g-6) := by
  unfold Safe at hs
  unfold gap site at hg ⊢
  unfold trim
  split_ifs at * <;> omega

end UndirectedThreshold.Row
end
end

