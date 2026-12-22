module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Clocks
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace UndirectedThreshold

/-- The stationary columns outside the exchange pairs. -/
def stationary (k j : ℕ) : Prop :=
  j % 3 = 1 ∧ (j % 6 ≠ 4 ∨ 6 * ((k - 4) / 6) < j + 2)

/-- In each run of six positions one stationary column is untouched.
The final incomplete group of six can straddle the row boundary. -/
theorem fixed_window (k i : ℕ) (hk : 22 ≤ k) :
    ∃ u < 6, stationary k ((i + u) % (k - 1)) := by
  let r := i % (k - 1)
  have hr : r < k - 1 := Nat.mod_lt _ (by omega)
  have inrow (j : ℕ) (h : r ≤ j) (h' : j < k - 1) (hg : j < r + 6)
      (hs : stationary k j) : ∃ u < 6, stationary k ((i + u) % (k - 1)) := by
    refine ⟨j - r, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show i % (k - 1) + (j - r) = j by unfold r at *; omega,
      Nat.mod_eq_of_lt h']
    exact hs
  by_cases ht : k - 1 + 1 < r + 6
  · refine ⟨k - 1 + 1 - r, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show i % (k - 1) + (k - 1 + 1 - r) = k - 1 + 1 by
      unfold r at *; omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    unfold stationary
    omega
  let j := 6 * ((r + 4) / 6) + 1
  by_cases hj : j < k - 1
  · exact inrow j (by unfold j; omega) hj (by unfold j; omega)
      (by unfold stationary j; omega)
  · apply inrow (j - 3) <;> unfold j at * <;> first | omega | unfold stationary; omega

/-- Two fixed columns at distance one through six would have opposite
orders in the two copies. Their doubled distance is below the row width. -/
theorem no_reflection {k : ℕ} (hk : 22 ≤ k) (w : ℕ → Fin k)
    (fixed : ∀ i j, stationary k (i % (k - 1)) → w i = w j → i ≡ j [MOD k - 1])
    (i j a : ℕ) (ha : 12 ≤ a) : ¬ Reflected w i j a := by
  intro h
  obtain ⟨u, hu, hfu⟩ := fixed_window k i hk
  obtain ⟨v, hv, hfv⟩ := fixed_window k (i + u + 1) hk
  rw [show i + u + 1 + v = i + (u + 1 + v) by omega] at hfv
  have h1 := fixed _ _ hfu (h u (by omega))
  have h2 := fixed _ _ hfv (h (u + 1 + v) (by omega))
  have h4 := h2.add_right (1 + v)
  rw [show j + (a - 1 - (u + 1 + v)) + (1 + v) = j + (a - 1 - u) by omega] at h4
  have hd := (h1.trans h4.symm).dvd'
  rw [show i + (u + 1 + v) + (1 + v) - (i + u) = 2 * (1 + v) by omega] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem same_column {k : ℕ} (hk : 22 ≤ k) (w : ℕ → Fin k)
    (fixed : ∀ i j, stationary k (i % (k - 1)) → w i = w j → i ≡ j [MOD k - 1])
    (i p a : ℕ) (ha : 6 ≤ a) (he : Direct w i (i + p) a) : k - 1 ∣ p := by
  obtain ⟨u, hu, hf⟩ := fixed_window k i hk
  have hd := (fixed _ _ hf (he u (by omega))).dvd'
  rwa [show i + p + u - (i + u) = p by omega] at hd

end UndirectedThreshold
end
end
