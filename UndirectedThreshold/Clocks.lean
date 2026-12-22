module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Prefix
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace UndirectedThreshold

/-- Second clock column. The first is column four. -/
def clockFive (k : ℕ) : ℕ := 4 + 6 * ((k - 1 + 6) / 12)

/-- A length-c interval hits a clock even if it straddles a row boundary. -/
theorem clock_window (k i : ℕ) (hk : 22 ≤ k) :
    ∃ u < mobile k, (i + u) % (k - 1) = 4 ∨ (i + u) % (k - 1) = clockFive k := by
  have hl : 0 < k - 1 := by omega
  have hi := Nat.mod_lt i hl
  have hj : clockFive k < k - 1 := by unfold clockFive; omega
  let r := i % (k - 1)
  have hgap : clockFive k - 4 < mobile k ∧ k - 1 + 4 - clockFive k < mobile k := by
    unfold mobile clockFive
    omega
  have hre (u : ℕ) : (i + u) % (k - 1) = (r + u) % (k - 1) := by
    unfold r
    rw [Nat.mod_add_mod]
  by_cases h : r ≤ 4
  · refine ⟨4 - r, by unfold mobile; omega, Or.inl ?_⟩
    rw [hre, Nat.add_sub_of_le h, Nat.mod_eq_of_lt (by omega)]
  by_cases hjr : r ≤ clockFive k
  · refine ⟨clockFive k - r, by omega, Or.inr ?_⟩
    rw [hre, Nat.add_sub_of_le hjr, Nat.mod_eq_of_lt hj]
  refine ⟨k - 1 + 4 - r, by omega, Or.inl ?_⟩
  rw [hre, Nat.add_sub_of_le (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Any full row of consecutive positions contains every column. -/
theorem column_window (L i j : ℕ) (hj : j < L) :
    ∃ u < L, (i + u) % L = j := by
  have hi := Nat.mod_lt i (by omega : 0 < L)
  by_cases h : i % L ≤ j
  · refine ⟨j - i % L, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hj]
  refine ⟨L + j - i % L, by omega, ?_⟩
  rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hj]

/-- At displacement dB a violation spans more than dc letters. The
one-block case meets at least one clock, while later cases meet both. -/
theorem clock_divides {k : ℕ} (hk : 22 ≤ k) (w : ℕ → Fin k)
    (h4 : ∀ j d, j % (k - 1) = 4 → w j = w (j + d * block k) → 4 ∣ d)
    (h5 : ∀ j d, j % (k - 1) = clockFive k → w j = w (j + d * block k) → 5 ∣ d)
    (i d a : ℕ) (hd : 0 < d) (hv : d * block k < (k - 2) * a)
    (he : Direct w i (i + d * block k) a) : 20 ∣ d := by
  have hlen : d * mobile k < a := by
    by_contra! hn
    apply (not_le_of_gt hv)
    unfold block
    rw [← Nat.mul_assoc, Nat.mul_comm (k - 2)]
    exact Nat.mul_le_mul hn (by omega)
  have hm (u : ℕ) (hu : u < a) : w (i + u) = w (i + u + d * block k) := by
    rw [Nat.add_right_comm i u]
    exact he u hu
  by_cases hd1 : d = 1
  · subst d
    rw [one_mul] at hlen
    obtain ⟨u, hu, h⟩ := clock_window k i hk
    rcases h with h | h
    · have := h4 _ 1 h (hm u (by omega))
      omega
    · have := h5 _ 1 h (hm u (by omega))
      omega
  have ha : k - 1 ≤ a := by
    have := Nat.mul_le_mul_right (mobile k) (show 2 ≤ d by omega)
    unfold mobile at *
    omega
  obtain ⟨u, hu, h⟩ := column_window (k - 1) i 4 (by omega)
  obtain ⟨v, hv', h'⟩ := column_window (k - 1) i (clockFive k) (by unfold clockFive; omega)
  have hfour := h4 _ d h (hm u (hu.trans_le ha))
  have hfive := h5 _ d h' (hm v (hv'.trans_le ha))
  omega

/-- After discarding the first row width, more than 12t rows remain. -/
theorem data_window {k a t : ℕ} (hk : 22 ≤ k) (ht : 1 ≤ t)
    (hv : 20 * t * block k < (k - 2) * a) :
    (k - 1) + 12 * t * (k - 1) < a := by
  have hc : 13 * (k - 2) ≤ 20 * mobile k := by unfold mobile; omega
  have hh : (k - 2) * (1 + 12 * t) ≤ 20 * t * mobile k := by
    nlinarith only [Nat.mul_le_mul_right t hc, Nat.mul_le_mul_left (k - 2) ht]
  by_contra! hn
  apply (not_le_of_gt hv)
  calc
    _ ≤ (k - 2) * ((k - 1) + 12 * t * (k - 1)) := Nat.mul_le_mul_left _ hn
    _ = (k - 2) * (1 + 12 * t) * (k - 1) := by ring
    _ ≤ 20 * t * mobile k * (k - 1) := Nat.mul_le_mul_right _ hh
    _ = _ := by unfold block; ring

end UndirectedThreshold
end
end
