module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Anchors
public import UndirectedThreshold.Readout

public section
noncomputable section
namespace UndirectedThreshold

/-- Combine the stationary and mobile anchors. The latter are needed
only in the first twelve positions and only for aligned displacements. -/
theorem synchronized {k : ℕ} (hk : 22 ≤ k) (w : ℕ → Fin k)
    (fixed : ∀ i j, stationary k (i % (k - 1)) → w i = w j → i ≡ j [MOD k - 1])
    (anchor : ∀ i, ∃ u < 12, ∀ r, w (i + u) = w (i + u + r * (k - 1)) → mobile k ∣ r)
    (i p a : ℕ) (ha : 12 ≤ a) (he : Direct w i (i + p) a) : block k ∣ p := by
  obtain ⟨r, hr⟩ := same_column hk w fixed i p a (by omega) he
  obtain ⟨u, hu, hz⟩ := anchor i
  have h : mobile k ∣ r := by
    apply hz r
    rw [Nat.mul_comm r, ← hr, Nat.add_right_comm i u p]
    exact he u (by omega)
  obtain ⟨d, hd⟩ := h
  exact ⟨d, by rw [hr, hd, block]; ring⟩

theorem long_of_registers {k : ℕ} (hk : 22 ≤ k)
    (reads : ℕ → Bool) (init : ℕ → Fin k) (x : ℕ → Bool) (w : ℕ → Fin k)
    (hx : Control.infinite (4 * sites k) (20 * bits k) x)
    (fixed : ∀ i j, stationary k (i % (k - 1)) → w i = w j → i ≡ j [MOD k - 1])
    (anchor : ∀ i, ∃ u < 12, ∀ r, w (i + u) = w (i + u + r * (k - 1)) → mobile k ∣ r)
    (h4 : ∀ j d, j % (k - 1) = 4 → w j = w (j + d * block k) → 4 ∣ d)
    (h5 : ∀ j d, j % (k - 1) = clockFive k → w j = w (j + d * block k) → 5 ∣ d)
    (period : ∀ i, tally reads (i + block k) = tally reads i + bits k)
    (dense : ∀ j t, 1 ≤ t →
      tally reads j + 4 * sites k * t ≤ tally reads (j + 12 * t * (k - 1)))
    (recover : ∀ j, reads j = true → x (tally reads j) = changed init w j)
    (i p a : ℕ) (hlong : 12 ≤ a) (harm : Arms w i p a) :
    (k - 2) * a ≤ p := by
  have hp := harm.1.trans_le harm.2.1
  have he := harm.2.2.resolve_right (no_reflection hk w fixed i (i + p) a hlong)
  obtain ⟨d, hd⟩ := synchronized hk w fixed anchor i p a hlong he
  rw [Nat.mul_comm] at hd
  subst p
  by_contra! hv
  have hd' : 0 < d := Nat.pos_of_mul_pos_right hp
  obtain ⟨t, ht⟩ := clock_divides hk w h4 h5 i d a hd' hv he
  subst d
  exact (not_le_of_gt hv) (exclude_long hk reads init x w hx period dense recover
    i t a (by omega) he)

end UndirectedThreshold
end
end
