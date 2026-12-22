module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Cycles
public import UndirectedThreshold.Transfer

public section
noncomputable section
namespace UndirectedThreshold
namespace Row

/-- The constructed word satisfies the threshold inequality for all long arms. -/
theorem long_bound {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool)
    (hx : Control.infinite (4 * sites k) (20 * bits k) x)
    (i p a : ℕ) (ha : 12 ≤ a) (h : Arms (encode hk x) i p a) :
    (k - 2) * a ≤ p :=
  long_of_registers hk (reads k) (initial hk) x (encode hk x) hx
    (fixed hk (swaps k x)) (anchor hk x) (return_four hk x) (return_five hk x)
    (exact_period hk) (dense hk) (recovery hk x) i p a ha h

theorem good_of_short {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool)
    (hx : Control.infinite (4 * sites k) (20 * bits k) x)
    (short : ∀ i p a, a ≤ 11 → Arms (encode hk x) i p a → (k - 2) * a ≤ p) :
    Good (encode hk x) := by
  refine ⟨?_, fun i j => reversal_free hk (swaps k x) i j 12 le_rfl⟩
  intro i p a harm
  by_cases ha : a ≤ 11
  · exact short i p a ha harm
  exact long_bound hk x hx i p a (by omega) harm

theorem growth_of_short (k n : ℕ) (hk : 22 ≤ k)
    (short : ∀ x i p a, a ≤ 11 → Arms (encode hk x) i p a → (k - 2) * a ≤ p) :
    beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ) :=
  growth_of_encoding k n hk (encode hk)
    (fun x hx => good_of_short hk x hx (short x)) (prefix_recovery hk n)

end Row
end UndirectedThreshold
end
end
