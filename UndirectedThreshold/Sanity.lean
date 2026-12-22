module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Finish
import Mathlib.Tactic.NormNum

/-! Calibration examples for the word predicates. The ternary cycle
checks the definitions only. It does not witness the k ≥ 22 assertion.
The threshold corollary additionally requires one literature input. -/

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Sanity

def cycle (i : ℕ) : Fin 3 := ⟨i % 3, by omega⟩

theorem direct_yes : Direct cycle 0 3 3 := by
  intro u _
  apply Fin.ext
  change (0 + u) % 3 = (3 + u) % 3
  omega

theorem direct_no : ¬ Direct cycle 0 1 3 := fun h => by
  have := h 0 (by decide)
  exact absurd this (by decide)

theorem reflected_yes : Reflected (fun _ => (0 : Fin 4)) 0 0 12 :=
  fun _ _ => rfl

theorem cycle_good : Good cycle := by
  constructor
  · intro i p a h
    simpa using h.2.1
  · intro i j h
    have he := congrArg Fin.val (h 0 (by decide))
    have he' := congrArg Fin.val (h 1 (by decide))
    simp only [cycle] at he he'
    omega

theorem reflected_no : ¬ Reflected cycle 0 0 12 := cycle_good.2 0 0

theorem arms_yes : Arms cycle 0 3 3 := ⟨by decide, le_rfl, Or.inl direct_yes⟩

theorem arms_no : ¬ Arms (fun _ => (0 : Fin 4)) 0 2 3 :=
  fun h => (by decide : ¬ 3 ≤ 2) h.2.1

theorem threshold_yes : AtThreshold cycle := cycle_good.1

theorem threshold_no : ¬ AtThreshold (fun _ => (0 : Fin 22)) := by
  intro h
  have := h 0 1 1 ⟨by decide, le_rfl, Or.inl (fun _ _ => rfl)⟩
  omega

theorem good_no : ¬ Good (fun _ => (0 : Fin 22)) := fun h => threshold_no h.1

theorem prefix_yes : (fun i : Fin 3 => cycle i.val) ∈ prefixes 3 3 :=
  ⟨cycle, cycle_good, fun _ => rfl⟩

theorem prefix_no : (fun _ => (0 : Fin 3)) ∉ prefixes 3 12 := by
  rintro ⟨w, hw, he⟩
  apply hw.2 0 0
  intro u hu
  exact (he ⟨0 + u, by omega⟩).symm.trans (he ⟨0 + (12 - 1 - u), by omega⟩)

theorem count_yes : 0 < count 3 3 := positive_prefix cycle cycle_good 3

theorem count_no : count 1 12 = 0 := by
  have he : prefixes 1 12 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨w, hw, _⟩
    exact hw.2 0 0 (fun _ _ => Subsingleton.elim _ _)
  simp [count, he]

theorem sites_yes : sites 22 = 1 := by decide
theorem sites_no : sites 27 ≠ 2 := by decide
theorem mobile_yes : mobile 22 = 15 := by decide
theorem mobile_no : mobile 23 ≠ 15 := by decide
theorem block_yes : block 22 = 315 := by decide
theorem block_no : block 22 ≠ 330 := by decide
theorem bits_yes : bits 22 = 5 := by decide
theorem bits_no : bits 23 ≠ 5 := by decide
theorem beta_yes : beta 1 = 3 / 2 := by norm_num [beta]
theorem beta_no : beta 2 ≠ 3 / 2 := by norm_num [beta]
theorem alpha_yes : alpha 22 = 21 / 20 := by norm_num [alpha]
theorem alpha_no : alpha 4 ≠ 2 := by norm_num [alpha]
theorem rate_yes : rate 1 12 = 0 := by simp [rate, count_no]
theorem rate_no : rate 1 12 ≠ 1 := by rw [rate_yes]; norm_num

theorem avoidable_no : (1 : ℝ) ∉ avoidable 22 := fun h => (lt_irrefl _) h.1

/-- The numerical binders of growth and the upper bound at the cutoff. -/
theorem boundary : 22 ≤ (22 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ alpha 22 < 2 ∧ (2 : ℝ) ≤ 2 := by
  norm_num [alpha]

/-- The upper bound at k = 22 supplies actual membership, including
the infinite word, beyond the numerical binder checks above. -/
theorem avoidable_yes : (2 : ℝ) ∈ avoidable 22 :=
  upper 22 boundary.1 2 boundary.2.2.1 boundary.2.2.2

/-- Negative count check, distinct from the equality evaluation. -/
theorem no_singleton : count 1 12 ≠ 1 := by rw [count_no]; decide

/-- Non-vacuity of the numerical hypotheses for density and existence. -/
theorem density_nonvacuous : ∃ k : ℕ, ∃ _ : 22 ≤ k, True := ⟨22, le_rfl, trivial⟩

theorem existence_nonvacuous : ∃ k : ℕ, ∃ _ : 22 ≤ k, True := density_nonvacuous

theorem growth_nonvacuous : ∃ k n : ℕ, ∃ _ : 22 ≤ k, ∃ _ : 1 ≤ n, True :=
  ⟨22, 1, le_rfl, le_rfl, trivial⟩

theorem upper_nonvacuous : ∃ k : ℕ, ∃ _ : 22 ≤ k, ∃ r : ℝ,
    ∃ _ : alpha k < r, ∃ _ : r ≤ 2, True :=
  ⟨22, le_rfl, 2, boundary.2.2.1, le_rfl, trivial⟩

/-- A full premise witness using an actual infinite threshold word. -/
theorem lower_nonvacuous : ∃ k : ℕ, ∃ _ : 4 ≤ k, ∃ r : ℝ,
    ∃ _ : r ∈ avoidable k, True :=
  ⟨22, by decide, 2, avoidable_yes, trivial⟩

/-- At k = 22 the conditional hypothesis has a false antecedent. We
supply a word even without that antecedent. This witnesses the full
premise set at 22 only and supplies no construction for 4 through 21. -/
theorem threshold_nonvacuous : ∃ k : ℕ, ∃ _ : 4 ≤ k,
    ∃ _ : (k ≤ 21 → ∃ w : ℕ → Fin k, AtThreshold w), True := by
  obtain ⟨w, hw⟩ := existence 22 le_rfl
  exact ⟨22, by decide, fun _ => ⟨w, hw.1⟩, trivial⟩

end Sanity
end UndirectedThreshold
end
end
