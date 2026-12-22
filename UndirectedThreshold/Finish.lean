module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Correct
public import UndirectedThreshold.Reduce
public import UndirectedThreshold.Lower

public section
noncomputable section
namespace UndirectedThreshold

theorem Row.no_obstruction (k : ℕ) (hk : 22 ≤ k) : ¬ Row.Obstruction k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k ≤ 120
    · exact Row.finite_exclusion hk hl
    exact fun ho => ih (k - 6) (by omega) (by omega) (Row.decrease (by omega) ho)

theorem Row.short_bound {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (i p a : ℕ) (ha : a ≤ 11) (h : Arms (Row.printed hk sw) i p a) :
    (k - 2) * a ≤ p := by
  by_contra! hp
  exact Row.no_obstruction k hk (Row.obstruction_of_match hk sw i p a ha h hp)

theorem growth (k n : ℕ) (hk : 22 ≤ k) (hn : 1 ≤ n) :
    beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ) :=
  have _ := hn
  Row.growth_of_short k n hk (fun x => Row.short_bound hk (Row.swaps k x))

theorem existence (k : ℕ) (hk : 22 ≤ k) :
    ∃ w : ℕ → Fin k, Good w :=
  word_of_growth hk (fun n => growth k n hk)

theorem entropy :
    ∃ h : ℕ → ℝ, (∀ k ≥ 22,
      Filter.Tendsto (rate k) Filter.atTop (nhds (h k)) ∧
      Real.logb 2 (3 / 2) / 63 ≤ h k) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, 5 / 36 - ε ≤ h k :=
  entropy_of_growth (fun k hk n => growth k n hk)

theorem upper (k : ℕ) (hk : 22 ≤ k) (r : ℝ)
    (hr : alpha k < r) (hr2 : r ≤ 2) : r ∈ avoidable k := by
  obtain ⟨w, hw⟩ := existence k hk
  exact above (by omega) hw.1 hr hr2

theorem threshold (k : ℕ) (hk : 4 ≤ k)
    (small : k ≤ 21 → ∃ w : ℕ → Fin k, AtThreshold w) :
    IsGLB (avoidable k) (alpha k) := by
  by_cases hs : k ≤ 21
  · obtain ⟨w, hw⟩ := small hs
    exact glb_of_word hk hw (lower k hk)
  obtain ⟨w, hw⟩ := existence k (by omega)
  exact glb_of_word hk hw.1 (lower k hk)

end UndirectedThreshold
end
end
