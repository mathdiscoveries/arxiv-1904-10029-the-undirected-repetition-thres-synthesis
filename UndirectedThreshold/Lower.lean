module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace UndirectedThreshold

/-- A block of k-1 distinct letters omits only one possible symbol. -/
theorem missing_unique {k : ℕ} (w : ℕ → Fin k) (i : ℕ) (x y : Fin k)
    (sep : ∀ a b, a < b → b ≤ a + (k-2) → w a ≠ w b)
    (hx : ∀ t, i < t → t < i+k → x ≠ w t)
    (hy : ∀ t, i < t → t < i+k → y ≠ w t) : x = y := by
  let f := fun j : Fin k => if j.val = 0 then x else w (i + j.val)
  have hi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    unfold f at hab
    split_ifs at hab with ha hb hb
    · omega
    · exact (hx _ (by omega) (by omega) hab).elim
    · exact (hx _ (by omega) (by omega) hab.symm).elim
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (sep _ _ (by omega) (by omega) hab).elim
    · exact h
    · exact (sep _ _ (by omega) (by omega) hab.symm).elim
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi y
  unfold f at ha
  split at ha
  · exact ha
  · exact (hy _ (by omega) (by omega) ha.symm).elim

/-- At the lower bound it suffices to consider arms of length one and two.
An isolated return at distance k-1 forces a reversed pair. Without such
returns, k successive symbols are distinct and two adjacent letters recur. -/
theorem short_repeat {k : ℕ} (hk : 4 ≤ k) (w : ℕ → Fin k) :
    ∃ i p a, Arms w i p a ∧ p ≤ (k-2)*a := by
  by_contra! bad
  have sep (i j : ℕ) (h : i < j) (h' : j ≤ i+(k-2)) : w i ≠ w j := by
    intro he
    have ha : Arms w i (j-i) 1 := by
      refine ⟨by decide, by omega, Or.inl ?_⟩
      intro u hu
      rw [show u = 0 by omega, Nat.add_zero, Nat.add_zero, Nat.add_sub_of_le h.le]
      exact he
    have := bad i (j-i) 1 ha
    omega
  have pair (i p : ℕ) (hp : 2 ≤ p) (hp' : p ≤ k)
      (h : w i = w (i+p) ∧ w (i+1) = w (i+p+1) ∨
           w i = w (i+p+1) ∧ w (i+1) = w (i+p)) : False := by
    have ha : Arms w i p 2 := by
      refine ⟨by decide, hp, ?_⟩
      rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · left
        intro u hu
        rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
        · exact h₀
        · exact h₁
      · right
        intro u hu
        rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
        · exact h₀
        · exact h₁
    have := bad i p 2 ha
    omega
  have avoid (i : ℕ) : w (i+1) ≠ w (i+k) := by
    intro he
    apply pair i k (by omega) le_rfl
    refine Or.inr ⟨missing_unique w i _ _ sep ?_ ?_, he⟩
    · intro t ht ht'
      by_cases h : t = i + (k-1)
      · subst t
        intro he'
        apply pair i (k-1) (by omega) (by omega)
        exact Or.inl ⟨he', by rwa [show i+(k-1)+1 = i+k by omega]⟩
      exact sep _ _ ht (by omega)
    · intro t ht ht'
      by_cases h : t = i+1
      · rw [h, he]
        exact (sep _ _ (by omega) (by omega)).symm
      by_cases h' : t = i+2
      · subst t
        intro he'
        apply pair (i+1) (k-1) (by omega) (by omega)
        rw [show i+1+(k-1) = i+k by omega]
        exact Or.inl ⟨he, he'.symm⟩
      exact (sep _ _ (by omega) (by omega)).symm
  have periodic (i : ℕ) (hi : 1 ≤ i) : w i = w (i+k) := by
    apply missing_unique w i _ _ sep
    · intro t ht ht'
      by_cases h : t = i-1+k
      · rw [h]
        simpa [Nat.sub_add_cancel hi] using avoid (i-1)
      exact sep _ _ ht (by omega)
    · intro t ht ht'
      by_cases h : t = i+1
      · rw [h]; exact (avoid i).symm
      exact (sep _ _ ht' (by omega)).symm
  exact pair 1 k (by omega) le_rfl (Or.inl ⟨periodic 1 le_rfl, by
    rw [show 1+k+1 = 1+1+k by omega]
    exact periodic 2 (by omega)⟩)

/-- The lower bound of Currie and Mol, proved here from short repeats. -/
theorem lower (k : ℕ) (hk : 4 ≤ k) (r : ℝ) (hr : r ∈ avoidable k) :
    alpha k ≤ r := by
  obtain ⟨_, _, w, hw⟩ := hr
  obtain ⟨i, p, a, h, hu⟩ := short_repeat hk w
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) - 2 := by linarith
  have hp : 0 < (p : ℝ) := by exact_mod_cast h.1.trans_le h.2.1
  have ht : (p : ℝ) ≤ ((k : ℝ) - 2) * a := by
    have : (p : ℝ) ≤ ((k-2 : ℕ) : ℝ) * a := by exact_mod_cast hu
    rwa [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at this
  apply le_trans _ (hw i p a h).le
  have ha : alpha k = 1 + 1 / ((k : ℝ) - 2) := by
    unfold alpha
    field_simp
    ring
  rw [ha, add_le_add_iff_left, div_le_div_iff₀ hd hp, one_mul, mul_comm]
  exact ht

end UndirectedThreshold
end
end
