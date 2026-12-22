module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Extensions
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace UndirectedThreshold

theorem count_multiple (k n b : ℕ) (hb : 1 ≤ b) :
    count k (n * b) ≤ count k n ^ b := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (submultiplicative _ _ _).trans (Nat.mul_le_mul_right _ ih)

/-- Lift a finite prefix distinction to a cardinality bound by choosing
one continuation for each extendible binary prefix. -/
theorem injection_bound {k a d b n : ℕ}
    (f : (ℕ → Bool) → ℕ → Fin k)
    (hgood : ∀ x, Control.infinite a d x → Good (f x))
    (hrec : ∀ x y, (∀ i < n, f x i = f y i) → ∀ j < b, x j = y j) :
    (Control.extendible a d b).ncard ≤ count k n := by
  classical
  let S := Control.extendible a d b
  have hs (x : Fin b → Bool) (hx : x ∈ S) :
      ∃ w, Control.infinite a d w ∧ x = Control.truncate w := hx
  choose! w hw he using hs
  let g (x : Fin b → Bool) (i : Fin n) := f (w x) i.val
  unfold count
  apply Set.ncard_le_ncard_of_injOn g
  · intro x hx
    exact ⟨_, hgood _ (hw x hx), fun _ => rfl⟩
  · intro x hx y hy h
    have hh : ∀ i < n, f (w x) i = f (w y) i := fun i hi => congrFun h ⟨i, hi⟩
    rw [he x hx, he y hy]
    funext j
    exact hrec _ _ hh j.val j.isLt

/-- Matching binary input blocks and output blocks suffice for every
positive prefix length, including those shorter than one block. -/
theorem growth_of_encoding (k n : ℕ) (hk : 22 ≤ k)
    (f : (ℕ → Bool) → ℕ → Fin k)
    (hgood : ∀ x, Control.infinite (4 * sites k) (20 * bits k) x → Good (f x))
    (hrec : ∀ x y, (∀ i < n * block k, f x i = f y i) →
      ∀ j < n * bits k, x j = y j) :
    beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ) := by
  have hm := sites_pos hk
  have hd : 4 * sites k ≤ 20 * bits k := by
    have hv : 5 ≤ mobile k - (mobile k + 5) / 6 - 7 := by unfold mobile; omega
    unfold bits
    nlinarith [Nat.mul_le_mul_left (sites k) hv]
  have hb := block_pos hk
  have hbr : (block k : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hβ : 0 ≤ beta (sites k) := le_trans (by norm_num) (beta_lower hm)
  have hchain := (injection_bound f hgood hrec).trans (count_multiple k n (block k) hb)
  have hc : beta (sites k) ^ (n * bits k) ≤ (count k n : ℝ) ^ block k :=
    (Control.infinite_growth _ _ _ hm hd).trans (by exact_mod_cast hchain)
  apply le_of_not_gt
  intro h
  have hp := pow_lt_pow_left₀ h (Nat.cast_nonneg _) hb.ne'
  rw [← Real.rpow_mul_natCast hβ, div_mul_cancel₀ _ hbr, ← Nat.cast_mul,
    Real.rpow_natCast] at hp
  exact (not_lt_of_ge hc) hp

end UndirectedThreshold
end
end
