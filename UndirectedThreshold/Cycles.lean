module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Phase

public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical Finset

/-- Between two equal clock readings, the number of elapsed blocks is
divisible by one more than the number of clock suppliers. -/
theorem clock_return {k j m : ℕ} (hk : 22 ≤ k) (hj : site k j)
    (P : ℕ → Prop) (hc : ∑ v ∈ range (mobile k), flag (P v) = m)
    (sw : ℕ → ℕ → Bool) (hs : ∀ r, sw r j = true ↔ P (z k r (j + 2)))
    (exclusive : ∀ r l, site k l → sw r l = true → P (z k r (l + 2)) → l = j)
    (i d : ℕ) (hi : i % (k - 1) = j)
    (he : printed hk sw i = printed hk sw (i + d * block k)) : m + 1 ∣ d := by
  obtain ⟨color, invariant⟩ := phase_invariant hk hj P hc sw hs exclusive
  let r := i / (k - 1) + 1
  have hval := congrArg Fin.val he
  simp only [printed, block, ← Nat.mul_assoc, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (show 0 < k - 1 by omega), hi,
    (paired hk hj _).2.1] at hval
  rw [Nat.add_right_comm (i / (k - 1)) (d * mobile k) 1] at hval
  have h := invariant r
  rw [hval] at h
  have ht := h.symm.trans (invariant (r + d * mobile k))
  have step (n : ℕ) : phase k j P (r + n * mobile k) = phase k j P r + n * m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, phase_period hk P hc, ih, Nat.succ_mul,
        Nat.add_assoc]
  rw [step] at ht
  have hd : m + 1 ∣ d * m := by simpa using ht.dvd'
  have hsum : m + 1 ∣ d * m + d := by
    rw [← Nat.mul_succ]
    exact dvd_mul_left _ _
  exact (Nat.dvd_add_right hd).mp hsum

theorem clock_sites {k : ℕ} (hk : 22 ≤ k) :
    site k 4 ∧ site k (clockFive k) ∧ clockFive k ≠ 4 := by
  unfold site clockFive
  omega

theorem only_clock {k : ℕ} (x : ℕ → Bool) (r l : ℕ)
    (hs : swaps k x r l = true) :
    (four (z k r (l + 2)) → l = 4) ∧ (five (z k r (l + 2)) → l = clockFive k) := by
  have disj (v : ℕ) : ¬ (four v ∧ five v) := by unfold four five; omega
  unfold swaps at hs
  split_ifs at hs with h h' hd
  · rw [decide_eq_true_eq] at hs
    exact ⟨fun _ => h, fun hv => (disj _ ⟨hs, hv⟩).elim⟩
  · rw [decide_eq_true_eq] at hs
    exact ⟨fun hv => (disj _ ⟨hv, hs⟩).elim, fun _ => h'⟩
  · exact ⟨fun hv => (hd.2.2.2.2.1 hv).elim, fun hv => (hd.2.2.2.2.2 hv).elim⟩

theorem return_four {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool) (i d : ℕ)
    (hi : i % (k - 1) = 4) (he : encode hk x i = encode hk x (i + d * block k)) :
    4 ∣ d := by
  have hc (c : ℕ) (h : 15 ≤ c) : ∑ v ∈ range c, flag (four v) = 3 := by
    induction c, h using Nat.le_induction with
    | base => norm_num [sum_range_succ, flag, four]
    | succ c h ih =>
      have hn : ¬ four c := by unfold four; omega
      rw [sum_range_succ, ih, show flag (four c) = 0 by simp [flag, hn], add_zero]
  exact clock_return hk (clock_sites hk).1 four (hc _ (by unfold mobile; omega))
    (swaps k x) (fun r => by simp [swaps])
    (fun r l _ hs => (only_clock x r l hs).1) i d hi he

theorem return_five {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool) (i d : ℕ)
    (hi : i % (k - 1) = clockFive k)
    (he : encode hk x i = encode hk x (i + d * block k)) : 5 ∣ d := by
  have hc (c : ℕ) (h : 15 ≤ c) : ∑ v ∈ range c, flag (five v) = 4 := by
    induction c, h using Nat.le_induction with
    | base => norm_num [sum_range_succ, flag, five]
    | succ c h ih =>
      have hn : ¬ five c := by unfold five; omega
      rw [sum_range_succ, ih, show flag (five c) = 0 by simp [flag, hn], add_zero]
  exact clock_return hk (clock_sites hk).2.1 five (hc _ (by unfold mobile; omega))
    (swaps k x) (fun r => by simp [swaps, (clock_sites hk).2.2])
    (fun r l _ hs => (only_clock x r l hs).2) i d hi he

end Row
end UndirectedThreshold
end
end
