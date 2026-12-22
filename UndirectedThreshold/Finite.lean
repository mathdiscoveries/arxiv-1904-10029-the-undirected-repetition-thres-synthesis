module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Binary
public import UndirectedThreshold.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section
noncomputable section
namespace UndirectedThreshold
namespace Control

/-- The first summand plus the remaining shifted charges. -/
theorem charge_step (a d n T : ℕ) (h : a ≤ n) :
    charge a d n (T + 1) = charge a d (n - a) T + N a d (n - a) := by
  unfold charge
  rw [Finset.sum_range_succ', Nat.zero_add, Nat.mul_one, ite_eq_left h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_succ a (i + 1), Nat.add_comm (a * (i + 1)), ← Nat.sub_sub]
  simp only [Nat.add_comm a (a * (i + 1)), Nat.le_sub_iff_add_le h]

theorem charge_zero (a d n T : ℕ) (h : n < a) : charge a d n T = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right (by rw [Nat.mul_succ]; omega : ¬ a * (i + 1) ≤ n)]

/-- Clearing the geometric denominator leaves a single power comparison. -/
theorem discount (m : ℕ) (hm : 1 ≤ m) :
    2 ≤ (1 / 2 : ℝ) ^ m * beta m ^ (4 * m) := by
  have hb := beta_lower hm
  rw [pow_mul, ← mul_pow]
  have h : (2 : ℝ) ≤ 1 / 2 * beta m ^ 4 := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hb 4
    linarith
  exact h.trans (le_self_pow₀ (by linarith) (by omega))

theorem iterate_bound {b : ℝ} (hb : 0 ≤ b) {f : ℕ → ℝ} {n : ℕ}
    (h : ∀ j < n, b * f j ≤ f (j + 1)) (i l : ℕ) (hil : i + l ≤ n) :
    b ^ l * f i ≤ f (i + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hb).trans (h (i + l) (by omega))

/-- Finite version of the geometric-series argument. Removing one
block of a letters shifts every later term back one index. -/
theorem charge_bound {a d : ℕ} {b δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 0 ≤ δ) (he : b + δ = 2) (hp : 2 ≤ δ * b ^ a)
    (T n : ℕ) (h : ∀ j < n, b * (N a d j : ℝ) ≤ N a d (j + 1)) :
    (charge a d (n + 1) T : ℝ) ≤ δ * N a d n := by
  induction T generalizing n with
  | zero => simp [charge]; positivity
  | succ T ih =>
    by_cases hna : a ≤ n + 1
    · rw [charge_step _ _ _ _ hna, Nat.cast_add]
      let i := n + 1 - a
      have hi : i ≤ n := by unfold i; omega
      have hb' : 0 < b := by linarith
      have htail : (charge a d i T : ℝ) * b ≤ δ * N a d i := by
        by_cases hz : i = 0
        · rw [hz, charge_zero _ _ _ _ ha, Nat.cast_zero, zero_mul]
          positivity
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
        rw [hj]
        have hprev := ih j (fun r hr => h r (by omega))
        have hstep := h j (by omega)
        calc
          _ ≤ δ * N a d j * b := mul_le_mul_of_nonneg_right hprev hb'.le
          _ = δ * (b * N a d j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hstep hd
      have hrun : b ^ a * N a d i ≤ b * (N a d n : ℝ) := by
        have heq : i + (a - 1) = n := by unfold i; omega
        have hh := iterate_bound hb'.le (f := fun j => (N a d j : ℝ)) h i (a - 1) heq.le
        rw [heq] at hh
        have hpow : b ^ a = b * b ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha]
        rw [hpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hh hb'.le
      apply (mul_le_mul_iff_left₀ hb').mp
      change ((charge a d i T : ℝ) + N a d i) * b ≤ _
      calc
        _ ≤ (b + δ) * N a d i := by linarith
        _ ≤ δ * b ^ a * N a d i := by
          rw [he]
          exact mul_le_mul_of_nonneg_right hp (by positivity)
        _ = δ * (b ^ a * N a d i) := by ring
        _ ≤ δ * (b * N a d n) := mul_le_mul_of_nonneg_left hrun hd
        _ = _ := by ring
    · rw [charge_zero _ _ _ _ (by omega), Nat.cast_zero]
      positivity

theorem step_bound (m d : ℕ) (hm : 1 ≤ m) (hd : 4 * m ≤ d) (n : ℕ) :
    beta m * (N (4 * m) d n : ℝ) ≤ N (4 * m) d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr : 2 * (N (4 * m) d n : ℝ) ≤
        N (4 * m) d (n + 1) + (charge (4 * m) d (n + 1) (n + 1) : ℝ) := by
      exact_mod_cast recurrence (4 * m) d n (by omega) hd
    have hb : 1 ≤ beta m := le_trans (by norm_num) (beta_lower hm)
    have he : beta m + (1 / 2 : ℝ) ^ m = 2 := by unfold beta; ring
    have hc := charge_bound (a := 4 * m) (d := d) (by omega) hb
      (by positivity) he (discount m hm) (n + 1) n ih
    linarith [congrArg (fun x : ℝ => x * N (4 * m) d n) he]

/-- Finite admissible controls grow at least as fast as beta to the n. -/
theorem finite_growth (m d : ℕ) (hm : 1 ≤ m) (hd : 4 * m ≤ d) (n : ℕ) :
    beta m ^ n ≤ (N (4 * m) d n : ℝ) := by
  have hn : 0 < N (4 * m) d 0 := by
    apply (Set.ncard_pos (Set.toFinite (words (4 * m) d 0))).mpr
    refine ⟨_, fun _ => false, ?_, rfl⟩
    intro t ht i hi
    have hpos := Nat.mul_pos (show 0 < 4 * m by omega) (show 0 < t by omega)
    omega
  have hb : 0 ≤ beta m := le_trans (by norm_num) (beta_lower hm)
  have h1 : (1 : ℝ) ≤ N (4 * m) d 0 := by exact_mod_cast (show 1 ≤ N (4 * m) d 0 from hn)
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hb).trans (step_bound m d hm hd n)

end Control

end UndirectedThreshold
end
end
