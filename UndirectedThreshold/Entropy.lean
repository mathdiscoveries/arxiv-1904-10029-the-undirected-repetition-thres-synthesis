module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Prefix
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section
noncomputable section
namespace UndirectedThreshold
open Filter Topology

theorem sites_pos {k : ℕ} (hk : 22 ≤ k) : 1 ≤ sites k := by
  unfold sites
  omega

theorem block_pos {k : ℕ} (hk : 22 ≤ k) : 0 < block k := by
  unfold block mobile
  exact Nat.mul_pos (by omega) (by omega)

theorem beta_lower {m : ℕ} (hm : 1 ≤ m) : 3 / 2 ≤ beta m := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 ≤ 1) hm
  unfold beta
  rw [pow_one] at h
  linarith

/-- A linear error term suffices for the limiting lower bound. -/
theorem density_error (k : ℕ) (hk : 22 ≤ k) :
    5 * block k ≤ 36 * bits k + 382 * mobile k := by
  have hm : 6 * sites k + 20 ≥ k - 1 := by unfold sites; omega
  have hc : 5 * mobile k ≤ 6 * (mobile k - (mobile k + 5) / 6 - 7) + 47 := by
    unfold mobile
    omega
  have hs : sites k ≤ mobile k := by unfold sites mobile; omega
  unfold block bits
  nlinarith only [Nat.mul_le_mul_left (5 * mobile k) hm,
    Nat.mul_le_mul_left (6 * sites k) hc, hs]

theorem density_lower {k : ℕ} (hk : 22 ≤ k) :
    5 / 36 - 382 / (36 * ((k : ℝ) - 1)) ≤ (bits k : ℝ) / block k := by
  have hc : 0 < (mobile k : ℝ) := by
    exact_mod_cast (show 0 < mobile k by unfold mobile; omega)
  have hl : 0 < (k : ℝ) - 1 := by
    have : (22 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have he : (5 : ℝ) * block k ≤ 36 * bits k + 382 * mobile k := by
    exact_mod_cast density_error k hk
  rw [block, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at he ⊢
  field_simp
  linarith

theorem beta_limit : Tendsto (fun k => beta (sites k)) atTop (𝓝 2) := by
  have hs : Tendsto sites atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (6 * b + 16)] with k hk
    unfold sites
    omega
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).comp hs
  simpa only [Function.comp_def, sub_zero, beta] using
    (tendsto_const_nhds (x := (2 : ℝ))).sub hz

theorem asymptotic_rate :
    Tendsto (fun k : ℕ => (5 / 36 - 382 / (36 * ((k : ℝ) - 1))) *
      Real.logb 2 (beta (sites k))) atTop (𝓝 (5 / 36)) := by
  have hz : Tendsto (fun k : ℕ => (382 : ℝ) / (36 * ((k : ℝ) - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (show Tendsto
      (fun k : ℕ => 36 * ((k : ℝ) - 1)) atTop atTop from by
        apply tendsto_atTop.2
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt (b / 36 + 1)
        filter_upwards [eventually_ge_atTop N] with k hk
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
  have hlog : Tendsto (fun k => Real.logb 2 (beta (sites k))) atTop (𝓝 1) := by
    have h : ContinuousAt (Real.logb 2) (2 : ℝ) :=
      Real.continuousAt_logb (by norm_num)
    simpa [Function.comp_def] using h.tendsto.comp beta_limit
  simpa only [sub_zero, mul_one] using
    ((tendsto_const_nhds (x := (5 / 36 : ℝ))).sub hz).mul hlog

theorem positive_prefix {k : ℕ} (w : ℕ → Fin k) (hw : Good w) (n : ℕ) :
    0 < count k n := by
  apply (Set.ncard_pos (Set.toFinite (prefixes k n))).mpr
  exact ⟨fun i => w i.val, w, hw, fun _ => rfl⟩

/-- The limit uses subadditivity on the actual infinite-word language. -/
theorem rate_limit {k : ℕ} (w : ℕ → Fin k) (hw : Good w) :
    ∃ x : ℝ, Tendsto (rate k) atTop (𝓝 x) := by
  have hp (n : ℕ) : 1 ≤ (count k n : ℝ) := by
    exact_mod_cast (positive_prefix w hw n : 1 ≤ count k n)
  have hpos (n : ℕ) := zero_lt_one.trans_le (hp n)
  have hsub : Subadditive (fun n => Real.logb 2 (count k n)) := by
    intro n m
    rw [← Real.logb_mul (hpos n).ne' (hpos m).ne']
    apply Real.logb_le_logb_of_le (by norm_num) (hpos _)
    exact_mod_cast submultiplicative k n m
  refine ⟨hsub.lim, hsub.tendsto_lim ?_⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Real.logb_nonneg (by norm_num) (hp n)) (by positivity)

/-- Pass a pointwise prefix bound to any limit of the binary rates. -/
theorem limit_lower {k : ℕ} (hk : 22 ≤ k) {x : ℝ} (hx : Tendsto (rate k) atTop (𝓝 x))
    (hg : ∀ n : ℕ, 1 ≤ n → beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ)) :
    (bits k : ℝ) / block k * Real.logb 2 (beta (sites k)) ≤ x := by
  have hb : 0 < beta (sites k) := lt_of_lt_of_le (by norm_num) (beta_lower (sites_pos hk))
  apply ge_of_tendsto hx
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos hb _) (hg n hn)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hb] at h
  unfold rate
  rw [le_div_iff₀ hn']
  convert h using 1
  ring

/-- A single positive-length lower bound already forces an infinite witness. -/
theorem word_of_growth {k : ℕ} (hk : 22 ≤ k)
    (hg : ∀ n : ℕ, 1 ≤ n →
      beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ)) :
    ∃ w : ℕ → Fin k, Good w := by
  have hb : 0 < beta (sites k) := lt_of_lt_of_le (by norm_num) (beta_lower (sites_pos hk))
  have hp : (0 : ℝ) < count k 1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hb _) (hg 1 le_rfl)
  have hc : 0 < (prefixes k 1).ncard := by exact_mod_cast (show (0 : ℝ) < (prefixes k 1).ncard from hp)
  obtain ⟨_, w, hw, _⟩ := (Set.ncard_pos (Set.toFinite _)).mp hc
  exact ⟨w, hw⟩

/-- Deduce both analytic conclusions from the prefix inequality. -/
theorem entropy_of_growth
    (hg : ∀ k : ℕ, 22 ≤ k → ∀ n : ℕ, 1 ≤ n →
      beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ)) :
    ∃ h : ℕ → ℝ, (∀ k ≥ 22,
      Tendsto (rate k) atTop (𝓝 (h k)) ∧
      Real.logb 2 (3 / 2) / 63 ≤ h k) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, 5 / 36 - ε ≤ h k := by
  have hlim (k : ℕ) : ∃ x : ℝ, 22 ≤ k → Tendsto (rate k) atTop (𝓝 x) := by
    by_cases hk : 22 ≤ k
    · obtain ⟨w, hw⟩ := word_of_growth hk (hg k hk)
      obtain ⟨x, hx⟩ := rate_limit w hw
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose h ht using hlim
  have lo (k : ℕ) (hk : 22 ≤ k) := limit_lower hk (ht k hk) (hg k hk)
  refine ⟨h, ?_, ?_⟩
  · intro k hk
    refine ⟨ht k hk, le_trans ?_ (lo k hk)⟩
    have hbl : (0 : ℝ) < block k := by exact_mod_cast block_pos hk
    have hd : (1 : ℝ) / 63 ≤ (bits k : ℝ) / block k := by
      rw [div_le_div_iff₀ (by norm_num) hbl, one_mul, mul_comm]
      exact_mod_cast (density k hk).1
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul hd (Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (beta_lower (sites_pos hk))) (Real.logb_nonneg (by norm_num) (by norm_num))
      (by positivity)
  · intro ε hε
    have he := asymptotic_rate.eventually (lt_mem_nhds (sub_lt_self _ hε))
    apply eventually_atTop.1
    filter_upwards [eventually_ge_atTop 22, he] with k hk hk'
    have hpos : 1 ≤ beta (sites k) :=
      le_trans (by norm_num) (beta_lower (sites_pos hk))
    exact le_trans (le_of_lt hk') ((mul_le_mul_of_nonneg_right (density_lower hk)
      (Real.logb_nonneg (by norm_num) hpos)).trans (lo k hk))

end UndirectedThreshold
end
end
