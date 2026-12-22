module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Encoder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical Finset

theorem read_period {k : ℕ} (hk : 22 ≤ k) (i : ℕ) :
    reads k (i + block k) = reads k i := by
  apply Bool.eq_iff_iff.mpr
  unfold reads block
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega)]
  simp only [data, z, Nat.add_mod_right]

theorem block_shift {k : ℕ} (hk : 22 ≤ k) (i : ℕ) :
    tally (reads k) (i + block k) = tally (reads k) i + tally (reads k) (block k) := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    rw [Nat.succ_add, tally, ih, read_period hk, tally]
    omega

def flag (P : Prop) : ℕ := if P then 1 else 0

theorem tally_sum (s : ℕ → Bool) (i n : ℕ) :
    tally s (i + n) = tally s i + ∑ j ∈ range n, flag (s (i + j) = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, tally, ih, sum_range_succ, Nat.add_assoc]
    simp [flag]

theorem rows_sum (s : ℕ → Bool) (L R : ℕ) :
    tally s (R * L) = ∑ r ∈ range R, ∑ j ∈ range L, flag (s (r * L + j) = true) := by
  induction R with
  | zero => simp [tally]
  | succ R ih => rw [Nat.succ_mul, tally_sum, ih, sum_range_succ]

theorem sum_flag (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ∑ j ∈ range n, flag (P j) = ((range n).filter P).card := by
  have hf (j : ℕ) : flag (P j) = if P j then 1 else 0 := by
    by_cases hj : P j <;> simp [flag, hj]
  simp_rw [hf]
  simp

theorem reserve_count (c : ℕ) (hc : 15 ≤ c) :
    ∑ v ∈ range c, flag (reserved c v) = (c + 5) / 6 := by
  rw [sum_flag]
  let f (j : ℕ) := if 1 + 6 * j < c then 1 + 6 * j else c - 2
  have he : (range c).filter (reserved c) = (range ((c + 5) / 6)).image f := by
    ext v
    simp only [mem_filter, mem_range, mem_image, reserved]
    constructor
    · rintro ⟨hv, h | h⟩
      · exact ⟨v / 6, by omega, by unfold f; split <;> omega⟩
      · exact ⟨c / 6, by omega, by unfold f; split <;> omega⟩
    · rintro ⟨j, hj, rfl⟩
      unfold f
      split <;> omega
  rw [he, card_image_of_injOn, card_range]
  intro j hj l hl heq
  have hj' := Finset.mem_range.mp (show j ∈ range ((c + 5) / 6) from hj)
  have hl' := Finset.mem_range.mp (show l ∈ range ((c + 5) / 6) from hl)
  unfold f at heq
  split_ifs at heq <;> omega

theorem clock_count (c : ℕ) (hc : 15 ≤ c) :
    ∑ v ∈ range c, flag (four v ∨ five v) = 7 := by
  induction c, hc using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ, flag, four, five]
  | succ c hc ih =>
    have h : ¬ (four c ∨ five c) := by unfold four five; omega
    rw [sum_range_succ, ih, show flag (four c ∨ five c) = 0 by simp [flag, h], add_zero]

theorem free_count {k : ℕ} (hk : 22 ≤ k) :
    ∑ v ∈ range (mobile k), flag (free k v) = mobile k - (mobile k + 5) / 6 - 7 := by
  have hc : 15 ≤ mobile k := by unfold mobile; omega
  have part (v : ℕ) : flag (free k v) + flag (reserved (mobile k) v) +
      flag (four v ∨ five v) = 1 := by
    have hs : reserved (mobile k) v → ¬ (four v ∨ five v) := by
      unfold reserved four five
      omega
    unfold flag free
    split_ifs <;> tauto
  have h := sum_congr (s₁ := range (mobile k)) rfl (fun v _ => part v)
  rw [sum_add_distrib, sum_add_distrib, reserve_count _ hc, clock_count _ hc,
    sum_const, card_range, smul_eq_mul, mul_one] at h
  omega

def dataSite (k j : ℕ) : Prop := site k j ∧ j ≠ 4 ∧ j ≠ clockFive k

theorem site_count {k : ℕ} (hk : 22 ≤ k) :
    ∑ j ∈ range (k - 1), flag (dataSite k j) = sites k := by
  have he : (range (k - 1)).filter (site k) =
      (range ((k - 4) / 6)).image (fun i => 6 * i + 4) := by
    ext j
    simp only [mem_filter, mem_range, mem_image, site]
    constructor
    · intro h
      exact ⟨j / 6, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have hcard : ((range (k - 1)).filter (site k)).card = (k - 4) / 6 := by
    rw [he, card_image_of_injOn, card_range]
    intro i _ j _ h
    change 6 * i + 4 = 6 * j + 4 at h
    omega
  have hp (j : ℕ) : flag (dataSite k j) + flag (j = 4) + flag (j = clockFive k) =
      flag (site k j) := by
    unfold flag dataSite site clockFive
    split_ifs <;> omega
  have h := sum_congr (s₁ := range (k - 1)) rfl (fun j _ => hp j)
  rw [sum_add_distrib, sum_add_distrib, sum_flag (site k), hcard] at h
  have h4 : 4 < k - 1 := by omega
  have h5 : clockFive k < k - 1 := by unfold clockFive; omega
  have hone (v : ℕ) (hv : v < k - 1) :
      ∑ j ∈ range (k - 1), flag (j = v) = 1 := by
    rw [sum_eq_single_of_mem v (mem_range.mpr hv)]
    · simp [flag]
    · intro i _ hi
      simp [flag, hi]
  rw [hone _ h4, hone _ h5] at h
  unfold sites
  omega

theorem residue_sum {k : ℕ} (hk : 22 ≤ k) (j : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ range (mobile k), g (z k r j) = ∑ v ∈ range (mobile k), g v := by
  let f := fun r => z k r j
  have inj : Set.InjOn f ↑(range (mobile k)) := by
    intro r hr s hs he
    have hr' := mem_range.mp (show r ∈ range (mobile k) from hr)
    have hs' := mem_range.mp (show s ∈ range (mobile k) from hs)
    have h : mobile k - r % mobile k ≡ mobile k - s % mobile k [MOD mobile k] :=
      Nat.ModEq.add_left_cancel' (base k j) he
    rw [Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hs'] at h
    have heq := h.add_right (r + s)
    rw [show mobile k - r + (r + s) = s + mobile k by omega,
        show mobile k - s + (r + s) = r + mobile k by omega] at heq
    unfold Nat.ModEq at heq
    simpa [Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hs'] using heq.symm
  have him : (range (mobile k)).image f = range (mobile k) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨r, _, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (z_lt hk _ _)
    · rw [card_image_of_injOn inj]
  exact (sum_image (f := g) inj).symm.trans (congrArg (fun s => ∑ i ∈ s, g i) him)

theorem read_at {k : ℕ} (_hk : 22 ≤ k) (r j : ℕ) (hj : j < k - 1) :
    reads k (r * (k - 1) + j) = true ↔ dataSite k j ∧ free k (z k r (j + 2)) := by
  unfold reads
  rw [decide_eq_true_eq, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, zero_add]
  simp only [data, dataSite, and_assoc]

theorem block_count {k : ℕ} (hk : 22 ≤ k) : tally (reads k) (block k) = bits k := by
  unfold block bits
  rw [rows_sum, sum_comm, ← site_count hk, sum_mul]
  apply sum_congr rfl
  intro j hj
  have h (r : ℕ) : flag (reads k (r * (k - 1) + j) = true) =
      flag (dataSite k j) * flag (free k (z k r (j + 2))) := by
    rw [propext (read_at hk r j (mem_range.mp hj))]
    unfold flag
    split_ifs <;> simp_all
  simp_rw [h]
  rw [← mul_sum, residue_sum hk (j + 2) (fun v => flag (free k v)), free_count hk]

theorem exact_period {k : ℕ} (hk : 22 ≤ k) (i : ℕ) :
    tally (reads k) (i + block k) = tally (reads k) i + bits k := by
  rw [block_shift hk, block_count hk]

theorem prefix_recovery {k : ℕ} (hk : 22 ≤ k) (n : ℕ) (x y : ℕ → Bool)
    (he : ∀ i < n * block k, encode hk x i = encode hk y i) :
    ∀ q < n * bits k, x q = y q :=
  recover_prefix (reads k) (initial hk) (encode hk) (exact_period hk)
    (recovery hk) n x y he
end Row

end UndirectedThreshold
end
end
