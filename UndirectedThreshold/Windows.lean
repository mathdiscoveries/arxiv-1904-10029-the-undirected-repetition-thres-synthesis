module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Frequency

public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical Finset

theorem z_add {k : ℕ} (hk : 22 ≤ k) (r j : ℕ) :
    z k r j + r ≡ base k j [MOD mobile k] := by
  have hr := Nat.mod_lt r (by unfold mobile; omega : 0 < mobile k)
  unfold Nat.ModEq z
  rw [Nat.mod_add_mod, Nat.add_mod (base k j + _) r, Nat.mod_add_mod,
      Nat.add_assoc, Nat.sub_add_cancel hr.le, Nat.add_mod_right]

theorem shifted_residue {k : ℕ} (hk : 22 ≤ k) (r j d : ℕ) :
    z k (r + d) j + d ≡ z k r j [MOD mobile k] := by
  have he := (z_add hk (r + d) j).trans (z_add hk r j).symm
  rw [show z k (r + d) j + (r + d) = z k (r + d) j + d + r by omega] at he
  exact Nat.ModEq.add_right_cancel' r he

/-- Move back by the residue modulo three. No cyclic wrap is necessary. -/
theorem free_triple {k : ℕ} (hk : 22 ≤ k) (r j : ℕ) :
    ∃ d < 3, free k (z k (r + d) j) := by
  let d := z k r j % 3
  have hd : d < 3 := Nat.mod_lt _ (by decide)
  have hle : d ≤ z k r j := Nat.mod_le _ _
  have he := shifted_residue hk r j d
  rw [show z k r j = z k r j - d + d from (Nat.sub_add_cancel hle).symm] at he
  have hh := Nat.ModEq.add_right_cancel' d he
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt (z_lt hk _ _),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (z_lt hk r j))] at hh
  refine ⟨d, hd, ?_⟩
  have hm : z k (r + d) j % 3 = 0 := by rw [hh]; unfold d; omega
  have hc : 15 ≤ mobile k := by unfold mobile; omega
  unfold free reserved four five
  omega

theorem hit_site {k : ℕ} (hk : 22 ≤ k) (i j : ℕ) (hj : j < k - 1) (hs : dataSite k j) :
    ∃ v < 3 * (k - 1), (i + v) % (k - 1) = j ∧ reads k (i + v) = true := by
  obtain ⟨u, hu, he⟩ := column_window (k - 1) i j hj
  obtain ⟨d, hd, hf⟩ := free_triple hk ((i + u) / (k - 1)) (j + 2)
  have hd' := Nat.mul_le_mul_right (k - 1) (show d ≤ 2 by omega)
  refine ⟨u + d * (k - 1), by omega, ?_, ?_⟩
  · rwa [← Nat.add_assoc, Nat.add_mul_mod_self_right]
  · unfold reads
    rw [decide_eq_true_eq, ← Nat.add_assoc, Nat.add_mul_div_right _ _ (by omega),
      Nat.add_mul_mod_self_right, he]
    exact ⟨hs.1, hs.2.1, hs.2.2, hf⟩

theorem three_rows {k : ℕ} (hk : 22 ≤ k) (i : ℕ) :
    tally (reads k) i + sites k ≤ tally (reads k) (i + 3 * (k - 1)) := by
  rw [tally_sum, ← site_count hk, sum_flag, sum_flag]
  apply Nat.add_le_add_left
  let S := (range (k - 1)).filter (dataSite k)
  let U := (range (3 * (k - 1))).filter fun v => reads k (i + v) = true
  let project := fun v => (i + v) % (k - 1)
  have sub : S ⊆ U.image project := by
    intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    obtain ⟨v, hv, he, hr⟩ := hit_site hk i j (mem_range.mp hj) hs
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_range.mpr hv, hr⟩, he⟩
  exact (card_le_card sub).trans (show (U.image project).card ≤ U.card from card_image_le)

theorem dense {k : ℕ} (hk : 22 ≤ k) (i t : ℕ) (_ht : 1 ≤ t) :
    tally (reads k) i + 4 * sites k * t ≤ tally (reads k) (i + 12 * t * (k - 1)) := by
  have iter (u : ℕ) :
      tally (reads k) i + u * sites k ≤ tally (reads k) (i + u * (3 * (k - 1))) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
      exact (Nat.add_le_add_right ih _).trans (three_rows hk _)
  rw [show 12 * t * (k - 1) = 4 * t * (3 * (k - 1)) by ring,
    Nat.mul_right_comm 4 (sites k)]
  exact iter _
end Row

end UndirectedThreshold
end
end
