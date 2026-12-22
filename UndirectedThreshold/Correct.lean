module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Trail
public import UndirectedThreshold.Rows

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

theorem paths_succ (k t j : ℕ) :
    paths k (t + 1) j = (1 ||| (paths k t (backCol k j (ordinary k j)) <<< ordinary k j)) |||
      (if pair k j then paths k t (backCol k j (k+1)) <<< (k+1) else 0) := by
  simp only [paths, atCol_eq]

theorem Trail.bit {k j m b : ℕ} (w : Trail k j m b) {t : ℕ} (ht : b ≤ t) :
    (paths k t j).testBit m = true := by
  induction w generalizing t with
  | stop j =>
    cases t with
    | zero => simp [paths]
    | succ t => simp [paths_succ]
  | @step j g m b hg _ ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hm : (paths k t (backCol k j g) <<< g).testBit (g + m) = true := by
        rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left]
        simp [ih (show b ≤ t by omega)]
      rw [paths_succ, Nat.testBit_or, Nat.testBit_or]
      rcases hg with hg | ⟨rfl, hp⟩
      · change g = ordinary k j at hg
        rw [← hg, hm]
        simp
      · have hpair : pair k j = true := by simpa [pair, site] using hp
        simp [hpair, hm]

theorem overlap_bit {k j n e d : ℕ} (hj : j < k - 1)
    (hw : ∀ u ≤ n, ∃ b ≤ 11, Trail k ((j + u) % (k - 1)) (e * u + d) b) :
    (overlap k j e n).testBit d = true := by
  induction n with
  | zero =>
    obtain ⟨b, hb, ht⟩ := hw 0 le_rfl
    change (paths k 11 j).testBit d = true
    simpa [Nat.mod_eq_of_lt hj] using ht.bit hb
  | succ n ih =>
    obtain ⟨b, hb, ht⟩ := hw (n+1) le_rfl
    change (overlap k j e n &&& (paths k 11 ((j + (n + 1)) % (k - 1)) >>>
      (e * (n + 1)))).testBit d = true
    rw [Nat.testBit_and, Nat.testBit_shiftRight, ht.bit hb, ih (fun u hu => hw u (by omega))]
    rfl

theorem finite_exclusion {k : ℕ} (hk : 22 ≤ k) (hl : k ≤ 120) : ¬ Obstruction k := by
  rintro ⟨j, n, e, d, hj, hn, he, hd, hu, hw⟩
  have hc := checked_window hk hl hj hn
  have hb := overlap_bit hj hw
  let width := (k - 2) * (n + 1) - (n + 1)
  have hz : (overlap k j e n >>> floorGap e n) % 2 ^ width = 0 := by
    simp only [emptyWindow, Bool.and_eq_true, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hc
    rcases he with rfl | rfl
    · exact hc.1
    · exact hc.2
  have ht := congrArg (fun v : ℕ => v.testBit (d - floorGap e n)) hz
  have hd' : d - floorGap e n < width := by unfold width; omega
  simp [Nat.testBit_mod_two_pow, hd', Nat.testBit_shiftRight, Nat.add_sub_of_le hd, hb] at ht

end UndirectedThreshold.Row
end
end

