module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Gap

public section
noncomputable section
namespace UndirectedThreshold
namespace Row

/-- Even for arbitrary simultaneous swaps, distinct positions with the
same output are at least k - 2 apart. -/
theorem separated {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (i n : ℕ) (hi : i < n) (he : printed hk sw i = printed hk sw n) :
    i + (k - 2) ≤ n := by
  let L := k - 1
  let l := i % L
  let j := n % L
  let r := i / L
  let s := n / L
  have pos : 0 < L := by unfold L; omega
  have hl : l < L := Nat.mod_lt _ pos
  have hj : j < L := Nat.mod_lt _ pos
  have ei : r * L + l = i := Nat.div_add_mod' i L
  have en : s * L + j = n := Nat.div_add_mod' n L
  have hval : state k sw (r + 1) (addr k r l) =
      state k sw (s + 1) (addr k s j) := congrArg Fin.val he
  have rs : r ≤ s := Nat.div_le_div_right hi.le
  rcases eq_or_lt_of_le rs with h | h
  · rw [← h] at hval en
    have := same_row hk r l j (by omega) hj (distinct hk sw _ hval)
    unfold L at *; omega
  by_cases hnext : s = r + 1
  · rw [hnext, Nat.succ_mul] at en
    rw [hnext] at hval
    have heq : addr k r l = exchange k (r + 1) (sw (r + 1)) (addr k (r + 1) j) :=
      distinct hk sw (r + 1) hval
    by_cases h0 : l = 0
    · unfold L at *; omega
    have last (t : ℕ) (hlo : l < t) (ht : t < k - 1) (ha : addr k r l = addr k r t) :
        False := h0 (same_row hk r l t hlo ht ha).1
    have hb := (gap_range hk (previous_gap hk r l j _ hl hj heq last)).1
    unfold L at *
    omega
  have hfar := Nat.mul_le_mul_right L (show r + 2 ≤ s by omega)
  rw [Nat.add_mul, two_mul] at hfar
  unfold L at *
  omega

theorem single_arm {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (i p : ℕ)
    (h : Arms (printed hk sw) i p 1) : (k - 2) * 1 ≤ p := by
  have he : printed hk sw i = printed hk sw (i + p) := by
    rcases h.2.2 with hd | hr
    · simpa using hd 0 (by decide)
    · simpa using hr 0 (by decide)
  have hp := h.2.1
  have := separated hk sw i (i + p) (by omega) he
  omega

end Row
end UndirectedThreshold
end
end
