module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Skip

public section
noncomputable section
namespace UndirectedThreshold
namespace Row

set_option maxHeartbeats 1200000 in
/-- Every immediate predecessor distance is an entry of the column table,
including when a register is skipped in an intervening row. -/
theorem predecessor {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (i n : ℕ) (hi : i < n) (he : printed hk sw i = printed hk sw n)
    (last : ∀ t, i < t → t < n → printed hk sw t ≠ printed hk sw n) :
    gap k (n % (k - 1)) (n - i) := by
  let L := k - 1
  let l := i % L
  let j := n % L
  let r := i / L
  have pos : 0 < L := by unfold L; omega
  have hl : l < L := Nat.mod_lt _ pos
  have hj : j < L := Nat.mod_lt _ pos
  have ei : r * L + l = i := Nat.div_add_mod' i L
  have en : n / L * L + j = n := Nat.div_add_mod' n L
  have hval : state k sw (r + 1) (addr k r l) =
      state k sw (n / L + 1) (addr k (n / L) j) := congrArg Fin.val he
  change gap k j (n - i)
  have rs : r ≤ n / L := Nat.div_le_div_right hi.le
  rcases eq_or_lt_of_le rs with h | h
  · rw [← h] at hval en
    obtain ⟨hl0, hjk, hj3⟩ := same_row hk r l j (by omega) hj (distinct hk sw _ hval)
    left
    split_ifs <;> omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le r) h))
  rw [hs] at hval h
  rw [hs, Nat.succ_mul] at en
  have back (t : ℕ) (ht : t < L)
      (ha : addr k s t = exchange k (s + 1) (sw (s + 1)) (addr k (s + 1) j)) :
      printed hk sw (s * L + t) = printed hk sw n := by
    apply Fin.ext
    rw [printed_at hk sw s t ht, ha]
    change _ = state k sw (n / L + 1) (addr k (n / L) j)
    rw [hs]
    rfl
  by_cases hrs : r = s
  · subst s
    have hb := previous_gap hk r l j (sw (r + 1)) hl hj (distinct hk sw (r + 1) hval)
    have hd : n - i = k - 1 + j - l := by unfold L at *; omega
    rw [hd]
    apply hb
    intro t hlt ht ha
    apply last (r * L + t) (by omega) (by omega)
    apply back t ht
    exact ha.symm.trans (distinct hk sw (r + 1) hval)
  have far := Nat.mul_le_mul_right L (show r + 1 ≤ s by omega)
  rw [Nat.succ_mul] at far
  have hfirst : ¬ (j = k - 2 ∧ j % 3 = 2) := by
    rintro ⟨hj', hj3⟩
    have hb : base k 0 = base k j := by unfold base mobile; split_ifs <;> omega
    apply last ((s + 1) * L + 0) (by rw [Nat.succ_mul]; omega)
      (by rw [Nat.succ_mul]; omega)
    apply Fin.ext
    rw [printed_at hk sw (s + 1) 0 pos]
    change _ = state k sw (n / L + 1) (addr k (n / L) j)
    rw [hs]
    simp [addr, z, hb, hj3]
  have absent (t : ℕ) (ht : t < L)
      (ha : addr k s t = exchange k (s + 1) (sw (s + 1)) (addr k (s + 1) j)) :
      False := last _ (by omega : i < s * L + t) (by omega) (back t ht ha)
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos r) (by omega : r + 1 ≤ s)))
  subst s
  obtain ⟨hcase, h1, h2⟩ := missing hk (u + 1) j hj sw absent hfirst
  obtain ⟨t, ht, ha, hg⟩ := previous_two hk u j hcase
  have ht' : t < L := ht
  have hp : printed hk sw (u * L + t) = printed hk sw n := by
    apply Fin.ext
    rw [printed_at hk sw u t ht, ha]
    change _ = state k sw (n / L + 1) (addr k (n / L) j)
    rw [hs]
    change _ = state k sw (u + 1) (exchange k (u + 1) (sw (u + 1))
      (exchange k (u + 2) (sw (u + 2)) (addr k (u + 2) j)))
    rw [h1, h2]
  rw [Nat.succ_mul] at en
  have htlt : u * L + t < n := by omega
  have hd : n - (u * L + t) = 2 * (k - 1) + j - t := by unfold L at *; omega
  rw [← hd] at hg
  rcases lt_trichotomy i (u * L + t) with hlt | heq | hgt
  · exact (last _ hlt htlt hp).elim
  · rwa [heq]
  · have := (gap_range hk hg).2
    have := separated hk sw (u * L + t) i hgt (hp.trans he.symm)
    have := separated hk sw i n hi he
    omega

end Row
end UndirectedThreshold
end
end
