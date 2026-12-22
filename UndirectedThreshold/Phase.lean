module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Mobile

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical Finset

def phase (k j : ℕ) (P : ℕ → Prop) (r : ℕ) : ℕ :=
  ∑ t ∈ range r, flag (P (z k t (j + 2)))

theorem phase_period {k j m : ℕ} (hk : 22 ≤ k) (P : ℕ → Prop)
    (hc : ∑ v ∈ range (mobile k), flag (P v) = m) (r : ℕ) :
    phase k j P (r + mobile k) = phase k j P r + m := by
  induction r with
  | zero =>
    simpa [phase] using (residue_sum hk (j + 2) (fun v => flag (P v))).trans hc
  | succ r ih =>
    unfold phase at *
    rw [Nat.succ_add, sum_range_succ, ih, sum_range_succ]
    simp only [z, Nat.add_mod_right]
    omega

theorem z_inj {k : ℕ} (hk : 22 ≤ k) (j r t : ℕ)
    (he : z k r j = z k t j) : r ≡ t [MOD mobile k] := by
  have h := z_add hk t j
  rw [← he] at h
  exact Nat.ModEq.add_left_cancel' _ ((z_add hk r j).trans h.symm)

/-- Label the initial clock cells by the order in which they feed the stationary
register. At any row, the next supplier still carries its predicted phase. -/
theorem phase_invariant {k j m : ℕ} (hk : 22 ≤ k) (hj : site k j)
    (P : ℕ → Prop) (hc : ∑ v ∈ range (mobile k), flag (P v) = m)
    (sw : ℕ → ℕ → Bool) (hs : ∀ r, sw r j = true ↔ P (z k r (j + 2)))
    (exclusive : ∀ r l, site k l → sw r l = true → P (z k r (l + 2)) → l = j) :
    ∃ color : ℕ → ℕ, ∀ r,
      color (state k sw r (mobile k + j / 3)) ≡ phase k j P r [MOD m + 1] := by
  let c := mobile k
  let a := c + j / 3
  let b := base k (j + 2)
  let Z := fun r => z k r (j + 2)
  let T := phase k j P
  let color := fun v => if v < c then T ((b + c - v) % c) + 1 else 0
  have pos : 0 < c := by unfold c mobile; omega
  have lt (r) : Z r < c := z_lt hk _ _
  have cycle (r) : Z (r + c) = Z r := by simp [Z, z, c]
  have init (q : ℕ) (hq : q < c) : (b + c - Z q) % c = q := by
    have h : Z q + q ≡ b [MOD c] := z_add hk q (j + 2)
    have h' : Z q + (b + c - Z q) ≡ b [MOD c] := by
      rw [Nat.add_sub_of_le (by have := lt q; omega)]
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    have he := Nat.ModEq.add_left_cancel' _ (h'.trans h.symm)
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt hq] at he
  have inv (r : ℕ) :
      color (state k sw r a) ≡ T r [MOD m + 1] ∧
      ∀ q, r ≤ q → q < r + c → P (Z q) →
      color (state k sw r (Z q)) ≡ T q + 1 [MOD m + 1] := by
    induction r with
    | zero =>
      constructor
      · simp [color, a, state, T, phase, Nat.ModEq]
      · intro q _ hq _
        rw [zero_add] at hq
        change (if Z q < c then T ((b + c - Z q) % c) + 1 else 0) ≡ T q + 1 [MOD m + 1]
        rw [ite_eq_left (lt q), init q hq]
    | succ r ih =>
      have swap (h : P (Z r)) : edge k r (sw r) a (Z r) :=
        ⟨j, hj, (hs r).mpr h, Or.inl ⟨rfl, rfl⟩⟩
      have step : T (r + 1) = T r + flag (P (Z r)) := sum_range_succ _ _
      constructor
      · simp only [state, step]
        by_cases h : P (Z r)
        · rw [exchanged hk (swap h), show flag (P (Z r)) = 1 by simp [flag, h]]
          exact ih.2 r le_rfl (by omega) h
        · have h0 : sw r j = false := Bool.eq_false_iff.mpr (mt (hs r).mp h)
          have hid : exchange k r (sw r) a = a := idle hk hj (sw r) h0
          rw [hid, show flag (P (Z r)) = 0 by simp [flag, h], add_zero]
          exact ih.1
      · intro q hlo hhi hit
        simp only [state]
        by_cases he : q = r + c
        · subst q
          rw [cycle] at hit ⊢
          rw [exchanged hk (swap hit).symm]
          have hT : T (r + c) = T r + m := phase_period hk P hc r
          rw [hT, Nat.add_assoc, Nat.ModEq, Nat.add_mod_right]
          exact ih.1
        have hn : ¬ ∃ v, edge k r (sw r) (Z q) v := by
          rintro ⟨v, l, hl, hs', h⟩
          have eq : Z q = z k r (l + 2) := by
            rcases h with h | h
            · have := lt q; have hh : Z q = c + l / 3 := h.1; omega
            · exact h.2
          have el := exclusive r l hl hs' (eq ▸ hit)
          subst l
          have hmod : r ≡ q [MOD c] := z_inj hk _ _ _ eq.symm
          have hd : c ∣ q - r := hmod.dvd'
          have := Nat.le_of_dvd (by omega : 0 < q - r) hd
          omega
        rw [show exchange k r (sw r) (Z q) = Z q by simp [exchange, hn]]
        exact ih.2 q (by omega) (by omega) hit
  exact ⟨color, fun r => (inv r).1⟩

end Row
end UndirectedThreshold
end
end
