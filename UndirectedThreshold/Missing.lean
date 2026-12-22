module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Separation

public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical

theorem z_match {k : ℕ} (hk : 22 ≤ k) (r l j d : ℕ)
    (h : base k l + d ≡ base k j [MOD mobile k]) :
    z k r l = z k (r + d) j := by
  have he := ((z_add hk r l).add_right d).trans (h.trans (z_add hk (r + d) j).symm)
  rw [Nat.add_assoc] at he
  have h' := Nat.ModEq.add_right_cancel' (r + d) he
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt (z_lt hk _ _), Nat.mod_eq_of_lt (z_lt hk _ _)] at h'

theorem behind {k : ℕ} (hk : 22 ≤ k) (r j : ℕ)
    (_hj : j < k - 1) (h : 6 ≤ j) (h3 : j % 3 = 0) :
    addr k r (j - 4) = z k (r + 1) j := by
  rw [addr, ite_eq_right (by omega : ¬ (j - 4) % 3 = 1)]
  apply z_match hk
  have he : base k (j - 4) + 1 = base k j := by
    unfold base
    split_ifs <;> omega
  rw [he]

/-- If the source of the current output was absent from the preceding
row, then it could not have been exchanged at either step. -/
theorem missing {k : ℕ} (hk : 22 ≤ k) (r j : ℕ) (hj : j < k - 1)
    (sw : ℕ → ℕ → Bool)
    (absent : ∀ l, l < k - 1 →
      addr k r l ≠ exchange k (r + 1) (sw (r + 1)) (addr k (r + 1) j))
    (first : ¬ (j = k - 2 ∧ j % 3 = 2)) :
    (j = 0 ∨ (j = 3 ∧ k % 3 = 1)) ∧
    exchange k (r + 1) (sw (r + 1)) (addr k (r + 1) j) = z k (r + 1) j ∧
    exchange k r (sw r) (z k (r + 1) j) = z k (r + 1) j := by
  have no : ¬ ∃ v, edge k (r + 1) (sw (r + 1)) (addr k (r + 1) j) v := by
    rintro ⟨v, hv⟩
    rw [exchanged hk hv] at absent
    obtain ⟨u, hu, _, he⟩ := hv
    have h := (paired hk hu r).1
    rcases he with he | he
    · apply absent (u + 2 - 4) (by omega)
      rw [he.2]
      unfold site at hu
      exact behind hk r _ h (by omega) (by omega)
    · apply absent u (by omega)
      rw [he.1, (paired hk hu r).2.1]
  have he : exchange k (r + 1) (sw (r + 1)) (addr k (r + 1) j) = addr k (r + 1) j :=
    by simp [exchange, no]
  rw [he] at absent ⊢
  by_cases ha : j % 3 = 1
  · exact (absent j hj (by simp [addr, ha])).elim
  rw [show addr k (r + 1) j = z k (r + 1) j by simp [addr, ha]] at absent ⊢
  have idle' : ¬ ∃ v, edge k r (sw r) (z k (r + 1) j) v := by
    rintro ⟨v, u, hu, _, he'⟩
    have hp := paired hk hu r
    rcases he' with he' | he'
    · have := z_lt hk (r + 1) j; omega
    · exact absent _ hp.1 (hp.2.2.1.trans he'.2.symm)
  refine ⟨?_, rfl, by simp [exchange, idle']⟩
  by_cases hb : j % 3 = 2
  · exfalso
    apply absent (j + 1) (by omega)
    rw [addr, ite_eq_right (by omega : ¬ (j + 1) % 3 = 1)]
    apply z_match hk
    have hbase : base k (j + 1) + 1 = base k j := by
      unfold base
      rw [ite_eq_right (by omega : ¬ j + 1 = 0),
        ite_eq_right (by omega : ¬ (j + 1) % 3 = 2),
        ite_eq_right (by omega : ¬ j = 0), ite_eq_left hb]
      omega
    rw [hbase]
  by_cases hlarge : 6 ≤ j
  · exact (absent (j - 4) (by omega) (behind hk r j hj hlarge (by omega))).elim
  by_cases hz : j = 0
  · exact Or.inl hz
  have h3 : j = 3 := by omega
  refine Or.inr ⟨h3, ?_⟩
  by_contra h
  apply absent 0 (by omega)
  rw [addr, ite_eq_right (by decide : ¬ 0 % 3 = 1)]
  apply z_match hk
  rw [show base k 0 + 1 = mobile k by unfold base mobile; split_ifs <;> omega,
    show base k j = 0 by subst j; rfl]
  simp [Nat.ModEq]

end Row
end UndirectedThreshold
end
end
