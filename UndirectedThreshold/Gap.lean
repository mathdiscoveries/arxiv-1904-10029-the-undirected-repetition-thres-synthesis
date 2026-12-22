module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Long

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical

/-- Permitted predecessor gaps. The two exchange endpoints can also have
gap L + 2. The table uses actual distances to avoid signed offsets. -/
def gap (k j g : ℕ) : Prop :=
  g = (if j = 0 then (if k % 3 = 0 then k + 2 else if k % 3 = 1 then k + 3 else k + 1)
       else if j = 3 then (if k % 3 = 1 then k + 3 else k + 2)
       else if j % 3 = 0 then k + 3
       else if j % 3 = 1 then k - 1 else k - 2) ∨
  (g = k + 1 ∧ (site k j ∨ site k (j - 2)))

theorem gap_range {k j g : ℕ} (hk : 22 ≤ k) (h : gap k j g) :
    k - 2 ≤ g ∧ g ≤ k + 3 := by
  unfold gap at h
  split_ifs at h <;> omega

theorem base_lt {k : ℕ} (hk : 22 ≤ k) (j : ℕ) (hj : j < k - 1) :
    base k j < mobile k := by
  unfold base mobile
  split_ifs <;> omega

theorem base_eq {k : ℕ} (hk : 22 ≤ k) (r l j : ℕ)
    (hl : l < k - 1) (hj : j < k - 1) (he : z k r l = z k r j) :
    base k l = base k j := by
  have hb : base k l ≡ base k j [MOD mobile k] :=
    Nat.ModEq.add_right_cancel' (mobile k - r % mobile k) he
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (base_lt hk _ hl), Nat.mod_eq_of_lt (base_lt hk _ hj)] at hb

set_option maxHeartbeats 1500000 in
theorem same_row {k : ℕ} (hk : 22 ≤ k) (r l j : ℕ)
    (hlt : l < j) (hj : j < k - 1) (he : addr k r l = addr k r j) :
    l = 0 ∧ j = k - 2 ∧ j % 3 = 2 := by
  have hlz := z_lt hk r l
  have hjz := z_lt hk r j
  unfold addr at he
  split_ifs at he
  · omega
  · omega
  · omega
  have hb := base_eq hk r l j (by omega) hj he
  unfold base mobile at hb
  split_ifs at hb <;> omega

theorem previous_base {k : ℕ} (hk : 22 ≤ k) (r l j : ℕ)
    (hl : l < k - 1) (hj : j < k - 1) (he : z k r l = z k (r + 1) j) :
    base k l + 1 = base k j ∨ (base k l + 1 = mobile k ∧ base k j = 0) := by
  have hb : base k l + 1 ≡ base k j [MOD mobile k] := by
    have ha := (z_add hk r l).symm.add_right 1
    rw [he, Nat.add_assoc] at ha
    exact ha.trans (z_add hk (r + 1) j)
  have hlt := base_lt hk l hl
  unfold Nat.ModEq at hb
  rw [Nat.mod_eq_of_lt (base_lt hk _ hj)] at hb
  by_cases h : base k l + 1 = mobile k
  · rw [h, Nat.mod_self] at hb
    exact Or.inr ⟨h, hb.symm⟩
  · rw [Nat.mod_eq_of_lt (by omega : base k l + 1 < mobile k)] at hb
    exact Or.inl hb

set_option maxHeartbeats 2500000 in
theorem previous_gap {k : ℕ} (hk : 22 ≤ k) (r l j : ℕ) (sw : ℕ → Bool)
    (hl : l < k - 1) (hj : j < k - 1)
    (he : addr k r l = exchange k (r + 1) sw (addr k (r + 1) j))
    (last : ∀ t, l < t → t < k - 1 → addr k r l ≠ addr k r t) :
    gap k j (k - 1 + j - l) := by
  have hzl := z_lt hk r l
  have hzj := z_lt hk (r + 1) j
  have avoid : ¬ (l = 0 ∧ k % 3 = 1) := by
    rintro ⟨rfl, h⟩
    apply last (k - 2) (by omega) (by omega)
    have hb : base k 0 = base k (k - 2) := by
      unfold base mobile
      split_ifs <;> omega
    simp only [addr, z, hb, ite_eq_right (by omega : ¬ (k - 2) % 3 = 1),
      ite_eq_right (by decide : ¬ 0 % 3 = 1)]
  by_cases hs : ∃ v, edge k (r + 1) sw (addr k (r + 1) j) v
  · obtain ⟨v, hv⟩ := hs
    rw [exchanged hk hv] at he
    obtain ⟨u, hu, _, hd⟩ := hv
    have hub := (paired hk hu r).1
    have hzu := z_lt hk (r + 1) (u + 2)
    right
    unfold addr at hd he
    unfold site at hu ⊢
    rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · split at h₁ <;> [skip; omega]
      split at he <;> [omega; skip]
      have hb := previous_base hk r l (u + 2) hl hub (he.trans h₂)
      unfold base mobile at hb
      split_ifs at hb <;> omega
    · split at h₂ <;> [omega; skip]
      split at he <;> [skip; omega]
      have ea : addr k (r + 1) j = addr k (r + 1) (u + 2) := by
        unfold addr
        rw [ite_eq_right (by omega : ¬ j % 3 = 1),
          ite_eq_right (by omega : ¬ (u + 2) % 3 = 1), h₂]
      have eq : j = u + 2 := by
        rcases lt_trichotomy j (u + 2) with h | h | h
        · have := same_row hk _ _ _ h hub ea
          omega
        · exact h
        · have := same_row hk _ _ _ h hj ea.symm
          omega
      subst j
      have el : l = u := by omega
      subst l
      exact ⟨by omega, Or.inr (by simpa using hu)⟩
  rw [show exchange k (r + 1) sw (addr k (r + 1) j) = addr k (r + 1) j by
    simp [exchange, hs]] at he
  left
  unfold addr at he
  split_ifs at he
  · split_ifs <;> omega
  · omega
  · omega
  have hb := previous_base hk r l j hl hj he
  have nl : l % 3 ≠ 1 := by assumption
  have nj : j % 3 ≠ 1 := by assumption
  clear * - hk hl hj avoid hb nl nj
  unfold base mobile at hb
  rcases hb with hb | ⟨hb, hz⟩
  · split_ifs at hb ⊢ <;> omega
  · split_ifs at hb hz ⊢ <;> omega

end Row
end UndirectedThreshold
end
end
