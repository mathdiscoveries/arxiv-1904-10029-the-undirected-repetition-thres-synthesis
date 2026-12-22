module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Combine
import Mathlib.Tactic.SplitIfs

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical

/-- Exchange sites are indexed by the stationary column. -/
def site (k j : ℕ) : Prop := j % 6 = 4 ∧ j + 2 ≤ 6 * ((k - 4) / 6)

/-- Shifted mobile index before subtracting the row number modulo c. -/
def base (k j : ℕ) : ℕ :=
  if j = 0 then mobile k - (if k % 3 = 1 then 2 else 1)
  else if j % 3 = 2 then 2 * (j / 3) + 1 else 2 * (j / 3) - 2

def z (k r j : ℕ) : ℕ :=
  (base k j + (mobile k - r % mobile k)) % mobile k

/-- Register addresses 0 through c-1 move. The remaining q are stationary. -/
def addr (k r j : ℕ) : ℕ :=
  if j % 3 = 1 then mobile k + j / 3 else z k r j

theorem z_lt {k : ℕ} (hk : 22 ≤ k) (r j : ℕ) : z k r j < mobile k :=
  Nat.mod_lt _ (by unfold mobile; omega)

theorem addr_lt {k : ℕ} (hk : 22 ≤ k) (r j : ℕ) (hj : j < k - 1) : addr k r j < k := by
  have := z_lt hk r j
  unfold addr
  split <;> unfold mobile at * <;> omega

theorem paired {k j : ℕ} (hk : 22 ≤ k) (hj : site k j) (r : ℕ) :
    j + 2 < k - 1 ∧ addr k r j = mobile k + j / 3 ∧
    addr k r (j + 2) = z k r (j + 2) ∧ base k (j + 2) < mobile k := by
  unfold site at hj
  unfold addr base mobile
  split_ifs <;> omega

theorem unique_partner {k j l : ℕ} (hk : 22 ≤ k) (hj : site k j) (hl : site k l)
    (r : ℕ) (he : z k r (j + 2) = z k r (l + 2)) : j = l := by
  have h : base k (j + 2) ≡ base k (l + 2) [MOD mobile k] :=
    Nat.ModEq.add_right_cancel' (mobile k - r % mobile k) he
  have hj' := (paired hk hj r).2.2.2
  have hl' := (paired hk hl r).2.2.2
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hl'] at h
  have form (u : ℕ) (hu : site k u) : base k (u + 2) = 4 * (u / 6) + 2 := by
    unfold site at hu
    rw [base, ite_eq_right (by omega : ¬ u + 2 = 0),
      ite_eq_right (by omega : ¬ (u + 2) % 3 = 2)]
    omega
  rw [form j hj, form l hl] at h
  unfold site at hj hl
  omega

/-- Each chosen exchange gives the two orientations of one edge. -/
def edge (k r : ℕ) (sw : ℕ → Bool) (u v : ℕ) : Prop :=
  ∃ j, site k j ∧ sw j = true ∧
    ((u = mobile k + j / 3 ∧ v = z k r (j + 2)) ∨
     (v = mobile k + j / 3 ∧ u = z k r (j + 2)))

theorem edge.symm {k r u v : ℕ} {sw : ℕ → Bool} (h : edge k r sw u v) :
    edge k r sw v u := by
  obtain ⟨j, hj, hs, he⟩ := h
  exact ⟨j, hj, hs, he.symm⟩

theorem edge.unique {k r u v y : ℕ} {sw : ℕ → Bool} (hk : 22 ≤ k)
    (h : edge k r sw u v) (h' : edge k r sw u y) : v = y := by
  obtain ⟨j, hj, _, h⟩ := h
  obtain ⟨l, hl, _, h'⟩ := h'
  have hj' := z_lt hk r (j + 2)
  have hl' := z_lt hk r (l + 2)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have : j = l := by unfold site at hj hl; omega
    subst l
    exact h2.trans h4.symm
  · omega
  · omega
  · have := unique_partner hk hj hl r (h2.symm.trans h4)
    omega

def exchange (k r : ℕ) (sw : ℕ → Bool) (u : ℕ) : ℕ :=
  if h : ∃ v, edge k r sw u v then Classical.choose h else u

theorem exchanged {k r u v : ℕ} {sw : ℕ → Bool} (hk : 22 ≤ k)
    (h : edge k r sw u v) : exchange k r sw u = v := by
  unfold exchange
  split
  · exact edge.unique hk (Classical.choose_spec ‹∃ y, edge k r sw u y›) h
  · exfalso
    exact (show ¬ ∃ y, edge k r sw u y by assumption) ⟨v, h⟩

theorem exchange_twice {k : ℕ} (hk : 22 ≤ k) (r : ℕ) (sw : ℕ → Bool) :
    Function.Involutive (exchange k r sw) := by
  intro u
  by_cases h : ∃ v, edge k r sw u v
  · obtain ⟨v, hv⟩ := h
    rw [exchanged hk hv, exchanged hk hv.symm]
  · have he : exchange k r sw u = u := by simp [exchange, h]
    rw [he, he]

theorem exchange_lt {k : ℕ} (hk : 22 ≤ k) (r : ℕ) (sw : ℕ → Bool)
    (u : ℕ) (hu : u < k) : exchange k r sw u < k := by
  by_cases h : ∃ v, edge k r sw u v
  · obtain ⟨v, hv⟩ := h
    rw [exchanged hk hv]
    obtain ⟨j, hj, _, he⟩ := hv
    have := z_lt hk r (j + 2)
    unfold site at hj
    unfold mobile at *
    omega
  · simpa [exchange, h]

/-- State after exactly r completed rows. Each simultaneous exchange
acts on addresses before looking up the previous contents. -/
def state (k : ℕ) (sw : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0 => id
  | r + 1 => fun u => state k sw r (exchange k r (sw r) u)

theorem distinct {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (r : ℕ) :
    Function.Injective (state k sw r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih => exact ih.comp (exchange_twice hk r (sw r)).injective

theorem state_lt {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (r u : ℕ)
    (hu : u < k) : state k sw r u < k := by
  induction r generalizing u with
  | zero => exact hu
  | succ r ih => exact ih _ (exchange_lt hk r (sw r) u hu)

def printed {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (i : ℕ) : Fin k :=
  ⟨state k sw (i / (k - 1) + 1) (addr k (i / (k - 1)) (i % (k - 1))),
    state_lt hk sw _ _ (addr_lt hk _ _ (Nat.mod_lt _ (by omega)))⟩

theorem stays {k : ℕ} (_hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (u : ℕ)
    (h : ∀ r v, ¬ edge k r (sw r) u v) (r : ℕ) : state k sw r u = u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hn : ¬ ∃ v, edge k r (sw r) u v := by simpa using h r
    simp [state, exchange, hn, ih]

theorem fixed {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (i j : ℕ)
    (hi : stationary k (i % (k - 1))) (he : printed hk sw i = printed hk sw j) :
    i ≡ j [MOD k - 1] := by
  let c := i % (k - 1)
  have hc : c % 3 = 1 := hi.1
  have hfix (r : ℕ) : state k sw r (mobile k + c / 3) = mobile k + c / 3 := by
    apply stays hk
    rintro r v ⟨l, hl, _, h⟩
    have := z_lt hk r (l + 2)
    change stationary k c at hi
    unfold stationary at hi
    unfold site at hl
    omega
  have hh := congrArg Fin.val he
  change state k sw _ (addr k _ c) = state k sw _ (addr k _ (j % (k - 1))) at hh
  rw [show addr k (i / (k - 1)) c = mobile k + c / 3 by simp [addr, hc],
    hfix, ← hfix (j / (k - 1) + 1)] at hh
  have ha := distinct hk sw _ hh
  have := z_lt hk (j / (k - 1)) (j % (k - 1))
  change c = j % (k - 1)
  unfold addr at ha
  split at ha <;> omega

theorem reversal_free {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (i j a : ℕ)
    (ha : 12 ≤ a) : ¬ Reflected (printed hk sw) i j a :=
  no_reflection hk _ (fixed hk sw) i j a ha
end Row

end UndirectedThreshold
end
end
