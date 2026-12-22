module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Registers

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row
open Classical

/-- Fixed mobile registers have gaps at most six, including the wrap. -/
def reserved (c v : ℕ) : Prop := v % 6 = 1 ∨ (c % 6 = 1 ∧ v = c - 2)

def four (v : ℕ) : Prop := v = 2 ∨ v = 4 ∨ v = 5
def five (v : ℕ) : Prop := v = 8 ∨ v = 10 ∨ v = 11 ∨ v = 14

def free (k v : ℕ) : Prop := ¬ reserved (mobile k) v ∧ ¬ four v ∧ ¬ five v

def data (k r j : ℕ) : Prop :=
  site k j ∧ j ≠ 4 ∧ j ≠ clockFive k ∧ free k (z k r (j + 2))

def reads (k i : ℕ) : Bool :=
  decide (data k (i / (k - 1)) (i % (k - 1)))

def swaps (k : ℕ) (x : ℕ → Bool) (r j : ℕ) : Bool :=
  if j = 4 then decide (four (z k r (j + 2)))
  else if j = clockFive k then decide (five (z k r (j + 2)))
  else if data k r j then x (tally (reads k) (r * (k - 1) + j)) else false

def encode {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool) : ℕ → Fin k :=
  printed hk (swaps k x)

def initial {k : ℕ} (hk : 22 ≤ k) (j : ℕ) : Fin k :=
  ⟨addr k 0 (j % (k - 1)), addr_lt hk _ _ (Nat.mod_lt _ (by omega))⟩

theorem idle {k j r : ℕ} (hk : 22 ≤ k) (hj : site k j)
    (sw : ℕ → Bool) (hs : sw j = false) :
    exchange k r sw (mobile k + j / 3) = mobile k + j / 3 := by
  have none : ¬ ∃ v, edge k r sw (mobile k + j / 3) v := by
    rintro ⟨v, l, hl, hsw, he⟩
    have := z_lt hk r (l + 2)
    have heq : l = j := by unfold site at hj hl; omega
    subst l
    simp [hs] at hsw
  simp [exchange, none]

/-- At a data site the stationary address changes content exactly on a swap. -/
theorem swap_test {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (r j : ℕ)
    (hj : site k j) :
    sw r j = decide (state k sw (r + 1) (mobile k + j / 3) ≠
      state k sw r (mobile k + j / 3)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [state]
  cases h : sw r j
  · simp [idle (r := r) hk hj _ h]
  · have he : edge k r (sw r) (mobile k + j / 3) (z k r (j + 2)) :=
      ⟨j, hj, h, Or.inl ⟨rfl, rfl⟩⟩
    rw [exchanged hk he]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    intro heq
    have := distinct hk sw r heq
    have := z_lt hk r (j + 2)
    omega

/-- The previous stationary content is visible one row earlier.
For the first row it is given by the initial address. -/
theorem previous {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool) (i : ℕ)
    (hj : site k (i % (k - 1))) :
    (if i < k - 1 then initial hk i else printed hk sw (i - (k - 1))).val =
      state k sw (i / (k - 1)) (mobile k + (i % (k - 1)) / 3) := by
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h]
    exact (paired hk hj 0).2.1
  · rename_i h
    have hp : 0 < k - 1 := by omega
    have hdiv : (i - (k - 1)) / (k - 1) + 1 = i / (k - 1) := by
      conv => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt h)]
      exact (Nat.add_div_right _ hp).symm
    have hmod : (i - (k - 1)) % (k - 1) = i % (k - 1) := by
      conv => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt h)]
      exact (Nat.add_mod_right _ _).symm
    simp only [printed, hdiv, hmod, (paired hk hj _).2.1]

theorem recovery {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool) (i : ℕ)
    (hi : reads k i = true) :
    x (tally (reads k) i) = changed (initial hk) (encode hk x) i := by
  have h : data k (i / (k - 1)) (i % (k - 1)) := of_decide_eq_true hi
  have hs : swaps k x (i / (k - 1)) (i % (k - 1)) = x (tally (reads k) i) := by
    simp only [swaps, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_left h,
      Nat.div_add_mod']
  rw [← hs, swap_test hk (swaps k x) (i / (k - 1)) _ h.1]
  unfold changed encode
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Ne, Ne, ← Fin.val_inj, previous hk _ _ h.1]
  simp only [printed, (paired hk h.1 _).2.1]

theorem mobile_fixed {k v : ℕ} (hk : 22 ≤ k) (hv : v < mobile k)
    (h : reserved (mobile k) v) (x : ℕ → Bool) (r : ℕ) :
    state k (swaps k x) r v = v := by
  apply stays hk
  rintro r u ⟨j, _, hs, he⟩
  have heq : z k r (j + 2) = v := by omega
  have hc : 15 ≤ mobile k := by unfold mobile; omega
  have h4 : ¬ four v := by unfold reserved at h; unfold four; omega
  have h5 : ¬ five v := by unfold reserved at h; unfold five; omega
  have hn : ¬ data k r j := fun hd => hd.2.2.2.1 (heq.symm ▸ h)
  simp [swaps, hn, heq, h4, h5] at hs

end Row

end UndirectedThreshold
end
end
