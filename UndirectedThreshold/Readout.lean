module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Clocks
public import UndirectedThreshold.Transfer

@[expose] public section
noncomputable section
namespace UndirectedThreshold

/-- Number of bits consumed strictly before position n. -/
def tally (reads : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally reads n + if reads n then 1 else 0

theorem select_read (reads : ℕ → Bool) (i n q : ℕ)
    (lo : tally reads i ≤ q) (hi : q < tally reads n) :
    ∃ j, i ≤ j ∧ j < n ∧ reads j = true ∧ tally reads j = q := by
  induction n with
  | zero => simp [tally] at hi
  | succ n ih =>
    by_cases h : q < tally reads n
    · obtain ⟨j, hj, hn, hr, hq⟩ := ih h
      exact ⟨j, hj, by omega, hr, hq⟩
    have hni : i ≤ n := by
      by_contra! hn
      have hmono : Monotone (tally reads) :=
        monotone_nat_of_le_succ fun j => by rw [tally]; omega
      exact (not_lt_of_ge ((hmono hn).trans lo)) hi
    rw [tally] at hi
    split at hi
    · exact ⟨n, hni, by omega, by assumption, by omega⟩
    · omega

theorem shifted_tally {reads : ℕ → Bool} {B F : ℕ}
    (period : ∀ i, tally reads (i + B) = tally reads i + F)
    (i d : ℕ) : tally reads (i + d * B) = tally reads i + d * F := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, period, ih, Nat.succ_mul, Nat.add_assoc]

/-- Compare the current stationary letter to the previous one, taking
the initial letter from the register table when there is no prior row. -/
def changed {k : ℕ} (init : ℕ → Fin k) (w : ℕ → Fin k) (j : ℕ) : Bool :=
  decide (w j ≠ if j < k - 1 then init j else w (j - (k - 1)))

theorem recover_prefix {k : ℕ} (reads : ℕ → Bool) (init : ℕ → Fin k)
    (f : (ℕ → Bool) → ℕ → Fin k)
    (period : ∀ i, tally reads (i + block k) = tally reads i + bits k)
    (recover : ∀ x j, reads j = true → x (tally reads j) = changed init (f x) j)
    (n : ℕ) (x y : ℕ → Bool) (h : ∀ i < n * block k, f x i = f y i) :
    ∀ q < n * bits k, x q = y q := by
  intro q hq
  have ht : tally reads (n * block k) = n * bits k := by
    simpa [tally] using shifted_tally period 0 n
  obtain ⟨j, _, hj, hr, he⟩ := select_read reads 0 (n * block k) q
    (by simp [tally]) (by omega)
  rw [← he, recover x j hr, recover y j hr]
  unfold changed
  rw [h j hj, h (j - (k - 1)) (by omega)]

/-- No equal arm with displacement 20tB can violate the threshold:
the read positions after the first width would copy a forbidden pair. -/
theorem exclude_long {k : ℕ} (hk : 22 ≤ k) (reads : ℕ → Bool) (init : ℕ → Fin k)
    (x : ℕ → Bool) (w : ℕ → Fin k)
    (hx : Control.infinite (4 * sites k) (20 * bits k) x)
    (period : ∀ i, tally reads (i + block k) = tally reads i + bits k)
    (dense : ∀ j t, 1 ≤ t →
      tally reads j + 4 * sites k * t ≤ tally reads (j + 12 * t * (k - 1)))
    (recover : ∀ j, reads j = true → x (tally reads j) = changed init w j)
    (i t a : ℕ) (ht : 1 ≤ t) (he : Direct w i (i + 20 * t * block k) a) :
    (k - 2) * a ≤ 20 * t * block k := by
  by_contra! hv
  have hlen := data_window hk ht hv
  let start := i + (k - 1)
  let stop := start + 12 * t * (k - 1)
  let p := 20 * t * block k
  have eq (j : ℕ) (hl : i ≤ j) (hr : j < i + a) : w j = w (j + p) := by
    have h := he (j - i) (by omega)
    rwa [show i + (j - i) = j by omega, show i + 20 * t * block k + (j - i) = j + p by
      unfold p; omega] at h
  let q := tally reads start
  apply hx (q + 20 * bits k * t + 4 * sites k * t) t ht q le_rfl
  intro u hu
  have hh : q + u < tally reads stop :=
    lt_of_lt_of_le (Nat.add_lt_add_left hu q) (dense start t ht)
  obtain ⟨j, hj, hj', hr, hq⟩ := select_read reads start stop (q + u) (by unfold q; omega) hh
  have hshift (z : ℕ) : tally reads (z + p) = tally reads z + 20 * bits k * t := by
    unfold p
    rw [shifted_tally period, Nat.mul_right_comm 20 t]
  have hr' : reads (j + p) = true := by
    have h := hshift (j + 1)
    rw [Nat.add_right_comm j 1, tally, hshift, tally, hr] at h
    by_contra! h'
    simp [h'] at h
  have hjlo : i + (k - 1) ≤ j := hj
  have hjhi : j < i + a := by unfold stop start at hj'; omega
  have heq : changed init w j = changed init w (j + p) := by
    unfold changed
    rw [ite_eq_right (by omega : ¬ j < k - 1),
      ite_eq_right (by omega : ¬ j + p < k - 1),
      eq j (by omega) hjhi, eq (j - (k - 1)) (by omega) (by omega),
      show j - (k - 1) + p = j + p - (k - 1) by omega]
  rw [show q + 20 * bits k * t + u = tally reads (j + p) by
    rw [hshift, hq]; omega, ← hq, recover j hr, recover (j + p) hr']
  exact heq

end UndirectedThreshold
end
end
