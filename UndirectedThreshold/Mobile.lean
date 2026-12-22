module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Windows

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Row

/-- The first complete mobile pair following the current three-column
group is printed in reverse order, as are the pairs that follow it. -/
def pairColumn (t : ℕ) : ℕ := 3 * (t / 2) + if t % 2 = 0 then 3 else 2

theorem pair_base (k t : ℕ) :
    pairColumn t % 3 ≠ 1 ∧ base k (pairColumn t) = t := by
  unfold pairColumn
  by_cases h : t % 2 = 0
  · rw [ite_eq_left h]
    have a : 3 * (t / 2) + 3 ≠ 0 := by omega
    have b : (3 * (t / 2) + 3) % 3 ≠ 2 := by omega
    rw [base, ite_eq_right a, ite_eq_right b]
    constructor <;> omega
  · rw [ite_eq_right h]
    have a : 3 * (t / 2) + 2 ≠ 0 := by omega
    have b : (3 * (t / 2) + 2) % 3 = 2 := by omega
    rw [base, ite_eq_right a, ite_eq_left b]
    constructor <;> omega

set_option maxHeartbeats 1600000 in
/-- In a twelve-letter window beginning in column h, each of the six
residues starting at 2 floor(h/3) has a representative. The column at
the seam is handled separately from complete reversed pairs. -/
theorem placement {k : ℕ} (hk : 22 ≤ k) (h v : ℕ) (hh : h < k - 1) (hv : v < 6) :
    ∃ e j : ℕ, j < k - 1 ∧ h ≤ e * (k - 1) + j ∧ e * (k - 1) + j < h + 12 ∧
      j % 3 ≠ 1 ∧ base k j ≡ 2 * (h / 3) + v + e [MOD mobile k] := by
  let t := 2 * (h / 3) + v
  by_cases hi : pairColumn t < k - 1
  · refine ⟨0, pairColumn t, hi, ?_, ?_, (pair_base k t).1, ?_⟩
    · rw [zero_mul]; unfold pairColumn t; split <;> omega
    · rw [zero_mul]; unfold pairColumn t; split <;> omega
    · rw [(pair_base k t).2, add_zero]
  by_cases hseam : t + 1 < mobile k
  · refine ⟨1, 0, by omega, by simpa using hh.le, ?_, by decide, ?_⟩
    · rw [one_mul]
      unfold pairColumn t at hi
      split at hi <;> omega
    · have he : base k 0 = t + 1 := by
        simp only [base, ↓reduceIte]
        unfold mobile at *
        unfold pairColumn t at hi
        unfold t at *
        split_ifs at * <;> omega
      rw [he]
  let y := t + 1 - mobile k
  have hy : pairColumn y ≤ 11 ∧ k - 1 + pairColumn y < h + 12 := by
    unfold mobile at hseam
    unfold pairColumn y t mobile
    split <;> omega
  refine ⟨1, pairColumn y, by omega, by rw [one_mul]; omega,
    by rw [one_mul]; exact hy.2, (pair_base k y).1, ?_⟩
  rw [(pair_base k y).2]
  change y ≡ t + 1 [MOD mobile k]
  have he : y + mobile k = t + 1 := Nat.sub_add_cancel (by omega)
  unfold Nat.ModEq
  rw [← he, Nat.add_mod_right]

theorem six_hit (c b : ℕ) (hc : 15 ≤ c) :
    ∃ v < 6, reserved c ((b + v) % c) := by
  let u := b % c
  have hu : u < c := Nat.mod_lt _ (by omega)
  let j := 6 * ((u + 4) / 6) + 1
  have go (w : ℕ) (h1 : u ≤ w) (h2 : w < u + 6) (h3 : w < c) (h4 : reserved c w) :
      ∃ v < 6, reserved c ((b + v) % c) := by
    refine ⟨w - u, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h1, Nat.mod_eq_of_lt h3]
    exact h4
  by_cases hj : j < c
  · exact go j (by unfold j; omega) (by unfold j; omega) hj
      (Or.inl (by unfold j; omega))
  by_cases hw : c + 1 < u + 6
  · refine ⟨c + 1 - u, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (show u ≤ c + 1 by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact Or.inl rfl
  unfold j at hj
  exact go (c - 2) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, rfl⟩)

/-- A fixed mobile register is encountered in every twelve positions. -/
theorem mobile_window {k : ℕ} (hk : 22 ≤ k) (i : ℕ) :
    ∃ u < 12, (i + u) % (k - 1) % 3 ≠ 1 ∧
      reserved (mobile k) (z k ((i + u) / (k - 1)) ((i + u) % (k - 1))) := by
  let L := k - 1
  let h := i % L
  let r := i / L
  let b := 2 * (h / 3) + (mobile k - r % mobile k)
  have hL : 0 < L := by unfold L; omega
  obtain ⟨v, hv, hres⟩ := six_hit (mobile k) b (by unfold mobile; omega)
  obtain ⟨e, j, hj, hlo, hhi, hj3, he⟩ := placement hk h v (Nat.mod_lt _ hL) hv
  let u := e * L + j - h
  have hi : r * L + h = i := Nat.div_add_mod' i L
  have heq : i + u = j + (r + e) * L := by
    rw [Nat.add_mul]
    change h ≤ e * L + j at hlo
    unfold u
    omega
  have hd : (i + u) / L = r + e := by
    rw [heq, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, zero_add]
  have hm : (i + u) % L = j := by
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine ⟨u, by unfold u L; omega, ?_⟩
  change (i + u) % L % 3 ≠ 1 ∧ reserved (mobile k) (z k ((i + u) / L) ((i + u) % L))
  rw [hm, hd]
  refine ⟨hj3, ?_⟩
  have hz : z k (r + e) j ≡ b + v [MOD mobile k] := by
    have hr := Nat.mod_lt r (by unfold mobile; omega : 0 < mobile k)
    have hbr : b + v + (r + e) ≡ 2 * (h / 3) + v + e [MOD mobile k] := by
      have hre : r ≡ r % mobile k [MOD mobile k] := (Nat.mod_modEq _ _).symm
      apply ((hre.add_right e).add_left (b + v)).trans
      rw [show b + v + (r % mobile k + e) = 2 * (h / 3) + v + e + mobile k by
        unfold b; omega]
      unfold Nat.ModEq
      rw [Nat.add_mod_right]
    exact Nat.ModEq.add_right_cancel' (r + e)
      (((z_add hk (r + e) j).trans he).trans hbr.symm)
  unfold Nat.ModEq at hz
  rw [Nat.mod_eq_of_lt (z_lt hk _ _)] at hz
  rwa [hz]

/-- Equality at the reserved position forces a whole number of mobile periods. -/
theorem anchor {k : ℕ} (hk : 22 ≤ k) (x : ℕ → Bool) (i : ℕ) :
    ∃ u < 12, ∀ d : ℕ, encode hk x (i + u) = encode hk x (i + u + d * (k - 1)) →
      mobile k ∣ d := by
  obtain ⟨u, hu, hj, hres⟩ := mobile_window hk i
  refine ⟨u, hu, ?_⟩
  intro d he
  let r := (i + u) / (k - 1)
  let j := (i + u) % (k - 1)
  have hval := congrArg Fin.val he
  simp only [encode, printed, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (show 0 < k - 1 by omega), addr, ite_eq_right hj] at hval
  have fixed := mobile_fixed hk (z_lt hk r j) hres x
  rw [fixed (r + 1), ← fixed (r + d + 1)] at hval
  have hz := distinct hk (swaps k x) (r + d + 1) hval
  have hd := shifted_residue hk r j d
  rw [← hz] at hd
  simpa using hd.symm.dvd'

end Row

end UndirectedThreshold
end
end
