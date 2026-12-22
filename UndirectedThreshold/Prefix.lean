module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section
noncomputable section
namespace UndirectedThreshold

/-- Six boundary cases precede a uniform product estimate. -/
theorem density (k : ℕ) (hk : 22 ≤ k) :
    block k ≤ 63 * bits k ∧ (block k = 63 * bits k ↔ k = 22) := by
  by_cases h : k ≤ 27
  · interval_cases k <;> decide
  have hm : 2 ≤ sites k := by unfold sites; omega
  have hc : 15 ≤ mobile k := by unfold mobile; omega
  have hL : k - 1 ≤ 16 * sites k := by unfold sites; omega
  have hV : mobile k ≤ 3 * (mobile k - (mobile k + 5) / 6 - 7) := by
    omega
  have hsmall : block k ≤ 48 * bits k := by
    unfold block bits
    exact (Nat.mul_le_mul hV hL).trans_eq (by ring)
  have hb : 0 < block k := Nat.mul_pos (by omega) (by omega)
  omega

/-- The two defining avoidance conditions persist under every shift. -/
theorem suffix {k : ℕ} {w : ℕ → Fin k} (h : Good w) (n : ℕ) :
    Good (fun i => w (n + i)) := by
  constructor
  · intro i p a hmatch
    apply h.1 (n + i) p a
    simpa only [Arms, Direct, Reflected, Nat.add_assoc] using hmatch
  · intro i j hmatch
    apply h.2 (n + i) (n + j)
    simpa only [Reflected, Nat.add_assoc] using hmatch

/-- Split each extendible prefix, retaining the original infinite witness
for the left part and using its suffix for the right. -/
theorem submultiplicative (k n m : ℕ) :
    count k (n + m) ≤ count k n * count k m := by
  unfold count
  rw [← Set.ncard_prod]
  let split := fun x : Fin (n + m) → Fin k =>
    ((fun i : Fin n => x (Fin.castAdd m i)), fun j : Fin m => x (Fin.natAdd n j))
  apply Set.ncard_le_ncard_of_injOn split
  · rintro x ⟨w, hw, hx⟩
    exact ⟨⟨w, hw, fun i => hx (Fin.castAdd m i)⟩,
      ⟨fun i => w (n + i), suffix hw n, fun j => hx (Fin.natAdd n j)⟩⟩
  · intro x _ y _ h
    funext i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have he : Fin.castAdd m j = i := Fin.ext rfl
      rw [← he]
      exact congrFun (congrArg Prod.fst h) j
    · let j : Fin m := ⟨i.val - n, by omega⟩
      have he : Fin.natAdd n j = i := by
        apply Fin.ext
        change n + (i.val - n) = i.val
        omega
      rw [← he]
      exact congrFun (congrArg Prod.snd h) j

/-- Above the threshold the non-strict integer spacing implies strict
avoidance of every exponent at least r. -/
theorem above {k : ℕ} (hk : 4 ≤ k) {w : ℕ → Fin k} (hw : AtThreshold w)
    {r : ℝ} (hr : alpha k < r) (hr2 : r ≤ 2) : r ∈ avoidable k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) - 2 := by linarith
  have ha : alpha k = 1 + 1 / ((k : ℝ) - 2) := by
    unfold alpha
    field_simp
    ring
  rw [ha] at hr
  refine ⟨lt_trans (lt_add_of_pos_right 1 (by positivity)) hr, hr2, w, ?_⟩
  intro i p a h
  have hp : 0 < (p : ℝ) := by exact_mod_cast h.1.trans_le h.2.1
  have hs : ((k : ℝ) - 2) * a ≤ p := by
    have hc : ((k - 2 : ℕ) : ℝ) * a ≤ p := by exact_mod_cast hw i p a h
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hc
    exact hc
  apply lt_of_le_of_lt _ hr
  apply add_le_add_right
  rw [div_le_div_iff₀ hp hd, one_mul, mul_comm]
  exact hs

/-- The set contains every point of the interval just above alpha.
This argument does not assume that the infimum itself is avoidable. -/
theorem glb_of_word {k : ℕ} (hk : 4 ≤ k) {w : ℕ → Fin k} (hw : AtThreshold w)
    (lower : ∀ r ∈ avoidable k, alpha k ≤ r) :
    IsGLB (avoidable k) (alpha k) := by
  refine ⟨fun _ hr => lower _ hr, ?_⟩
  intro b hb
  by_contra! h
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : alpha k < 2 := by
    unfold alpha
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < k - 2)]
    linarith
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min h ha)
  exact (not_le_of_gt (lt_min_iff.mp hr').1)
    (hb (above hk hw hr (lt_min_iff.mp hr').2.le))

end UndirectedThreshold
end
end
