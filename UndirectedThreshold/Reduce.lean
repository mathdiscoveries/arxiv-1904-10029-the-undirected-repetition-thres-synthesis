module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Shrink

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

theorem trim_trail {k c j m b : ℕ} (hk : 121 ≤ k) (hc : 4 ≤ c) (hc' : c+17 ≤ k)
    (w : Trail k j m b) (hb : b ≤ 11) (hs : Safe k c j (4*b) b) :
    Trail (k-6) (trim c j) (m-6*b) b := by
  induction w with
  | stop => exact .stop _
  | @step j g m b hg hw ih =>
    have hg' := trim_gap hk hc hc' hs hg
    have bg := gap_range (by omega : 22 ≤ k) hg
    have hm := (hw.bounds (by omega)).1
    have hm' := Nat.mul_le_mul_right b (show 6 ≤ k-2 by omega)
    have hmove : Safe k c (backCol k j g) (4*b) b ∧
        trim c (backCol k j g) = backCol (k-6) (trim c j) (g-6) := by
      unfold backCol
      apply safe_move hk hc hc' hs <;> omega
    have hnext := ih (by omega) hmove.1
    rw [hmove.2] at hnext
    rw [show g+m-6*(b+1) = (g-6)+(m-6*b) by omega]
    exact .step hg' hnext

theorem same_steps {k j j' d b b' u e : ℕ} (hk : 121 ≤ k)
    (h : Trail k j d b) (h' : Trail k j' (e*u+d) b') (hb : b ≤ 11) (hb' : b' ≤ 11)
    (he : e = 0 ∨ e = 2) (hu : u ≤ 10) : b' = b := by
  have := h.bounds (by omega)
  have := h'.bounds (by omega)
  have : e*u ≤ 20 := by rcases he with rfl | rfl <;> omega
  rcases lt_trichotomy b' b with hlt | hbe | hgt
  · have := Nat.mul_le_mul_left (k-2) (show b'+1 ≤ b by omega)
    rw [Nat.mul_succ] at this
    omega
  · exact hbe
  · have := Nat.mul_le_mul_left (k-2) (show b+1 ≤ b' by omega)
    rw [Nat.mul_succ] at this
    omega

/-- Every matched distance decreases by six per predecessor step.
No gap needs to cross a deleted column. -/
theorem decrease {k : ℕ} (hk : 121 ≤ k) (h : Obstruction k) : Obstruction (k-6) := by
  obtain ⟨j, n, e, d, hj, hn, he, hd, hu, hw⟩ := h
  obtain ⟨c, hc, hc', hs⟩ := choose_cut hk hj
  obtain ⟨b, hb, w⟩ := hw 0 (by omega)
  rw [Nat.add_zero, Nat.mod_eq_of_lt hj, Nat.mul_zero, Nat.zero_add] at w
  obtain ⟨hmin, hmax⟩ := w.bounds (by omega)
  have hf : 1 ≤ floorGap e n ∧ floorGap e n ≤ 11 := by unfold floorGap; split <;> omega
  have bp : 0 < b := by by_contra! hz; rw [show b = 0 by omega, Nat.mul_zero] at hmax; omega
  have hmin' := Nat.mul_le_mul_right b (show 119 ≤ k-2 by omega)
  have hj' : trim c j < k-6-1 := by unfold Safe at hs; unfold trim; split <;> omega
  refine ⟨trim c j, n, e, d-6*b, hj', hn, he, by omega, ?_, ?_⟩
  · have mul (v : ℕ) : (k-2)*v = (k-6-2)*v + 6*v := by
      rw [← Nat.add_mul, show k-6-2+6 = k-2 by omega]
    rw [mul] at hu hmax
    by_cases hnb : n+1 ≤ b
    · omega
    have := Nat.mul_le_mul_left (k-6-2) (show b+1 ≤ n+1 by omega)
    rw [Nat.mul_succ] at this
    omega
  · intro u hnu
    obtain ⟨a, ha, wa⟩ := hw u hnu
    have ha' := same_steps hk w wa hb ha he (by omega)
    subst a
    obtain ⟨hs', hcol⟩ := safe_move (x := j+u+(k-1)) (y := trim c j+u+(k-6-1))
      (l' := 4*b) (r' := b) hk hc hc' hs (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.add_mod_right] at hs' hcol
    rw [Nat.add_mod_right] at hcol
    have wt := trim_trail hk hc hc' wa hb hs'
    rw [hcol, Nat.add_sub_assoc (by omega : 6*b ≤ d)] at wt
    exact ⟨b, hb, wt⟩

end UndirectedThreshold.Row
end
end

