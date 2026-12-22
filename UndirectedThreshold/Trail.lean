module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Masks

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

/-- A predecessor walk from column j, with distance m and b steps. -/
inductive Trail (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop (j : ℕ) : Trail k j 0 0
  | step {j g m b : ℕ} : gap k j g → Trail k (backCol k j g) m b →
      Trail k j (g + m) (b + 1)

theorem Trail.bounds {k j m b : ℕ} (w : Trail k j m b) (hk : 22 ≤ k) :
    (k - 2) * b ≤ m ∧ m ≤ (k - 2) * b + 5 * b := by
  induction w with
  | stop => simp
  | step h _ ih =>
    have := gap_range hk h
    rw [Nat.mul_succ]
    omega

theorem trail_of_match {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (n i : ℕ) (hi : i ≤ n) (he : printed hk sw i = printed hk sw n) :
    ∃ b, Trail k (n % (k - 1)) (n - i) b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hi with h | h
    · subst i
      exact ⟨0, by rw [Nat.sub_self]; exact .stop _⟩
    let P := fun d => 0 < d ∧ i + d ≤ n ∧ printed hk sw (n - d) = printed hk sw n
    have hex : ∃ d, P d := by
      refine ⟨n - i, by omega, by omega, ?_⟩
      rwa [show n - (n - i) = i by omega]
    let g := Nat.find hex
    obtain ⟨hg, hn, he'⟩ : P g := Nat.find_spec hex
    have hgap : gap k (n % (k - 1)) g := by
      have hprev := predecessor hk sw (n - g) n (by omega) he' (by
        intro t ht htn ht'
        have hm : g ≤ n - t := Nat.find_min' hex (show P (n - t) from
          ⟨by omega, by omega, by rw [show n - (n - t) = t by omega]; exact ht'⟩)
        omega)
      rwa [show n - (n - g) = g by omega] at hprev
    obtain ⟨b, hw⟩ := ih (n - g) (by omega) (by omega) (he.trans he'.symm)
    have hb : backCol k (n % (k - 1)) g = (n - g) % (k - 1) := by
      have := gap_range hk hgap
      unfold backCol
      rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod, ← Nat.add_sub_assoc (by omega),
        show n + 2 * (k - 1) - g = (n - g) + 2 * (k - 1) by omega, Nat.add_mul_mod_self_right]
    refine ⟨b + 1, ?_⟩
    rw [show n - i = g + (n - g - i) by omega]
    apply Trail.step hgap
    rwa [hb]

/-- For length n+1, the minimum test distance is n+1 in the direct
orientation and 1 in the reversed orientation. -/
def floorGap (e n : ℕ) := if e = 0 then n + 1 else 1

def Obstruction (k : ℕ) : Prop :=
  ∃ j n e d : ℕ, j < k - 1 ∧ n ≤ 10 ∧ (e = 0 ∨ e = 2) ∧ floorGap e n ≤ d ∧
    d + (n + 1) < (k - 2) * (n + 1) + floorGap e n ∧
    ∀ u ≤ n, ∃ b ≤ 11, Trail k ((j + u) % (k - 1)) (e * u + d) b

theorem obstruction_of_match {k : ℕ} (hk : 22 ≤ k) (sw : ℕ → ℕ → Bool)
    (i p a : ℕ) (ha : a ≤ 11) (harm : Arms (printed hk sw) i p a)
    (hp : p < (k - 2) * a) : Obstruction k := by
  obtain ⟨ha', hpa, hor⟩ := harm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha'.ne'
  change p < (k - 2) * (n + 1) at hp
  have trace (u l : ℕ) (hu : u ≤ n) (hl : l ≤ n)
      (he : printed hk sw (i + l) = printed hk sw (i + p + u)) :
      ∃ b ≤ 11, Trail k (((i+p) % (k-1) + u) % (k-1)) (i+p+u-(i+l)) b := by
    rw [Nat.mod_add_mod]
    obtain ⟨b, hw⟩ := trail_of_match hk sw _ _ (by omega) he
    refine ⟨b, ?_, hw⟩
    by_contra! hb
    have := (hw.bounds hk).1
    have := Nat.mul_le_mul_left (k - 2) (show n + 1 + 1 ≤ b by omega)
    rw [Nat.mul_succ (k - 2) (n + 1)] at this
    omega
  rcases hor with hd | hr
  · refine ⟨(i+p) % (k-1), n, 0, p, Nat.mod_lt _ (by omega), by omega, .inl rfl,
      hpa, by unfold floorGap; split <;> omega, ?_⟩
    intro u hu
    simpa [show i+p+u-(i+u) = p by omega] using trace u u hu hu (hd u (by omega))
  · refine ⟨(i+p) % (k-1), n, 2, p-n, Nat.mod_lt _ (by omega), by omega, .inr rfl,
      by unfold floorGap; split <;> omega, by unfold floorGap; split <;> omega, ?_⟩
    intro u hu
    have he := hr (n-u) (by omega)
    rw [show n + 1 - 1 - (n-u) = u by omega] at he
    rw [show 2 * u + (p-n) = i+p+u-(i+(n-u)) by omega]
    exact trace u (n-u) hu (by omega) he

end UndirectedThreshold.Row
end
end

