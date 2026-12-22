module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Control
open Filter

/-- Every finite initial segment satisfies the binary avoidance rule. -/
def infinite (a d : ℕ) (w : ℕ → Bool) : Prop := ∀ n, Allowed a d n w

def extendible (a d b : ℕ) : Set (Fin b → Bool) :=
  {x | ∃ w, infinite a d w ∧ x = truncate w}

theorem truncation_iff {a d n : ℕ} {w : ℕ → Bool} :
    truncate w ∈ words a d n ↔ Allowed a d n w := by
  refine ⟨?_, fun h => ⟨w, h, rfl⟩⟩
  intro hx t ht i hi he
  apply mem_words.mp hx t ht i hi
  intro u hu
  rw [read_truncate _ (by omega), read_truncate _ (by omega)]
  exact he u hu

/-- Arbitrarily long admissible continuations give one infinite continuation. -/
theorem compact_extension {a d b : ℕ} {x : Fin b → Bool}
    (h : ∀ n : ℕ, ∃ w, Allowed a d n w ∧ x = truncate w) :
    x ∈ extendible a d b := by
  let _ : TopologicalSpace Bool := ⊥
  let _ : DiscreteTopology Bool := ⟨rfl⟩
  let C := fun n => {w : ℕ → Bool | Allowed a d n w ∧ x = truncate w}
  have closed (n : ℕ) : IsClosed (C n) := by
    have ht (j : ℕ) : Continuous (truncate (n := j)) :=
      continuous_pi fun i => continuous_apply i.val
    have he : C n = truncate ⁻¹' (words a d n) ∩ truncate ⁻¹' ({x} : Set (Fin b → Bool)) := by
      ext w
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        truncation_iff, Set.mem_singleton_iff, eq_comm]
    rw [he]
    exact ((Set.toFinite _).isClosed.preimage (ht n)).inter
      (isClosed_singleton.preimage (ht b))
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun i _ hi => ⟨hi.1.restrict (by omega), hi.2⟩) h (closed 0).isCompact closed
  have hall := Set.mem_iInter.mp hw
  exact ⟨w, fun n => (hall n).1, (hall 0).2⟩

theorem eventual_extension (a d b : ℕ) :
    ∃ n : ℕ, ∀ w, Allowed a d n w → truncate w ∈ extendible a d b := by
  have hx (x : Fin b → Bool) :
      ∀ᶠ n : ℕ in atTop, ∀ w, Allowed a d n w → x = truncate w →
        x ∈ extendible a d b := by
    by_cases he : x ∈ extendible a d b
    · exact Eventually.of_forall fun _ _ _ _ => he
    have h := mt (compact_extension (a := a) (d := d) (x := x)) he
    push Not at h
    obtain ⟨m, hm⟩ := h
    filter_upwards [eventually_ge_atTop m] with n hn
    intro w hw heq
    exact (hm w (hw.restrict hn) heq).elim
  obtain ⟨n, hn⟩ := (eventually_all.mpr hx).exists
  exact ⟨n, fun w hw => hn _ w hw rfl⟩

theorem Allowed.shift {a d b n : ℕ} {w : ℕ → Bool} (hw : Allowed a d (b + n) w) :
    Allowed a d n (fun i => w (b + i)) := by
  intro t ht i hi he
  apply hw t ht (b + i) (by omega)
  intro u hu
  simpa only [Nat.add_assoc] using he u hu

theorem split_bound (a d b : ℕ) :
    ∃ n : ℕ, N a d (b + n) ≤ (extendible a d b).ncard * N a d n := by
  obtain ⟨n, hn⟩ := eventual_extension a d b
  refine ⟨n, ?_⟩
  unfold N
  rw [← Set.ncard_prod]
  let split := fun x : Fin (b + n) → Bool =>
    ((fun i : Fin b => x (Fin.castAdd n i)), fun j : Fin n => x (Fin.natAdd b j))
  apply Set.ncard_le_ncard_of_injOn split
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨hn w (hw.restrict (by omega)), _, hw.shift, rfl⟩
  · intro x _ y _ he
    funext i
    by_cases hi : i.val < b
    · let j : Fin b := ⟨i.val, hi⟩
      have hij : Fin.castAdd n j = i := Fin.ext rfl
      rw [← hij]
      exact congrFun (congrArg Prod.fst he) j
    · let j : Fin n := ⟨i.val - b, by omega⟩
      have hij : Fin.natAdd b j = i := by
        apply Fin.ext
        change b + (i.val - b) = i.val
        omega
      rw [← hij]
      exact congrFun (congrArg Prod.snd he) j

/-- The finite step bound gives beta^b times N(n), so a single
sufficiently long suffix suffices and its count cancels. -/
theorem infinite_growth (m d b : ℕ) (hm : 1 ≤ m) (hd : 4 * m ≤ d) :
    beta m ^ b ≤ ((extendible (4 * m) d b).ncard : ℝ) := by
  obtain ⟨n, hn⟩ := split_bound (4 * m) d b
  have hb : 0 < beta m := lt_of_lt_of_le (by norm_num) (beta_lower hm)
  have hpos := lt_of_lt_of_le (pow_pos hb n) (finite_growth m d hm hd n)
  apply (mul_le_mul_iff_left₀ hpos).mp
  have hi := iterate_bound hb.le (f := fun j => (N (4 * m) d j : ℝ))
    (n := b + n) (fun j _ => step_bound m d hm hd j) n b (by omega)
  rw [Nat.add_comm n b] at hi
  exact hi.trans (by exact_mod_cast hn)
end Control

end UndirectedThreshold
end
end
