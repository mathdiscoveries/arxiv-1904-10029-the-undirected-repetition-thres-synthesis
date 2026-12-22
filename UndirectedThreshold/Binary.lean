module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace UndirectedThreshold
namespace Control

/-- Extend a finite word by zeros only for indexing. All comparisons
in the language below require the two factors to be in bounds. -/
def readBit {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

def truncate {n : ℕ} (b : ℕ → Bool) : Fin n → Bool := fun i => b i.val

theorem read_truncate {n i : ℕ} (b : ℕ → Bool) (hi : i < n) :
    readBit (truncate (n := n) b) i = b i := by
  simp [readBit, hi, truncate]

theorem truncate_read {n : ℕ} (x : Fin n → Bool) :
    truncate (n := n) (readBit x) = x := by
  funext i
  simp [truncate, readBit]

/-- The parameters a and d are respectively 4m and 20F.
The t-th forbidden pair has length at and displacement dt. -/
def Allowed (a d n : ℕ) (b : ℕ → Bool) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ i : ℕ, i + d * t + a * t ≤ n →
    ¬ ∀ u < a * t, b (i + u) = b (i + d * t + u)

def words (a d n : ℕ) : Set (Fin n → Bool) :=
  {x | ∃ b, Allowed a d n b ∧ x = truncate b}

def N (a d n : ℕ) : ℕ := (words a d n).ncard

theorem mem_words {a d n : ℕ} {x : Fin n → Bool} :
    x ∈ words a d n ↔ Allowed a d n (readBit x) := by
  constructor
  · rintro ⟨b, hb, rfl⟩ t ht i hi he
    apply hb t ht i hi
    intro u hu
    simpa only [read_truncate b (show i + u < n by omega),
      read_truncate b (show i + d * t + u < n by omega)] using he u hu
  · exact fun h => ⟨_, h, (truncate_read x).symm⟩

theorem Allowed.restrict {a d n m : ℕ} {b : ℕ → Bool}
    (h : Allowed a d n b) (hm : m ≤ n) : Allowed a d m b :=
  fun t ht i hi => h t ht i (hi.trans hm)

/-- Record only extensions with an admissible proper prefix and a
specified final pair. The period is fixed before counting. -/
def rejected (a d n t : ℕ) : Set (Fin n → Bool) :=
  {x | Allowed a d (n - 1) (readBit x) ∧ ∃ i, i + d * t + a * t = n ∧
    ∀ u < a * t, readBit x (i + u) = readBit x (i + d * t + u)}

theorem rejected_bound (a d n t : ℕ) (ha : 0 < a) (hd : a ≤ d) (ht : 1 ≤ t) :
    (rejected a d n t).ncard ≤ if a * t ≤ n then N a d (n - a * t) else 0 := by
  split
  · have hat : 0 < a * t := Nat.mul_pos ha ht
    have hdt := Nat.mul_le_mul_right t hd
    unfold N
    apply Set.ncard_le_ncard_of_injOn (fun x => truncate (readBit x))
    · intro x hx
      exact ⟨_, hx.1.restrict (by omega), rfl⟩
    · rintro x ⟨_, i, hi, hx⟩ y ⟨_, j, hj, hy⟩ h
      have hij : j = i := by omega
      subst j
      have pre (u : ℕ) (hu : u < n - a * t) : readBit x u = readBit y u :=
        congrFun h ⟨u, hu⟩
      funext z
      have hz : readBit x z.val = readBit y z.val := by
        by_cases hpre : z.val < n - a * t
        · exact pre _ hpre
        · let u := z.val - (i + d * t)
          have hu : u < a * t := by unfold u; omega
          have he : z.val = i + d * t + u := by unfold u; omega
          rw [he, ← hx u hu, ← hy u hu]
          exact pre _ (by omega)
      simpa [readBit] using hz
  · have hempty : rejected a d n t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_, i, hi, _⟩
      omega
    simp [hempty]

def charge (a d n T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, if a * (t + 1) ≤ n then N a d (n - a * (t + 1)) else 0

theorem cover (a d n T : ℕ) (ha : 0 < a) (hd : a ≤ d) :
    {x | ∃ t < T, x ∈ rejected a d n (t + 1)}.ncard ≤ charge a d n T := by
  induction T with
  | zero => simp [charge]
  | succ T ih =>
    let S := {x | ∃ t < T, x ∈ rejected a d n (t + 1)}
    have hs : {x | ∃ t < T + 1, x ∈ rejected a d n (t + 1)} ⊆
        S ∪ rejected a d n (T + 1) := by
      rintro x ⟨t, ht, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact Or.inl ⟨t, h, hx⟩
      · exact Or.inr hx
    unfold charge at *
    rw [Finset.sum_range_succ]
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ih (rejected_bound a d n (T + 1) ha hd (by omega))))

def extend {n : ℕ} (p : (Fin n → Bool) × Bool) : Fin (n + 1) → Bool :=
  fun i => if i.val < n then readBit p.1 i.val else p.2

theorem extend_injective {n : ℕ} : Function.Injective (extend (n := n)) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa [extend, readBit, i.isLt] using congrFun h ⟨i.val, by omega⟩
  · simpa [extend] using congrFun h ⟨n, by omega⟩

theorem recurrence (a d n : ℕ) (ha : 0 < a) (hd : a ≤ d) :
    2 * N a d n ≤ N a d (n + 1) + charge a d (n + 1) (n + 1) := by
  let bad := {x | ∃ t < n + 1, x ∈ rejected a d (n + 1) (t + 1)}
  have hmap : ∀ p ∈ words a d n ×ˢ (Set.univ : Set Bool),
      extend p ∈ words a d (n + 1) ∪ bad := by
    intro p hp
    have hw := mem_words.mp hp.1
    have he (i : ℕ) (hi : i < n) : readBit (extend p) i = readBit p.1 i := by
      simp [readBit, extend, hi, show i < n + 1 by omega]
    have hpre : Allowed a d n (readBit (extend p)) := by
      intro t ht i hi heq
      apply hw t ht i hi
      intro u hu
      rw [← he (i + u) (by omega), ← he (i + d * t + u) (by omega)]
      exact heq u hu
    by_cases h : Allowed a d (n + 1) (readBit (extend p))
    · exact Or.inl (mem_words.mpr h)
    right
    unfold Allowed at h
    push Not at h
    obtain ⟨t, ht, i, hi, hmatch⟩ := h
    have hlast : i + d * t + a * t = n + 1 := by
      by_contra hne
      exact hpre t ht i (by omega) hmatch
    have hlength : t ≤ a * t := Nat.le_mul_of_pos_left t ha
    obtain _ | t := t
    · omega
    exact ⟨t, by omega, by simpa using hpre, i, hlast, hmatch⟩
  have h := Set.ncard_le_ncard_of_injOn extend hmap extend_injective.injOn
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.mul_comm] at h
  exact h.trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (cover a d (n + 1) (n + 1) ha hd) _))

end Control

end UndirectedThreshold
end
end
