module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-! The alphabet has exactly k letters. All indices start at zero. -/

@[expose] public section
noncomputable section
namespace UndirectedThreshold

/-- Equal length-a factors at starts i and j. -/
def Direct {k : ℕ} (w : ℕ → Fin k) (i j a : ℕ) : Prop :=
  ∀ u < a, w (i + u) = w (j + u)

/-- Reversed factors, allowing arbitrary starts, even coincident ones. -/
def Reflected {k : ℕ} (w : ℕ → Fin k) (i j a : ℕ) : Prop :=
  ∀ u < a, w (i + u) = w (j + (a - 1 - u))

/-- The outer arms have positive length and may touch but cannot overlap. -/
def Arms {k : ℕ} (w : ℕ → Fin k) (i p a : ℕ) : Prop :=
  0 < a ∧ a ≤ p ∧ (Direct w i (i + p) a ∨ Reflected w i (i + p) a)

/-- Avoid exponents strictly above 1 + 1/(k-2). Equality is permitted. -/
def AtThreshold {k : ℕ} (w : ℕ → Fin k) : Prop :=
  ∀ i p a, Arms w i p a → (k - 2) * a ≤ p

/-- Infinite threshold words with no reversed pair of length twelve anywhere. -/
def Good {k : ℕ} (w : ℕ → Fin k) : Prop :=
  AtThreshold w ∧ ∀ i j, ¬ Reflected w i j 12

/-- Distinct prefixes of infinite good words, with no multiplicity. -/
def prefixes (k n : ℕ) : Set (Fin n → Fin k) :=
  {x | ∃ w : ℕ → Fin k, Good w ∧ ∀ i : Fin n, x i = w i.val}

/-- Number of distinct extendible prefixes of length n. -/
def count (k n : ℕ) : ℕ := (prefixes k n).ncard

/-- Number of data sites in a row after allocating the two clocks. -/
def sites (k : ℕ) : ℕ := (k - 4) / 6 - 2

/-- Number of mobile registers. -/
def mobile (k : ℕ) : ℕ := k - k / 3

/-- Printed length of a block of c rows. -/
def block (k : ℕ) : ℕ := mobile k * (k - 1)

/-- Number of free binary decisions per block. -/
def bits (k : ℕ) : ℕ := sites k * (mobile k - (mobile k + 5) / 6 - 7)

/-- Growth base for the binary control language. -/
def beta (m : ℕ) : ℝ := 2 - (1 / 2 : ℝ) ^ m

/-- Binary entropy per letter at finite prefix length n. -/
def rate (k n : ℕ) : ℝ := Real.logb 2 (count k n) / n

/-- Real exponents r in (1,2] for which some infinite word avoids
every undirected power of exponent at least r. -/
def avoidable (k : ℕ) : Set ℝ :=
  {r | 1 < r ∧ r ≤ 2 ∧ ∃ w : ℕ → Fin k, ∀ i p a, Arms w i p a →
    1 + (a : ℝ) / p < r}

/-- The proposed threshold for k at least four. -/
def alpha (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) - 2)

/-! These are Palomar statement placeholders. Proofs belong in Solution. -/

/-- For k ≥ 22 the free-bit ratio is at least 1/63, with equality only at 22. -/
theorem density (k : ℕ) (hk : 22 ≤ k) :
    block k ≤ 63 * bits k ∧ (block k = 63 * bits k ↔ k = 22) := sorry

/-- Suffix closure bounds the number of extendible prefixes, including length zero. -/
theorem submultiplicative (k n m : ℕ) :
    count k (n + m) ≤ count k n * count k m := sorry

/-- For every k ≥ 22 and n ≥ 1, count length-n prefixes extendible to infinite good words. -/
theorem growth (k n : ℕ) (hk : 22 ≤ k) (hn : 1 ≤ n) :
    beta (sites k) ^ ((n : ℝ) * bits k / block k) ≤ (count k n : ℝ) := sorry

/-- For each k ≥ 22 one infinite word meets both avoidance conditions. -/
theorem existence (k : ℕ) (hk : 22 ≤ k) :
    ∃ w : ℕ → Fin k, Good w := sorry

/-- The limiting binary entropy exists for every k ≥ 22, is at least log₂(3/2)/63, and has lower limit at least 5/36 as k tends to infinity. -/
theorem entropy :
    ∃ h : ℕ → ℝ, (∀ k ≥ 22,
      Filter.Tendsto (rate k) Filter.atTop (nhds (h k)) ∧
      Real.logb 2 (3 / 2) / 63 ≤ h k) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, 5 / 36 - ε ≤ h k := sorry

/-- For k ≥ 22, every real r strictly above the threshold and at most two is avoidable. -/
theorem upper (k : ℕ) (hk : 22 ≤ k) (r : ℝ)
    (hr : alpha k < r) (hr2 : r ≤ 2) : r ∈ avoidable k := sorry

/-- For k ≥ 4 every avoidable real exponent is at least (k-1)/(k-2). -/
theorem lower (k : ℕ) (hk : 4 ≤ k) (r : ℝ) (hr : r ∈ avoidable k) :
    alpha k ≤ r := sorry

/-- For k ≥ 4 the threshold is the greatest lower bound. Only the
cited construction for 4 ≤ k ≤ 21 is supplied as a hypothesis. -/
theorem threshold (k : ℕ) (hk : 4 ≤ k)
    (small : k ≤ 21 → ∃ w : ℕ → Fin k, AtThreshold w) :
    IsGLB (avoidable k) (alpha k) := sorry

end UndirectedThreshold
end
end
