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

end UndirectedThreshold
end
end
