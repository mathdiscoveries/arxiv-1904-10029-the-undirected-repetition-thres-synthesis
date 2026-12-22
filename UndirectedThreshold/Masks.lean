module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import UndirectedThreshold.Predecessor

@[expose] public section
noncomputable section
namespace UndirectedThreshold.Row

def ordinary (k j : ℕ) : ℕ :=
  if j = 0 then (if k % 3 = 0 then k + 2 else if k % 3 = 1 then k + 3 else k + 1)
  else if j = 3 then (if k % 3 = 1 then k + 3 else k + 2)
  else if j % 3 = 0 then k + 3
  else if j % 3 = 1 then k - 1 else k - 2

def pair (k j : ℕ) : Bool :=
  (j % 6 == 4 && j + 2 ≤ 6 * ((k - 4) / 6)) ||
  ((j - 2) % 6 == 4 && j - 2 + 2 ≤ 6 * ((k - 4) / 6))

def backCol (k j g : ℕ) : ℕ := (j + 2 * (k - 1) - g) % (k - 1)

/-- Normalize the residue once so kernel evaluation shares repeated columns. -/
def atCol (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) j (f 0) (fun i => f (i + 1))

theorem atCol_eq (f : ℕ → ℕ) (j : ℕ) : atCol f j = f j := by cases j <;> rfl

/-- Bit m records a sum of at most t consecutive predecessor gaps. -/
def paths (k t : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ prev => atCol fun j =>
    let move := fun g => prev (backCol k j g) <<< g
    (1 ||| move (ordinary k j)) ||| (if pair k j then move (k + 1) else 0)) t

/-- Intersect distance sets after accounting for the direction of the match. -/
def overlap (k j e n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (paths k 11 j) (fun i acc =>
    acc &&& (paths k 11 ((j + (i + 1)) % (k - 1)) >>> (e * (i + 1)))) n

def emptyWindow (k j n : ℕ) : Bool :=
  let width := (k - 2) * (n + 1) - (n + 1)
  ((overlap k j 0 n >>> (n + 1)) % (1 <<< width) == 0) &&
  ((overlap k j 2 n >>> 1) % (1 <<< width) == 0)

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i) n

def clearRow (k : ℕ) : Bool :=
  allBelow (k - 1) fun j => allBelow 11 (emptyWindow k j)


end UndirectedThreshold.Row
end
end

