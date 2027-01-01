# Undirected Threshold on at Least 22 Letters

For an alphabet of size **k ≥ 22**, how many length-n prefixes extend to
infinite words avoiding all undirected powers strictly above (k−1)/(k−2)?
Even if we also forbid every pair of reversed length-12 factors, the
number grows exponentially. Equal exponents at the threshold are allowed.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## What is proved

Lean checks 8 of 8 statements listed in `comparator.json` and exported by
`Solution.lean`. These comprise three theorems, three corollaries and two
supporting lemmas. Seven require no external mathematical input.
The eighth, `threshold`, takes a small-alphabet construction as an explicit
hypothesis. The namespace is `UndirectedThreshold`.

* `density` gives F/B ≥ 1/63 for k ≥ 22, with equality exactly at 22.
  Here m = ⌊(k−4)/6⌋−2, c = k−⌊k/3⌋, B = c(k−1), and F = m(c−⌈c/6⌉−7).
* `submultiplicative` bounds the prefix count at n+t by the product of
  the two shorter counts. We count distinct extendible prefixes once each.
* `growth` gives Pₖ(n) ≥ (2−2⁻ᵐ)^(nF/B) for every k ≥ 22 and n ≥ 1.
  `existence` gives an infinite word satisfying both avoidance conditions.
* `entropy` proves that log₂(Pₖ(n))/n has a limit for each k ≥ 22.
  Each limit is at least log₂(3/2)/63, and the lower limit as k grows
  is at least 5/36.
* `upper` proves avoidability for k ≥ 22 at every real exponent above
  (k−1)/(k−2) and at most 2. `lower` proves that every avoidable exponent
  is at least this ratio for k ≥ 4.
* `threshold` identifies the greatest lower bound for k ≥ 4. For
  4 ≤ k ≤ 21 it requires the existence of an infinite word avoiding
  exponents strictly above the ratio, as in Currie and Mol's construction.
  Neither growth nor the extra reversal condition is asserted in that range.

## Proof and trust boundary

The construction uses rows of k−1 letters. Binary choices exchange register
pairs, while fixed columns and two clocks constrain long matches. For short
matches, `Trail.lean` converts equal letters into walks along predecessor
gaps. `Rows.lean` checks 152,460 combinations of alphabet size, starting
column, arm length and orientation by kernel reduction. From walks for
k ≥ 121 that meet the necessary condition for a short violation,
`Reduce.lean` obtains such walks for k−6 by deleting six unused columns.
No external computation certificate is assumed.

To obtain the stated exponential growth bound `growth`, the binary control
stream obeys the avoidance rule `Control.Allowed` (`Binary.lean`,
`Finite.lean`) with parameters `a = 4m` and `d = 20F`: for every `t ≥ 1`, no
two equal factors of length `at` occur at displacement `dt`. Each rejected
one-bit extension at period `t` is fixed by its prefix of length `n − at`,
giving the finite step bound `N(a, d, j + 1) ≥ β(m) N(a, d, j)` with
`β(m) = 2 − 2⁻ᵐ`. In `Extensions.lean`, compactness (`compact_extension`)
turns arbitrarily long admissible continuations into infinite admissible
controls (`Control.extendible`), so for any prefix length `b` there is a
single sufficiently long suffix length `n` such that every admissible word of
length `b + n` has an infinitely extendible length-`b` prefix (`split_bound`:
`N(b + n) ≤ |extendible(b)| · N(n)`). Iterating the finite step bound gives
`β(m)^b N(n) ≤ N(b + n) ≤ |extendible(b)| · N(n)`, and cancelling `N(n) > 0`
yields `|extendible(b)| ≥ (2 − 2⁻ᵐ)^b` (`infinite_growth`). Note that Lean
obtains this infinitely extendible count by splitting at one sufficiently
long suffix and cancelling its count, whereas Lemma 9(2) of the companion
written proof uses repeated block splitting and a limit. Finally, in
`Readout.lean`, each length-`B` block consumes exactly `F` control bits at
fixed read positions (`tally`, `shifted_tally`), and at every read position
`j` the control bit is recovered directly from whether the printed letter
`w j` differs from the preceding stationary letter (`changed`,
`recover_prefix`). Distinct `nF`-bit prefixes of infinitely extendible
controls therefore produce distinct `nB`-letter prefixes of infinite
threshold words, giving `Pₖ(n) ≥ (2 − 2⁻ᵐ)^(nF/B)`.

The lower bound uses only one- and two-letter arms. In the absence of
a close single-letter repeat, k−1 consecutive symbols are distinct.
A return at distance k−1 either repeats a pair or forces a reversed pair.
Without such returns, two adjacent letters recur at distance k.

Build with `lake build` using Lean 4.35.0 and Mathlib v4.35.0, then run
`lake env lean UndirectedThreshold/Verify.lean`. The eight intentional
`sorry` placeholders in `Challenge.lean` specify the comparison targets.
The solution proofs contain no `sorry` or `native_decide`. The 152 explicit
axiom queries in `Verify.lean` cover the eight targets and 144 supporting
declarations. The permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. `Sanity.lean` tests the definitions and witnesses the
conditional threshold premises at 22, outside the small-alphabet range.

[Companion result](https://mathdiscoveries.org/results/arxiv-1904-10029-the-undirected-repetition-thres-synthesis) · Apache-2.0

## Prior Work and Antecedents

- **James D. Currie and Lucas Mol** (2019), *"The undirected repetition threshold"* (`https://doi.org/10.1007/978-3-030-28796-2_11`) (`arXiv:1904.10029v2`) — Source of the undirected repetition threshold conjecture and the `k ≥ 4` lower bound formalized in `lower` (`UndirectedThreshold/Lower.lean`) via one- and two-letter repetitions; the exponential growth, binary entropy, reversed length-12 avoidance, and `k ≥ 22` upper-bound results are original contributions of the companion preprint.
- **James D. Currie and Lucas Mol** (2021), *"The undirected repetition threshold and undirected pattern avoidance"* (`https://doi.org/10.1016/j.tcs.2021.03.010`) (`arXiv:2006.07474`) — `lower` formalizes the inequality URT(k) ≥ (k−1)/(k−2) for k ≥ 4 in Theorem 3, which restates Theorem 6 of the 2019 paper. The other part of that theorem, that the longest undirected (k−1)/(k−2)-free word has length k+3, is not formalized. Theorem 5, the construction for 4 ≤ k ≤ 21, is not proved in Lean. It enters the threshold theorem as an explicit hypothesis.
- Arseny M. Shur (2023), [publisher abstract of *Approaching Repetition Thresholds via Local Resampling and Entropy Compression*](https://doi.org/10.1007/978-3-031-33264-7_18). The abstract reports the alphabet bound d + O(1) for avoiding undirected powers of exponent 1 + 1/d.
- Arseny M. Shur (2024), [publisher abstract of *Non-Constructive Upper Bounds for Repetition Thresholds*](https://doi.org/10.1007/s00224-024-10187-7). The abstract describes reversible resampling and the d + O(1) bound.

Only the publisher abstracts of these two works by Shur were consulted. The full articles were unavailable. Their role is to place the problem in context. Neither is a premise of any formal statement.

### Ordinary threshold languages

- Arseny M. Shur and Irina A. Gorbunova, [*On the growth rates of complexity of threshold languages*](https://doi.org/10.1051/ita/2010012), RAIRO - Theoretical Informatics and Applications 44 (2010), 175–192. Regular upper approximations and preservation of the growth rate under two-sided extension. The limiting ordinary base near 1.242 is conjectured.
- Roman Kolpakov and Michaël Rao, [*On the number of Dejean words over alphabets of 5, 6, 7, 8, 9 and 10 letters*](https://doi.org/10.1016/j.tcs.2011.08.006), Theoretical Computer Science 412 (2011), 6507–6516. Weighted suffix counts and lower bounds on the ordinary exponential base for 5 through 10 letters, including 1.239287 at 10.
- James D. Currie, Lucas Mol and Narad Rampersad, [*The Number of Threshold Words on n Letters Grows Exponentially for Every n ≥ 27*](https://arxiv.org/abs/1911.05779v1), arXiv preprint (2019). Ordinary threshold growth from 27 letters, with distinct constructions for 27 through 32 and from 33 upwards. The latter loses a factor of four and the uniform expansion factor in the exponent.
- Mikhail Gruznov, [*Pure threshold words and Ochem's exponential growth conjecture*](https://arxiv.org/abs/2612.29453v1), arXiv preprint (2026). Four choices per input letter followed by Pansiot decoding. The preprint reports at least 2^(n/2500) pure ordinary words for even alphabet sizes 12 through 26. The external computation was not rerun.

These comparisons explain the different avoidance conditions. No result in the formalization uses these ordinary growth estimates.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
