# The Last Exception for Two-Colour Rado Numbers (`x + y + c = kz`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490761.svg)](https://doi.org/10.5281/zenodo.24490761)

Pure core Lean 4 (`v4.35.0`, **zero Mathlib imports (core prelude only)**; `Solution.lean` and the `RadoNu` library: `0 sorry`, `0 native_decide`; the `RadoNu` library audited in `RadoNu/Verify.lean`: standard axioms only; `Challenge.lean` holds `sorry` placeholders by design) formalization proving both halves of the exact last-exception formula for the 2-colour Rado number $R(c, k)$ of $x + y + c = kz$ for every integer $k \ge 3$:

$$c^*(k) = \begin{cases} \dfrac{k(k^2 + k - 4)}{2} & (k \text{ odd}), \\[6pt] \dfrac{k(k^2 - 2)}{2} & (k \text{ even}), \end{cases}$$

so that $R(c, k) = \mathrm{LB}(c, k)$ for every valid $c > c^*(k)$ (where valid means $k$ odd or $c$ even), while $[1, \mathrm{LB}(c^*(k), k)]$ admits a 2-colouring with no monochromatic solution (`not_forced_cstar`). Adding one point forces a solution, giving $R(c^*(k),k)=\mathrm{LB}(c^*(k),k)+1$ (`boundary_value`). In `nu_iff`, the property "$R(c, k) = \mathrm{LB}(c, k)$ for all valid $c \ge v$" holds for all natural-number cutoffs $v > c^*(k)$ (so the least integer cutoff is $c^*(k) + 1$), while restricting to valid cutoffs (`Valid (ν(k)) k`, i.e., even when $k$ is even) gives the least valid cutoff $\nu(k) = c^*(k) + 1$ for odd $k$ and $c^*(k) + 2$ for even $k$, namely $13, 30, 66, 104, 183, 250, 388, 492, \dots$ for $k = 3, \dots, 10$, settling the conjecture $\nu(5) = 66$ of Kim, Song, and Hwang (2023).

## Prior Work and Antecedents

- **Bernie Martinelli and Daniel Schaal**, *"On Generalized Schur Numbers for x_1 + x_2 + c = kx_3"* (Ars Combinatoria 85 (2007), 33-42) — Formalizes Lemma 2 (p. 36), which establishes the general lower bound LB(c, k) = ceil((2 ceil((c + 2)/k) + c)/k) for all positive integers c and k via a two-block colouring (lower_col / lower in RadoNu/RadoNu.lean). Note that Lemma 3 (p. 37) treats negative c; the boundary colouring at c*(k) formalized in not_forced_cstar is separate.
- **Byeong Moon Kim, Byung Chul Song, and Woonjae Hwang**, *"Two-color Rado number of x + y + c = kz for large c"* (`https://doi.org/10.1016/j.disc.2023.113597`) — Establishes R(c, k) = LB(c, k) above an asymptotic threshold (Theorem 1: every k >= 5 and every valid c >= 2k^3 + 2k^2 - k) and poses determining the exact threshold nu(k), including the conjecture nu(5) = 66. Their Remark quotes nu(2) = 1 under the unrestricted positive-integer cutoff convention and nu(4) = 30 = c*(4) + 2 under the least valid cutoff convention (vs. unrestricted integer cutoff 29 in `nu_iff`); both conventions give 66 for odd k = 5. Theorem 1 is a case of rado_eq_LB, proved here independently: the companion paper's reflection proof does not use it. nu_5_eq_66 settles the conjecture.
- **S. Jones and D. Schaal**, *"Two-color Rado numbers for x + y + c = kz"* (`https://doi.org/10.1016/j.disc.2004.06.022`).
- **A. Kézdy, H. Snevily, and S. White**, *"Generalized Schur numbers for x_1 + x_2 + c = 3x_3"* (Electronic Journal of Combinatorics 16 (2009), 1-13) — Determines the k = 3 case nu(3) = 13, which is the k = 3 entry of nu_small_values and the k = 3 case of rado_eq_LB, proved here independently. Their Section 3 gives R(-b, 3) = n1(3, b) for b >= 4, the k = 3 equality obtained from reflected_forcing_large and the published lower bound.
- **S. Guo**, *"Two-color Rado number for x + y + c = 4z"* (Ars Combinatoria 94 (2010), 257-264) — Shows R(c, 4) = LB(c, 4) for even c >= 34 (full text read from original journal scans: Theorem 2, p. 258; Zbl 1240.05300). This is the k = 4, c >= 34 case of rado_eq_LB, and with the Kim-Song-Hwang (2023) Remark it gives the least valid cutoff nu(4) = 30 (the k = 4 case of nu_least_valid; the unrestricted integer cutoff in nu_iff is c*(4) + 1 = 29); both are proved here independently (the reflection proof does not use Guo's argument).
- **Byeong Moon Kim, Woonjae Hwang, and Byung Chul Song**, *"Two-color Rado number of x + y + c = kz for odd c and k with k >= c + 6"* (`https://doi.org/10.1016/j.disc.2021.112750`, Discrete Mathematics 345 (2022), 112750) — background result treating the complementary regime of positive odd parameters with k >= c + 6 (publisher abstract and bibliographic record only).
- **B. M. Kim, B. C. Song and W. Hwang**, *"Two and Three-color Rado numbers for x_1+...+x_n=y^2"* (`https://doi.org/10.1007/s00373-025-03009-1`, Graphs and Combinatorics, 2026) — a neighbouring result: Rado numbers for a nonlinear equation.
- **A. Khamseh and M. H. Safareh**, *A 33-polynomial proof of a three-color Rado number formula* (`https://arxiv.org/abs/2611.01714`, 2026) — a neighbouring result: the three-colour number for x + (k-1)y = z, with no constant term.
- **R. Adak, Y. Bakshi, L. S. Chandran and S. G. Nanoti**, *"Off-diagonal Rado number for x+y+c=z and x+qy=z"* (`https://arxiv.org/abs/2602.23954`, 2026) — a neighbouring result: off-diagonal Rado numbers for a pair of equations.
- **R. Adak, Y. Bakshi, L. S. Chandran and S. G. Nanoti**, *"Off-diagonal Rado numbers for x+y+c=z and x+y+k=z"* (`https://arxiv.org/abs/2603.28216`, 2026) — a neighbouring result: off-diagonal Rado numbers for a pair of equations.
- **I. Arora, S. Dwivedi and A. Tripathi**, *"On the two-colour Rado number for sum a_i x_i = c"* (`https://arxiv.org/abs/2410.16051`, 2024) — a neighbouring result: two-colour Rado numbers for a different family of linear equations.
- **T. Ahmed, L. Zaman and C. Bright**, *"Symbolic Sets for Proving Bounds on Rado Numbers"* (`https://arxiv.org/abs/2505.12085`, 2025) — a neighbouring result: three-colour bounds for the homogeneous equations ax + by = bz and ax + ay = bz.

## Provenance & Review Status

- **Author:** Tyler B. Hughes (`mathdiscoveries.org/results/rado-numbers-last-exception`)
- **Discovery & formalization:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.
- **Attribution:** The general lower bound $\mathrm{LB}(c, k)$ is due to Bernie Martinelli and Daniel Schaal (*Ars Combinatoria* 85, 2007, pp. 33-42, Lemma 2). The upper-half reflection proof for all $k \ge 3$ and the explicit boundary colouring at $c^*(k)$ are given in the [companion paper](https://mathdiscoveries.org/results/rado-numbers-last-exception) (Theorem 1), answering Byeong Moon Kim, Byung Chul Song, and Woonjae Hwang (*Discrete Mathematics* 346, 2023, 113597); this repository formalizes both halves in Lean 4.
- **Coverage.** This library checks 7 of 7 numbered results in pure core Lean 4 (76 public theorems of the `RadoNu` library axiom-audited in `RadoNu/Verify.lean`: 68 in `RadoNu/RadoNu.lean`, 2 in `RadoNu/BoundaryValue.lean` and 6 in `RadoNu/ChallengeAliases.lean`; 13 compared declarations in `comparator.json`: 12 theorems and 1 closed arithmetic evaluation, `nu_small_values`). The original Zenodo deposit and Palomar registration cover the earlier six.

## Build & Verify

Run `lake build && lake env lean RadoNu/Verify.lean` with Lean 4.35.0 to replay all proofs and compare the axiom footprint against `RadoNu/axioms.out`. Companion paper and archive: https://mathdiscoveries.org/results/rado-numbers-last-exception.

## Layout

- `Challenge.lean`: Self-contained definitions and theorem statements (`RadoNuChallenge.*`) for Palomar comparison.
- `Solution.lean`: Proofs connecting `RadoNuChallenge.*` to `RadoNu.*`.
- `RadoNu/RadoNu.lean`: Complete core Lean 4 proof (both lower and upper halves, 68 theorems).
- `RadoNu/BoundaryValue.lean`: Proof of the exact value at the exceptional constant (2 theorems).
- `RadoNu/ChallengeAliases.lean`: The definition `nu` and public aliases under `namespace RadoNu` matching the theorem names exported by `Challenge.lean` / `Solution.lean` (6 theorems).
- `RadoNu/Verify.lean`: `#print axioms` audit for the 76 public theorems of the `RadoNu` library.
- `sources/statements.md`: Informal statements for the 13 compared declarations (`sources_sha256` in `RadoNu/receipt.json` and `RadoNu/fidelity.json` is the combined SHA-256 of the six Lean source files listed in `per_file_sha256`, distinct from `sources/statements.md`).
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
