# The Last Exception for Two-Colour Rado Numbers (`x + y + c = kz`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490761.svg)](https://doi.org/10.5281/zenodo.24490761)

Pure core Lean 4 (`v4.35.0`, **zero external dependencies / zero Mathlib imports**, `0 sorry`, `0 native_decide`, standard axioms only) formalization proving both halves of the exact last-exception formula for the 2-colour Rado number $R(c, k)$ of $x + y + c = kz$ for every integer $k \ge 3$:

$$c^*(k) = \begin{cases} \dfrac{k(k^2 + k - 4)}{2} & (k \text{ odd}), \\[6pt] \dfrac{k(k^2 - 2)}{2} & (k \text{ even}), \end{cases}$$

so that $R(c, k) = \mathrm{LB}(c, k)$ for every valid $c > c^*(k)$ (where valid means $k$ odd or $c$ even), while $[1, \mathrm{LB}(c^*(k), k)]$ admits a 2-colouring with no monochromatic solution (`¬ Forced (cstar k) k (LB (cstar k) k)`, so $c^*(k)$ is an exception to $R(c, k) = \mathrm{LB}(c, k)$; finite existence of $R(c^*(k), k)$ itself is not formalized). In `nu_iff`, the property "$R(c, k) = \mathrm{LB}(c, k)$ for all valid $c \ge v$" holds for all natural-number cutoffs $v > c^*(k)$ (so the least integer cutoff is $c^*(k) + 1$), while restricting to valid cutoffs (`Valid (ν(k)) k`, i.e., even when $k$ is even) gives the least valid cutoff $\nu(k) = c^*(k) + 1$ for odd $k$ and $c^*(k) + 2$ for even $k$, namely $13, 30, 66, 104, 183, 250, 388, 492, \dots$ for $k = 3, \dots, 10$, settling the conjecture $\nu(5) = 66$ of Kim, Song, and Hwang (2023).

## Prior Work and Antecedents

- **Bernie Martinelli, Daniel Schaal**, *"On Generalized Schur Numbers for x_1 + x_2 + c = kx_3"* — Formalizes Lemma 2 (p. 36), which establishes the general lower bound LB(c, k) = ceil((2 ceil((c + 2)/k) + c)/k) for all positive integers c and k via a two-block colouring (lower_col / lower in RadoNu/RadoNu.lean). Note that Lemma 3 (p. 37) treats negative c; the boundary colouring at c*(k) formalized in not_forced_cstar is separate.
- **Byeong Moon Kim, Byung Chul Song, Woonjae Hwang**, *"Two-color Rado number of x + y + c = kz for large c"* ([doi:10.1016/j.disc.2023.113597](https://doi.org/10.1016/j.disc.2023.113597)) — Establishes R(c, k) = LB(c, k) above an asymptotic threshold (Theorem 1: every k >= 5 and every valid c >= 2k^3 + 2k^2 - k) and poses determining the exact threshold nu(k), including the conjecture nu(5) = 66. Theorem 1 is a case of rado_eq_LB, proved here independently: the companion paper's reflection proof does not use it. nu_5_eq_66 settles the conjecture.
- **S. Jones, D. Schaal**, *"Two-color Rado numbers for x + y + c = kz"* ([doi:10.1016/j.disc.2004.06.022](https://doi.org/10.1016/j.disc.2004.06.022))
- **A. Kézdy, H. Snevily, S. White**, *"Generalized Schur numbers for x_1 + x_2 + c = 3x_3"* — Determines the k = 3 case nu(3) = 13, which is the k = 3 entry of nu_small_values and the k = 3 case of rado_eq_LB, proved here independently.
- **S. Guo**, *"Two-color Rado number for x + y + c = 4z"* — Shows R(c, 4) = LB(c, 4) for even c >= 34 (from the zbMATH review, Zbl 1240.05300; full text unread [to check]). This is the k = 4, c >= 34 case of rado_eq_LB, and with the Kim-Song-Hwang (2023) Remark it gives nu(4) = 30, the k = 4 case of nu_iff and nu_least_valid; both are proved here independently (the reflection proof does not use Guo's argument).

## Provenance & Review Status

- **Author:** Tyler B. Hughes (`mathdiscoveries.org/results/rado-numbers-last-exception`)
- **Discovery & formalization:** Generated and checked by AI systems built and directed by Tyler B. Hughes.
- **Referee status:** No human mathematician has yet refereed the proof.
- **Attribution:** The general lower bound $\mathrm{LB}(c, k)$ is due to Bernie Martinelli and Daniel Schaal (*Ars Combinatoria* 85, 2007, pp. 33-42, Lemma 2). The upper-half reflection proof for all $k \ge 3$ and the explicit boundary colouring at $c^*(k)$ are given in the [companion paper](https://mathdiscoveries.org/results/rado-numbers-last-exception) (Theorem 1), answering Byeong Moon Kim, Byung Chul Song, and Woonjae Hwang (*Discrete Mathematics* 346, 2023, 113597); this repository formalizes both halves in Lean 4.
- **Coverage:** Main results: 6 of 6 in pure-kernel core Lean 4 (100%, all 6 compared in Palomar across 12 theorems in `Challenge.lean`: Theorem 1, Corollaries 2 and 3, Theorems 4 and 5, Lemma 6; 0 certificate-only, 0 written-only). Abstract claims: 6 of 6 in pure-kernel core Lean 4 (100%).

## Build & Verify

```sh
lake build
lake env lean RadoNu/Verify.lean
```

## Layout

- `Challenge.lean`: Self-contained definitions and theorem statements (`RadoNuChallenge.*`) for Palomar comparison.
- `Solution.lean`: Proofs connecting `RadoNuChallenge.*` to `RadoNu.*`.
- `RadoNu/RadoNu.lean`: Complete core Lean 4 proof (both lower and upper halves, 68 theorems).
- `RadoNu/Verify.lean`: `#print axioms` audit for every theorem and helper lemma.
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata.
