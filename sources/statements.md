# Informal Mathematical Statements for `RadoNu` (`rado-numbers-last-exception`)

Source: Companion paper "Exact Two-Colour Rado Last Exception c*(k) for All k >= 3" (`draft5`, `hughes-rado-numbers-last-exception-draft5.tex`, Definitions and Numbered Results).

Edition: C1-C13 below follow Draft 5 of the paper, dated December 28, 2026, which is the edition 2026-12-30-v8 on the result page and version v11 of December 31, 2026 on Zenodo ([10.5281/zenodo.25842719](https://doi.org/10.5281/zenodo.25842719)). The PDF is the same file, byte for byte, in both places. The DOI [10.5281/zenodo.25330501](https://doi.org/10.5281/zenodo.25330501) stands for all versions of the paper on Zenodo and names no single one. The first of them, v4 of December 17, 2026 ([10.5281/zenodo.25330502](https://doi.org/10.5281/zenodo.25330502)), is older than Draft 5 and has the earlier title *"The Last Exception for Two-Colour Rado Numbers of x + y + c = kz for Every k >= 3"*. The manuscripts of Drafts 2 to 5 state the seven numbered results in the same words, in the same order and with the same numbers, and give the same eight cutoffs for k = 3..10 (C9). The two PDFs on Zenodo, v4 and v11, were compared as well: both state the seven numbered results in the same words, in the same order and with the same numbers, and both give these eight cutoffs. So the statements and numbers below hold for v4, for v11 and for each of Drafts 2 to 5, and C13 is Theorem 7 in all of them. Draft 1 has no Theorem 7.

## Definitions

- For integers `c >= 0` and `k >= 3`, `LB(c, k) = ceil((2 * ceil((c + 2) / k) + c) / k)` is the Martinelli-Schaal lower bound (`RadoNuChallenge.LB`).
- The last exception `c*(k)` equals `k(k^2 + k - 4)/2` for odd `k` and `k(k^2 - 2)/2` for even `k` (`RadoNuChallenge.cstar`); the least valid cutoff `nu(k)` equals `c*(k) + 1` for odd `k` and `c*(k) + 2` for even `k` (`RadoNuChallenge.nu`).
- `c` is valid for `k` (`RadoNuChallenge.Valid c k`) if `k` is odd or `c` is even.
- `HasMono c k n col` holds if `col : Nat -> Bool` admits a monochromatic solution `(x, y, z) in [1, n]^3` of `x + y + c = k z`; `Forced c k n` holds if every 2-colouring of `[1, n]` has such a solution; `IsRado c k R` means `R` is the least natural number `n` with `Forced c k n` (so `R(c, k) = R`).
- `Good k b N col` means `col` avoids monochromatic solutions of the reflected equation `x + y = k z + b` in `[1, N]^3`, with forcing bounds `h0(k, b) = ceil((k + b)/2)`, `n1(k, b) = ceil((k * h0(k, b) + b)/2)`, `j0(k, b)` the least `j >= k + 1` with `k * j + b` even (when `b` is even whenever `k` is even), and `N2(k, b) = (k * j0(k, b) + b)/2`.

## Compared Statements (12 Theorems and 1 Closed Arithmetic Evaluation covering all 7 Numbered Results)

1. **C1 (`RadoNuChallenge.rado_last_exception`, Theorem 1 expanded):** For every integer k >= 3: (1) for every c > c*(k) with k odd or c even, every 2-colouring of [1, LB(c, k)] has a monochromatic solution of x + y + c = k z, while some 2-colouring of [1, LB(c, k) - 1] avoids monochromatic solutions; and (2) some 2-colouring of [1, LB(c*(k), k)] avoids monochromatic solutions of x + y + c*(k) = k z.
2. **C2 (`RadoNuChallenge.rado_last_exception_rado`, main & abstract — Theorem 1 in Rado-number form):** For every integer k >= 3: R(c, k) = LB(c, k) holds for every valid c > c*(k), [1, LB(c*(k), k)] is not forced for x + y + c*(k) = k z, and every Rado number R of (c*(k), k) satisfies LB(c*(k), k) < R.
3. **C3 (`RadoNuChallenge.rado_eq_LB`, Theorem 1 part 1):** For every integer k >= 3 and every valid c > c*(k), the two-colour Rado number R(c, k) equals LB(c, k).
4. **C4 (`RadoNuChallenge.not_forced_cstar`, Theorem 1 part 2):** For every integer k >= 3, [1, LB(c*(k), k)] is not forced for x + y + c*(k) = k z.
5. **C5 (`RadoNuChallenge.nu_iff`, main & abstract — Corollary 2 threshold equivalence):** For every integer k >= 3 and every natural number v, R(c, k) = LB(c, k) holds for all valid c >= v if and only if c*(k) < v.
6. **C6 (`RadoNuChallenge.nu_least_valid`, Corollary 2 least valid cutoff):** For every integer k >= 3, nu(k) is valid for k, R(c, k) = LB(c, k) holds for every valid c >= nu(k), and nu(k) is the least valid cutoff v with that property.
7. **C7 (`RadoNuChallenge.nu_5_eq_66`, main & abstract — Corollary 3):** For k = 5, R(c, 5) = LB(c, 5) holds for every valid c >= 66 and fails to hold for all valid c >= 65 (settling nu(5) = 66).
8. **C8 (`RadoNuChallenge.rado_66_5`, Corollary 3 instance):** R(66, 5) = 19.
9. **C9 (`RadoNuChallenge.nu_small_values`, closed arithmetic evaluation of small-k values):** For k = 3..10, the values c*(k) + 1 (odd k) and c*(k) + 2 (even k) equal 13, 30, 66, 104, 183, 250, 388, and 492 respectively.
10. **C10 (`RadoNuChallenge.reflected_forcing_large`, main — Theorem 4):** For every integer k >= 3, every b >= k + 1 with b even whenever k is even, and every 2-colouring col : Nat -> Bool, col is not good on [1, n1(k, b)] for the reflected equation x + y = k z + b.
11. **C11 (`RadoNuChallenge.reflected_forcing_small`, main — Theorem 5):** For every integer k >= 3, every 1 <= b <= k with b even whenever k is even, and every 2-colouring col : Nat -> Bool, col is not good on [1, N2(k, b)] for the reflected equation x + y = k z + b.
12. **C12 (`RadoNuChallenge.reflection_bridge`, main — Lemma 6):** For every integer k >= 3 and every valid c > c*(k), there exists b >= 1 such that c = (k - 2) * (LB(c, k) + 1) + b, b is even whenever k is even, n1(k, b) <= LB(c, k) if b >= k + 1, and N2(k, b) <= LB(c, k) if b <= k.
13. **C13 (`RadoNuChallenge.boundary_value`, main & abstract — Theorem 7):** For every integer k >= 3, the two-colour Rado number at the last exception is R(c*(k), k) = LB(c*(k), k) + 1.
