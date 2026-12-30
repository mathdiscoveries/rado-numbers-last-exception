# `RadoNu`: Exact Two-Colour Rado Last Exception `c*(k)` and Least Valid Cutoff `ν(k)` for All `k ≥ 3`

Unconditional Lean 4 (`v4.35.0`, core Lean prelude with zero Mathlib imports) formalization determining the exact last exception `c*(k)` and threshold cutoffs (both the unrestricted integer cutoff `c*(k) + 1` in `nu_iff` and the least valid cutoff `ν(k)` in `nu_least_valid`) for the two-colour Rado number of `x + y + c = k z` for every `k ≥ 3`, answering the open Remark of Kim, Song, and Hwang (*Discrete Mathematics* 346 (2023) 113597, "determine `ν(k)` for all `k`") and settling their printed conjecture `ν(5) = 66` as the `k = 5` instance. That Remark quotes `ν(2) = 1` under the unrestricted positive-integer cutoff convention and `ν(4) = 30 = c*(4) + 2` under the least valid cutoff convention (whereas the unrestricted integer cutoff at `k = 4` is `29`); for odd `k` such as `k = 5`, both conventions agree.

## Main Results Formalized

For the linear equation `x + y + c = k * z` over positive integers (`x, y, z ∈ [1, n]`, repeats allowed):
- `LB c k := (2 * ((c + 2 + k - 1) / k) + c + k - 1) / k` — Martinelli and Schaal's (2007) lower bound `⌈(2⌈(c + 2)/k⌉ + c)/k⌉`.
- `cstar k := if k % 2 = 1 then k * (k * k + k - 4) / 2 else k * (k * k - 2) / 2` — the exact last exception `c*(k)`.
- `Valid c k := k % 2 = 1 ∨ c % 2 = 0` — validity condition (when `k` is even and `c` is odd, parity colouring avoids monochromatic solutions on every `[1, n]`).
- `HasMono c k n col` — `col : Nat → Bool` admits a monochromatic solution of `x + y + c = k * z` in `[1, n]^3`.
- `Forced c k n := ∀ col : Nat → Bool, HasMono c k n col`.
- `IsRado c k R := Forced c k R ∧ ∀ n, n < R → ¬ Forced c k n`.

1. **Main Universal Theorem (`RadoNu.R17_3_1`, `RadoNu.R17_3_1_rado`, `RadoNu.nu_iff`)**:
   For every `k ≥ 3`:
   - For every valid `c > c*(k)`, the two-colour Rado number equals Martinelli and Schaal's lower bound: `R(c, k) = LB(c, k)` (`rado_eq_LB`), via upper bound `upper` and two-block lower bound `lower_col` / `lower`.
   - At `c = c*(k)`, there exists an explicit 2-colouring of `[1, LB(c*(k), k)]` with no monochromatic solution (`T2.T2`, `T2.T2_col`, `not_forced_cstar`), so any Rado number `R` for `(c*(k), k)` satisfies `R > LB(c*(k), k)` (existence and exact value `R = LB(c*(k), k) + 1` are proved in `boundary_value`).
   - Threshold characterization (`nu_iff`): `(∀ c, v ≤ c → Valid c k → IsRado c k (LB c k)) ↔ cstar k < v`. Hence the least integer threshold is `c*(k) + 1`, and the least *valid* threshold `ν(k)` is `c*(k) + 1` for odd `k` and `c*(k) + 2` for even `k` (`valid_cstar`).
2. **Reflected-Equation Forcing Theorems (`thm1`, `thm2`) and Arithmetic Bridge (`lemmaA`)**:
   - **Lemma 0 (`lemma0`)**, **Lemma S (`lemmaS`)**, **Lemma E (`lemmaE1`, `lemmaE2`)**, and **Lemma F (`lemmaF`)** for the reflected equation `x + y = k * z + b`.
   - **`thm1` (paper Theorem 4)**: for `k ≥ 3`, `b ≥ k + 1`, `k % 2 = 0 → b % 2 = 0`, no 2-colouring of `[1, n1 k b]` is good for `x + y = k * z + b`.
   - **`thm2` (paper Theorem 5)**: for `k ≥ 3`, `1 ≤ b ≤ k`, `k % 2 = 0 → b % 2 = 0`, no 2-colouring of `[1, N2 k b]` is good for `x + y = k * z + b`.
   - **Lemma A (`lemmaA`)**: for `k ≥ 3` and valid `c > c*(k)` with `N = LB c k`, writing `c = (k - 2)(N + 1) + b` yields `b ≥ 1`, parity compatibility, and `N ≥ n1 k b` (when `b ≥ k + 1`) or `N ≥ N2 k b` (when `b ≤ k`).
3. **Concrete Small-`k` Values and Kim–Song–Hwang (2023) Conjecture `ν(5) = 66`**:
   - `nu_small_values`: the arithmetic values `c*(k) + 1` (odd `k`), `c*(k) + 2` (even `k`) for `k = 3..10` are `13, 30, 66, 104, 183, 250, 388, 492` (a closed arithmetic evaluation; validity and leastness of `ν(k)` are `nu_least_valid`).
   - `rado_66_5`: `IsRado 66 5 19`.
   - `nu_5_eq_66`: `R(c, 5) = LB(c, 5)` for every valid `c ≥ 66`, and not for every valid `c ≥ 65`.
   - `intervals_k5`: `n1 5 6 = 18 ∧ N2 5 5 = 20 ∧ N2 5 1 = 18`.

## File Layout

- `RadoNu.lean` — Root library re-exporting `RadoNu.RadoNu`, `RadoNu.BoundaryValue` and `RadoNu.ChallengeAliases`.
- `RadoNu/RadoNu.lean` — Full self-contained core Lean 4.35.0 proof under `namespace RadoNu` (`T2`, Parts A–C, and small-`k` consequences).
- `RadoNu/BoundaryValue.lean` — Endpoint arithmetic and the exact boundary value (Theorem 7).
- `RadoNu/Verify.lean` — Kernel axiom audit (`#print axioms`) on each of the 76 declarations explicitly listed there.
- `RadoNu/receipt.json` — Verification receipt binding the audited inputs and kernel output.

## Theorem-to-Lean Mapping

| English statement (Theorem 1 / Kim–Song–Hwang 2023 Remark) | Lean declaration | Section |
|---|---|---|
| Lower bound `LB(c, k) = ⌈(2⌈(c + 2)/k⌉ + c)/k⌉` and last exception `c*(k)` | `RadoNu.T2.LB`, `RadoNu.T2.cstar` | `T2` |
| Closed form `LB(c*(k), k) = N(k)` for all `k ≥ 3` | `RadoNu.T2.LB_cstar` (`LB_odd`, `LB_even`) | `T2` |
| Explicit colouring `T2.col k` avoiding monochromatic solutions on `[1, LB(c*(k), k)]` | `RadoNu.T2.T2_col` (`odd_case`, `even_case`) | `T2` |
| **Lower half T2**: `[1, LB(c*(k), k)]` is not forced for `x + y + c*(k) = k z`, for all `k ≥ 3` | `RadoNu.T2.T2`, `RadoNu.not_forced_cstar` | `T2` / Part C |
| Exact value at the exception, `R(c*(k),k) = LB(c*(k),k)+1` | `RadoNu.boundary_value` | Theorem 7 |
| Reflected-equation good colouring predicate and forcing rules | `RadoNu.Good`, `force_z`, `force_y`, `force_xx`, `good_not`, `exists_mono` | Part A |
| **Lemma 0**: least red integer `t` satisfies `2 ≤ t ≤ ⌈(k + b)/2⌉` | `RadoNu.lemma0` | Part A |
| **Lemma S (spreading)**: every `z ∈ [t, H*]` is red | `RadoNu.lemmaS` (`lemmaS_start`, `red_of_blue`, `lemmaS_blue`) | Part A |
| **Lemma E (two red images)**, parts (i) and (ii) | `RadoNu.lemmaE1`, `RadoNu.lemmaE2` | Part A |
| **Lemma F (clash at `k + 1`)** | `RadoNu.lemmaF` | Part A |
| **Paper Theorem 4** (`k ≥ 3`, `b ≥ k + 1`, `b` even whenever `k` is even): no 2-colouring of `[1, n1 k b]` is good for `x + y = k z + b` | `RadoNu.thm1` (`thm1_aux`, `arith_F1`, `arith_F2`) | Part B |
| **Paper Theorem 5** (`k ≥ 3`, `1 ≤ b ≤ k`, `b` even whenever `k` is even): no 2-colouring of `[1, N2 k b]` is good for `x + y = k z + b` | `RadoNu.thm2` (`thm2_aux`, `j0_facts`, `arith_F3`) | Part B |
| **Lemma A**: arithmetic reflection bridge for valid `c > c*(k)` at `N = LB(c, k)` | `RadoNu.lemmaA` (`two_cstar`, `arith_A1`, `arith_A2`, `arith_A3`) | Part C |
| **Upper bound**: `R(c, k) ≤ LB(c, k)` for all `k ≥ 3` and valid `c > c*(k)` | `RadoNu.upper` | Part C |
| **Martinelli–Schaal lower bound**: two-block colouring gives `R(c, k) ≥ LB(c, k)` | `RadoNu.lower_col`, `RadoNu.lower` | Part C |
| Equality `R(c, k) = LB(c, k)` for all `k ≥ 3` and valid `c > c*(k)` | `RadoNu.rado_eq_LB` | Part C |
| **Main Theorem (Theorem 1, unfolded)**: full exact characterization for all `k ≥ 3` | `RadoNu.R17_3_1` | Part C |
| **Main Theorem (Theorem 1, via `IsRado`)**: for all `k ≥ 3`, `R(c, k) = LB(c, k)` for every valid `c > c*(k)`, `[1, LB(c*(k), k)]` is not forced for `x + y + c*(k) = k z`, and any Rado number `R` for `(c*(k), k)` satisfies `R > LB(c*(k), k)` | `RadoNu.R17_3_1_rado` | Part C |
| **Threshold `ν(k)` characterization**: `(∀ c ≥ v, Valid c k → IsRado c k (LB c k)) ↔ c*(k) < v` | `RadoNu.nu_iff`, `RadoNu.valid_cstar` | Part C |
| Arithmetic values `c*(k) + 1` / `c*(k) + 2` = `13, 30, 66, 104, 183, 250, 388, 492` for `k = 3..10` (closed evaluation), `R(66, 5) = 19`, and **Kim–Song–Hwang (2023) Conjecture `ν(5) = 66`** | `RadoNu.nu_small_values`, `RadoNu.rado_66_5`, `RadoNu.nu_5_eq_66`, `RadoNu.intervals_k5` | Part C |

## Trust Boundary

- **Axioms**: Every theorem in `RadoNu` depends ONLY on Lean 4's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) — several helper and decidable theorems use only a subset of those standard axioms (or none). Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Zero Mathlib imports & zero unproved parameters**: The Lean source files import only Lean 4's core prelude (`Init`)—note that `lakefile.toml` still declares `mathlib` (`v4.35.0`) as a Lake build dependency, so `lake build` resolves that dependency—and establish the universal statement unconditionally for all `k ≥ 3` and all valid `c > c*(k)`, with no external certificates or assumed parameters.
- **Scope note**: Covers Theorem 1 and its corollaries in full for every `k ≥ 3` (the `k = 2` benchmark `ν(2) = 1` quoted in the Remark of Kim, Song, and Hwang 2023 uses the unrestricted positive-integer cutoff convention rather than even valid cutoffs — whereas their `k = 4` benchmark `ν(4) = 30 = c*(4) + 2` uses the least valid cutoff convention, as against the unrestricted cutoff `c*(4) + 1 = 29` in `nu_iff` — and `k = 2` lies outside `hk : 3 ≤ k`). Separate negative-`c` and small-`c` regimes are not claimed here beyond the reflected-equation upper bounds `thm1` and `thm2`.
