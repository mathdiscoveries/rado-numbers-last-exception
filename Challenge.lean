/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Palomar Challenge: The Last Exception for Two-Colour Rado Numbers (`x + y + c = k z`)

Self-contained pure core Lean 4 statements (zero Mathlib imports, core prelude only)
determining the exact last exception `c*(k)` and threshold `ν(k)` for the 2-colour
Rado number `R(c, k)` of the linear equation `x + y + c = k z` for every `k ≥ 3`.
The theorems below are intentional `sorry` placeholders for Palomar Comparator;
`Solution.lean` and the `RadoNu` library prove them with zero `sorry` and zero
`native_decide`, and the 76 public theorems of the `RadoNu` library, audited in
`RadoNu/Verify.lean`, use standard axioms only.

Definitions (`LB` from Martinelli and Schaal 2007; `Valid` and `IsRado` as in Kim, Song,
and Hwang 2023; the closed-form formula `cstar` is the companion paper's):
* `LB c k = ⌈(2 ⌈(c + 2)/k⌉ + c)/k⌉`: the Martinelli–Schaal lower bound.
* `cstar k = k(k² + k - 4)/2` for odd `k`, and `k(k² - 2)/2` for even `k`.
* `Valid c k`: `k` is odd or `c` is even (necessary for `R(c, k)` to be finite).
* `HasMono c k n col`: `col : Nat → Bool` has a monochromatic solution of
  `x + y + c = k z` in `[1, n]³`.
* `Forced c k n`: every 2-colouring of `[1, n]` has a monochromatic solution.
* `IsRado c k R`: `R` is the least `n` with `Forced c k n`.
* `Good k b N col`: `col` avoids monochromatic solutions of the reflected equation
  `x + y = k z + b` in `[1, N]³`.
* `n1 k b = ⌈(k ⌈(k + b)/2⌉ + b)/2⌉` and `N2 k b = (k j0(k, b) + b)/2`: reflected-equation
  forcing intervals for `b ≥ k + 1` and `1 ≤ b ≤ k`, where `k ≥ 3` and `b` is even whenever
  `k` is even.

Statements for comparison (7 of 7 numbered results; 12 theorems + 1 closed arithmetic evaluation):
1. `rado_last_exception`: Unconditional both-halves characterization (Theorem 1) written
   out in explicit quantifiers for every `k ≥ 3`.
2. `rado_last_exception_rado`: Theorem 1 in Rado-number form — upper half, non-forcing at
   `LB(c*(k), k)`, and every Rado number `R` of `(c*(k), k)` satisfies `LB(c*(k), k) < R`.
3. `rado_eq_LB`: Upper half — `R(c, k) = LB(c, k)` for every `k ≥ 3` and every valid
   `c > c*(k)` (Theorem 1(1)).
4. `not_forced_cstar`: Boundary colouring — `c*(k)` is an exception:
   `[1, LB(c*(k), k)]` admits a 2-colouring with no monochromatic solution (Theorem 1(2)).
5. `nu_iff`: Exact threshold equivalence (Corollary 2) over all natural-number cutoffs `v` —
   `R(c, k) = LB(c, k)` holds for all valid `c ≥ v` if and only if `c*(k) < v`.
6. `nu_least_valid`: Corollary 2 least valid cutoff — `ν(k)` is valid, forces `R(c, k) = LB(c, k)`
   for every valid `c ≥ ν(k)`, and is the least valid cutoff with that property.
7. `nu_5_eq_66`: Settlement of the Kim–Song–Hwang (2023) conjecture `ν(5) = 66` (Corollary 3).
8. `rado_66_5`: Corollary 3 instance `R(66, 5) = 19`.
9. `nu_small_values`: Arithmetic values `c*(k) + 1` (odd `k`), `c*(k) + 2` (even `k`)
   equal `13, 30, 66, 104, 183, 250, 388, 492` for `k = 3..10` (closed arithmetic).
10. `reflected_forcing_large`: Reflected-equation forcing on `[1, n1(k, b)]` for every
    `k ≥ 3` and parity-compatible `b ≥ k + 1` (Theorem 4).
11. `reflected_forcing_small`: Reflected-equation forcing on `[1, N2(k, b)]` for every
    `k ≥ 3` and parity-compatible `1 ≤ b ≤ k` (Theorem 5).
12. `reflection_bridge`: Arithmetic reflection bridge showing `N = LB(c, k)` satisfies
    `c = (k - 2)(N + 1) + b` and meets `n1(k, b)` or `N2(k, b)` for every valid `c > c*(k)`
    (Lemma 6).
13. `boundary_value`: one additional point forces a solution at the last exception (Theorem 7).
-/

@[expose] public section

namespace RadoNuChallenge

/-- Martinelli–Schaal lower bound `LB(c, k) = ceil((2 ceil((c + 2)/k) + c)/k)`. -/
def LB (c k : Nat) : Nat := (2 * ((c + 2 + k - 1) / k) + c + k - 1) / k

/-- Exact last exception `c*(k)`: `k(k^2 + k - 4)/2` for odd `k`, `k(k^2 - 2)/2` for even `k`. -/
def cstar (k : Nat) : Nat :=
  if k % 2 = 1 then k * (k * k + k - 4) / 2 else k * (k * k - 2) / 2

/-- Least valid cutoff `ν(k)`: `c*(k) + 1` for odd `k`, `c*(k) + 2` for even `k`. -/
def nu (k : Nat) : Nat := if k % 2 = 1 then cstar k + 1 else cstar k + 2

/-- `col` has a monochromatic solution of `x + y + c = k z` in `[1, n]^3`. -/
def HasMono (c k n : Nat) (col : Nat → Bool) : Prop :=
  ∃ x y z : Nat, (1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n) ∧ (1 ≤ z ∧ z ≤ n) ∧
    x + y + c = k * z ∧ col x = col y ∧ col y = col z

/-- Every 2-colouring of `[1, n]` has a monochromatic solution of `x + y + c = k z`. -/
def Forced (c k n : Nat) : Prop := ∀ col : Nat → Bool, HasMono c k n col

/-- `R` is the 2-colour Rado number `R(c, k)`: the least `n` with `Forced c k n`. -/
def IsRado (c k R : Nat) : Prop := Forced c k R ∧ ∀ n, n < R → ¬ Forced c k n

/-- `c` is valid for `k`: `k` is odd or `c` is even. -/
def Valid (c k : Nat) : Prop := k % 2 = 1 ∨ c % 2 = 0

/-- A 2-colouring of `[1, N]` is good for the reflected equation `x + y = k z + b` when no
solution in `[1, N]^3` is monochromatic. -/
def Good (k b N : Nat) (col : Nat → Bool) : Prop :=
  ∀ x y z : Nat, 1 ≤ x → x ≤ N → 1 ≤ y → y ≤ N → 1 ≤ z → z ≤ N →
    x + y = k * z + b → ¬ (col x = col y ∧ col y = col z)

/-- `h0(k, b) = ceil((k + b) / 2)`. -/
def h0 (k b : Nat) : Nat := (k + b + 1) / 2

/-- Reflected-equation forcing interval `n1(k, b) = ceil((k * h0(k, b) + b) / 2)` for
`k ≥ 3` and `b ≥ k + 1`, with `b` even whenever `k` is even. -/
def n1 (k b : Nat) : Nat := (k * h0 k b + b + 1) / 2

/-- If `b` is even whenever `k` is even: the least `j ≥ k + 1` with `k * j + b` even.
(For even `k` and odd `b` there is no such `j`, and the value is `k + 2`.) -/
def j0 (k b : Nat) : Nat := if (k * (k + 1) + b) % 2 = 0 then k + 1 else k + 2

/-- Reflected-equation forcing interval `N2(k, b) = (k * j0(k, b) + b) / 2` for
`k ≥ 3` and `1 ≤ b ≤ k`, with `b` even whenever `k` is even. -/
def N2 (k b : Nat) : Nat := (k * j0 k b + b) / 2

/-- Complete unconditional both-halves characterization for every `k ≥ 3`, with all
quantifiers expanded explicitly. -/
theorem rado_last_exception (k : Nat) (hk : 3 ≤ k) :
    (∀ c : Nat, cstar k < c → (k % 2 = 1 ∨ c % 2 = 0) →
      (∀ col : Nat → Bool, ∃ x y z : Nat,
        (1 ≤ x ∧ x ≤ LB c k) ∧ (1 ≤ y ∧ y ≤ LB c k) ∧ (1 ≤ z ∧ z ≤ LB c k) ∧
        x + y + c = k * z ∧ col x = col y ∧ col y = col z) ∧
      (∃ col : Nat → Bool, ∀ x y z : Nat,
        1 ≤ x → x < LB c k → 1 ≤ y → y < LB c k → 1 ≤ z → z < LB c k →
        x + y + c = k * z → ¬ (col x = col y ∧ col y = col z))) ∧
    (∃ col : Nat → Bool, ∀ x y z : Nat,
      1 ≤ x → x ≤ LB (cstar k) k →
      1 ≤ y → y ≤ LB (cstar k) k →
      1 ≤ z → z ≤ LB (cstar k) k →
      x + y + cstar k = k * z →
      ¬ (col x = col y ∧ col y = col z)) := by
  sorry

/-- Upper half: `R(c, k) = LB(c, k)` for every `k ≥ 3` and every valid `c > c*(k)`. -/
theorem rado_eq_LB {k c : Nat} (hk : 3 ≤ k) (hc : cstar k < c)
    (hval : Valid c k) : IsRado c k (LB c k) := by
  sorry

/-- Boundary colouring: `[1, LB(c*(k), k)]` is not forced
for `x + y + c*(k) = k z` (some 2-colouring has no monochromatic solution, so `c*(k)`
is an exception to `R(c, k) = LB(c, k)`). -/
theorem not_forced_cstar {k : Nat} (hk : 3 ≤ k) :
    ¬ Forced (cstar k) k (LB (cstar k) k) := by
  sorry

/-- Exact threshold characterization over all natural-number cutoffs `v`:
`R(c, k) = LB(c, k)` for all valid `c ≥ v` if and only if `c*(k) < v`.
Hence the least integer cutoff is `c*(k) + 1`, while the least valid cutoff `ν(k)`
(requiring `Valid (ν(k)) k`) is `c*(k) + 1` for odd `k` and `c*(k) + 2` for even `k`. -/
theorem nu_iff (k : Nat) (hk : 3 ≤ k) (v : Nat) :
    (∀ c, v ≤ c → Valid c k → IsRado c k (LB c k)) ↔ cstar k < v := by
  sorry

/-- Settlement of the Kim–Song–Hwang (2023) conjecture `ν(5) = 66`. -/
theorem nu_5_eq_66 :
    (∀ c, 66 ≤ c → Valid c 5 → IsRado c 5 (LB c 5)) ∧
    ¬ (∀ c, 65 ≤ c → Valid c 5 → IsRado c 5 (LB c 5)) := by
  sorry

/-- Arithmetic values `c*(k) + 1` (odd `k`), `c*(k) + 2` (even `k`) for `k = 3..10`: a closed
arithmetic evaluation (validity and leastness of `ν(k)` are `nu_least_valid`). -/
theorem nu_small_values :
    cstar 3 + 1 = 13 ∧ cstar 4 + 2 = 30 ∧ cstar 5 + 1 = 66 ∧
    cstar 6 + 2 = 104 ∧ cstar 7 + 1 = 183 ∧ cstar 8 + 2 = 250 ∧
    cstar 9 + 1 = 388 ∧ cstar 10 + 2 = 492 := by
  sorry

/-- Theorem 4 (Reflected-Equation Forcing for `b ≥ k + 1`, with `b` even when `k` is even):
no 2-colouring of `[1, n1(k, b)]` avoids monochromatic solutions of `x + y = k z + b`. -/
theorem reflected_forcing_large {k b : Nat} (hk : 3 ≤ k) (hb : k + 1 ≤ b)
    (hpar : k % 2 = 0 → b % 2 = 0) (col : Nat → Bool) :
    ¬ Good k b (n1 k b) col := by
  sorry

/-- Theorem 5 (Reflected-Equation Forcing for `1 ≤ b ≤ k`, with `b` even when `k` is even):
no 2-colouring of `[1, N2(k, b)]` avoids monochromatic solutions of `x + y = k z + b`. -/
theorem reflected_forcing_small {k b : Nat} (hk : 3 ≤ k) (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hpar : k % 2 = 0 → b % 2 = 0) (col : Nat → Bool) :
    ¬ Good k b (N2 k b) col := by
  sorry

/-- Lemma 6 (Arithmetic Reflection Bridge): for every `k ≥ 3` and valid `c > c*(k)`,
`c = (k - 2) * (LB(c, k) + 1) + b` with `b ≥ 1`, parity-compatible, and
`LB(c, k)` meets `n1(k, b)` (when `b ≥ k + 1`) or `N2(k, b)` (when `b ≤ k`). -/
theorem reflection_bridge {k c : Nat} (hk : 3 ≤ k) (hc : cstar k < c) (hval : Valid c k) :
    ∃ b, 1 ≤ b ∧ c = (k - 2) * (LB c k + 1) + b ∧ (k % 2 = 0 → b % 2 = 0) ∧
      (k + 1 ≤ b → n1 k b ≤ LB c k) ∧ (b ≤ k → N2 k b ≤ LB c k) := by
  sorry

/-- Theorem 1 in Rado-number form: upper half, non-forcing at `LB(c*(k), k)`, and every
Rado number `R` of `(c*(k), k)` satisfies `LB(c*(k), k) < R`. -/
theorem rado_last_exception_rado (k : Nat) (hk : 3 ≤ k) :
    (∀ c, cstar k < c → Valid c k → IsRado c k (LB c k)) ∧
      ¬ Forced (cstar k) k (LB (cstar k) k) ∧
      ∀ R, IsRado (cstar k) k R → LB (cstar k) k < R := by
  sorry

/-- Corollary 2 (Least Valid Cutoff): for every `k ≥ 3`, `ν(k)` is valid,
`R(c, k) = LB(c, k)` holds for every valid `c ≥ ν(k)`, and `ν(k)` is the least valid
cutoff with that property. -/
theorem nu_least_valid (k : Nat) (hk : 3 ≤ k) :
    Valid (nu k) k ∧
      (∀ c, nu k ≤ c → Valid c k → IsRado c k (LB c k)) ∧
      ∀ v, Valid v k → (∀ c, v ≤ c → Valid c k → IsRado c k (LB c k)) → nu k ≤ v := by
  sorry

/-- Corollary 3 instance: `R(66, 5) = LB(66, 5) = 19`. -/
theorem rado_66_5 : IsRado 66 5 19 := by
  sorry

/-- Theorem 7. Exact value at the last exception for every integer multiplier at least three. -/
theorem boundary_value (k : Nat) (hk : 3 ≤ k) :
    IsRado (cstar k) k (LB (cstar k) k + 1) := by
  sorry

end RadoNuChallenge
