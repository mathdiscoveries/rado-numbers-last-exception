/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
Hypothesis-satisfiability witnesses and binder-inhabitation checks, plus
affirmative/negative (planted-mutant) definition tests for `RadoNuChallenge`
and `RadoNu`.
-/

@[expose] public section

namespace RadoNu.Sanity

open RadoNuChallenge

-- Hypothesis-satisfiability witnesses and binder-inhabitation checks for all 10
-- instantiable compared theorems

theorem rado_last_exception_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), True :=
  ⟨3, Nat.le_refl 3, trivial⟩

theorem rado_eq_LB_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_ : 3 ≤ k),
      ∃ (_ : RadoNuChallenge.cstar k < c), ∃ (_ : RadoNuChallenge.Valid c k), True :=
  ⟨3, 13, Nat.le_refl 3, by decide, Or.inl rfl, trivial⟩

theorem not_forced_cstar_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), True :=
  ⟨3, Nat.le_refl 3, trivial⟩

theorem nu_iff_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), ∃ (_ : Nat), True :=
  ⟨5, by decide, 66, trivial⟩

theorem reflected_forcing_large_nonvacuous :
    ∃ (k : Nat), ∃ (b : Nat), ∃ (_ : 3 ≤ k), ∃ (_ : k + 1 ≤ b),
      ∃ (_ : k % 2 = 0 → b % 2 = 0), ∃ (_ : Nat → Bool), True :=
  ⟨4, 6, by decide, by decide, fun _ => rfl, fun _ => false, trivial⟩

theorem reflected_forcing_small_nonvacuous :
    ∃ (k : Nat), ∃ (b : Nat), ∃ (_ : 3 ≤ k), ∃ (_ : 1 ≤ b), ∃ (_ : b ≤ k),
      ∃ (_ : k % 2 = 0 → b % 2 = 0), ∃ (_ : Nat → Bool), True :=
  ⟨4, 2, by decide, by decide, by decide, fun _ => rfl, fun _ => false, trivial⟩

theorem reflection_bridge_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_ : 3 ≤ k),
      ∃ (_ : RadoNuChallenge.cstar k < c), ∃ (_ : RadoNuChallenge.Valid c k), True :=
  ⟨5, 66, by decide, by decide, Or.inl rfl, trivial⟩

theorem rado_last_exception_rado_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), True :=
  ⟨5, by decide, trivial⟩

theorem nu_least_valid_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), True :=
  ⟨4, by decide, trivial⟩

theorem boundary_value_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), True :=
  ⟨3, Nat.le_refl 3, trivial⟩

-- Affirmative and negative (planted-mutant) definition tests

theorem lb_aff : RadoNuChallenge.LB 66 5 = 19 := by decide
theorem lb_neg : RadoNuChallenge.LB 66 5 ≠ 18 := by decide

theorem cstar_odd_aff : RadoNuChallenge.cstar 5 = 65 := by decide
theorem cstar_even_aff : RadoNuChallenge.cstar 4 = 28 := by decide
theorem cstar_neg : RadoNuChallenge.cstar 5 ≠ 66 := by decide

theorem nu_odd_aff : RadoNuChallenge.nu 5 = 66 := by decide
theorem nu_even_aff : RadoNuChallenge.nu 4 = 30 := by decide
theorem nu_neg : RadoNuChallenge.nu 4 ≠ 29 := by decide

theorem valid_odd_aff : RadoNuChallenge.Valid 13 3 := Or.inl rfl
theorem valid_even_aff : RadoNuChallenge.Valid 30 4 := Or.inr rfl
theorem valid_even_odd_neg : ¬ RadoNuChallenge.Valid 29 4 := by
  intro h
  rcases h with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

theorem h0_aff : RadoNuChallenge.h0 5 6 = 6 := by decide
theorem h0_neg : RadoNuChallenge.h0 5 6 ≠ 5 := by decide

theorem n1_aff : RadoNuChallenge.n1 5 6 = 18 := by decide
theorem n1_neg : RadoNuChallenge.n1 5 6 ≠ 17 := by decide

theorem j0_aff : RadoNuChallenge.j0 5 5 = 7 := by decide
theorem j0_neg : RadoNuChallenge.j0 5 5 ≠ 6 := by decide

theorem n2_aff : RadoNuChallenge.N2 5 5 = 20 := by decide
theorem n2_neg : RadoNuChallenge.N2 5 5 ≠ 19 := by decide

/-- Affirmative test: constant-`false` colouring has a monochromatic solution
`1 + 1 + 1 = 3 * 1` of `x + y + 1 = 3 z` in `[1, 1]`. -/
theorem hasMono_aff : RadoNuChallenge.HasMono 1 3 1 (fun _ => false) :=
  ⟨1, 1, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, rfl⟩

/-- Negative test: `x + y + 12 = 3 z` has no solution at all in `[1, 1]^3` (`14 ≠ 3`). -/
theorem hasMono_neg : ¬ RadoNuChallenge.HasMono 12 3 1 (fun _ => false) := by
  rintro ⟨x, y, z, hx, hy, hz, heq, -, -⟩
  omega

/-- Affirmative test: `Forced 1 3 1` holds via `x = y = z = 1`. -/
theorem forced_aff : RadoNuChallenge.Forced 1 3 1 := fun _ =>
  ⟨1, 1, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, rfl⟩

/-- Negative test: `c = 12, k = 3` is not forced at `n = 1`. -/
theorem forced_neg : ¬ RadoNuChallenge.Forced 12 3 1 := fun hf =>
  hasMono_neg (hf (fun _ => false))

/-- Affirmative test: `IsRado 1 3 1` holds (`Forced 1 3 1` and `¬ Forced 1 3 0`). -/
theorem isRado_aff : RadoNuChallenge.IsRado 1 3 1 := by
  refine ⟨forced_aff, fun n hn hf => ?_⟩
  obtain ⟨x, _, _, hx, _, _, _, _, _⟩ := hf (fun _ => false)
  omega

/-- Negative test: `R(1, 3) ≠ 2` since `n = 1 < 2` is already forced. -/
theorem isRado_neg : ¬ RadoNuChallenge.IsRado 1 3 2 := fun h =>
  h.2 1 (by decide) forced_aff

/-- Affirmative test: on `[1, 1]`, `x + y = 3 z + 1` has no solution (`2 ≠ 4`), so
the constant colouring is `Good 3 1 1`. -/
theorem good_aff : RadoNuChallenge.Good 3 1 1 (fun _ => false) := by
  intro x y z hx1 hx2 hy1 hy2 hz1 hz2 heq
  omega

/-- Negative test: on `[1, 2]`, `2 + 2 = 3 * 1 + 1` is monochromatic under constant `false`,
so constant `false` is not `Good 3 1 2`. -/
theorem good_neg : ¬ RadoNuChallenge.Good 3 1 2 (fun _ => false) := by
  intro hg
  exact hg 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ⟨rfl, rfl⟩

end RadoNu.Sanity
