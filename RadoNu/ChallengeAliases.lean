/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RadoNu.RadoNu
public import RadoNu.BoundaryValue

/-!
Public aliases under `namespace RadoNu` matching the exact theorem names
exported by `Challenge.lean` / `Solution.lean`.
-/

@[expose] public section

namespace RadoNu
open T2

/-- Least valid cutoff `ν(k)`: `c*(k) + 1` for odd `k`, `c*(k) + 2` for even `k`. -/
def nu (k : Nat) : Nat := if k % 2 = 1 then cstar k + 1 else cstar k + 2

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
      ¬ (col x = col y ∧ col y = col z)) :=
  R17_3_1 k hk

theorem reflected_forcing_large {k b : Nat} (hk : 3 ≤ k) (hb : k + 1 ≤ b)
    (hpar : k % 2 = 0 → b % 2 = 0) (col : Nat → Bool) :
    ¬ Good k b (n1 k b) col :=
  thm1 hk hb hpar col

theorem reflected_forcing_small {k b : Nat} (hk : 3 ≤ k) (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hpar : k % 2 = 0 → b % 2 = 0) (col : Nat → Bool) :
    ¬ Good k b (N2 k b) col :=
  thm2 hk hb1 hbk hpar col

theorem reflection_bridge {k c : Nat} (hk : 3 ≤ k) (hc : cstar k < c) (hval : Valid c k) :
    ∃ b, 1 ≤ b ∧ c = (k - 2) * (LB c k + 1) + b ∧ (k % 2 = 0 → b % 2 = 0) ∧
      (k + 1 ≤ b → n1 k b ≤ LB c k) ∧ (b ≤ k → N2 k b ≤ LB c k) :=
  lemmaA hk hc hval

theorem rado_last_exception_rado (k : Nat) (hk : 3 ≤ k) :
    (∀ c, cstar k < c → Valid c k → IsRado c k (LB c k)) ∧
      ¬ Forced (cstar k) k (LB (cstar k) k) ∧
      ∀ R, IsRado (cstar k) k R → LB (cstar k) k < R :=
  R17_3_1_rado k hk

theorem nu_least_valid (k : Nat) (hk : 3 ≤ k) :
    Valid (nu k) k ∧
      (∀ c, nu k ≤ c → Valid c k → IsRado c k (LB c k)) ∧
      ∀ v, Valid v k → (∀ c, v ≤ c → Valid c k → IsRado c k (LB c k)) → nu k ≤ v := by
  have hvc : Valid (cstar k) k := valid_cstar hk
  refine ⟨?_, ?_, ?_⟩
  · unfold nu Valid at *
    by_cases ho : k % 2 = 1
    · exact Or.inl ho
    · simp only [ho, ↓reduceIte]
      rcases hvc with h1 | h2
      · exact absurd h1 ho
      · exact Or.inr (by omega)
  · intro c hc hval
    have hgt : cstar k < nu k := by
      unfold nu
      by_cases ho : k % 2 = 1
      · simp only [ho, ↓reduceIte]; omega
      · simp only [ho, ↓reduceIte]; omega
    exact rado_eq_LB hk (by omega) hval
  · intro v hv hcut
    have hlt : cstar k < v := (nu_iff k hk v).mp hcut
    unfold nu Valid at *
    by_cases ho : k % 2 = 1
    · simp only [ho, ↓reduceIte]; omega
    · simp only [ho, ↓reduceIte]
      rcases hvc with h1 | h2
      · omega
      · rcases hv with h3 | h4
        · omega
        · omega

end RadoNu
