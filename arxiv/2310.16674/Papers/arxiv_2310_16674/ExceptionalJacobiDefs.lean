module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical

/-!
# Type I, II, and III $X_m$-Jacobi Polynomials (`arxiv-2310.16674`)

Formalizes Section II.3 definitions of type I, II, and III $X_m$-Jacobi exceptional orthogonal
polynomials (`\label{eq:j1}`--`\label{eq:j3}`) over any characteristic-zero field `K`,
reflection symmetry between types I and II, and sharp monicity and degree theorems with explicit
pole counterexamples.

## Main declarations

* `Papers.arxiv_2310_16674.xJacobiI`, `xJacobiI_def`, `monic_xJacobiI`, `natDegree_xJacobiI`,
  `xJacobiI_pole_sharpness`
* `Papers.arxiv_2310_16674.xJacobiII`, `xJacobiII_def`, `xJacobiII_eq_comp_neg_xJacobiI`,
  `monic_xJacobiII`, `natDegree_xJacobiII`, `xJacobiII_pole_sharpness`
* `Papers.arxiv_2310_16674.xJacobiIII`, `xJacobiIII_def`, `xJacobiIII_zero`,
  `xJacobiIII_of_ge`, `xJacobiIII_of_missing`, `monic_xJacobiIII`, `natDegree_xJacobiIII`,
  `xJacobiIII_pole_sharpness`

## Source correspondence

* `main.tex`, Section II.3 (`\label{eq:j1}`--`\label{eq:j3}`,
  lines 240--276).

## Formalization Notes

* `xJacobiI_pole_sharpness`, `xJacobiII_pole_sharpness`, and `xJacobiIII_pole_sharpness` witness the
  parameter poles documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_16674

section XJacobi

variable (K : Type*) [Field K] [CharZero K]

/-- Type-I $X_m$-Jacobi polynomial `\widehat{P}_n^{(\mathrm{I}, m)}(X; α, β)`, monic of degree
`n + m` away from poles:
`(β + n - m)⁻¹ (P_m^{(α,-β)}(X) (n (1 + X) P_{n-1}^{(α+1,β+1)}(X) + β P_n^{(α,β)}(X))`
`- m (1 + X) P_{m-1}^{(α+1,-β+1)}(X) P_n^{(α,β)}(X))`. -/
noncomputable def xJacobiI (α β : K) (m n : ℕ) : K[X] :=
  C ((β + (n : K) - (m : K))⁻¹) *
    (monicJacobi K α (-β) m *
        (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) +
          C β * monicJacobi K α β n) -
      C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) * monicJacobi K α β n)

/-- Definitional expansion of `xJacobiI`. -/
theorem xJacobiI_def (α β : K) (m n : ℕ) :
    xJacobiI K α β m n =
      C ((β + (n : K) - (m : K))⁻¹) *
        (monicJacobi K α (-β) m *
            (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) +
              C β * monicJacobi K α β n) -
          C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) * monicJacobi K α β n) :=
  rfl

/-- Type-II $X_m$-Jacobi polynomial `\widehat{P}_n^{(\mathrm{II}, m)}(X; α, β)`, monic of degree
`n + m` away from poles:
`(m - n - α)⁻¹ (P_m^{(-α,β)}(X) (n (1 - X) P_{n-1}^{(α+1,β+1)}(X) - α P_n^{(α,β)}(X))`
`- m (1 - X) P_{m-1}^{(-α+1,β+1)}(X) P_n^{(α,β)}(X))`. -/
noncomputable def xJacobiII (α β : K) (m n : ℕ) : K[X] :=
  C (((m : K) - (n : K) - α)⁻¹) *
    (monicJacobi K (-α) β m *
        (C (n : K) * (1 - X) * monicJacobi K (α + 1) (β + 1) (n - 1) -
          C α * monicJacobi K α β n) -
      C (m : K) * (1 - X) * monicJacobi K (-α + 1) (β + 1) (m - 1) * monicJacobi K α β n)

/-- Definitional expansion of `xJacobiII`. -/
theorem xJacobiII_def (α β : K) (m n : ℕ) :
    xJacobiII K α β m n =
      C (((m : K) - (n : K) - α)⁻¹) *
        (monicJacobi K (-α) β m *
            (C (n : K) * (1 - X) * monicJacobi K (α + 1) (β + 1) (n - 1) -
              C α * monicJacobi K α β n) -
          C (m : K) * (1 - X) * monicJacobi K (-α + 1) (β + 1) (m - 1) * monicJacobi K α β n) :=
  rfl

/-- Type-III $X_m$-Jacobi polynomial `\widehat{P}_n^{(\mathrm{III}, m)}(X; α, β)`, equal to `1` at
`n = 0`, `0` on `1 ≤ n ≤ m`, and
`(α + β + n - 2m - 1)⁻¹ ((α + β + n - m - 1) P_m^{(-α,-β)}(X) P_{n-m}^{(α-1,β-1)}(X)`
`+ m (1 - X^2) P_{m-1}^{(-α+1,-β+1)}(X) P_{n-m-1}^{(α,β)}(X))` for `m + 1 ≤ n`. -/
noncomputable def xJacobiIII (α β : K) (m n : ℕ) : K[X] :=
  if n = 0 then 1
  else if m + 1 ≤ n then
    C ((α + β + (n : K) - 2 * (m : K) - 1)⁻¹) *
      (C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
          monicJacobi K (α - 1) (β - 1) (n - m) +
        C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
          monicJacobi K α β (n - m - 1))
  else 0

/-- Definitional expansion of `xJacobiIII`. -/
theorem xJacobiIII_def (α β : K) (m n : ℕ) :
    xJacobiIII K α β m n =
      if n = 0 then 1
      else if m + 1 ≤ n then
        C ((α + β + (n : K) - 2 * (m : K) - 1)⁻¹) *
          (C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
              monicJacobi K (α - 1) (β - 1) (n - m) +
            C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
              monicJacobi K α β (n - m - 1))
      else 0 :=
  rfl

/-- At `n = 0`, `xJacobiIII K α β m 0 = 1`. -/
@[simp, grind =]
theorem xJacobiIII_zero (α β : K) (m : ℕ) : xJacobiIII K α β m 0 = 1 := by
  simp [xJacobiIII_def]

/-- Branch expansion of `xJacobiIII` for `m + 1 ≤ n`. -/
theorem xJacobiIII_of_ge (α β : K) {m n : ℕ} (h : m + 1 ≤ n) :
    xJacobiIII K α β m n =
      C ((α + β + (n : K) - 2 * (m : K) - 1)⁻¹) *
        (C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
            monicJacobi K (α - 1) (β - 1) (n - m) +
          C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
            monicJacobi K α β (n - m - 1)) := by
  have hn0 : n ≠ 0 := by omega
  simp [xJacobiIII_def, hn0, h]

/-- Vanishing of `xJacobiIII` on the `m` missing degrees `1 ≤ n ≤ m`. -/
theorem xJacobiIII_of_missing (α β : K) {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    xJacobiIII K α β m n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ m + 1 ≤ n := by omega
  simp [xJacobiIII_def, hn0, hnot]

/-- Type-I / type-II $X_m$-Jacobi reflection symmetry:
`xJacobiII K α β m n = C ((-1 : K) ^ (n + m)) * (xJacobiI K β α m n).comp (-X)`. -/
theorem xJacobiII_eq_comp_neg_xJacobiI (α β : K) (m n : ℕ) :
    xJacobiII K α β m n = C ((-1 : K) ^ (n + m)) * (xJacobiI K β α m n).comp (-X) := by
  rw [xJacobiII_def, xJacobiI_def]
  simp only [mul_comp, C_comp, sub_comp, add_comp, one_comp, X_comp, monicJacobi_comp_neg_X]
  have h1 : C ((-1 : K) ^ (n + m)) * C ((α + (n : K) - (m : K))⁻¹) =
      C (((m : K) - (n : K) - α)⁻¹) * C (-((-1 : K) ^ (n + m))) := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [show α + (n : K) - (m : K) = -((m : K) - (n : K) - α) by ring, inv_neg]; ring
  rw [← mul_assoc _ (C ((α + (n : K) - (m : K))⁻¹)), h1, mul_assoc (C (((m : K) - (n : K) - α)⁻¹))]
  congr 1
  have hsq : (-1 : K) ^ (n + m) * (-1 : K) ^ (n + m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hT2 : -((-1 : K) ^ (n + m)) * ((-1 : K) ^ m * (-1 : K) ^ n) = -1 := by
    rw [← pow_add, add_comm m n]
    calc -((-1 : K) ^ (n + m)) * (-1 : K) ^ (n + m)
        = -((-1 : K) ^ (n + m) * (-1 : K) ^ (n + m)) := by ring
      _ = -1 := by rw [hsq]
  have hc1 : C (-((-1 : K) ^ (n + m))) * C (n : K) *
      C ((-1 : K) ^ m) * C ((-1 : K) ^ (n - 1)) = C (n : K) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    cases n with
    | zero => simp
    | succ k =>
      have hT1 : -((-1 : K) ^ ((k + 1) + m)) * ((-1 : K) ^ m * (-1 : K) ^ ((k + 1) - 1)) = 1 := by
        rw [Nat.add_sub_cancel, ← pow_add, show m + k = k + m by omega,
          show k + 1 + m = k + m + 1 by omega, pow_succ]
        calc -((-1 : K) ^ (k + m) * (-1)) * (-1 : K) ^ (k + m)
            = (-1 : K) ^ (k + m) * (-1 : K) ^ (k + m) := by ring
          _ = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc -((-1 : K) ^ ((k + 1) + m)) * ((k + 1 : ℕ) : K) * (-1 : K) ^ m *
            (-1 : K) ^ ((k + 1) - 1)
          = ((k + 1 : ℕ) : K) *
              (-((-1 : K) ^ ((k + 1) + m)) * ((-1 : K) ^ m * (-1 : K) ^ ((k + 1) - 1))) := by ring
        _ = ((k + 1 : ℕ) : K) := by rw [hT1, mul_one]
  have hc2 : C (-((-1 : K) ^ (n + m))) * C α * C ((-1 : K) ^ m) * C ((-1 : K) ^ n) = -C α := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_neg]; congr 1
    calc -((-1 : K) ^ (n + m)) * α * (-1 : K) ^ m * (-1 : K) ^ n
        = α * (-((-1 : K) ^ (n + m)) * ((-1 : K) ^ m * (-1 : K) ^ n)) := by ring
      _ = -α := by rw [hT2, mul_neg_one]
  have hc3 : C (-((-1 : K) ^ (n + m))) * C (m : K) * C ((-1 : K) ^ (m - 1)) * C ((-1 : K) ^ n) =
      C (m : K) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    cases m with
    | zero => simp
    | succ k =>
      have hT3 : -((-1 : K) ^ (n + (k + 1))) * ((-1 : K) ^ ((k + 1) - 1) * (-1 : K) ^ n) = 1 := by
        rw [Nat.add_sub_cancel, ← pow_add, show k + n = n + k by omega,
          show n + (k + 1) = n + k + 1 by omega, pow_succ]
        calc -((-1 : K) ^ (n + k) * (-1)) * (-1 : K) ^ (n + k)
            = (-1 : K) ^ (n + k) * (-1 : K) ^ (n + k) := by ring
          _ = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc -((-1 : K) ^ (n + (k + 1))) * ((k + 1 : ℕ) : K) * (-1 : K) ^ ((k + 1) - 1) *
            (-1 : K) ^ n
          = ((k + 1 : ℕ) : K) *
              (-((-1 : K) ^ (n + (k + 1))) * ((-1 : K) ^ ((k + 1) - 1) * (-1 : K) ^ n)) := by ring
        _ = ((k + 1 : ℕ) : K) := by rw [hT3, mul_one]
  have hsub : (1 : K[X]) + -X = 1 - X := by ring
  rw [hsub]
  let P1 : K[X] := (1 - X) * monicJacobi K (-α) β m * monicJacobi K (α + 1) (β + 1) (n - 1)
  let P2 : K[X] := monicJacobi K (-α) β m * monicJacobi K α β n
  let P3 : K[X] := (1 - X) * monicJacobi K (-α + 1) (β + 1) (m - 1) * monicJacobi K α β n
  have hL : C (-((-1 : K) ^ (n + m))) *
        (((-1 : K[X]) ^ m * monicJacobi K (-α) β m) *
            (C (n : K) * (1 - X) * ((-1 : K[X]) ^ (n - 1) *
                monicJacobi K (α + 1) (β + 1) (n - 1)) +
              C α * ((-1 : K[X]) ^ n * monicJacobi K α β n)) -
          C (m : K) * (1 - X) *
              ((-1 : K[X]) ^ (m - 1) * monicJacobi K (-α + 1) (β + 1) (m - 1)) *
            ((-1 : K[X]) ^ n * monicJacobi K α β n)) =
      (C (-((-1 : K) ^ (n + m))) * C (n : K) * C ((-1 : K) ^ m) * C ((-1 : K) ^ (n - 1))) * P1 +
      (C (-((-1 : K) ^ (n + m))) * C α * C ((-1 : K) ^ m) * C ((-1 : K) ^ n)) * P2 -
      (C (-((-1 : K) ^ (n + m))) * C (m : K) * C ((-1 : K) ^ (m - 1)) * C ((-1 : K) ^ n)) * P3 := by
    dsimp [P1, P2, P3]
    have hmC : ((-1 : K[X]) ^ m) = C ((-1 : K) ^ m) := by simp
    have hn1C : ((-1 : K[X]) ^ (n - 1)) = C ((-1 : K) ^ (n - 1)) := by simp
    have hnC : ((-1 : K[X]) ^ n) = C ((-1 : K) ^ n) := by simp
    have hm1C : ((-1 : K[X]) ^ (m - 1)) = C ((-1 : K) ^ (m - 1)) := by simp
    rw [hmC, hn1C, hnC, hm1C]
    ring
  have hR : monicJacobi K (-α) β m *
        (C (n : K) * (1 - X) * monicJacobi K (α + 1) (β + 1) (n - 1) -
          C α * monicJacobi K α β n) -
      C (m : K) * (1 - X) * monicJacobi K (-α + 1) (β + 1) (m - 1) * monicJacobi K α β n =
      C (n : K) * P1 - C α * P2 - C (m : K) * P3 := by
    dsimp [P1, P2, P3]; ring
  rw [hR, hL, hc1, hc2, hc3]
  ring

private lemma xJacobiI_num_degree_coeff (α β : K) (m n : ℕ)
    (h1 : Ring.choose (α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    let P : K[X] := monicJacobi K α (-β) m *
      (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) + C β * monicJacobi K α β n)
    let Q : K[X] := C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) *
      monicJacobi K α β n
    (P - Q).degree ≤ ((n + m : ℕ) : WithBot ℕ) ∧
      (P - Q).coeff (n + m) = β + (n : K) - (m : K) := by
  let P : K[X] := monicJacobi K α (-β) m *
    (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) + C β * monicJacobi K α β n)
  let Q : K[X] := C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) *
    monicJacobi K α β n
  have hm_deg : (monicJacobi K α (-β) m).degree = (m : WithBot ℕ) :=
    degree_monicJacobi (by convert h1 using 2; ring)
  have hm_nd : (monicJacobi K α (-β) m).natDegree = m :=
    natDegree_monicJacobi (by convert h1 using 2; ring)
  have hm_mon : (monicJacobi K α (-β) m).Monic :=
    monic_monicJacobi (by convert h1 using 2; ring)
  have hn_deg : (monicJacobi K α β n).degree = (n : WithBot ℕ) := degree_monicJacobi h2
  have hn_nd : (monicJacobi K α β n).natDegree = n := natDegree_monicJacobi h2
  have hn_mon : (monicJacobi K α β n).Monic := monic_monicJacobi h2
  have h1X_deg : (1 + X : K[X]).degree ≤ (1 : WithBot ℕ) :=
    (degree_add_le 1 X).trans (max_le (degree_one_le.trans (by simp)) (by rw [degree_X]))
  have h1X_mon : (1 + X : K[X]).Monic := by
    rw [add_comm]; exact monic_X_add_C (1 : K)
  have h1X_nd : (1 + X : K[X]).natDegree = 1 := by
    rw [add_comm]; exact natDegree_X_add_C (1 : K)
  have hP1_deg : (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1)).degree ≤
      (n : WithBot ℕ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, map_zero, zero_mul, degree_zero]; exact bot_le
    · have hch_n1 : Ring.choose (α + 1 + (β + 1) + 2 * ((n - 1 : ℕ) : K)) (n - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h2 ⊢
        intro k hk h0
        apply h2 (k + 1) (by omega)
        rw [Nat.cast_sub hn_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have d1 : (C (n : K) * (1 + X)).degree ≤ (1 : WithBot ℕ) := by
        simpa only [zero_add] using degree_mul_le_of_le (degree_C_le (a := (n : K))) h1X_deg
      refine (degree_mul_le _ _).trans ?_
      rw [degree_monicJacobi hch_n1]
      exact (add_le_add d1 le_rfl).trans (by exact_mod_cast (by omega : 1 + (n - 1) ≤ n))
  have hP2_deg : (C β * monicJacobi K α β n).degree ≤ (n : WithBot ℕ) := by
    refine (degree_mul_le _ _).trans ?_
    rw [hn_deg]
    simpa only [zero_add] using add_le_add (degree_C_le (a := β)) le_rfl
  have hP_deg : P.degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
    dsimp [P]
    refine (degree_mul_le _ _).trans ?_
    rw [hm_deg, show ((n + m : ℕ) : WithBot ℕ) = (m : WithBot ℕ) + (n : WithBot ℕ) by
      push_cast; ring]
    exact add_le_add le_rfl ((degree_add_le _ _).trans (max_le hP1_deg hP2_deg))
  have h1' : Ring.choose (α + (-β) + 2 * (m : K)) m ≠ 0 := by convert h1 using 2; ring
  have hQ_deg : Q.degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
    dsimp [Q]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, map_zero, zero_mul, degree_zero]; exact bot_le
    · have hch_m1 : Ring.choose (α + 1 + (-β + 1) + 2 * ((m - 1 : ℕ) : K)) (m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h1' ⊢
        intro k hk h0
        apply h1' (k + 1) (by omega)
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have d1 : (C (m : K) * (1 + X)).degree ≤ (1 : WithBot ℕ) := by
        simpa only [zero_add] using degree_mul_le_of_le (degree_C_le (a := (m : K))) h1X_deg
      have d2 : (C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1)).degree ≤
          (m : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        rw [degree_monicJacobi hch_m1]
        exact (add_le_add d1 le_rfl).trans (by exact_mod_cast (by omega : 1 + (m - 1) ≤ m))
      refine (degree_mul_le _ _).trans ?_
      rw [hn_deg, show ((n + m : ℕ) : WithBot ℕ) = (m : WithBot ℕ) + (n : WithBot ℕ) by
        push_cast; ring]
      exact add_le_add d2 le_rfl
  have hP1_coeff : (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1)).coeff n =
      (n : K) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hch_n1 : Ring.choose (α + 1 + (β + 1) + 2 * ((n - 1 : ℕ) : K)) (n - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h2 ⊢
        intro k hk h0
        apply h2 (k + 1) (by omega)
        rw [Nat.cast_sub hn_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have hm_1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (β + 1) (n - 1)).Monic :=
        h1X_mon.mul (monic_monicJacobi hch_n1)
      have hd_1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (β + 1) (n - 1)).natDegree = n := by
        rw [natDegree_mul h1X_mon.ne_zero (monicJacobi_ne_zero hch_n1), h1X_nd,
          natDegree_monicJacobi hch_n1]
        omega
      rw [mul_assoc (C (n : K)), coeff_C_mul]
      have hcoeff_1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (β + 1) (n - 1)).coeff n = 1 := by
        have hlc := hm_1X.coeff_natDegree
        convert hlc using 2; exact hd_1X.symm
      rw [hcoeff_1X, mul_one]
  have hP2_coeff : (C β * monicJacobi K α β n).coeff n = β := by
    rw [coeff_C_mul]
    have hcoeff_n : (monicJacobi K α β n).coeff n = 1 := by
      have hlc := hn_mon.coeff_natDegree
      convert hlc using 2; exact hn_nd.symm
    rw [hcoeff_n, mul_one]
  have hP_coeff : P.coeff (n + m) = (n : K) + β := by
    dsimp [P]
    have hsum_deg : (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) +
        C β * monicJacobi K α β n).natDegree ≤ n :=
      natDegree_le_of_degree_le ((degree_add_le _ _).trans (max_le hP1_deg hP2_deg))
    rw [add_comm n m, coeff_mul_add_eq_of_natDegree_le hm_nd.le hsum_deg]
    have hm_c : (monicJacobi K α (-β) m).coeff m = 1 := by
      have hlc := hm_mon.coeff_natDegree
      convert hlc using 2; exact hm_nd.symm
    rw [hm_c, one_mul, coeff_add, hP1_coeff, hP2_coeff]
  have hQ_coeff : Q.coeff (n + m) = (m : K) := by
    dsimp [Q]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hch_m1 : Ring.choose (α + 1 + (-β + 1) + 2 * ((m - 1 : ℕ) : K)) (m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h1' ⊢
        intro k hk h0
        apply h1' (k + 1) (by omega)
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have hm_1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (-β + 1) (m - 1)).Monic :=
        h1X_mon.mul (monic_monicJacobi hch_m1)
      have hd_1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (-β + 1) (m - 1)).natDegree = m := by
        rw [natDegree_mul h1X_mon.ne_zero (monicJacobi_ne_zero hch_m1), h1X_nd,
          natDegree_monicJacobi hch_m1]
        omega
      have hQ1_deg : (C (m : K) * ((1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1))).natDegree ≤
          m := by
        rw [natDegree_C_mul (by exact_mod_cast hm_pos.ne'), hd_1X]
      rw [mul_assoc (C (m : K)), add_comm n m,
        coeff_mul_add_eq_of_natDegree_le hQ1_deg hn_nd.le]
      have hQ1_c : (C (m : K) * ((1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1))).coeff m =
          (m : K) := by
        rw [coeff_C_mul]
        have hc1X : ((1 + X : K[X]) * monicJacobi K (α + 1) (-β + 1) (m - 1)).coeff m = 1 := by
          have hlc := hm_1X.coeff_natDegree
          convert hlc using 2; exact hd_1X.symm
        rw [hc1X, mul_one]
      have hn_c : (monicJacobi K α β n).coeff n = 1 := by
        have hlc := hn_mon.coeff_natDegree
        convert hlc using 2; exact hn_nd.symm
      rw [hQ1_c, hn_c, mul_one]
  refine ⟨(degree_sub_le P Q).trans (max_le hP_deg hQ_deg), ?_⟩
  rw [coeff_sub, hP_coeff, hQ_coeff]; ring

/-- Away from poles (`Ring.choose (α - β + 2m) m ≠ 0`, `Ring.choose (α + β + 2n) n ≠ 0`,
and `β + n - m ≠ 0`), `xJacobiI K α β m n` is monic. -/
theorem monic_xJacobiI {α β : K} {m n : ℕ}
    (h1 : Ring.choose (α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (hden : β + (n : K) - (m : K) ≠ 0) :
    (xJacobiI K α β m n).Monic := by
  have haux := xJacobiI_num_degree_coeff K α β m n h1 h2
  let P : K[X] := monicJacobi K α (-β) m *
    (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) + C β * monicJacobi K α β n)
  let Q : K[X] := C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) *
    monicJacobi K α β n
  have hnd : (P - Q).natDegree = n + m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
    rw [haux.2]; exact hden
  have hlc : (P - Q).leadingCoeff = β + (n : K) - (m : K) := by
    rw [leadingCoeff, hnd, haux.2]
  rw [xJacobiI_def]
  change (C ((β + (n : K) - (m : K))⁻¹) * (P - Q)).Monic
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hden]

/-- Away from poles, `(xJacobiI K α β m n).natDegree = n + m`. -/
theorem natDegree_xJacobiI {α β : K} {m n : ℕ}
    (h1 : Ring.choose (α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (hden : β + (n : K) - (m : K) ≠ 0) :
    (xJacobiI K α β m n).natDegree = n + m := by
  have haux := xJacobiI_num_degree_coeff K α β m n h1 h2
  let P : K[X] := monicJacobi K α (-β) m *
    (C (n : K) * (1 + X) * monicJacobi K (α + 1) (β + 1) (n - 1) + C β * monicJacobi K α β n)
  let Q : K[X] := C (m : K) * (1 + X) * monicJacobi K (α + 1) (-β + 1) (m - 1) *
    monicJacobi K α β n
  have hnd : (P - Q).natDegree = n + m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
    rw [haux.2]; exact hden
  rw [xJacobiI_def, natDegree_C_mul (inv_ne_zero hden)]
  exact hnd

/-- Pole sharpness for `xJacobiI`: at `α = 0, β = 1, m = 1, n = 0`, `β + n - m = 0`, so
`xJacobiI K 0 1 1 0 = 0` is neither monic nor of degree `0 + 1`. -/
theorem xJacobiI_pole_sharpness :
    (1 : K) + ((0 : ℕ) : K) - ((1 : ℕ) : K) = 0 ∧
      xJacobiI K 0 1 1 0 = 0 ∧ ¬ (xJacobiI K 0 1 1 0).Monic ∧
        (xJacobiI K 0 1 1 0).natDegree ≠ 0 + 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp [xJacobiI_def]
  · simp [xJacobiI_def]
  · simp [xJacobiI_def]

/-- Away from poles (`Ring.choose (β - α + 2m) m ≠ 0`, `Ring.choose (α + β + 2n) n ≠ 0`,
and `m - n - α ≠ 0`), `xJacobiII K α β m n` is monic. -/
theorem monic_xJacobiII {α β : K} {m n : ℕ}
    (h1 : Ring.choose (β - α + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (hden : (m : K) - (n : K) - α ≠ 0) :
    (xJacobiII K α β m n).Monic := by
  rw [xJacobiII_eq_comp_neg_xJacobiI]
  have h1' : Ring.choose (β - α + 2 * (m : K)) m ≠ 0 := h1
  have h2' : Ring.choose (β + α + 2 * (n : K)) n ≠ 0 := by convert h2 using 2; ring
  have hden' : α + (n : K) - (m : K) ≠ 0 := fun hz ↦ hden (by linear_combination -hz)
  have hmon := monic_xJacobiI K h1' h2' hden'
  have hnd := natDegree_xJacobiI K h1' h2' hden'
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq, hnd, hmon.leadingCoeff,
    mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Away from poles, `(xJacobiII K α β m n).natDegree = n + m`. -/
theorem natDegree_xJacobiII {α β : K} {m n : ℕ}
    (h1 : Ring.choose (β - α + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (hden : (m : K) - (n : K) - α ≠ 0) :
    (xJacobiII K α β m n).natDegree = n + m := by
  rw [xJacobiII_eq_comp_neg_xJacobiI]
  have h2' : Ring.choose (β + α + 2 * (n : K)) n ≠ 0 := by convert h2 using 2; ring
  have hden' : α + (n : K) - (m : K) ≠ 0 := fun hz ↦ hden (by linear_combination -hz)
  rw [natDegree_C_mul (pow_ne_zero (n + m) (by norm_num)), natDegree_comp,
    natDegree_xJacobiI K h1 h2' hden', natDegree_neg, natDegree_X, mul_one]

/-- Pole sharpness for `xJacobiII`: at `α = 1, β = 0, m = 1, n = 0`, `m - n - α = 0`, so
`xJacobiII K 1 0 1 0 = 0` is neither monic nor of degree `0 + 1`. -/
theorem xJacobiII_pole_sharpness :
    ((1 : ℕ) : K) - ((0 : ℕ) : K) - (1 : K) = 0 ∧
      xJacobiII K 1 0 1 0 = 0 ∧ ¬ (xJacobiII K 1 0 1 0).Monic ∧
        (xJacobiII K 1 0 1 0).natDegree ≠ 0 + 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp [xJacobiII_def]
  · simp [xJacobiII_def]
  · simp [xJacobiII_def]

private lemma xJacobiIII_num_degree_coeff (α β : K) {m n : ℕ} (h : m + 1 ≤ n)
    (h1 : Ring.choose (-α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β - 2 + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0) :
    let A : K[X] := C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
      monicJacobi K (α - 1) (β - 1) (n - m)
    let B : K[X] := C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
      monicJacobi K α β (n - m - 1)
    (A + B).degree ≤ (n : WithBot ℕ) ∧
      (A + B).coeff n = α + β + (n : K) - 2 * (m : K) - 1 := by
  let A : K[X] := C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
    monicJacobi K (α - 1) (β - 1) (n - m)
  let B : K[X] := C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
    monicJacobi K α β (n - m - 1)
  have hm_deg : (monicJacobi K (-α) (-β) m).degree = (m : WithBot ℕ) :=
    degree_monicJacobi (by convert h1 using 2; ring)
  have hm_nd : (monicJacobi K (-α) (-β) m).natDegree = m :=
    natDegree_monicJacobi (by convert h1 using 2; ring)
  have hm_mon : (monicJacobi K (-α) (-β) m).Monic :=
    monic_monicJacobi (by convert h1 using 2; ring)
  have hnm_deg : (monicJacobi K (α - 1) (β - 1) (n - m)).degree = ((n - m : ℕ) : WithBot ℕ) :=
    degree_monicJacobi (by convert h2 using 2; ring)
  have hnm_nd : (monicJacobi K (α - 1) (β - 1) (n - m)).natDegree = n - m :=
    natDegree_monicJacobi (by convert h2 using 2; ring)
  have hnm_mon : (monicJacobi K (α - 1) (β - 1) (n - m)).Monic :=
    monic_monicJacobi (by convert h2 using 2; ring)
  have hA_deg : A.degree ≤ (n : WithBot ℕ) := by
    dsimp [A]
    rw [mul_assoc]
    refine (degree_mul_le _ _).trans ?_
    have hd : (monicJacobi K (-α) (-β) m * monicJacobi K (α - 1) (β - 1) (n - m)).degree ≤
        (n : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      rw [hm_deg, hnm_deg]
      exact_mod_cast (by omega : m + (n - m) ≤ n)
    simpa only [zero_add] using add_le_add (degree_C_le (a := α + β + (n : K) - (m : K) - 1)) hd
  have hA_coeff : A.coeff n = α + β + (n : K) - (m : K) - 1 := by
    dsimp [A]
    have hprod_mon : (monicJacobi K (-α) (-β) m *
        monicJacobi K (α - 1) (β - 1) (n - m)).Monic := hm_mon.mul hnm_mon
    have hprod_nd : (monicJacobi K (-α) (-β) m *
        monicJacobi K (α - 1) (β - 1) (n - m)).natDegree = n := by
      rw [natDegree_mul hm_mon.ne_zero hnm_mon.ne_zero, hm_nd, hnm_nd]; omega
    rw [mul_assoc, coeff_C_mul]
    have hcoeff_prod : (monicJacobi K (-α) (-β) m *
        monicJacobi K (α - 1) (β - 1) (n - m)).coeff n = 1 := by
      have hlc := hprod_mon.coeff_natDegree
      convert hlc using 2; exact hprod_nd.symm
    rw [hcoeff_prod, mul_one]
  have h1X2_eq : (1 - X ^ 2 : K[X]) = -(X ^ 2 - C 1) := by simp
  have hX2_mon : (X ^ 2 - C (1 : K)).Monic := monic_X_pow_sub_C (1 : K) (by norm_num)
  have hX2_nd : (X ^ 2 - C (1 : K)).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (1 : K))
  have h1X2_deg : (1 - X ^ 2 : K[X]).degree ≤ (2 : WithBot ℕ) := by
    rw [h1X2_eq, degree_neg, degree_eq_natDegree hX2_mon.ne_zero, hX2_nd]
    exact le_rfl
  have h1X2_lc : (1 - X ^ 2 : K[X]).leadingCoeff = -1 := by
    rw [h1X2_eq, leadingCoeff_neg, hX2_mon.leadingCoeff]
  have h1X2_nd : (1 - X ^ 2 : K[X]).natDegree = 2 := by
    rw [h1X2_eq, natDegree_neg, hX2_nd]
  have h1' : Ring.choose ((-α) + (-β) + 2 * (m : K)) m ≠ 0 := by convert h1 using 2; ring
  have h2' : Ring.choose ((α - 1) + (β - 1) + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0 := by
    convert h2 using 2; ring
  have hB_deg : B.degree ≤ (n : WithBot ℕ) := by
    dsimp [B]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, map_zero, zero_mul, degree_zero]; exact bot_le
    · have hch_m1 : Ring.choose (-α + 1 + (-β + 1) + 2 * ((m - 1 : ℕ) : K)) (m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h1' ⊢
        intro k hk h0
        apply h1' (k + 1) (by omega)
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have hch_nm1 : Ring.choose (α + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h2' ⊢
        intro k hk h0
        apply h2' (k + 1) (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_one] at h0
        push_cast; linear_combination h0
      have d1 : (C (m : K) * (1 - X ^ 2)).degree ≤ (2 : WithBot ℕ) := by
        simpa only [zero_add] using degree_mul_le_of_le (degree_C_le (a := (m : K))) h1X2_deg
      have d2 : (C (m : K) * (1 - X ^ 2) *
          monicJacobi K (-α + 1) (-β + 1) (m - 1)).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        rw [degree_monicJacobi hch_m1]
        have hm1le : 2 + (m - 1) ≤ m + 1 := by omega
        calc (C (m : K) * (1 - X ^ 2)).degree + ((m - 1 : ℕ) : WithBot ℕ)
            ≤ (2 : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) := add_le_add d1 le_rfl
          _ = ((2 + (m - 1) : ℕ) : WithBot ℕ) := by push_cast; ring
          _ ≤ ((m + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hm1le
      refine (degree_mul_le _ _).trans ?_
      rw [degree_monicJacobi hch_nm1]
      have hmnle : m + 1 + (n - m - 1) ≤ n := by omega
      calc (C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1)).degree +
            ((n - m - 1 : ℕ) : WithBot ℕ)
          ≤ ((m + 1 : ℕ) : WithBot ℕ) + ((n - m - 1 : ℕ) : WithBot ℕ) := add_le_add d2 le_rfl
        _ = ((m + 1 + (n - m - 1) : ℕ) : WithBot ℕ) := by push_cast; ring
        _ ≤ (n : WithBot ℕ) := by exact_mod_cast hmnle
  have hB_coeff : B.coeff n = -(m : K) := by
    dsimp [B]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hch_m1 : Ring.choose (-α + 1 + (-β + 1) + 2 * ((m - 1 : ℕ) : K)) (m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h1' ⊢
        intro k hk h0
        apply h1' (k + 1) (by omega)
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at h0
        push_cast; linear_combination h0
      have hch_nm1 : Ring.choose (α + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) ≠ 0 := by
        rw [ringChoose_jacobi_ne_zero_iff] at h2' ⊢
        intro k hk h0
        apply h2' (k + 1) (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_one] at h0
        push_cast; linear_combination h0
      have hm1_mon := monic_monicJacobi hch_m1
      have hm1_nd := natDegree_monicJacobi hch_m1
      have hnm1_mon := monic_monicJacobi hch_nm1
      have hnm1_nd := natDegree_monicJacobi hch_nm1
      have h1X2_ne : (1 - X ^ 2 : K[X]) ≠ 0 := fun hz ↦ by
        rw [hz, leadingCoeff_zero] at h1X2_lc; norm_num at h1X2_lc
      have hp_nd : ((1 - X ^ 2 : K[X]) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
          monicJacobi K α β (n - m - 1)).natDegree = n := by
        rw [natDegree_mul (mul_ne_zero h1X2_ne hm1_mon.ne_zero) hnm1_mon.ne_zero,
          natDegree_mul h1X2_ne hm1_mon.ne_zero, h1X2_nd, hm1_nd, hnm1_nd]
        omega
      have hp_lc : ((1 - X ^ 2 : K[X]) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
          monicJacobi K α β (n - m - 1)).leadingCoeff = -1 := by
        rw [leadingCoeff_mul, leadingCoeff_mul, h1X2_lc, hm1_mon.leadingCoeff,
          hnm1_mon.leadingCoeff, mul_one, mul_one]
      have hp_coeff : ((1 - X ^ 2 : K[X]) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
          monicJacobi K α β (n - m - 1)).coeff n = -1 := by
        convert hp_lc using 2; rw [leadingCoeff, hp_nd]
      rw [mul_assoc (C (m : K)), mul_assoc (C (m : K)), coeff_C_mul, hp_coeff, mul_neg_one]
  refine ⟨(degree_add_le A B).trans (max_le hA_deg hB_deg), ?_⟩
  rw [coeff_add, hA_coeff, hB_coeff]; ring

/-- Away from poles (`Ring.choose (-α - β + 2m) m ≠ 0`,
`Ring.choose (α + β - 2 + 2(n - m)) (n - m) ≠ 0`, and `α + β + n - 2m - 1 ≠ 0`),
`xJacobiIII K α β m n` is monic on every valid degree `n = 0 ∨ m + 1 ≤ n`. -/
theorem monic_xJacobiIII {α β : K} {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n)
    (h1 : Ring.choose (-α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β - 2 + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0)
    (hden : α + β + (n : K) - 2 * (m : K) - 1 ≠ 0) :
    (xJacobiIII K α β m n).Monic := by
  rcases hn with rfl | h
  · simp
  · have haux := xJacobiIII_num_degree_coeff K α β h h1 h2
    let A : K[X] := C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
      monicJacobi K (α - 1) (β - 1) (n - m)
    let B : K[X] := C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
      monicJacobi K α β (n - m - 1)
    have hnd : (A + B).natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
      rw [haux.2]; exact hden
    have hlc : (A + B).leadingCoeff = α + β + (n : K) - 2 * (m : K) - 1 := by
      rw [leadingCoeff, hnd, haux.2]
    rw [xJacobiIII_of_ge K α β h]
    change (C ((α + β + (n : K) - 2 * (m : K) - 1)⁻¹) * (A + B)).Monic
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hden]

/-- Away from poles, `(xJacobiIII K α β m n).natDegree = n` for every `n = 0 ∨ m + 1 ≤ n`. -/
theorem natDegree_xJacobiIII {α β : K} {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n)
    (h1 : Ring.choose (-α - β + 2 * (m : K)) m ≠ 0)
    (h2 : Ring.choose (α + β - 2 + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0)
    (hden : α + β + (n : K) - 2 * (m : K) - 1 ≠ 0) :
    (xJacobiIII K α β m n).natDegree = n := by
  rcases hn with rfl | h
  · simp
  · have haux := xJacobiIII_num_degree_coeff K α β h h1 h2
    let A : K[X] := C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (-α) (-β) m *
      monicJacobi K (α - 1) (β - 1) (n - m)
    let B : K[X] := C (m : K) * (1 - X ^ 2) * monicJacobi K (-α + 1) (-β + 1) (m - 1) *
      monicJacobi K α β (n - m - 1)
    have hnd : (A + B).natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le haux.1)
      rw [haux.2]; exact hden
    rw [xJacobiIII_of_ge K α β h, natDegree_C_mul (inv_ne_zero hden)]
    exact hnd

/-- Pole sharpness for `xJacobiIII`: at `α = 0, β = 1, m = 1, n = 2`, the denominator
`α + β + n - 2m - 1 = 0` vanishes, so `xJacobiIII K 0 1 1 2 = 0` is neither monic nor of degree
`2`. -/
theorem xJacobiIII_pole_sharpness :
    (0 : K) + 1 + ((2 : ℕ) : K) - 2 * ((1 : ℕ) : K) - 1 = 0 ∧
      xJacobiIII K 0 1 1 2 = 0 ∧ ¬ (xJacobiIII K 0 1 1 2).Monic ∧
        (xJacobiIII K 0 1 1 2).natDegree ≠ 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [xJacobiIII_of_ge K 0 1 (by omega)]
    norm_num
  · rw [xJacobiIII_of_ge K 0 1 (by omega)]
    norm_num
  · rw [xJacobiIII_of_ge K 0 1 (by omega)]
    norm_num


end XJacobi

end Papers.arxiv_2310_16674
