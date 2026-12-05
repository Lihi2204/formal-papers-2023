module

/-
Source paper attribution (adapted work):
- Title: Orthogonality of the big -1 Jacobi polynomials for non-standard parameters
- Authors: Howard S. Cohl, Roberto S. Costas-Santos
- Source: https://arxiv.org/abs/2308.13583 (arXiv:2308.13583v1)
- Copyright / Dedication: CC0 1.0 Public Domain Dedication (2023) by the authors
- License: Creative Commons CC0 1.0 Universal
  https://creativecommons.org/publicdomain/zero/1.0/
  https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as-is" without warranty of any kind (CC0 1.0 Section 4).
- Adaptation notice: This AI-generated Lean 4 module is an adaptation of the source paper above.
- Non-endorsement: The authors and creators do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2308_13583.JetForms

/-!
# Theorem 3.5: Non-Standard Orthogonality of Big $-1$ Jacobi Polynomials

This module proves Theorem 3.5 (`\label{thm:1}`, Equations (3.16)–(3.17)) of Cohl and
Costas-Santos (`arXiv:2308.13583v1`):
- The degenerate bilinear forms $\langle \cdot, \cdot \rangle_1$ (`degenerateBilinFormAlpha`) and
  $\langle \cdot, \cdot \rangle_2$ (`degenerateBilinFormBeta`).
- The three-step proof (i)–(iii) (`degenerateBilinFormAlpha_step_i`,
  `degenerateBilinFormAlpha_step_ii`, `degenerateBilinFormAlpha_step_iii`) and modular gluing
  theorems (`theorem_3_5_orthogonality_alpha_neg_of_bilinForm`,
  `theorem_3_5_orthogonality_alpha_neg`, `theorem_3_5_orthogonality_beta_neg_of_bilinForm`,
  `theorem_3_5_orthogonality_beta_neg`).
- Unconditional general-$N$ existence theorems for both branches with zero functional or
  orthogonality callback binders (`theorem_3_5_exists_alpha_neg`,
  `theorem_3_5_exists_beta_neg_favard`, `theorem_3_5_exists_beta_neg`).
-/

namespace Papers.arxiv_2308_13583

open Complex PaperLib Polynomial Finset

public section

/-- The bilinear form $\langle p, q \rangle_1$ of Theorem 3.5 Equation (3.16):
$$\langle p, q \rangle_1 =
  \mathscr{L}_0(p, q) + \lambda_N(\beta)\,
    \langle \mathbf{u}_1, (\tau_\alpha^{2N + 1} p)(\tau_\alpha^{2N + 1} q) \rangle.$$ -/
noncomputable def degenerateBilinFormAlpha
    (L0 : LinearMap.BilinForm ℂ ℂ[X]) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN : ℂ) (N : ℕ) : LinearMap.BilinForm ℂ ℂ[X] :=
  L0 + lamN • LinearMap.compl₁₂
    (bilinFormOfFunctional (reflectFunctional uShifted)) (tauAlphaIter N) (tauAlphaIter N)

theorem degenerateBilinFormAlpha_apply
    (L0 : LinearMap.BilinForm ℂ ℂ[X]) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN : ℂ) (N : ℕ) (p q : ℂ[X]) :
    degenerateBilinFormAlpha L0 uShifted lamN N p q =
      L0 p q + lamN * reflectFunctional uShifted (tauAlphaIter N p * tauAlphaIter N q) := by
  simp [degenerateBilinFormAlpha]

/-- The bilinear form $\langle p, q \rangle_2$ of Theorem 3.5 Equation (3.17):
$$\langle p, q \rangle_2 =
  \mathscr{L}_1(p, q) + \lambda_N(\alpha)\,
    \langle \mathbf{u}_2, (\tau_\beta^{2N + 1} p)(\tau_\beta^{2N + 1} q) \rangle.$$ -/
noncomputable def degenerateBilinFormBeta
    (L1 : LinearMap.BilinForm ℂ ℂ[X]) (u2 : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN : ℂ) (N : ℕ) (c : ℂ) : LinearMap.BilinForm ℂ ℂ[X] :=
  L1 + lamN • LinearMap.compl₁₂
    (bilinFormOfFunctional u2) (tauBetaIter N c) (tauBetaIter N c)

theorem degenerateBilinFormBeta_apply
    (L1 : LinearMap.BilinForm ℂ ℂ[X]) (u2 : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN : ℂ) (N : ℕ) (c : ℂ) (p q : ℂ[X]) :
    degenerateBilinFormBeta L1 u2 lamN N c p q =
      L1 p q + lamN * u2 (tauBetaIter N c p * tauBetaIter N c q) := by
  simp [degenerateBilinFormBeta]

/-- Step (i) of the proof of Theorem 3.5 (lines 794–809): for $n, m < 2N + 1$,
$\tau_\alpha^{2N + 1}(Q_n^{(0)}) = 0$, so
$$\langle Q_n^{(0)}, Q_m^{(0)} \rangle_1 = \mathscr{L}_0(Q_n^{(0)}, Q_m^{(0)}).$$ -/
theorem degenerateBilinFormAlpha_step_i
    (L0 : LinearMap.BilinForm ℂ ℂ[X]) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN : ℂ) (N n m : ℕ) (β c : ℂ)
    (hn : n < 2 * N + 1) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ n, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) :
    degenerateBilinFormAlpha L0 uShifted lamN N
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) =
      L0 (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) := by
  rw [degenerateBilinFormAlpha_apply,
    tauAlphaIter_bigMinusOneJacobiPoly_of_lt N n β c hn hc1 hcm1 hvalid,
    zero_mul, map_zero, mul_zero, add_zero]

/-- Step (ii) of the proof of Theorem 3.5 (lines 810–813): for $m < 2N + 1 \le n$,
$\mathscr{L}_0(Q_n^{(0)} \cdot Q_m^{(0)}) = 0$ and $\tau_\alpha^{2N + 1}(Q_m^{(0)}) = 0$, so
$$\langle Q_n^{(0)}, Q_m^{(0)} \rangle_1 = 0.$$ -/
theorem degenerateBilinFormAlpha_step_ii
    (N n m : ℕ) (lam mu : ℕ → ℂ) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN β c : ℂ) (hm : m < 2 * N + 1) (hn : 2 * N + 1 ≤ n)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid_m : ∀ r ≤ m, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0)
    (hβ_n : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) = 0 := by
  rw [degenerateBilinFormAlpha_apply,
    jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge N n lam mu β c _ hn hc1 hcm1 hβ_n,
    tauAlphaIter_bigMinusOneJacobiPoly_of_lt N m β c hm hc1 hcm1 hvalid_m,
    mul_zero, map_zero, mul_zero, add_zero]

/-- Step (iii) of the proof of Theorem 3.5 (lines 814–832): for $n, m \ge 2N + 1$,
$\mathscr{L}_0(Q_n^{(0)} \cdot Q_m^{(0)}) = 0$ and
$$\langle Q_n^{(0)}, Q_m^{(0)} \rangle_1 =
  (-1)^{(n - (2N + 1)) + (m - (2N + 1))} \lambda_N(\beta)\,
  \langle \mathbf{u}_{\text{shifted}},
    Q_{n - (2N + 1)}^{(0)}(X; 2N + 1, \beta, -c)\,
    Q_{m - (2N + 1)}^{(0)}(X; 2N + 1, \beta, -c) \rangle.$$ -/
theorem degenerateBilinFormAlpha_step_iii
    (N n m : ℕ) (lam mu : ℕ → ℂ) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN β c : ℂ) (hn : 2 * N + 1 ≤ n) (hm : 2 * N + 1 ≤ m)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ_n : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0)
    (hβ_m : ∀ k ≤ N,
      ((((m - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (m - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) =
      (-1 : ℂ) ^ ((n - (2 * N + 1)) + (m - (2 * N + 1))) * lamN *
        uShifted (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) (n - (2 * N + 1)) *
          bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) (m - (2 * N + 1))) := by
  rw [degenerateBilinFormAlpha_apply,
    jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge N n lam mu β c _ hn hc1 hcm1 hβ_n,
    zero_add]
  rcases Nat.exists_eq_add_of_le hn with ⟨k1, rfl⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨k2, rfl⟩
  rw [Nat.add_sub_cancel_left] at hβ_n hβ_m ⊢
  rw [Nat.add_sub_cancel_left]
  rw [tauAlphaIter_bigMinusOneJacobiPoly_add N k1 β c hc1 hcm1 hβ_n,
    tauAlphaIter_bigMinusOneJacobiPoly_add N k2 β c hc1 hcm1 hβ_m,
    reflectFunctional_apply]
  set P1 := bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) k1
  set P2 := bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) k2
  have hcomp : (((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) *
      ((-1 : ℂ[X]) ^ k2 * P2.comp (-X))).comp (-X) =
      ((-1 : ℂ) ^ (k1 + k2)) • (P1 * P2) := by
    rw [show ((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) * ((-1 : ℂ[X]) ^ k2 * P2.comp (-X)) =
        C ((-1 : ℂ) ^ (k1 + k2)) * (P1 * P2).comp (-X) by
      rw [pow_add, map_mul, map_pow, map_pow, map_neg, map_one, mul_comp]; ring]
    rw [mul_comp, C_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, smul_eq_C_mul]
  rw [hcomp, map_smul, smul_eq_mul]
  ring

/-- General bilinear-form gluing lemma for Theorem 3.5 (`\label{thm:1}`, Case 1, Equation (3.16)
`\label{case1}`): discharged unconditionally for all $N \in \mathbb{N}_0$ in
`theorem_3_5_exists_alpha_neg`. -/
theorem theorem_3_5_orthogonality_alpha_neg_of_bilinForm
    (N : ℕ) (L0 : LinearMap.BilinForm ℂ ℂ[X]) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN β c : ℂ) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0)
    (hβ : ∀ m : ℕ, ∀ k ≤ N,
      (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0)
    (hL0_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      L0 (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j) = 0)
    (hL0_norm : ∀ i < 2 * N + 1,
      L0 (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i) ≠ 0)
    (hL0_vanish_left : ∀ n ≥ 2 * N + 1, ∀ q : ℂ[X],
      L0 (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) q = 0)
    (hL0_vanish_right : ∀ n ≥ 2 * N + 1, ∀ p : ℂ[X],
      L0 p (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) = 0)
    (hu_orth : Polynomial.IsOrthogonalFamily uShifted
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c))) :
    (∀ n m : ℕ, n ≠ m →
      degenerateBilinFormAlpha L0 uShifted lamN N
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) = 0) ∧
    (∀ n : ℕ,
      degenerateBilinFormAlpha L0 uShifted lamN N
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) ≠ 0) := by
  refine ⟨fun n m hnm ↦ ?_, fun n ↦ ?_⟩
  · by_cases hn : n < 2 * N + 1
    · by_cases hm : m < 2 * N + 1
      · rw [degenerateBilinFormAlpha_step_i _ _ _ N n m β c hn hc1 hcm1
          (fun r _ hr ↦ hvalid r hr)]
        exact hL0_orth n hn m hm hnm
      · have hm' : 2 * N + 1 ≤ m := Nat.le_of_not_lt hm
        rw [degenerateBilinFormAlpha_apply, hL0_vanish_right m hm',
          tauAlphaIter_bigMinusOneJacobiPoly_of_lt N n β c hn hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
          zero_mul, map_zero, mul_zero, add_zero]
    · have hn' : 2 * N + 1 ≤ n := Nat.le_of_not_lt hn
      by_cases hm : m < 2 * N + 1
      · rw [degenerateBilinFormAlpha_apply, hL0_vanish_left n hn',
          tauAlphaIter_bigMinusOneJacobiPoly_of_lt N m β c hm hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
          mul_zero, map_zero, mul_zero, add_zero]
      · have hm' : 2 * N + 1 ≤ m := Nat.le_of_not_lt hm
        rw [degenerateBilinFormAlpha_apply, hL0_vanish_left n hn', zero_add]
        rcases Nat.exists_eq_add_of_le hn' with ⟨k1, rfl⟩
        rcases Nat.exists_eq_add_of_le hm' with ⟨k2, rfl⟩
        rw [tauAlphaIter_bigMinusOneJacobiPoly_add N k1 β c hc1 hcm1 (hβ k1),
          tauAlphaIter_bigMinusOneJacobiPoly_add N k2 β c hc1 hcm1 (hβ k2),
          reflectFunctional_apply]
        set P1 := bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) k1
        set P2 := bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) k2
        have hcomp : (((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) *
            ((-1 : ℂ[X]) ^ k2 * P2.comp (-X))).comp (-X) =
            ((-1 : ℂ) ^ (k1 + k2)) • (P1 * P2) := by
          rw [show ((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) * ((-1 : ℂ[X]) ^ k2 * P2.comp (-X)) =
              C ((-1 : ℂ) ^ (k1 + k2)) * (P1 * P2).comp (-X) by
            rw [pow_add, map_mul, map_pow, map_pow, map_neg, map_one, mul_comp]; ring]
          rw [mul_comp, C_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, smul_eq_C_mul]
        have hk_ne : k1 ≠ k2 := by omega
        rw [hcomp, map_smul, smul_eq_mul, hu_orth.apply_mul_eq_zero hk_ne, mul_zero, mul_zero]
  · by_cases hn : n < 2 * N + 1
    · rw [degenerateBilinFormAlpha_step_i _ _ _ N n n β c hn hc1 hcm1 (fun r _ hr ↦ hvalid r hr)]
      exact hL0_norm n hn
    · have hn' : 2 * N + 1 ≤ n := Nat.le_of_not_lt hn
      rw [degenerateBilinFormAlpha_apply, hL0_vanish_left n hn', zero_add]
      rcases Nat.exists_eq_add_of_le hn' with ⟨k1, rfl⟩
      rw [tauAlphaIter_bigMinusOneJacobiPoly_add N k1 β c hc1 hcm1 (hβ k1),
        reflectFunctional_apply]
      set P1 := bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) k1
      have hcomp : (((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) *
          ((-1 : ℂ[X]) ^ k1 * P1.comp (-X))).comp (-X) = P1 ^ 2 := by
        have hpow : ((-1 : ℂ) ^ k1) * ((-1 : ℂ) ^ k1) = 1 := by
          rw [← pow_add, show k1 + k1 = 2 * k1 by omega, pow_mul, neg_one_sq, one_pow]
        rw [show ((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) * ((-1 : ℂ[X]) ^ k1 * P1.comp (-X)) =
            C (((-1 : ℂ) ^ k1) * ((-1 : ℂ) ^ k1)) * (P1 * P1).comp (-X) by
          rw [map_mul, map_pow, map_neg, map_one, mul_comp]; ring]
        rw [hpow, map_one, one_mul, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, sq]
      rw [hcomp]
      exact mul_ne_zero hlamN (hu_orth.apply_sq_ne_zero k1)

/-- Jet-moment specialization of `theorem_3_5_orthogonality_alpha_neg_of_bilinForm` for
explicit weights `lam, mu`; discharged unconditionally for all $N \in \mathbb{N}_0$ in
`theorem_3_5_exists_alpha_neg`. -/
theorem theorem_3_5_orthogonality_alpha_neg
    (N : ℕ) (lam mu : ℕ → ℂ) (uShifted : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN β c : ℂ) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0)
    (hβ : ∀ m : ℕ, ∀ k ≤ N,
      (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0)
    (hL0_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      jetMomentBilinFormAlpha N lam mu
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j) = 0)
    (hL0_norm : ∀ i < 2 * N + 1,
      jetMomentBilinFormAlpha N lam mu
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i) ≠ 0)
    (hu_orth : Polynomial.IsOrthogonalFamily uShifted
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c))) :
    (∀ n m : ℕ, n ≠ m →
      degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) = 0) ∧
    (∀ n : ℕ,
      degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) ≠ 0) :=
  theorem_3_5_orthogonality_alpha_neg_of_bilinForm N (jetMomentBilinFormAlpha N lam mu) uShifted
    lamN β c hc1 hcm1 hlamN hvalid hβ hL0_orth hL0_norm
    (fun n hn q ↦ jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge N n lam mu β c q hn hc1
      hcm1 (hβ (n - (2 * N + 1))))
    (fun n hn p ↦ jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_right_of_ge N n lam mu β c p hn hc1
      hcm1 (hβ (n - (2 * N + 1))))
    hu_orth

/-- General bilinear-form gluing lemma for Theorem 3.5 (`\label{thm:1}`, Case 2, Equation (3.17)
`\label{case2}`): discharged unconditionally for all $N \in \mathbb{N}_0$ in
`theorem_3_5_exists_beta_neg_favard` (all $c \ne \pm 1$) and `theorem_3_5_exists_beta_neg`
($c \ne 0, \pm 1$). -/
theorem theorem_3_5_orthogonality_beta_neg_of_bilinForm
    (N : ℕ) (L1 : LinearMap.BilinForm ℂ ℂ[X]) (u2 : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN α c : ℂ) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0)
    (hα : ∀ m : ℕ, ∀ k ≤ N,
      ((α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0)
    (hL1_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      L1 (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j) = 0)
    (hL1_norm : ∀ i < 2 * N + 1,
      L1 (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i) ≠ 0)
    (hL1_vanish_left : ∀ n ≥ 2 * N + 1, ∀ q : ℂ[X],
      L1 (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) q = 0)
    (hL1_vanish_right : ∀ n ≥ 2 * N + 1, ∀ p : ℂ[X],
      L1 p (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) = 0)
    (hu_orth : Polynomial.IsOrthogonalFamily u2
      (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c))) :
    (∀ n m : ℕ, n ≠ m →
      degenerateBilinFormBeta L1 u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c m) = 0) ∧
    (∀ n : ℕ,
      degenerateBilinFormBeta L1 u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) ≠ 0) := by
  refine ⟨fun n m hnm ↦ ?_, fun n ↦ ?_⟩
  · by_cases hn : n < 2 * N + 1
    · by_cases hm : m < 2 * N + 1
      · rw [degenerateBilinFormBeta_apply,
          tauBetaIter_bigMinusOneJacobiPoly_of_lt N n α c hn hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
          zero_mul, map_zero, mul_zero, add_zero]
        exact hL1_orth n hn m hm hnm
      · have hm' : 2 * N + 1 ≤ m := Nat.le_of_not_lt hm
        rw [degenerateBilinFormBeta_apply, hL1_vanish_right m hm',
          tauBetaIter_bigMinusOneJacobiPoly_of_lt N n α c hn hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
          zero_mul, map_zero, mul_zero, add_zero]
    · have hn' : 2 * N + 1 ≤ n := Nat.le_of_not_lt hn
      by_cases hm : m < 2 * N + 1
      · rw [degenerateBilinFormBeta_apply, hL1_vanish_left n hn',
          tauBetaIter_bigMinusOneJacobiPoly_of_lt N m α c hm hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
          mul_zero, map_zero, mul_zero, add_zero]
      · have hm' : 2 * N + 1 ≤ m := Nat.le_of_not_lt hm
        rw [degenerateBilinFormBeta_apply, hL1_vanish_left n hn', zero_add]
        rcases Nat.exists_eq_add_of_le hn' with ⟨k1, rfl⟩
        rcases Nat.exists_eq_add_of_le hm' with ⟨k2, rfl⟩
        rw [tauBetaIter_bigMinusOneJacobiPoly_add N k1 α c hc1 hcm1 (hα k1),
          tauBetaIter_bigMinusOneJacobiPoly_add N k2 α c hc1 hcm1 (hα k2)]
        have hk_ne : k1 ≠ k2 := by omega
        rw [hu_orth.apply_mul_eq_zero hk_ne, mul_zero]
  · by_cases hn : n < 2 * N + 1
    · rw [degenerateBilinFormBeta_apply,
        tauBetaIter_bigMinusOneJacobiPoly_of_lt N n α c hn hc1 hcm1 (fun r _ hr ↦ hvalid r hr),
        zero_mul, map_zero, mul_zero, add_zero]
      exact hL1_norm n hn
    · have hn' : 2 * N + 1 ≤ n := Nat.le_of_not_lt hn
      rw [degenerateBilinFormBeta_apply, hL1_vanish_left n hn', zero_add]
      rcases Nat.exists_eq_add_of_le hn' with ⟨k1, rfl⟩
      rw [tauBetaIter_bigMinusOneJacobiPoly_add N k1 α c hc1 hcm1 (hα k1), ← sq]
      exact mul_ne_zero hlamN (hu_orth.apply_sq_ne_zero k1)

/-- Jet-moment specialization of `theorem_3_5_orthogonality_beta_neg_of_bilinForm` for explicit
weights `kap, ell` ($c \ne 0, \pm 1$; see `jetMomentBilinFormBeta_zero_degenerate`); discharged
unconditionally for all $N \in \mathbb{N}_0$ in `theorem_3_5_exists_beta_neg`. -/
theorem theorem_3_5_orthogonality_beta_neg
    (N : ℕ) (kap ell : ℕ → ℂ) (u2 : ℂ[X] →ₗ[ℂ] ℂ)
    (lamN α c : ℂ) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0)
    (hα : ∀ m : ℕ, ∀ k ≤ N,
      ((α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0)
    (hL1_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      jetMomentBilinFormBeta N c kap ell
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j) = 0)
    (hL1_norm : ∀ i < 2 * N + 1,
      jetMomentBilinFormBeta N c kap ell
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i) ≠ 0)
    (hu_orth : Polynomial.IsOrthogonalFamily u2
      (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c))) :
    (∀ n m : ℕ, n ≠ m →
      degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c m) = 0) ∧
    (∀ n : ℕ,
      degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) ≠ 0) :=
  theorem_3_5_orthogonality_beta_neg_of_bilinForm N (jetMomentBilinFormBeta N c kap ell) u2
    lamN α c hc1 hcm1 hlamN hvalid hα hL1_orth hL1_norm
    (fun n hn q ↦ jetMomentBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge N n kap ell α c q hn hc1
      hcm1 (hα (n - (2 * N + 1))))
    (fun n hn p ↦ jetMomentBilinFormBeta_bigMinusOneJacobiPoly_right_of_ge N n kap ell α c p hn hc1
      hcm1 (hα (n - (2 * N + 1))))
    hu_orth

/-! ## Unconditional General-$N$ Theorem 3.5 Existence Theorems (Zero Callback Binders) -/

private theorem recU_prefix_alpha_ne_zero (N : ℕ) {β c : ℂ}
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ_odd : ∀ r : ℕ, β + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ 2 * N) :
    bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c k ≠ 0 := by
  rw [bigMinusOneJacobiRecU_def]
  have hden : (-2 * (N : ℂ) - 1) + β + 2 * (k : ℂ) ≠ 0 := hvalid k (by omega)
  split_ifs with he
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (sub_ne_zero.mpr hc1)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
      · have hrne : r ≠ 0 := by omega
        have h := hvalid r hrne
        rw [hr]; push_cast; exact h
      · exact (Nat.not_even_iff_odd.mpr ⟨r, hr⟩ he).elim
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hcm1; linear_combination h)
    · intro h
      have hcast : (k : ℂ) = 2 * (N : ℂ) + 1 := by linear_combination h
      have hnat : k = 2 * N + 1 := by exact_mod_cast hcast
      omega
    · rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
      · exact (he (hr ▸ even_two_mul r)).elim
      · rw [hr]; push_cast; exact hβ_odd r

private theorem recU_shifted_alpha_ne_zero (N : ℕ) {β c : ℂ}
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ_odd : ∀ r : ℕ, β + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) (k : ℕ) :
    bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c) (k + 1) ≠ 0 := by
  rw [bigMinusOneJacobiRecU_def]
  have hden : (2 * (N : ℂ) + 1) + β + 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    have h := hvalid (2 * N + k + 2) (by omega)
    push_cast at h ⊢; convert h using 1; ring
  split_ifs with he
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hcm1; linear_combination -h)
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    · rcases Nat.even_or_odd' (k + 1) with ⟨r, hr | hr⟩
      · have h := hvalid (2 * N + r + 1) (by omega)
        rw [hr]; push_cast at h ⊢; convert h using 1; ring
      · exact (Nat.not_even_iff_odd.mpr ⟨r, hr⟩ he).elim
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hc1; linear_combination -h)
    · have h : (2 * (N : ℂ) + 1) + ((k + 1 : ℕ) : ℂ) = ((2 * N + k + 2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [h]; exact Nat.cast_ne_zero.mpr (by omega)
    · rcases Nat.even_or_odd' (k + 1) with ⟨r, hr | hr⟩
      · exact (he (hr ▸ even_two_mul r)).elim
      · have h := hβ_odd r
        rw [hr]; push_cast; exact h

private theorem recU_prefix_beta_ne_zero (N : ℕ) {α c : ℂ}
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα_odd : ∀ r : ℕ, α + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ 2 * N) :
    bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c k ≠ 0 := by
  rw [bigMinusOneJacobiRecU_def]
  have hden : α + (-2 * (N : ℂ) - 1) + 2 * (k : ℂ) ≠ 0 := hvalid k (by omega)
  split_ifs with he
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (sub_ne_zero.mpr hc1)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
      · have hrne : r ≠ 0 := by omega
        have h := hvalid r hrne
        rw [hr]; push_cast; exact h
      · exact (Nat.not_even_iff_odd.mpr ⟨r, hr⟩ he).elim
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hcm1; linear_combination h)
    · rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
      · exact (he (hr ▸ even_two_mul r)).elim
      · rw [hr]; push_cast; exact hα_odd r
    · intro h
      have hcast : (k : ℂ) = 2 * (N : ℂ) + 1 := by linear_combination h
      have hnat : k = 2 * N + 1 := by exact_mod_cast hcast
      omega

private theorem recU_shifted_beta_ne_zero (N : ℕ) {α c : ℂ}
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα_odd : ∀ r : ℕ, α + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) (k : ℕ) :
    bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c) (k + 1) ≠ 0 := by
  rw [bigMinusOneJacobiRecU_def]
  have hden : α + (2 * (N : ℂ) + 1) + 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    have h := hvalid (2 * N + k + 2) (by omega)
    push_cast at h ⊢; convert h using 1; ring
  split_ifs with he
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hcm1; linear_combination -h)
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    · rcases Nat.even_or_odd' (k + 1) with ⟨r, hr | hr⟩
      · have h := hvalid (2 * N + r + 1) (by omega)
        rw [hr]; push_cast at h ⊢; convert h using 1; ring
      · exact (Nat.not_even_iff_odd.mpr ⟨r, hr⟩ he).elim
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 hden)
    · exact pow_ne_zero 2 (by intro h; apply hc1; linear_combination -h)
    · rcases Nat.even_or_odd' (k + 1) with ⟨r, hr | hr⟩
      · exact (he (hr ▸ even_two_mul r)).elim
      · rw [hr]; push_cast; exact hα_odd r
    · have h : (2 * (N : ℂ) + 1) + ((k + 1 : ℕ) : ℂ) = ((2 * N + k + 2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [h]; exact Nat.cast_ne_zero.mpr (by omega)

/-- Unconditional general-$N$ Theorem 3.5 (`\label{thm:1}`, Case 1, Equation (3.16)
`\label{case1}`) with zero functional or orthogonality callback binders: for every
$N \in \mathbb{N}_0$, every $c \in \mathbb{C} \setminus \{\pm 1\}$, every non-degenerate
$\beta \in \mathbb{C}$ (avoiding odd negative integers and the even pole locus
$(-2N - 1) + \beta \in -2\mathbb{N}$), and every nonzero multiplier $\lambda_N \ne 0$, there exist
discrete jet moment weights $\lambda, \mu : \mathbb{N} \to \mathbb{C}$ and an orthogonal linear
functional $\mathbf{u}_{\text{shifted}} \in \mathbb{P}'$ for
$(Q_n^{(0)}(X; 2N + 1, \beta, -c))_{n \ge 0}$ such that the full sequence
$(Q_n^{(0)}(X; -2N - 1, \beta, c))_{n \ge 0}$ is pairwise orthogonal with non-vanishing squared
norms under
$$\langle p, q \rangle_1 =
  \mathscr{L}_0(p \cdot q) + \lambda_N\,
    \langle \mathbf{u}_1, (\tau_\alpha^{2N + 1} p)(\tau_\alpha^{2N + 1} q) \rangle.$$ -/
theorem theorem_3_5_exists_alpha_neg (N : ℕ) (β c lamN : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hβ_odd : ∀ r : ℕ, β + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) :
    ∃ (lam mu : ℕ → ℂ) (uShifted : ℂ[X] →ₗ[ℂ] ℂ),
      Polynomial.IsOrthogonalFamily uShifted
        (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c)) ∧
      (∀ n m : ℕ, n ≠ m →
        degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) = 0) ∧
      (∀ n : ℕ,
        degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) ≠ 0) := by
  let b := bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c
  let u := bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c
  let L := favardFunctional b u
  let b' := bigMinusOneJacobiRecB (2 * (N : ℂ) + 1) β (-c)
  let u' := bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c)
  let uShifted := favardFunctional b' u'
  have hQ_eq : ∀ n : ℕ,
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n = Polynomial.monicThreeTerm b u n :=
    fun n ↦ bigMinusOneJacobiPoly_eq_monicThreeTerm (-2 * (N : ℂ) - 1) β c n hc1 hcm1
      (fun r _ hrne ↦ hvalid r hrne)
  have hQ'_eq : bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) =
      Polynomial.monicThreeTerm b' u' := by
    ext n : 1
    have hmc1 : -c ≠ 1 := by intro h; apply hcm1; linear_combination -h
    have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
    refine bigMinusOneJacobiPoly_eq_monicThreeTerm _ _ _ n hmc1 hmcm1 fun r _ hrne ↦ ?_
    have h := hvalid (2 * N + r + 1) (by omega)
    push_cast at h ⊢; convert h using 1; ring
  have hβ_fac : ∀ m : ℕ, ∀ k ≤ N,
      (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0 := by
    intro m k _
    split_ifs
    · have h := hβ_odd (m / 2 + k)
      intro h0; apply h; push_cast; linear_combination 2 * h0
    · have h := hβ_odd (m / 2 + k + 1)
      intro h0; apply h; push_cast; linear_combination 2 * h0
  have hL_ker : ∀ q : ℂ[X], L ((X - C (1 : ℂ)) ^ (N + 1) * (X - C (-1 : ℂ)) ^ N * q) = 0 := by
    intro q
    have hM_eq : (X - C (1 : ℂ)) ^ (N + 1) * (X - C (-1 : ℂ)) ^ N =
        Polynomial.monicThreeTerm b u (2 * N + 1) := by
      rw [← hQ_eq (2 * N + 1),
        bigMinusOneJacobiPoly_two_mul_add_one_alpha_neg N β c hc1 hcm1 (fun k hk ↦ by
          have h := hβ_fac 0 k hk
          simpa using h)]
      rw [map_neg, map_one, sub_neg_eq_add,
        show (X : ℂ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring, mul_pow, pow_succ (X - 1) N]
      ring
    rw [hM_eq, mul_comm, show L (q * Polynomial.monicThreeTerm b u (2 * N + 1)) =
        (∏ j ∈ range (2 * N + 1), u (j + 1)) * favardFunctionalAt b u (2 * N + 1) q from
      favardFunctional_mul_monicThreeTerm b u (2 * N + 1) q]
    have hprod0 : ∏ j ∈ range (2 * N + 1), u (j + 1) = 0 := by
      refine Finset.prod_eq_zero (mem_range.mpr (by omega : 2 * N < 2 * N + 1)) ?_
      exact bigMinusOneJacobiRecU_two_mul_add_one_alpha_neg N β c
    rw [hprod0, zero_mul]
  rcases exists_jetWeights_of_dvd_ker (by norm_num : (1 : ℂ) ≠ -1) N L hL_ker with
    ⟨lam, mu, hrep⟩
  have hL_eq : jetMomentFunctionalAlpha N lam mu = L := by
    refine LinearMap.ext fun p ↦ ?_
    rw [jetMomentFunctionalAlpha_apply, ← hrep p]
  have hu_orth : Polynomial.IsOrthogonalFamily uShifted
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c)) := by
    rw [hQ'_eq]
    exact isOrthogonalFamily_favardFunctional b' u'
      (recU_shifted_alpha_ne_zero N hc1 hcm1 hβ_odd hvalid)
  have hL0_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      jetMomentBilinFormAlpha N lam mu
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j) = 0 := by
    intro i _ j _ hij
    rw [jetMomentBilinFormAlpha_apply, hL_eq, hQ_eq i, hQ_eq j]
    exact favardFunctional_monicThreeTerm_mul_eq_zero b u hij
  have hL0_norm : ∀ i < 2 * N + 1,
      jetMomentBilinFormAlpha N lam mu
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i) ≠ 0 := by
    intro i hi
    rw [jetMomentBilinFormAlpha_apply, hL_eq, hQ_eq i, ← sq, favardFunctional_monicThreeTerm_sq]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [mem_range] at hj
    exact recU_prefix_alpha_ne_zero N hc1 hcm1 hβ_odd hvalid (Nat.succ_pos j) (by omega)
  have hthm := theorem_3_5_orthogonality_alpha_neg N lam mu uShifted lamN β c hc1 hcm1 hlamN
    hvalid hβ_fac hL0_orth hL0_norm hu_orth
  exact ⟨lam, mu, uShifted, hu_orth, hthm.1, hthm.2⟩

/-- Unconditional general-$N$ Theorem 3.5 (`\label{thm:1}`, Case 2, Equation (3.17)
`\label{case2}`) using the canonical Favard moment bilinear form `L1 = bilinFormOfFunctional
(favardFunctional b u)`: holds for **all** $c \in \mathbb{C} \setminus \{\pm 1\}$ (including
$c = 0$) and all $N \in \mathbb{N}_0$, with zero functional or orthogonality callback binders. -/
theorem theorem_3_5_exists_beta_neg_favard (N : ℕ) (α c lamN : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hα_odd : ∀ r : ℕ, α + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) :
    let L1 : LinearMap.BilinForm ℂ ℂ[X] :=
      bilinFormOfFunctional
        (favardFunctional
          (bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c)
          (bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c))
    let u2 : ℂ[X] →ₗ[ℂ] ℂ :=
      favardFunctional
        (bigMinusOneJacobiRecB α (2 * (N : ℂ) + 1) (-c))
        (bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c))
    Polynomial.IsOrthogonalFamily u2
      (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c)) ∧
    (∀ n m : ℕ, n ≠ m →
      degenerateBilinFormBeta L1 u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c m) = 0) ∧
    (∀ n : ℕ,
      degenerateBilinFormBeta L1 u2 lamN N c
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) ≠ 0) := by
  dsimp only
  let b := bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c
  let u := bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c
  let b' := bigMinusOneJacobiRecB α (2 * (N : ℂ) + 1) (-c)
  let u' := bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c)
  have hQ_eq : ∀ n : ℕ,
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n = Polynomial.monicThreeTerm b u n :=
    fun n ↦ bigMinusOneJacobiPoly_eq_monicThreeTerm α (-2 * (N : ℂ) - 1) c n hc1 hcm1
      (fun r _ hrne ↦ hvalid r hrne)
  have hQ'_eq : bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) =
      Polynomial.monicThreeTerm b' u' := by
    ext n : 1
    have hmc1 : -c ≠ 1 := by intro h; apply hcm1; linear_combination -h
    have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
    refine bigMinusOneJacobiPoly_eq_monicThreeTerm _ _ _ n hmc1 hmcm1 fun r _ hrne ↦ ?_
    have h := hvalid (2 * N + r + 1) (by omega)
    push_cast at h ⊢; convert h using 1; ring
  have hα_fac : ∀ m : ℕ, ∀ k ≤ N,
      ((α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0 := by
    intro m k _
    split_ifs
    · have h := hα_odd (m / 2 + k)
      intro h0; apply h; push_cast; linear_combination 2 * h0
    · have h := hα_odd (m / 2 + k + 1)
      intro h0; apply h; push_cast; linear_combination 2 * h0
  have hu_orth : Polynomial.IsOrthogonalFamily (favardFunctional b' u')
      (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c)) := by
    rw [hQ'_eq]
    exact isOrthogonalFamily_favardFunctional b' u'
      (recU_shifted_beta_ne_zero N hc1 hcm1 hα_odd hvalid)
  have hL1_orth : ∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
      bilinFormOfFunctional (favardFunctional b u)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j) = 0 := by
    intro i _ j _ hij
    rw [bilinFormOfFunctional_apply, hQ_eq i, hQ_eq j]
    exact favardFunctional_monicThreeTerm_mul_eq_zero b u hij
  have hL1_norm : ∀ i < 2 * N + 1,
      bilinFormOfFunctional (favardFunctional b u)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i) ≠ 0 := by
    intro i hi
    rw [bilinFormOfFunctional_apply, hQ_eq i, ← sq, favardFunctional_monicThreeTerm_sq]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [mem_range] at hj
    exact recU_prefix_beta_ne_zero N hc1 hcm1 hα_odd hvalid (Nat.succ_pos j) (by omega)
  have hL1_vanish_left : ∀ n ≥ 2 * N + 1, ∀ q : ℂ[X],
      bilinFormOfFunctional (favardFunctional b u)
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) q = 0 := by
    intro n hn q
    rw [bilinFormOfFunctional_apply, hQ_eq n, mul_comm, favardFunctional_mul_monicThreeTerm]
    have hprod0 : ∏ j ∈ range n, u (j + 1) = 0 := by
      refine Finset.prod_eq_zero (mem_range.mpr (by omega : 2 * N < n)) ?_
      exact bigMinusOneJacobiRecU_two_mul_add_one_beta_neg N α c
    rw [hprod0, zero_mul]
  have hL1_vanish_right : ∀ n ≥ 2 * N + 1, ∀ p : ℂ[X],
      bilinFormOfFunctional (favardFunctional b u) p
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) = 0 := by
    intro n hn p
    rw [bilinFormOfFunctional_apply, mul_comm, ← bilinFormOfFunctional_apply]
    exact hL1_vanish_left n hn p
  have hthm := theorem_3_5_orthogonality_beta_neg_of_bilinForm N
    (bilinFormOfFunctional (favardFunctional b u)) (favardFunctional b' u') lamN α c
    hc1 hcm1 hlamN hvalid hα_fac
    hL1_orth hL1_norm hL1_vanish_left hL1_vanish_right hu_orth
  exact ⟨hu_orth, hthm.1, hthm.2⟩

/-- Unconditional general-$N$ Theorem 3.5 (`\label{thm:1}`, Case 2, Equation (3.17)
`\label{case2}`) with explicit two-point discrete jet moment weights $\kappa, \ell$ for all
$c \in \mathbb{C} \setminus \{0, \pm 1\}$ and zero functional/orthogonality callback binders:
there exist $\kappa, \ell : \mathbb{N} \to \mathbb{C}$ and an orthogonal linear functional
$\mathbf{u}_2 \in \mathbb{P}'$ for $(Q_n^{(0)}(X; \alpha, 2N + 1, -c))_{n \ge 0}$ such that
$(Q_n^{(0)}(X; \alpha, -2N - 1, c))_{n \ge 0}$ is pairwise orthogonal with non-vanishing squared
norms under
$$\langle p, q \rangle_2 =
  \mathscr{L}_1(p \cdot q) + \lambda_N\,
    \langle \mathbf{u}_2, (\tau_\beta^{2N + 1} p)(\tau_\beta^{2N + 1} q) \rangle.$$ -/
theorem theorem_3_5_exists_beta_neg (N : ℕ) (α c lamN : ℂ)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) (hlamN : lamN ≠ 0)
    (hα_odd : ∀ r : ℕ, α + (2 * (r : ℂ) + 1) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) :
    ∃ (kap ell : ℕ → ℂ) (u2 : ℂ[X] →ₗ[ℂ] ℂ),
      Polynomial.IsOrthogonalFamily u2
        (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c)) ∧
      (∀ n m : ℕ, n ≠ m →
        degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c m) = 0) ∧
      (∀ n : ℕ,
        degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) ≠ 0) := by
  let b := bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c
  let u := bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c
  let L := favardFunctional b u
  have hQ_eq : ∀ n : ℕ,
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n = Polynomial.monicThreeTerm b u n :=
    fun n ↦ bigMinusOneJacobiPoly_eq_monicThreeTerm α (-2 * (N : ℂ) - 1) c n hc1 hcm1
      (fun r _ hrne ↦ hvalid r hrne)
  have hL_ker : ∀ q : ℂ[X], L ((X - C (-c)) ^ (N + 1) * (X - C c) ^ N * q) = 0 := by
    intro q
    have hM_eq : (X - C (-c)) ^ (N + 1) * (X - C c) ^ N =
        Polynomial.monicThreeTerm b u (2 * N + 1) := by
      rw [← hQ_eq (2 * N + 1),
        bigMinusOneJacobiPoly_two_mul_add_one_beta_neg N α c hc1 hcm1 (fun k _ ↦ by
          have h := hα_odd k
          intro h0; apply h; linear_combination 2 * h0)]
      rw [map_neg, sub_neg_eq_add,
        show (X : ℂ[X]) ^ 2 - C c ^ 2 = (X + C c) * (X - C c) by ring, mul_pow,
        pow_succ (X + C c) N]
      ring
    rw [hM_eq, mul_comm, show L (q * Polynomial.monicThreeTerm b u (2 * N + 1)) =
        (∏ j ∈ range (2 * N + 1), u (j + 1)) * favardFunctionalAt b u (2 * N + 1) q from
      favardFunctional_mul_monicThreeTerm b u (2 * N + 1) q]
    have hprod0 : ∏ j ∈ range (2 * N + 1), u (j + 1) = 0 := by
      refine Finset.prod_eq_zero (mem_range.mpr (by omega : 2 * N < 2 * N + 1)) ?_
      exact bigMinusOneJacobiRecU_two_mul_add_one_beta_neg N α c
    rw [hprod0, zero_mul]
  have hmc_ne : -c ≠ c := by
    intro h
    apply hc0
    have h2 : (2 : ℂ) * c = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rcases exists_jetWeights_of_dvd_ker hmc_ne N L hL_ker with ⟨kap, ell, hrep⟩
  have hL_eq : jetMomentFunctionalBeta N c kap ell = L := by
    refine LinearMap.ext fun p ↦ ?_
    rw [jetMomentFunctionalBeta_apply, ← hrep p]
  have hfav := theorem_3_5_exists_beta_neg_favard N α c lamN hc1 hcm1 hlamN hα_odd hvalid
  have hbf : jetMomentBilinFormBeta N c kap ell = bilinFormOfFunctional L := by
    refine LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_
    rw [jetMomentBilinFormBeta_apply, hL_eq, bilinFormOfFunctional_apply]
  refine ⟨kap, ell, favardFunctional (bigMinusOneJacobiRecB α (2 * (N : ℂ) + 1) (-c))
    (bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c)), ?_, ?_, ?_⟩
  · exact hfav.1
  · rw [hbf]; exact hfav.2.1
  · rw [hbf]; exact hfav.2.2

end

end Papers.arxiv_2308_13583
