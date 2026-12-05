/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Mizohata, Tetsuya J. Kobayashi,
   Louis-S. Bouchard, Hideyuki Miyahara, "Information geometric bound on general chemical
   reaction networks", arXiv:2309.10334 (v1), https://arxiv.org/abs/2309.10334v1, DOI:
   https://doi.org/10.1103/PhysRevE.109.044308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10334.Defs
public import Papers.arxiv_2309_10334.Dynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Information-Geometric Speed Limit and Upper-Bound CRN System

Formalization of Sections V, VI, and VII of Mizohata, Kobayashi, Bouchard, and Miyahara
(`arXiv:2309.10334v1`), establishing:
1. Entrywise and Frobenius norm bounds on the stoichiometric matrix `S` via `S_{\mathrm{ub}}`, and
   the Cauchy--Schwarz estimate `|(S^\intercal v)_e| \le \|S^\intercal\|_{\mathrm{F}} \|v\|_2`
   (Section V.A--B, Eqs. (5.10)--(5.11) and (5.13)).
2. Monotonicity and sign-symmetry of `\partial_f \Psi^*_\omega(f)` in Frobenius norm, yielding the
   network speed bound on `\|\dot{x}\|_{\mathrm{F}}` (Section V.A, Eq. (5.5)).
3. Spectral Rayleigh-quotient bound for the diagonal KL Hessian `G_{\phi_{\mathrm{KL}}}(x)` and
   its worst-case unit basis direction `e_t` (Section V.A, Eq. (5.12)).
4. Class-uniform upper-bound exponent matrix `R_{\mathrm{ub}}(x)`, upper-bound frenetic activity
   `\omega_{\mathrm{ub}}(x)`, and the class-level CRN speed bound (Section V.B,
   Eqs. (5.14)--(5.16)).
5. Entropy-production relation to the KL divergence change (Sections VI.D and VII, Eq. (6.3)/(7.1))
   and joint satisfiability on the four-species quartic CRN `X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4`
   (Section VI.A, Eq. (6.1a)), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_10334.abs_stoichiometricMatrix_le_reactionOrder`,
  `Papers.arxiv_2309_10334.frobeniusNorm_upperBoundStoichiometricMatrix`,
  `Papers.arxiv_2309_10334.frobeniusNorm_stoichiometricMatrix_le`,
  `Papers.arxiv_2309_10334.frobeniusNorm_stoichiometricMatrix_transpose_le`,
  `Papers.arxiv_2309_10334.abs_transpose_mulVec_le_frobenius`.
- `Papers.arxiv_2309_10334.norm_gradDissipationPotentialStar_absVec`,
  `Papers.arxiv_2309_10334.norm_gradDissipationPotentialStar_mono`,
  `Papers.arxiv_2309_10334.creDrift_frobenius_le_network_bound`.
- `Papers.arxiv_2309_10334.quadForm_klHessian_le_inv_min`,
  `Papers.arxiv_2309_10334.quadForm_klHessian_basis_eq_inv_min`,
  `Papers.arxiv_2309_10334.exists_basis_quadForm_klHessian_eq_inv_min`.
- `Papers.arxiv_2309_10334.activityExponent_le_upperBound_of_le_one`,
  `Papers.arxiv_2309_10334.activityExponent_ge_upperBound_of_gt_one`,
  `Papers.arxiv_2309_10334.freneticActivity_le_upperBoundFreneticActivity`,
  `Papers.arxiv_2309_10334.creDrift_frobenius_le_class_upperBound`.
- `Papers.arxiv_2309_10334.totalEntropy`,
  `Papers.arxiv_2309_10334.entropyProduction_change_eq`,
  `Papers.arxiv_2309_10334.fourSpeciesQuarticCRN`,
  `Papers.arxiv_2309_10334.fourSpeciesQuarticCRN_creDrift_frobenius_le_class_upperBound`.

## Source correspondence

- `paper_speed-limit_CRN_000_001_main.tex` (`arXiv:2309.10334v1`):
  - Section V.A (`\label{main_eq_maximum_x_dot_001_001}`--
    `\label{main_eq_optimal_e_vector_001_001}`):
    `abs_transpose_mulVec_le_frobenius`, `norm_gradDissipationPotentialStar_absVec`,
    `norm_gradDissipationPotentialStar_mono`, `creDrift_frobenius_le_network_bound`,
    `quadForm_klHessian_le_inv_min`, `exists_basis_quadForm_klHessian_eq_inv_min`.
  - Section V.B (`\label{main_eq_S_ub_001}`--`\label{main_eq_R_ub_001}` and Eq. (5.15)):
    `abs_stoichiometricMatrix_le_reactionOrder`, `frobeniusNorm_upperBoundStoichiometricMatrix`,
    `frobeniusNorm_stoichiometricMatrix_le`, `frobeniusNorm_stoichiometricMatrix_transpose_le`,
    `activityExponent_le_upperBound_of_le_one`, `activityExponent_ge_upperBound_of_gt_one`,
    `freneticActivity_le_upperBoundFreneticActivity`, `creDrift_frobenius_le_class_upperBound`.
  - Section VI.A:
    `fourSpeciesQuarticCRN` and its joint satisfiability and speed-bound theorem.
  - Sections VI.D and VII:
    `totalEntropy`, `entropyProduction_change_eq`.

## Formalization Notes

None in Sections V--VII.
-/

public section

namespace Papers.arxiv_2309_10334

open Matrix ODE Optimization Real
open scoped Matrix.Norms.Frobenius

/-! ## Section 1: Frobenius Norm and Cauchy--Schwarz Bounds on Stoichiometric Matrices -/

section StoichiometricAndFrobenius

private lemma frobeniusNorm_sq_eq_sum {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin c, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hterm : ∀ i j, ‖A i j‖ ^ (2 : ℝ) = (A i j) ^ 2 := fun i j ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [hterm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma frobeniusNorm_replicateCol_sq {m : ℕ} (v : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) v‖ ^ 2 = ∑ e : Fin m, (v e) ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum]; simp

private lemma frobeniusNorm_le_of_abs_le {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ)
    (h : ∀ i j, |A i j| ≤ |B i j|) : ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (by simpa [Real.norm_eq_abs] using h i j) (by norm_num))
    (by norm_num)

private lemma frobeniusNorm_replicateCol_mulVec_le {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ) (w : Fin c → ℝ) :
    ‖Matrix.replicateCol (Fin 1) (A *ᵥ w)‖ ≤ ‖A‖ * ‖Matrix.replicateCol (Fin 1) w‖ := by
  have hmul : Matrix.replicateCol (Fin 1) (A *ᵥ w) = A * Matrix.replicateCol (Fin 1) w := by
    ext i k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul]
  exact Matrix.frobenius_norm_mul A (Matrix.replicateCol (Fin 1) w)

/-- Every entry of `C.stoichiometricMatrix` is bounded in absolute value by `C.reactionOrder`. -/
theorem abs_stoichiometricMatrix_le_reactionOrder {N_X N_v N_e : ℕ}
    (C : HypergraphCRN N_X N_v N_e) (j : Fin N_X) (e : Fin N_e) :
    |C.stoichiometricMatrix j e| ≤ (C.reactionOrder : ℝ) := by
  rw [HypergraphCRN.stoichiometricMatrix_apply]
  have hmax : max (C.gamma j (C.head e)) (C.gamma j (C.tail e)) ≤ C.reactionOrder := by
    rw [HypergraphCRN.reactionOrder_def]
    exact Finset.le_sup (f := fun p : Fin N_X × Fin N_e ↦
      max (C.gamma p.1 (C.head p.2)) (C.gamma p.1 (C.tail p.2))) (Finset.mem_univ (j, e))
  have hhead : (C.gamma j (C.head e) : ℝ) ≤ (C.reactionOrder : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans hmax
  have htail : (C.gamma j (C.tail e) : ℝ) ≤ (C.reactionOrder : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hmax
  have hhead_nn : (0 : ℝ) ≤ (C.gamma j (C.head e) : ℝ) := Nat.cast_nonneg _
  have htail_nn : (0 : ℝ) ≤ (C.gamma j (C.tail e) : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact Frobenius norm `\|S_{\mathrm{ub}}\|_{\mathrm{F}} = m \sqrt{N_X N_e}` of the
constant upper-bound stoichiometric matrix (Eq. (5.13)). -/
theorem frobeniusNorm_upperBoundStoichiometricMatrix (N_X N_e m : ℕ) :
    ‖upperBoundStoichiometricMatrix N_X N_e m‖ = (m : ℝ) * Real.sqrt ((N_X : ℝ) * (N_e : ℝ)) := by
  have hsq : ‖upperBoundStoichiometricMatrix N_X N_e m‖ ^ 2 =
      (m : ℝ) ^ 2 * ((N_X : ℝ) * (N_e : ℝ)) := by
    rw [frobeniusNorm_sq_eq_sum]
    simp only [upperBoundStoichiometricMatrix_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg m)] at hsqrt

/-- Frobenius norm bound `\|S\|_{\mathrm{F}} \le \|S_{\mathrm{ub}}\|_{\mathrm{F}}`. -/
theorem frobeniusNorm_stoichiometricMatrix_le {N_X N_v N_e : ℕ}
    (C : HypergraphCRN N_X N_v N_e) :
    ‖C.stoichiometricMatrix‖ ≤ ‖upperBoundStoichiometricMatrix N_X N_e C.reactionOrder‖ := by
  refine frobeniusNorm_le_of_abs_le _ _ fun j e ↦ ?_
  calc |C.stoichiometricMatrix j e|
      ≤ (C.reactionOrder : ℝ) := abs_stoichiometricMatrix_le_reactionOrder C j e
    _ = |upperBoundStoichiometricMatrix N_X N_e C.reactionOrder j e| := by
        rw [upperBoundStoichiometricMatrix_apply, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Transposed Frobenius norm bound
`\|S^\intercal\|_{\mathrm{F}} \le \|S_{\mathrm{ub}}^\intercal\|_{\mathrm{F}}`. -/
theorem frobeniusNorm_stoichiometricMatrix_transpose_le {N_X N_v N_e : ℕ}
    (C : HypergraphCRN N_X N_v N_e) :
    ‖C.stoichiometricMatrixᵀ‖ ≤
      ‖(upperBoundStoichiometricMatrix N_X N_e C.reactionOrder)ᵀ‖ := by
  rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
  exact frobeniusNorm_stoichiometricMatrix_le C

/-- Cauchy--Schwarz bound `|(S^\intercal v)_e| \le \|S^\intercal\|_{\mathrm{F}} \|v\|_2`
(Eqs. (5.10)--(5.11)). -/
theorem abs_transpose_mulVec_le_frobenius {N_X N_e : ℕ}
    (S : Matrix (Fin N_X) (Fin N_e) ℝ) (v : Fin N_X → ℝ) (e : Fin N_e) :
    |(Sᵀ *ᵥ v) e| ≤ ‖Sᵀ‖ * frobeniusBroadcast v e := by
  have hcs : ((Sᵀ *ᵥ v) e) ^ 2 ≤
      (∑ j : Fin N_X, (Sᵀ e j) ^ 2) * (∑ j : Fin N_X, (v j) ^ 2) := by
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Sᵀ e j) v
  have hrow : ∑ j : Fin N_X, (Sᵀ e j) ^ 2 ≤ ‖Sᵀ‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum]
    exact Finset.single_le_sum (fun e' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ e)
  have hmul_le : ((Sᵀ *ᵥ v) e) ^ 2 ≤ (‖Sᵀ‖ * frobeniusBroadcast v e) ^ 2 := by
    calc ((Sᵀ *ᵥ v) e) ^ 2
        ≤ (∑ j : Fin N_X, (Sᵀ e j) ^ 2) * (∑ j : Fin N_X, (v j) ^ 2) := hcs
      _ ≤ ‖Sᵀ‖ ^ 2 * (∑ j : Fin N_X, (v j) ^ 2) :=
          mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (‖Sᵀ‖ * frobeniusBroadcast v e) ^ 2 := by
          rw [frobeniusBroadcast_def, ← frobeniusNorm_replicateCol_sq]; ring
  have hsqrt := Real.sqrt_le_sqrt hmul_le
  rwa [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (by rw [frobeniusBroadcast_def]; exact norm_nonneg _))]
    at hsqrt

end StoichiometricAndFrobenius

/-! ## Section 2: Dissipation Gradient Monotonicity and Network Speed Bound -/

section NetworkSpeedBound

/-- Taking entrywise absolute values of the thermodynamic force vector leaves the Frobenius norm of
`\partial_f \Psi^*_\omega(f)` unchanged when `\omega \ge 0` (Eq. (5.4)). -/
theorem norm_gradDissipationPotentialStar_absVec {m : ℕ} {omega : Fin m → ℝ}
    (homega : ∀ e, 0 ≤ omega e) (f : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) (gradDissipationPotentialStar omega f)‖ =
      ‖Matrix.replicateCol (Fin 1) (gradDissipationPotentialStar omega (absVec f))‖ := by
  have habs : ∀ e : Fin m,
      |gradDissipationPotentialStar omega f e| =
        |gradDissipationPotentialStar omega (absVec f) e| := by
    intro e
    rw [gradDissipationPotentialStar_def, gradDissipationPotentialStar_def, absVec_def, abs_mul,
      abs_mul, abs_of_nonneg (homega e)]
    congr 1
    rcases le_or_gt 0 (f e) with h | h
    · rw [abs_of_nonneg h]
    · have hle : Real.sinh (f e) ≤ 0 := by
        simpa using Real.sinh_le_sinh.mpr h.le
      rw [abs_of_neg h, abs_of_nonpos hle, Real.sinh_neg, abs_of_nonneg (neg_nonneg.mpr hle)]
  exact le_antisymm
    (frobeniusNorm_le_of_abs_le _ _ fun e _ ↦ by
      simp only [Matrix.replicateCol_apply]; exact (habs e).le)
    (frobeniusNorm_le_of_abs_le _ _ fun e _ ↦ by
      simp only [Matrix.replicateCol_apply]; exact (habs e).symm.le)

/-- Monotonicity of `\|\partial_f \Psi^*_\omega(f)\|_{\mathrm{F}}` in nonnegative activity `\omega`
and nonnegative force `f`. -/
theorem norm_gradDissipationPotentialStar_mono {m : ℕ} {omega₁ omega₂ f₁ f₂ : Fin m → ℝ}
    (homega₁ : ∀ e, 0 ≤ omega₁ e) (homega_le : ∀ e, omega₁ e ≤ omega₂ e)
    (hf₁ : ∀ e, 0 ≤ f₁ e) (hf_le : ∀ e, f₁ e ≤ f₂ e) :
    ‖Matrix.replicateCol (Fin 1) (gradDissipationPotentialStar omega₁ f₁)‖ ≤
      ‖Matrix.replicateCol (Fin 1) (gradDissipationPotentialStar omega₂ f₂)‖ := by
  refine frobeniusNorm_le_of_abs_le _ _ fun e _ ↦ ?_
  simp only [Matrix.replicateCol_apply, gradDissipationPotentialStar_def]
  have hsinh1_nn : 0 ≤ Real.sinh (f₁ e) := Real.sinh_nonneg_iff.mpr (hf₁ e)
  have hprod1_nn : 0 ≤ omega₁ e * Real.sinh (f₁ e) := mul_nonneg (homega₁ e) hsinh1_nn
  have hprod_le : omega₁ e * Real.sinh (f₁ e) ≤ omega₂ e * Real.sinh (f₂ e) :=
    mul_le_mul (homega_le e) (Real.sinh_le_sinh.mpr (hf_le e)) hsinh1_nn
      ((homega₁ e).trans (homega_le e))
  rw [abs_of_nonneg hprod1_nn, abs_of_nonneg (hprod1_nn.trans hprod_le)]
  exact hprod_le

/-- Network-level CRN speed bound (Eq. (5.5)):
`\|\dot{x}\|_{\mathrm{F}} \le \|S\|_{\mathrm{F}} \|\partial_f \Psi^*_{\omega(x)}(\frac{1}{2}
\|S^\intercal\|_{\mathrm{F}} \|\nabla_x D_{\mathrm{KL}}(x \Vert \hat{x})\|_{\mathrm{F}}^{N_X
\to N_e})\|_{\mathrm{F}}`. -/
theorem creDrift_frobenius_le_network_bound {N_X N_v N_e : ℕ}
    (C : HypergraphCRN N_X N_v N_e) (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {xEq xHat x : Fin N_X → ℝ} (hdb : C.SatisfiesDetailedBalance xEq)
    (hxHat : xHat ∈ C.equilibriumSet) (hx : ∀ j, 0 < x j) :
    ‖Matrix.replicateCol (Fin 1) (C.creDrift x)‖ ≤
      ‖C.stoichiometricMatrix‖ *
        ‖Matrix.replicateCol (Fin 1)
          (gradDissipationPotentialStar (C.freneticActivity x)
            ((1 / 2 * ‖C.stoichiometricMatrixᵀ‖) •
              frobeniusBroadcast (gradKlDivVec x xHat)))‖ := by
  let f : Fin N_e → ℝ := -(1 / 2 : ℝ) • (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat)
  have hmul : ‖Matrix.replicateCol (Fin 1) (C.creDrift x)‖ ≤
      ‖C.stoichiometricMatrix‖ *
        ‖Matrix.replicateCol (Fin 1) (gradDissipationPotentialStar (C.freneticActivity x) f)‖ := by
    rw [C.creDrift_eq_geometric_equilibrium h hk hdb hxHat hx]
    exact frobeniusNorm_replicateCol_mulVec_le C.stoichiometricMatrix _
  have hle : ∀ e : Fin N_e,
      absVec f e ≤
        ((1 / 2 * ‖C.stoichiometricMatrixᵀ‖) • frobeniusBroadcast (gradKlDivVec x xHat)) e := by
    intro e
    simp only [absVec_def, f, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_transpose_mulVec_le_frobenius C.stoichiometricMatrix (gradKlDivVec x xHat) e)
      (by norm_num)
  have hmono :
      ‖Matrix.replicateCol (Fin 1)
          (gradDissipationPotentialStar (C.freneticActivity x) (absVec f))‖ ≤
        ‖Matrix.replicateCol (Fin 1)
          (gradDissipationPotentialStar (C.freneticActivity x)
            ((1 / 2 * ‖C.stoichiometricMatrixᵀ‖) •
              frobeniusBroadcast (gradKlDivVec x xHat)))‖ :=
    norm_gradDissipationPotentialStar_mono (C.freneticActivity_nonneg x) (fun _ ↦ le_rfl)
      (fun e ↦ abs_nonneg (f e)) hle
  rw [norm_gradDissipationPotentialStar_absVec (C.freneticActivity_nonneg x) f] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left hmono (norm_nonneg _))

end NetworkSpeedBound

/-! ## Section 3: Worst-Case Unit Direction for the KL Hessian -/

section KLHessianRayleigh

/-- Equivalence between the unit Euclidean sphere condition `\sum_i e_i^2 = 1` and unit Frobenius
norm `\|e\|_{\mathrm{F}} = 1` of the column representation. -/
theorem sum_sq_eq_one_iff_frobeniusNorm_replicateCol_eq_one {N_X : ℕ} (e : Fin N_X → ℝ) :
    (∑ i : Fin N_X, (e i) ^ 2 = 1) ↔ ‖Matrix.replicateCol (Fin 1) e‖ = 1 := by
  rw [← frobeniusNorm_replicateCol_sq]
  exact ⟨fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one],
    fun h ↦ by rw [h, one_pow]⟩

/-- Rayleigh quotient bound `e^\intercal G_{\phi_{\mathrm{KL}}}(x) e \le (\min_i x_i)^{-1}` for
every unit vector `e` (`\sum_i e_i^2 = 1`) and `x > 0` (Eq. (5.12)). -/
theorem quadForm_klHessian_le_inv_min {N_X : ℕ} [NeZero N_X] {x : Fin N_X → ℝ}
    (hx : ∀ i, 0 < x i) {e : Fin N_X → ℝ} (he : ∑ i : Fin N_X, (e i) ^ 2 = 1) :
    dotProduct e (klHessian x *ᵥ e) ≤ (Finset.univ.inf' Finset.univ_nonempty x)⁻¹ := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hm_pos : 0 < m := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty x; rw [hi0]; exact hx i0
  have hdiag : dotProduct e (klHessian x *ᵥ e) = ∑ i : Fin N_X, (e i) ^ 2 * (x i)⁻¹ := by
    rw [klHessian_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; ring
  rw [hdiag]
  calc ∑ i : Fin N_X, (e i) ^ 2 * (x i)⁻¹
      ≤ ∑ i : Fin N_X, (e i) ^ 2 * m⁻¹ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos (Finset.inf'_le x (Finset.mem_univ i)))
            (sq_nonneg _)
    _ = (∑ i : Fin N_X, (e i) ^ 2) * m⁻¹ := by rw [← Finset.sum_mul]
    _ = m⁻¹ := by rw [he, one_mul]

/-- The basis vector `Pi.single iStar 1` at a coordinate `iStar` attaining `\min_i x_i` is a unit
vector attaining the spectral upper bound `(\min_i x_i)^{-1}` in Eq. (5.12). -/
theorem quadForm_klHessian_basis_eq_inv_min {N_X : ℕ} [NeZero N_X] {x : Fin N_X → ℝ}
    {iStar : Fin N_X} (hiStar : x iStar = Finset.univ.inf' Finset.univ_nonempty x) :
    (∑ i : Fin N_X, ((Pi.single iStar (1 : ℝ) : Fin N_X → ℝ) i) ^ 2 = 1) ∧
      dotProduct (Pi.single iStar (1 : ℝ)) (klHessian x *ᵥ Pi.single iStar (1 : ℝ)) =
        (Finset.univ.inf' Finset.univ_nonempty x)⁻¹ := by
  refine ⟨by simp [Pi.single_apply], ?_⟩
  rw [klHessian_def, dotProduct]
  simp [Matrix.mulVec_diagonal, Pi.single_apply, hiStar]

/-- Existence of a coordinate basis unit vector `Pi.single iStar 1` attaining the maximum Rayleigh
quotient `(\min_i x_i)^{-1}` of `klHessian x` (Eq. (5.12)). -/
theorem exists_basis_quadForm_klHessian_eq_inv_min {N_X : ℕ} [NeZero N_X] (x : Fin N_X → ℝ) :
    ∃ iStar : Fin N_X,
      x iStar = Finset.univ.inf' Finset.univ_nonempty x ∧
      (∑ i : Fin N_X, ((Pi.single iStar (1 : ℝ) : Fin N_X → ℝ) i) ^ 2 = 1) ∧
      dotProduct (Pi.single iStar (1 : ℝ)) (klHessian x *ᵥ Pi.single iStar (1 : ℝ)) =
        (Finset.univ.inf' Finset.univ_nonempty x)⁻¹ := by
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hbasis := quadForm_klHessian_basis_eq_inv_min hiStar.symm
  exact ⟨iStar, hiStar.symm, hbasis.1, hbasis.2⟩

end KLHessianRayleigh

/-! ## Section 4: Class-Uniform Upper-Bound System (`S_ub`, `R_ub`, `\omega_ub`) -/

section ClassUpperBound

/-- When `x_i \le 1`, `[R_{\mathrm{ub}}(x)]_{i,e} = \min_{i'} R_{i',e} \le R_{i,e}`
(Eq. (5.14)). -/
theorem activityExponent_le_upperBound_of_le_one {N_X N_e : ℕ} [NeZero N_X]
    (R : Matrix (Fin N_X) (Fin N_e) ℝ) (x : Fin N_X → ℝ) {i : Fin N_X}
    (hx : x i ≤ 1) (e : Fin N_e) :
    upperBoundActivityExponentMatrix R x i e ≤ R i e := by
  rw [upperBoundActivityExponentMatrix_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd hx hnot)]
  exact Finset.inf'_le (fun i' : Fin N_X ↦ R i' e) (Finset.mem_univ i)

/-- When `1 < x_i`, `R_{i,e} \le \max_{i'} R_{i',e} = [R_{\mathrm{ub}}(x)]_{i,e}`
(Eq. (5.14)). -/
theorem activityExponent_ge_upperBound_of_gt_one {N_X N_e : ℕ} [NeZero N_X]
    (R : Matrix (Fin N_X) (Fin N_e) ℝ) (x : Fin N_X → ℝ) {i : Fin N_X}
    (hx : 1 < x i) (e : Fin N_e) :
    R i e ≤ upperBoundActivityExponentMatrix R x i e := by
  rw [upperBoundActivityExponentMatrix_def,
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le_of_gt hx))]
  exact Finset.le_sup' (fun i' : Fin N_X ↦ R i' e) (Finset.mem_univ i)

/-- Entrywise power bound `x_i^{R_{i,e}/2} \le x_i^{[R_{\mathrm{ub}}(x)]_{i,e}/2}` for `x_i > 0`
across both regimes `0 < x_i \le 1` and `1 < x_i`. -/
theorem rpow_activityExponent_le_upperBound {N_X N_e : ℕ} [NeZero N_X]
    (R : Matrix (Fin N_X) (Fin N_e) ℝ) {x : Fin N_X → ℝ} {i : Fin N_X}
    (hx : 0 < x i) (e : Fin N_e) :
    (x i) ^ (R i e / 2) ≤ (x i) ^ (upperBoundActivityExponentMatrix R x i e / 2) := by
  by_cases hle : x i ≤ 1
  · refine Real.rpow_le_rpow_of_exponent_ge hx hle ?_
    linarith [activityExponent_le_upperBound_of_le_one R x hle e]
  · have hgt : 1 < x i := lt_of_not_ge hle
    refine Real.rpow_le_rpow_of_exponent_le hgt.le ?_
    linarith [activityExponent_ge_upperBound_of_gt_one R x hgt e]

/-- Entrywise dominance `\omega_e(x) \le \omega_{\mathrm{ub}, e}(x)` of the mass-action frenetic
activity by the class-uniform upper-bound frenetic activity (Eq. (5.16)). -/
theorem freneticActivity_le_upperBoundFreneticActivity {N_X N_v N_e : ℕ} [NeZero N_X]
    (C : HypergraphCRN N_X N_v N_e) (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    C.freneticActivity x e ≤ upperBoundFreneticActivity C x e := by
  rw [C.freneticActivity_eq_rate_geomMean_mul_rpow h hk hx e, upperBoundFreneticActivity_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hx j).le _) fun j _ ↦ ?_
  exact rpow_activityExponent_le_upperBound C.activityExponentMatrix (hx j) e

/-- Class-uniform upper bound on the CRE drift norm (Eq. (5.15)):
`\|\dot{x}\|_{\mathrm{F}} \le \|S_{\mathrm{ub}}\|_{\mathrm{F}} \|\partial_f
\Psi^*_{\omega_{\mathrm{ub}}(x)}(\frac{1}{2} \|S_{\mathrm{ub}}^\intercal\|_{\mathrm{F}}
\|\nabla_x D_{\mathrm{KL}}(x \Vert \hat{x})\|_{\mathrm{F}}^{N_X \to N_e})\|_{\mathrm{F}}`. -/
theorem creDrift_frobenius_le_class_upperBound {N_X N_v N_e : ℕ} [NeZero N_X]
    (C : HypergraphCRN N_X N_v N_e) (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {xEq xHat x : Fin N_X → ℝ} (hdb : C.SatisfiesDetailedBalance xEq)
    (hxHat : xHat ∈ C.equilibriumSet) (hx : ∀ j, 0 < x j) :
    ‖Matrix.replicateCol (Fin 1) (C.creDrift x)‖ ≤
      ‖upperBoundStoichiometricMatrix N_X N_e C.reactionOrder‖ *
        ‖Matrix.replicateCol (Fin 1)
          (gradDissipationPotentialStar (upperBoundFreneticActivity C x)
            ((1 / 2 * ‖(upperBoundStoichiometricMatrix N_X N_e C.reactionOrder)ᵀ‖) •
              frobeniusBroadcast (gradKlDivVec x xHat)))‖ := by
  have hf_nn : ∀ e : Fin N_e, 0 ≤
      ((1 / 2 * ‖C.stoichiometricMatrixᵀ‖) • frobeniusBroadcast (gradKlDivVec x xHat)) e :=
    fun e ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, frobeniusBroadcast_def]
      exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
  have hf_le : ∀ e : Fin N_e,
      ((1 / 2 * ‖C.stoichiometricMatrixᵀ‖) • frobeniusBroadcast (gradKlDivVec x xHat)) e ≤
        ((1 / 2 * ‖(upperBoundStoichiometricMatrix N_X N_e C.reactionOrder)ᵀ‖) •
          frobeniusBroadcast (gradKlDivVec x xHat)) e := fun e ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, frobeniusBroadcast_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (frobeniusNorm_stoichiometricMatrix_transpose_le C)
        (by norm_num)) (norm_nonneg _)
  have hgrad := norm_gradDissipationPotentialStar_mono (C.freneticActivity_nonneg x)
    (fun e ↦ freneticActivity_le_upperBoundFreneticActivity C h hk hx e) hf_nn hf_le
  exact (creDrift_frobenius_le_network_bound C h hk hdb hxHat hx).trans
    (mul_le_mul (frobeniusNorm_stoichiometricMatrix_le C) hgrad (norm_nonneg _) (norm_nonneg _))

end ClassUpperBound

/-! ## Section 5: Entropy Production Relation and Four-Species Quartic Witness -/

section EntropyAndQuarticWitness

/-- Total thermodynamic entropy `\Sigma_{\mathrm{tot}}(x) = \Sigma_0 - (V / T)
D_{\mathrm{KL}}(x \Vert \hat{x})` (Sections VI.D and VII). -/
@[expose] noncomputable def totalEntropy {n : ℕ} (sigma0 V T : ℝ)
    (x xHat : Fin n → ℝ) : ℝ :=
  sigma0 - (V / T) * klDivVec x xHat

theorem totalEntropy_def {n : ℕ} (sigma0 V T : ℝ) :
    totalEntropy (n := n) sigma0 V T = fun x xHat ↦ sigma0 - (V / T) * klDivVec x xHat := rfl

@[simp, grind =]
theorem totalEntropy_apply {n : ℕ} (sigma0 V T : ℝ) (x xHat : Fin n → ℝ) :
    totalEntropy sigma0 V T x xHat = sigma0 - (V / T) * klDivVec x xHat := rfl

/-- Entropy production relation `\Sigma_{\mathrm{tot}}(x_t) - \Sigma_{\mathrm{tot}}(x_{t'}) =
-(V / T) (D_{\mathrm{KL}}(x_t \Vert \hat{x}) - D_{\mathrm{KL}}(x_{t'} \Vert \hat{x}))`
(Eq. (6.3) / Eq. (7.1)). -/
theorem entropyProduction_change_eq {n : ℕ} (sigma0 V T : ℝ) (x x' xHat : Fin n → ℝ) :
    totalEntropy sigma0 V T x xHat - totalEntropy sigma0 V T x' xHat =
      -(V / T) * (klDivVec x xHat - klDivVec x' xHat) := by
  simp only [totalEntropy_apply]
  ring

/-- Nonnegativity of entropy production `\Sigma_{\mathrm{tot}}(x_t) - \Sigma_{\mathrm{tot}}(x_{t'})
\ge 0` whenever `V \ge 0`, `T > 0`, and KL divergence decreases from `x_{t'}` to `x_t`. -/
theorem entropyProduction_change_nonneg {n : ℕ} (sigma0 V T : ℝ) (x x' xHat : Fin n → ℝ)
    (hV : 0 ≤ V) (hT : 0 < T) (hkl : klDivVec x xHat ≤ klDivVec x' xHat) :
    0 ≤ totalEntropy sigma0 V T x xHat - totalEntropy sigma0 V T x' xHat := by
  rw [entropyProduction_change_eq]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg hV hT.le)) (sub_nonpos.mpr hkl)

/-- Reversible four-species quartic CRN `X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4` from Section VI.A,
Eq. (6.1a) (`N_X = 4`, `N_v = 2`, `N_e = 1`, `m = 4`, `k^+ = k^- = 1`). -/
@[expose] def fourSpeciesQuarticCRN : HypergraphCRN 4 2 1 where
  gamma := ![![1, 0], ![4, 0], ![0, 4], ![0, 4]]
  head := fun _ ↦ 0
  tail := fun _ ↦ 1
  kPlus := fun _ ↦ 1
  kMinus := fun _ ↦ 1

/-- Reference equilibrium state `\hat{x} = [1, 1, 1, 1]^\intercal` for Section VI.A. -/
@[expose] def fourSpeciesXHat : Fin 4 → ℝ := ![1, 1, 1, 1]

theorem fourSpeciesXHat_def : fourSpeciesXHat = ![1, 1, 1, 1] := rfl

/-- Initial state `x_{\mathrm{ini}} = [9/8, 87/80, 27/20, 27/20]^\intercal` for Section VI.A. -/
@[expose] noncomputable def fourSpeciesXIni : Fin 4 → ℝ := ![9 / 8, 87 / 80, 27 / 20, 27 / 20]

theorem fourSpeciesXIni_def : fourSpeciesXIni = ![9 / 8, 87 / 80, 27 / 20, 27 / 20] := rfl

/-- Reaction order of `fourSpeciesQuarticCRN` (`X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4`) equals `4`. -/
theorem fourSpeciesQuarticCRN_reactionOrder : fourSpeciesQuarticCRN.reactionOrder = 4 := by decide

/-- `fourSpeciesQuarticCRN` has distinct head and tail hypervertices. -/
theorem fourSpeciesQuarticCRN_hasDistinctEndpoints :
    fourSpeciesQuarticCRN.HasDistinctEndpoints := fun e ↦ by fin_cases e; decide

/-- `fourSpeciesQuarticCRN` has strictly positive forward and reverse reaction rates. -/
theorem fourSpeciesQuarticCRN_hasPosRates : fourSpeciesQuarticCRN.HasPosRates := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> (fin_cases e; norm_num [fourSpeciesQuarticCRN])

/-- `fourSpeciesQuarticCRN` satisfies detailed balance at `\hat{x} = [1, 1, 1, 1]^\intercal`. -/
theorem fourSpeciesQuarticCRN_satisfiesDetailedBalance :
    fourSpeciesQuarticCRN.SatisfiesDetailedBalance fourSpeciesXHat := by
  refine ⟨fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases j <;> norm_num [fourSpeciesXHat]
  · fin_cases e
    simp [fourSpeciesQuarticCRN, fourSpeciesXHat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `\hat{x} = [1, 1, 1, 1]^\intercal` lies in the equilibrium set of
`fourSpeciesQuarticCRN`. -/
theorem fourSpeciesXHat_mem_equilibriumSet :
    fourSpeciesXHat ∈ fourSpeciesQuarticCRN.equilibriumSet :=
  (fourSpeciesQuarticCRN.mem_equilibriumSet_iff_detailedBalance
    fourSpeciesQuarticCRN_hasDistinctEndpoints fourSpeciesQuarticCRN_hasPosRates
    fourSpeciesXHat).mpr fourSpeciesQuarticCRN_satisfiesDetailedBalance

/-- All coordinates of `fourSpeciesXIni` are strictly positive. -/
theorem fourSpeciesXIni_pos : ∀ j : Fin 4, 0 < fourSpeciesXIni j := by
  intro j
  fin_cases j <;> norm_num [fourSpeciesXIni]

/-- Exact Frobenius norm `\|S_{\mathrm{ub}}\|_{\mathrm{F}} = 8` for the `(4, 1, 4)` CRN class
containing `fourSpeciesQuarticCRN`. -/
theorem fourSpeciesQuarticCRN_norm_upperBoundStoichiometricMatrix :
    ‖upperBoundStoichiometricMatrix 4 1 fourSpeciesQuarticCRN.reactionOrder‖ = 8 := by
  rw [fourSpeciesQuarticCRN_reactionOrder, frobeniusNorm_upperBoundStoichiometricMatrix]
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  norm_num

/-- Explicit class-uniform speed limit inequality instantiated on the non-degenerate four-species
quartic CRN `X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4` at `x_{\mathrm{ini}} = [9/8, 87/80, 27/20, 27/20]`
and `\hat{x} = [1, 1, 1, 1]` (Eqs. (5.15) and (6.1a)). -/
theorem fourSpeciesQuarticCRN_creDrift_frobenius_le_class_upperBound :
    ‖Matrix.replicateCol (Fin 1) (fourSpeciesQuarticCRN.creDrift fourSpeciesXIni)‖ ≤
      ‖upperBoundStoichiometricMatrix 4 1 fourSpeciesQuarticCRN.reactionOrder‖ *
        ‖Matrix.replicateCol (Fin 1)
          (gradDissipationPotentialStar
            (upperBoundFreneticActivity fourSpeciesQuarticCRN fourSpeciesXIni)
            ((1 / 2 * ‖(upperBoundStoichiometricMatrix 4 1
              fourSpeciesQuarticCRN.reactionOrder)ᵀ‖) •
              frobeniusBroadcast (gradKlDivVec fourSpeciesXIni fourSpeciesXHat)))‖ :=
  creDrift_frobenius_le_class_upperBound fourSpeciesQuarticCRN
    fourSpeciesQuarticCRN_hasDistinctEndpoints fourSpeciesQuarticCRN_hasPosRates
    fourSpeciesQuarticCRN_satisfiesDetailedBalance fourSpeciesXHat_mem_equilibriumSet
    fourSpeciesXIni_pos

end EntropyAndQuarticWitness

end Papers.arxiv_2309_10334
