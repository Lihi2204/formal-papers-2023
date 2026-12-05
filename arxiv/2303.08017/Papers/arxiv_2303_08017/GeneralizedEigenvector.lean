module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2303_08017.MatrixLogDet
public import Papers.arxiv_2303_08017.SemanticInformation
public import Papers.arxiv_2303_08017.SystemModel
public import Mathlib.Analysis.Complex.Order

/-!
# Causality-Aware Beamforming with Generalized Eigenvectors

This module formalizes Section 3.2 (Causality Aware BF with Generalized Eigen Vectors (GEV)) of
C. K. Thomas and W. Saad, *"Reliable Beamforming at Terahertz Bands: Are Causal Representations
the Way Forward?"* (`arXiv:2303.08017v1`), covering the alternating optimization subproblem
$\mathcal{P}_2$ (`eq_P2`, Eq. (7)), concavity of the desired-signal term and convexity of the
multi-user leakage term on the positive semidefinite cone, the difference-of-convex (DC)
first-order Taylor minorization surrogate (`eq_V_opt_approx`, Eq. (9)), Theorem 1 (`theorem_gev`,
`eq_gev_theorem`, Eq. (8)), the directional `HasDerivAt` stationarity proof and vectorized
generalized-eigenvector stationarity equivalence (`eq_gev`, Eq. (10)), and dominant columnwise
generalized eigenvectors.

## Main declarations

- `Papers.arxiv_2303_08017.p2SignalTerm`, `Papers.arxiv_2303_08017.p2LeakageTerm`,
  `Papers.arxiv_2303_08017.p2Objective`: decomposition of subproblem $\mathcal{P}_2$ (`eq_P2`,
  Eq. (7)) into the desired-signal log-determinant term and the multi-user leakage log-determinant
  term, full-sum recombination (`Papers.arxiv_2303_08017.p2Objective_eq_sum_all`), concavity of
  the signal term (`Papers.arxiv_2303_08017.p2SignalTerm_concaveOn_posSemidef`), convexity of
  the leakage term (`Papers.arxiv_2303_08017.p2LeakageTerm_convexOn_posSemidef`), and the DC
  first-order Taylor minorization bounds (`Papers.arxiv_2303_08017.p2Leakage_surrogate_le`,
  `Papers.arxiv_2303_08017.p2Leakage_surrogate_eq_self`).
- `Papers.arxiv_2303_08017.txSignalMatrix`, `Papers.arxiv_2303_08017.txLeakageMatrix`,
  `Papers.arxiv_2303_08017.rxSignalMatrix`, `Papers.arxiv_2303_08017.rxLeakageMatrix`: the
  transmit and receive signal and leakage matrices $\boldsymbol{S}_{t,k}, \boldsymbol{I}_{t,k},
  \boldsymbol{S}_{r,k}, \boldsymbol{I}_{r,k}$ of Theorem 1 (`eq_gev_theorem`, Eq. (8)), together
  with their Hermitian symmetry (`Papers.arxiv_2303_08017.isHermitian_txSignalMatrix`,
  `Papers.arxiv_2303_08017.isHermitian_txLeakageMatrix`,
  `Papers.arxiv_2303_08017.isHermitian_rxSignalMatrix`,
  `Papers.arxiv_2303_08017.isHermitian_rxLeakageMatrix`), Kronecker sum factorization
  (`Papers.arxiv_2303_08017.txLeakageMatrix_eq_kronecker_sum`), and rank-1 outer-product
  representation (`Papers.arxiv_2303_08017.rxSignalMatrix_eq_vecMulVec`).
- `Papers.arxiv_2303_08017.dcLinearizedObjective`: the first-order Taylor / difference-of-convex
  linearized objective (`eq_V_opt_approx`, Eq. (9)), its vectorized quadratic-form representation
  (`Papers.arxiv_2303_08017.dcLinearizedObjective_eq_p2SignalTerm_sub_quadForm`), and its
  directional derivative along $\boldsymbol{V}_k + t\boldsymbol{\Delta}$
  (`Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_dir`).
- `Papers.arxiv_2303_08017.IsGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.IsColumnwiseGEV`,
  `Papers.arxiv_2303_08017.IsDominantColumnwiseGEV`: generalized eigenvector, columnwise
  generalized eigenvector, and dominant-$D$ generalized eigenvector predicates for Theorem 1
  (`theorem_gev`), the directional stationarity equivalences
  `Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_eq_zero_iff_stationarity`,
  `Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_eq_zero_iff_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.matrix_stationarity_iff_eq_gev`,
  `Papers.arxiv_2303_08017.eq_gev_iff_isGeneralizedEigenvector_tx`,
  `Papers.arxiv_2303_08017.theorem_gev_tx_stationarity_iff` (`eq_gev`, Eq. (10)), and
  `Papers.arxiv_2303_08017.theorem_gev_rx_stationarity_iff` (`eq_gev_theorem`, Eq. (8)), the
  Rayleigh quotient compromise identities
  (`Papers.arxiv_2303_08017.rayleigh_numer_eq_mul_of_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.rayleighQuotient_eq_of_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.IsColumnwiseGEV.rayleighQuotient_eq`,
  `Papers.arxiv_2303_08017.IsDominantColumnwiseGEV.rayleighQuotient_eq`), and the semantic
  null-space orthogonality theorems
  (`Papers.arxiv_2303_08017.txLeakageMatrix_mulVec_vec_eq_zero_of_active_channel_null`,
  `Papers.arxiv_2303_08017.conjTranspose_mul_rxLeakageMatrix_mul_eq_zero_of_effChannel_null`).

## Source correspondence

- Equation (7),  (lines 435–442) ↔
  `Papers.arxiv_2303_08017.p2SignalTerm`, `Papers.arxiv_2303_08017.p2LeakageTerm`,
  `Papers.arxiv_2303_08017.p2Objective`, `Papers.arxiv_2303_08017.p2Objective_eq_sum_all`,
  `Papers.arxiv_2303_08017.p2SignalTerm_concaveOn_posSemidef`,
  `Papers.arxiv_2303_08017.p2LeakageTerm_convexOn_posSemidef`
- Theorem 1,  and Equation (8),  (lines 443–457) ↔
  `Papers.arxiv_2303_08017.txSignalMatrix`, `Papers.arxiv_2303_08017.txLeakageMatrix`,
  `Papers.arxiv_2303_08017.rxSignalMatrix`, `Papers.arxiv_2303_08017.rxLeakageMatrix`,
  `Papers.arxiv_2303_08017.IsGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.IsColumnwiseGEV`,
  `Papers.arxiv_2303_08017.IsDominantColumnwiseGEV`,
  `Papers.arxiv_2303_08017.theorem_gev_rx_stationarity_iff`,
  `Papers.arxiv_2303_08017.rayleighQuotient_eq_of_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.IsColumnwiseGEV.rayleighQuotient_eq`,
  `Papers.arxiv_2303_08017.IsDominantColumnwiseGEV.rayleighQuotient_eq`
- Equation (9),  (lines 459–465) ↔
  `Papers.arxiv_2303_08017.p2Leakage_surrogate_le`,
  `Papers.arxiv_2303_08017.p2Leakage_surrogate_eq_self`,
  `Papers.arxiv_2303_08017.dcLinearizedObjective`,
  `Papers.arxiv_2303_08017.star_vec_dotProduct_txSignalMatrix_mulVec_vec`,
  `Papers.arxiv_2303_08017.star_vec_dotProduct_txLeakageMatrix_mulVec_vec`,
  `Papers.arxiv_2303_08017.dcLinearizedObjective_eq_p2SignalTerm_sub_quadForm`
- Equation (10),  and semantic null-space discussion (lines 466–478) ↔
  `Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_dir`,
  `Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_eq_zero_iff_stationarity`,
  `Papers.arxiv_2303_08017.hasDerivAt_dcLinearizedObjective_eq_zero_iff_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.txSignalMatrix_mulVec_vec`,
  `Papers.arxiv_2303_08017.txLeakageMatrix_mulVec_vec`,
  `Papers.arxiv_2303_08017.matrix_stationarity_iff_eq_gev`,
  `Papers.arxiv_2303_08017.eq_gev_iff_isGeneralizedEigenvector_tx`,
  `Papers.arxiv_2303_08017.theorem_gev_tx_stationarity_iff`,
  `Papers.arxiv_2303_08017.txLeakageMatrix_mulVec_vec_eq_zero_of_active_channel_null`,
  `Papers.arxiv_2303_08017.conjTranspose_mul_rxLeakageMatrix_mul_eq_zero_of_effChannel_null`

## Formalization notes

- In Equation (8) (, line 450), the transmit signal matrix
  $\boldsymbol{S}_{t,k}$ is written once with a nested subscript `\bmS_{t_k}` in the `where`
  clause while denoted `\bmS_{t,k}` in lines 448 and 470; we formalize it uniformly as
  `Papers.arxiv_2303_08017.txSignalMatrix`.
- In Equation (7) (, line 437) and the definition of $\boldsymbol{I}_{r,k}$ in
  Equation (8) (line 451), the inner semantic-state sum over $i \neq k$ is written with user $k$'s
  weights $w_{\widehat{z}_k}$, whereas in $\boldsymbol{I}_{t,k}$ (Equation 8, line 450),
  Equation (9) (, line 462), and Equation (10) (, line 469)
  the interfering user's weights $w_{\widehat{z}_i}$ are used. We follow the paper's literal weight
  index in each respective equation (`w_k : zHatIdx → ℝ` in
  `Papers.arxiv_2303_08017.p2LeakageTerm` and `Papers.arxiv_2303_08017.rxLeakageMatrix`, and
  `w : κ → zHatIdx → ℝ` in `Papers.arxiv_2303_08017.txLeakageMatrix` and
  `Papers.arxiv_2303_08017.dcLinearizedObjective`).
- In Equation (10) (, line 469), the first displayed line states the direct
  stationarity equality $\sum_{\widehat{z}_k} w_{\widehat{z}_k} \boldsymbol{S}_{t,k}
  \mathrm{vec}(\boldsymbol{V}_k) = \boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k)$ (which is
  the generalized eigenvalue equation $\boldsymbol{S}_{t,k} \mathrm{vec}(\boldsymbol{V}_k) = \mu_k
  \boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k)$ at normalized generalized eigenvalue
  $\mu_k = (\sum_{\widehat{z}_k} w_{\widehat{z}_k})^{-1}$). We formalize both the general
  multiplier predicate `Papers.arxiv_2303_08017.IsGeneralizedEigenvector S I mu v`
  ($\boldsymbol{S}\boldsymbol{v} = \mu \boldsymbol{I}\boldsymbol{v}$) and the exact equivalence
  between Equation (10) and `Papers.arxiv_2303_08017.IsGeneralizedEigenvector` at
  $\mu_k = (\sum_{\widehat{z}_k} w_{\widehat{z}_k})^{-1}$
  (`Papers.arxiv_2303_08017.eq_gev_iff_isGeneralizedEigenvector_tx`).
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix
open scoped Kronecker ComplexOrder

/-! ### Problem $\mathcal{P}_2$ decomposition into concave signal and convex leakage terms -/

section ProblemP2

variable {κ r zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype r] [DecidableEq r] [Fintype zHatIdx]

/-- The desired-signal log-determinant term
$\sum_{\doublehat{\boldsymbol{z}}_k} w_{\widehat{z}_k} \log\det(\boldsymbol{R}_{\overline{k}}^{-1}
\boldsymbol{R}_k)$ of Problem $\mathcal{P}_2$ (`eq_P2`, Eq. (7)), which is concave with respect to
user $k$'s transmit beamforming matrix $\boldsymbol{V}_k$. -/
noncomputable def p2SignalTerm
    (w_k : zHatIdx → ℝ) (R_kbar R_k : Matrix r r ℂ) : ℝ :=
  (∑ zh : zHatIdx, w_k zh) * Real.log (R_kbar⁻¹ * R_k).det.re

theorem p2SignalTerm_def
    (w_k : zHatIdx → ℝ) (R_kbar R_k : Matrix r r ℂ) :
    p2SignalTerm w_k R_kbar R_k =
      (∑ zh : zHatIdx, w_k zh) * Real.log (R_kbar⁻¹ * R_k).det.re := by
  rfl

@[simp, grind =]
theorem p2SignalTerm_zero_weight (R_kbar R_k : Matrix r r ℂ) :
    p2SignalTerm (0 : zHatIdx → ℝ) R_kbar R_k = 0 := by
  simp [p2SignalTerm]

@[simp, grind =]
theorem p2SignalTerm_one (w_k : zHatIdx → ℝ) :
    p2SignalTerm w_k (1 : Matrix r r ℂ) (1 : Matrix r r ℂ) = 0 := by
  simp [p2SignalTerm]

/-- The multi-user leakage log-determinant term
$\sum_{i \neq k} \sum_{\doublehat{\boldsymbol{z}}_k} w_{\widehat{z}_k}
\log\det(\boldsymbol{R}_{\overline{i}}^{-1} \boldsymbol{R}_i)$ of Problem $\mathcal{P}_2$
(`eq_P2`, Eq. (7)), which is convex with respect to user $k$'s transmit beamforming matrix
$\boldsymbol{V}_k$. -/
noncomputable def p2LeakageTerm
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, (∑ zh : zHatIdx, w_k zh) * Real.log ((R_bar i)⁻¹ * R i).det.re

theorem p2LeakageTerm_def
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) :
    p2LeakageTerm k w_k R_bar R =
      ∑ i ∈ Finset.univ.erase k,
        (∑ zh : zHatIdx, w_k zh) * Real.log ((R_bar i)⁻¹ * R i).det.re := by
  rfl

@[simp, grind =]
theorem p2LeakageTerm_zero_weight (k : κ) (R_bar R : κ → Matrix r r ℂ) :
    p2LeakageTerm k (0 : zHatIdx → ℝ) R_bar R = 0 := by
  simp [p2LeakageTerm]

@[simp, grind =]
theorem p2LeakageTerm_subsingleton [Subsingleton κ]
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) :
    p2LeakageTerm k w_k R_bar R = 0 := by
  have hEmpty : Finset.univ.erase k = ∅ := by
    ext i
    simp [Subsingleton.elim i k]
  simp [p2LeakageTerm, hEmpty]

/-- The full objective function of subproblem $\mathcal{P}_2$ (`eq_P2`, Eq. (7)), expressed as the
sum of the concave desired-signal term `p2SignalTerm` and the convex multi-user leakage term
`p2LeakageTerm`. -/
noncomputable def p2Objective
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) : ℝ :=
  p2SignalTerm w_k (R_bar k) (R k) + p2LeakageTerm k w_k R_bar R

theorem p2Objective_def
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) :
    p2Objective k w_k R_bar R =
      p2SignalTerm w_k (R_bar k) (R k) + p2LeakageTerm k w_k R_bar R := by
  rfl

/-- **Full-sum recombination for Problem $\mathcal{P}_2$** (`eq_P2`, Eq. (7)): the decomposed
signal-plus-leakage objective `p2Objective` recombines into the sum over all users $i \in
\mathcal{K}$ of the weighted log-determinant rate terms. -/
theorem p2Objective_eq_sum_all
    (k : κ) (w_k : zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ) :
    p2Objective k w_k R_bar R =
      ∑ i : κ, (∑ zh : zHatIdx, w_k zh) * Real.log ((R_bar i)⁻¹ * R i).det.re := by
  rw [p2Objective_def, p2SignalTerm_def, p2LeakageTerm_def]
  exact Finset.add_sum_erase Finset.univ
    (fun i ↦ (∑ zh : zHatIdx, w_k zh) * Real.log ((R_bar i)⁻¹ * R i).det.re)
    (Finset.mem_univ k)

/-- **Concavity of the desired-signal term of Problem $\mathcal{P}_2$** (`eq_P2`, Eq. (7)): when
the total semantic weight $\sum_{\widehat{z}_k} w_{\widehat{z}_k}$ is nonnegative and
$\boldsymbol{A} \succ 0$, the desired-signal log-determinant term
$\boldsymbol{Q} \mapsto \sum_{\widehat{z}_k} w_{\widehat{z}_k}
\log\det(\boldsymbol{A}^{-1}(\boldsymbol{A} + \boldsymbol{H}\boldsymbol{Q}\boldsymbol{H}^H))$
is concave on the positive semidefinite cone $\{\boldsymbol{Q} \succeq 0\}$. -/
theorem p2SignalTerm_concaveOn_posSemidef {m : Type*} [Fintype m]
    {w_k : zHatIdx → ℝ} (hw : 0 ≤ ∑ zh : zHatIdx, w_k zh)
    {A : Matrix r r ℂ} (hA : A.PosDef) (H : Matrix r m ℂ) :
    ConcaveOn ℝ {Q : Matrix m m ℂ | Q.PosSemidef}
      (fun Q ↦ p2SignalTerm w_k A (A + H * Q * Hᴴ)) := by
  have hconc := concaveOn_log_re_det_signal_posSemidef hA H
  refine ⟨hconc.1, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_⟩
  have hstep := hconc.2 hQ₁ hQ₂ ha hb hab
  simp only [smul_eq_mul, p2SignalTerm_def] at hstep ⊢
  calc
    a * ((∑ zh : zHatIdx, w_k zh) * Real.log (A⁻¹ * (A + H * Q₁ * Hᴴ)).det.re) +
        b * ((∑ zh : zHatIdx, w_k zh) * Real.log (A⁻¹ * (A + H * Q₂ * Hᴴ)).det.re)
      = (∑ zh : zHatIdx, w_k zh) *
          (a * Real.log (A⁻¹ * (A + H * Q₁ * Hᴴ)).det.re +
            b * Real.log (A⁻¹ * (A + H * Q₂ * Hᴴ)).det.re) := by ring
    _ ≤ (∑ zh : zHatIdx, w_k zh) *
          Real.log (A⁻¹ * (A + H * (a • Q₁ + b • Q₂) * Hᴴ)).det.re :=
        mul_le_mul_of_nonneg_left hstep hw

/-- **Convexity of the multi-user leakage term of Problem $\mathcal{P}_2$** (`eq_P2`, Eq. (7)):
when the total semantic weight $\sum_{\widehat{z}_k} w_{\widehat{z}_k}$ is nonnegative and
$\boldsymbol{A}_i \succ 0$, $\boldsymbol{S}_i \succeq 0$ for every interfering user $i \neq k$,
the multi-user leakage log-determinant sum
$\boldsymbol{Q} \mapsto \sum_{i \neq k} \sum_{\widehat{z}_k} w_{\widehat{z}_k}
\log\det((\boldsymbol{A}_i + \boldsymbol{H}_i \boldsymbol{Q} \boldsymbol{H}_i^H)^{-1}
(\boldsymbol{A}_i + \boldsymbol{S}_i + \boldsymbol{H}_i \boldsymbol{Q} \boldsymbol{H}_i^H))$ is
convex on the positive semidefinite cone $\{\boldsymbol{Q} \succeq 0\}$. -/
theorem p2LeakageTerm_convexOn_posSemidef {m : Type*} [Fintype m]
    (k : κ) {w_k : zHatIdx → ℝ} (hw : 0 ≤ ∑ zh : zHatIdx, w_k zh)
    {A S : κ → Matrix r r ℂ} (hA : ∀ i ≠ k, (A i).PosDef) (hS : ∀ i ≠ k, (S i).PosSemidef)
    (H : κ → Matrix r m ℂ) :
    ConvexOn ℝ {Q : Matrix m m ℂ | Q.PosSemidef}
      (fun Q ↦ ∑ i ∈ Finset.univ.erase k,
        (∑ zh : zHatIdx, w_k zh) *
          Real.log ((A i + H i * Q * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q * (H i)ᴴ)).det.re) := by
  have hbase : Convex ℝ {Q : Matrix m m ℂ | Q.PosSemidef} :=
    (concaveOn_log_re_det_signal_posSemidef (Matrix.PosDef.one (n := r) (R := ℂ)) 0).1
  refine ⟨hbase, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  have hconv := (convexOn_log_re_det_ratio_posSemidef (hA i hik) (hS i hik) (H i)).2
    hQ₁ hQ₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  calc
    (∑ zh : zHatIdx, w_k zh) *
          Real.log ((A i + H i * (a • Q₁ + b • Q₂) * (H i)ᴴ)⁻¹ *
            (A i + S i + H i * (a • Q₁ + b • Q₂) * (H i)ᴴ)).det.re
      ≤ (∑ zh : zHatIdx, w_k zh) *
          (a * Real.log ((A i + H i * Q₁ * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q₁ * (H i)ᴴ)).det.re +
            b * Real.log ((A i + H i * Q₂ * (H i)ᴴ)⁻¹ *
              (A i + S i + H i * Q₂ * (H i)ᴴ)).det.re) :=
        mul_le_mul_of_nonneg_left hconv hw
    _ = a * ((∑ zh : zHatIdx, w_k zh) *
          Real.log ((A i + H i * Q₁ * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q₁ * (H i)ᴴ)).det.re) +
        b * ((∑ zh : zHatIdx, w_k zh) *
          Real.log ((A i + H i * Q₂ * (H i)ᴴ)⁻¹ *
            (A i + S i + H i * Q₂ * (H i)ᴴ)).det.re) := by ring

/-- **DC first-order Taylor lower bound (minorization) for Problem $\mathcal{P}_2$** (`eq_P2`
Eq. (7) and `eq_V_opt_approx` Eq. (9)): replacing each interfering user's log-determinant ratio
by its first-order Taylor minorant at $\boldsymbol{Q}_0 \succeq 0$ yields a global lower bound
on the Problem $\mathcal{P}_2$ objective for every $\boldsymbol{Q} \succeq 0$. -/
theorem p2Leakage_surrogate_le {m : Type*} [Fintype m]
    (k : κ) {w : κ → zHatIdx → ℝ} (hw : ∀ i zh, 0 ≤ w i zh)
    {A S : κ → Matrix r r ℂ} (hA : ∀ i ≠ k, (A i).PosDef) (hS : ∀ i ≠ k, (S i).PosSemidef)
    (H : κ → Matrix r m ℂ) {Q₀ Q : Matrix m m ℂ} (hQ₀ : Q₀.PosSemidef) (hQ : Q.PosSemidef) :
    p2SignalTerm (w k) (A k) (A k + H k * Q * (H k)ᴴ) +
        ∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            w i zh *
              (Real.log ((A i + H i * Q₀ * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q₀ * (H i)ᴴ)).det.re -
                ((H i)ᴴ * ((A i + H i * Q₀ * (H i)ᴴ)⁻¹ - (A i + S i + H i * Q₀ * (H i)ᴴ)⁻¹) *
                  H i * (Q - Q₀)).trace.re) ≤
      p2SignalTerm (w k) (A k) (A k + H k * Q * (H k)ᴴ) +
        ∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            w i zh *
              Real.log ((A i + H i * Q * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q * (H i)ᴴ)).det.re := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  refine Finset.sum_le_sum fun zh _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (log_re_det_ratio_ge_firstOrder_taylor (hA i hik) (hS i hik) (H i) hQ₀ hQ) (hw i zh)

/-- **Exact tangency of the DC first-order Taylor surrogate at the expansion point**
(`eq_V_opt_approx`, Eq. (9)): at $\boldsymbol{Q} = \boldsymbol{Q}_0$, the first-order Taylor
surrogate equals the true Problem $\mathcal{P}_2$ objective. -/
theorem p2Leakage_surrogate_eq_self {m : Type*} [Fintype m]
    (k : κ) (w : κ → zHatIdx → ℝ) (A S : κ → Matrix r r ℂ)
    (H : κ → Matrix r m ℂ) (Q₀ : Matrix m m ℂ) :
    p2SignalTerm (w k) (A k) (A k + H k * Q₀ * (H k)ᴴ) +
        ∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            w i zh *
              (Real.log ((A i + H i * Q₀ * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q₀ * (H i)ᴴ)).det.re -
                ((H i)ᴴ * ((A i + H i * Q₀ * (H i)ᴴ)⁻¹ - (A i + S i + H i * Q₀ * (H i)ᴴ)⁻¹) *
                  H i * (Q₀ - Q₀)).trace.re) =
      p2SignalTerm (w k) (A k) (A k + H k * Q₀ * (H k)ᴴ) +
        ∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            w i zh *
              Real.log ((A i + H i * Q₀ * (H i)ᴴ)⁻¹ * (A i + S i + H i * Q₀ * (H i)ᴴ)).det.re := by
  simp

end ProblemP2

/-! ### Signal and leakage matrices of Theorem 1 — Equation (8) -/

section SignalAndLeakageMatrices

/-- Congruence preserves Hermitian symmetry: if $\boldsymbol{A}$ is Hermitian, then
$\boldsymbol{H}^H \boldsymbol{A} \boldsymbol{H}$ is Hermitian. -/
private theorem isHermitian_conjTranspose_mul_mul {r m : Type*} [Fintype r]
    (H : Matrix r m ℂ) {A : Matrix r r ℂ} (hA : A.IsHermitian) :
    (Hᴴ * A * H).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- The Kronecker product of two Hermitian complex matrices is Hermitian. -/
private theorem isHermitian_kronecker {d m : Type*}
    {A : Matrix d d ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- Scaling a Hermitian complex matrix by a real scalar (embedded in $\mathbb{C}$) preserves
Hermitian symmetry. -/
private theorem isHermitian_ofReal_smul {ι : Type*} (c : ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- A finite sum of Hermitian matrices is Hermitian. -/
private theorem isHermitian_sum {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isHermitian_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The transmit useful-signal matrix
$\boldsymbol{S}_{t,k} = \boldsymbol{z}_k \boldsymbol{z}_k^H \otimes \widehat{\boldsymbol{H}}_k^H
\boldsymbol{R}_k^{-1} \widehat{\boldsymbol{H}}_k \in \mathbb{C}^{DM \times DM}$ of Theorem 1
(`eq_gev_theorem`, Eq. (8), line 450). -/
noncomputable def txSignalMatrix {r m d : Type*} [Fintype r] [DecidableEq r]
    (z_k : d → ℝ) (HHat_k : Matrix r m ℂ) (R_k : Matrix r r ℂ) :
    Matrix (d × m) (d × m) ℂ :=
  causalOuterMatrix z_k ⊗ₖ (HHat_kᴴ * R_k⁻¹ * HHat_k)

theorem txSignalMatrix_def {r m d : Type*} [Fintype r] [DecidableEq r]
    (z_k : d → ℝ) (HHat_k : Matrix r m ℂ) (R_k : Matrix r r ℂ) :
    txSignalMatrix z_k HHat_k R_k =
      causalOuterMatrix z_k ⊗ₖ (HHat_kᴴ * R_k⁻¹ * HHat_k) := by
  rfl

@[simp, grind =]
theorem txSignalMatrix_zero_state {r m d : Type*} [Fintype r] [DecidableEq r]
    (HHat_k : Matrix r m ℂ) (R_k : Matrix r r ℂ) :
    txSignalMatrix (0 : d → ℝ) HHat_k R_k = 0 := by
  rw [txSignalMatrix_def, causalOuterMatrix_zero, zero_kronecker]

/-- The transmit signal matrix $\boldsymbol{S}_{t,k}$ is Hermitian whenever
$\boldsymbol{R}_k^{-1}$ is Hermitian. -/
theorem isHermitian_txSignalMatrix {r m d : Type*} [Fintype r] [DecidableEq r]
    (z_k : d → ℝ) (HHat_k : Matrix r m ℂ) {R_k : Matrix r r ℂ}
    (hR : (R_k⁻¹).IsHermitian) :
    (txSignalMatrix z_k HHat_k R_k).IsHermitian := by
  rw [txSignalMatrix_def]
  exact isHermitian_kronecker (isHermitian_causalOuterMatrix z_k)
    (isHermitian_conjTranspose_mul_mul HHat_k hR)

/-- The transmit multi-user leakage matrix
$\boldsymbol{I}_{t,k} = \sum_{i \neq k} \sum_{\widehat{z}_i} w_{\widehat{z}_i}
(\boldsymbol{z}_k \boldsymbol{z}_k^H \otimes \widehat{\boldsymbol{H}}_i^H
(\boldsymbol{R}_{\overline{i}}^{-1} - \boldsymbol{R}_i^{-1}) \widehat{\boldsymbol{H}}_i)
\in \mathbb{C}^{DM \times DM}$ of Theorem 1 (`eq_gev_theorem`, Eq. (8), line 450). -/
noncomputable def txLeakageMatrix {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) :
    Matrix (d × m) (d × m) ℂ :=
  ∑ i ∈ Finset.univ.erase k,
    ∑ zh : zHatIdx,
      (w i zh : ℂ) •
        (causalOuterMatrix z_k ⊗ₖ ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i))

theorem txLeakageMatrix_def {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) :
    txLeakageMatrix k w z_k HHat R_bar R =
      ∑ i ∈ Finset.univ.erase k,
        ∑ zh : zHatIdx,
          (w i zh : ℂ) •
            (causalOuterMatrix z_k ⊗ₖ ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) := by
  rfl

@[simp, grind =]
theorem txLeakageMatrix_zero_state {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) :
    txLeakageMatrix k w (0 : d → ℝ) HHat R_bar R = 0 := by
  rw [txLeakageMatrix_def]
  simp [causalOuterMatrix_zero]

/-- **Kronecker factorization of the transmit leakage matrix** (`eq_gev_theorem`, Eq. (8)):
the common causal state outer product $\boldsymbol{z}_k \boldsymbol{z}_k^H$ factors out on the
left of the Kronecker product in $\boldsymbol{I}_{t,k}$. -/
theorem txLeakageMatrix_eq_kronecker_sum {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) :
    txLeakageMatrix k w z_k HHat R_bar R =
      causalOuterMatrix z_k ⊗ₖ
        (∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [txLeakageMatrix_def, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun zh _ ↦ ?_
  ring

/-- The transmit leakage matrix $\boldsymbol{I}_{t,k}$ is Hermitian whenever
$\boldsymbol{R}_{\overline{i}}^{-1}$ and $\boldsymbol{R}_i^{-1}$ are Hermitian for all
interfering users $i \neq k$. -/
theorem isHermitian_txLeakageMatrix {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) {R_bar R : κ → Matrix r r ℂ}
    (hR_bar : ∀ i ≠ k, ((R_bar i)⁻¹).IsHermitian)
    (hR : ∀ i ≠ k, ((R i)⁻¹).IsHermitian) :
    (txLeakageMatrix k w z_k HHat R_bar R).IsHermitian := by
  rw [txLeakageMatrix_def]
  refine isHermitian_sum _ _ fun i hi ↦ ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  refine isHermitian_sum _ _ fun zh _ ↦ ?_
  exact isHermitian_ofReal_smul (w i zh)
    (isHermitian_kronecker (isHermitian_causalOuterMatrix z_k)
      (isHermitian_conjTranspose_mul_mul (HHat i) ((hR_bar i hik).sub (hR i hik))))

/-- The receive useful-signal covariance matrix
$\boldsymbol{S}_{r,k} = \widehat{\boldsymbol{H}}_k \boldsymbol{V}_k \boldsymbol{z}_k
\boldsymbol{z}_k^H \boldsymbol{V}_k^H \widehat{\boldsymbol{H}}_k^H \in \mathbb{C}^{N \times N}$
of Theorem 1 (`eq_gev_theorem`, Eq. (8), line 450). -/
def rxSignalMatrix {n m d : Type*} [Fintype m] [Fintype d]
    (HHat_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) : Matrix n n ℂ :=
  HHat_k * V_k * causalOuterMatrix z_k * V_kᴴ * HHat_kᴴ

theorem rxSignalMatrix_def {n m d : Type*} [Fintype m] [Fintype d]
    (HHat_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    rxSignalMatrix HHat_k V_k z_k =
      HHat_k * V_k * causalOuterMatrix z_k * V_kᴴ * HHat_kᴴ := by
  rfl

@[simp, grind =]
theorem rxSignalMatrix_zero_state {n m d : Type*} [Fintype m] [Fintype d]
    (HHat_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) :
    rxSignalMatrix HHat_k V_k (0 : d → ℝ) = 0 := by
  rw [rxSignalMatrix_def, causalOuterMatrix_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_mul]

/-- **Rank-1 outer-product factorization of the receive signal matrix** (`eq_gev_theorem`, Eq. (8)):
$\boldsymbol{S}_{r,k} = (\widehat{\boldsymbol{H}}_k \boldsymbol{V}_k \boldsymbol{z}_k)
(\widehat{\boldsymbol{H}}_k \boldsymbol{V}_k \boldsymbol{z}_k)^H$. -/
theorem rxSignalMatrix_eq_vecMulVec {n m d : Type*} [Fintype m] [Fintype d]
    (HHat_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    rxSignalMatrix HHat_k V_k z_k =
      vecMulVec ((HHat_k * V_k) *ᵥ toComplexVec z_k)
        (star ((HHat_k * V_k) *ᵥ toComplexVec z_k)) := by
  have hAssoc :
      rxSignalMatrix HHat_k V_k z_k =
        (HHat_k * V_k) * causalOuterMatrix z_k * (HHat_k * V_k)ᴴ := by
    rw [rxSignalMatrix_def, conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  generalize HHat_k * V_k = A
  ext i j
  simp only [Matrix.mul_apply, causalOuterMatrix_apply, conjTranspose_apply, vecMulVec_apply,
    Pi.star_apply, mulVec, dotProduct, toComplexVec_apply, Complex.star_def, map_sum, map_mul,
    Complex.conj_ofReal]
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The receive signal matrix $\boldsymbol{S}_{r,k}$ is always Hermitian. -/
theorem isHermitian_rxSignalMatrix {n m d : Type*} [Fintype m] [Fintype d]
    (HHat_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    (rxSignalMatrix HHat_k V_k z_k).IsHermitian := by
  rw [Matrix.IsHermitian, rxSignalMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_causalOuterMatrix]
  simp only [Matrix.mul_assoc]

/-- The receive multi-user leakage matrix
$\boldsymbol{I}_{r,k} = \sum_{i \neq k} \sum_{\widehat{z}_k} w_{\widehat{z}_k}
\widehat{\boldsymbol{H}}_k \boldsymbol{V}_i \boldsymbol{z}_i \boldsymbol{z}_i^H
\boldsymbol{V}_i^H \widehat{\boldsymbol{H}}_k^H \in \mathbb{C}^{N \times N}$ of Theorem 1
(`eq_gev_theorem`, Eq. (8), line 451). -/
def rxLeakageMatrix {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) : Matrix n n ℂ :=
  ∑ i ∈ Finset.univ.erase k, ∑ zh : zHatIdx, (w_k zh : ℂ) • rxSignalMatrix HHat_k (V i) (z i)

theorem rxLeakageMatrix_def {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) :
    rxLeakageMatrix k w_k HHat_k V z =
      ∑ i ∈ Finset.univ.erase k,
        ∑ zh : zHatIdx, (w_k zh : ℂ) • rxSignalMatrix HHat_k (V i) (z i) := by
  rfl

/-- The total semantic weight $\sum_{\widehat{z}_k} w_{\widehat{z}_k}$ factors out of the receive
leakage matrix $\boldsymbol{I}_{r,k}$. -/
theorem rxLeakageMatrix_eq_smul_sum {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) :
    rxLeakageMatrix k w_k HHat_k V z =
      ((∑ zh : zHatIdx, w_k zh : ℝ) : ℂ) •
        ∑ i ∈ Finset.univ.erase k, rxSignalMatrix HHat_k (V i) (z i) := by
  ext i₁ j₁
  simp only [rxLeakageMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]

/-- The receive leakage matrix $\boldsymbol{I}_{r,k}$ is always Hermitian. -/
theorem isHermitian_rxLeakageMatrix {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) :
    (rxLeakageMatrix k w_k HHat_k V z).IsHermitian := by
  rw [rxLeakageMatrix_def]
  refine isHermitian_sum _ _ fun i _ ↦ ?_
  refine isHermitian_sum _ _ fun zh _ ↦ ?_
  exact isHermitian_ofReal_smul (w_k zh) (isHermitian_rxSignalMatrix HHat_k (V i) (z i))

end SignalAndLeakageMatrices

/-! ### Theorem 1 proof steps: DC linearized objective (Eq. 9) and GEV stationarity (Eq. 10) -/

section Theorem1ProofAndStationarity

open scoped Matrix.Norms.Operator

/-- The difference-of-convex (DC) first-order Taylor linearized objective (`eq_V_opt_approx`,
Eq. (9), line 462):
$$\sum_{\widehat{z}_k} w_{\widehat{z}_k} \log\det(\boldsymbol{R}_{\overline{k}}^{-1}
\boldsymbol{R}_k) - \sum_{i \neq k} \sum_{\widehat{z}_i} w_{\widehat{z}_i}
\mathrm{tr}\{\widehat{\boldsymbol{H}}_i^H (\boldsymbol{R}_{\overline{i}}^{-1} -
\boldsymbol{R}_i^{-1}) \widehat{\boldsymbol{H}}_i \boldsymbol{V}_k \boldsymbol{z}_k
\boldsymbol{z}_k^H \boldsymbol{V}_k^H\}.$$ -/
noncomputable def dcLinearizedObjective {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (HHat : κ → Matrix r m ℂ)
    (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) : ℝ :=
  p2SignalTerm (w k) (R_bar k) (R k) -
    (∑ i ∈ Finset.univ.erase k,
      ∑ zh : zHatIdx,
        (w i zh : ℂ) *
          ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i * V_k *
            causalOuterMatrix z_k * V_kᴴ).trace).re

theorem dcLinearizedObjective_def {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (HHat : κ → Matrix r m ℂ)
    (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    dcLinearizedObjective k w HHat R_bar R V_k z_k =
      p2SignalTerm (w k) (R_bar k) (R k) -
        (∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i * V_k *
                causalOuterMatrix z_k * V_kᴴ).trace).re := by
  rfl

/-- **Kronecker vectorization identity for $\boldsymbol{S}_{t,k}$** (Theorem 1 proof, line 466):
applying $\mathrm{vec}(\boldsymbol{A}\boldsymbol{X}\boldsymbol{B}) =
(\boldsymbol{B}^T \otimes \boldsymbol{A})\mathrm{vec}(\boldsymbol{X})$ to the transmit signal
matrix yields
$\boldsymbol{S}_{t,k} \mathrm{vec}(\boldsymbol{V}_k) =
\mathrm{vec}(\widehat{\boldsymbol{H}}_k^H \boldsymbol{R}_k^{-1} \widehat{\boldsymbol{H}}_k
\boldsymbol{V}_k \boldsymbol{z}_k \boldsymbol{z}_k^H)$. -/
theorem txSignalMatrix_mulVec_vec {r m d : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d]
    (z_k : d → ℝ) (HHat_k : Matrix r m ℂ) (R_k : Matrix r r ℂ) (V_k : Matrix m d ℂ) :
    txSignalMatrix z_k HHat_k R_k *ᵥ V_k.vec =
      (HHat_kᴴ * R_k⁻¹ * HHat_k * V_k * causalOuterMatrix z_k).vec := by
  rw [txSignalMatrix_def, kronecker_mulVec_vec, transpose_causalOuterMatrix]

/-- **Kronecker vectorization identity for $\boldsymbol{I}_{t,k}$** (Theorem 1 proof, line 466):
applying $\mathrm{vec}(\boldsymbol{A}\boldsymbol{X}\boldsymbol{B}) =
(\boldsymbol{B}^T \otimes \boldsymbol{A})\mathrm{vec}(\boldsymbol{X})$ to the transmit leakage
matrix yields
$\boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k) =
\mathrm{vec}\!\left(\left(\sum_{i \neq k} \sum_{\widehat{z}_i} w_{\widehat{z}_i}
\widehat{\boldsymbol{H}}_i^H (\boldsymbol{R}_{\overline{i}}^{-1} - \boldsymbol{R}_i^{-1})
\widehat{\boldsymbol{H}}_i\right) \boldsymbol{V}_k \boldsymbol{z}_k \boldsymbol{z}_k^H\right)$. -/
theorem txLeakageMatrix_mulVec_vec {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) :
    txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec =
      ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) *
        V_k * causalOuterMatrix z_k).vec := by
  rw [txLeakageMatrix_eq_kronecker_sum, kronecker_mulVec_vec, transpose_causalOuterMatrix]

/-- **Signal quadratic-form trace identity**: the vectorized Hermitian quadratic form
$\mathrm{vec}(\boldsymbol{V}_k)^H \boldsymbol{S}_{t,k} \mathrm{vec}(\boldsymbol{V}_k)$ equals the
matrix trace $\mathrm{tr}(\widehat{\boldsymbol{H}}_k^H \boldsymbol{R}_k^{-1}
\widehat{\boldsymbol{H}}_k \boldsymbol{V}_k \boldsymbol{z}_k \boldsymbol{z}_k^H
\boldsymbol{V}_k^H)$. -/
theorem star_vec_dotProduct_txSignalMatrix_mulVec_vec {r m d : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype d]
    (z_k : d → ℝ) (HHat_k : Matrix r m ℂ) (R_k : Matrix r r ℂ) (V_k : Matrix m d ℂ) :
    star V_k.vec ⬝ᵥ (txSignalMatrix z_k HHat_k R_k *ᵥ V_k.vec) =
      (HHat_kᴴ * R_k⁻¹ * HHat_k * V_k * causalOuterMatrix z_k * V_kᴴ).trace := by
  rw [txSignalMatrix_mulVec_vec, star_vec_dotProduct_vec, Matrix.trace_mul_comm]

/-- **Leakage quadratic-form trace identity** (`eq_V_opt_approx`, Eq. (9)): the vectorized
Hermitian quadratic form
$\mathrm{vec}(\boldsymbol{V}_k)^H \boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k)$ equals the
linearized multi-user leakage trace sum in Equation (9). -/
theorem star_vec_dotProduct_txLeakageMatrix_mulVec_vec {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) :
    star V_k.vec ⬝ᵥ (txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec) =
      ∑ i ∈ Finset.univ.erase k,
        ∑ zh : zHatIdx,
          (w i zh : ℂ) *
            ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i * V_k *
              causalOuterMatrix z_k * V_kᴴ).trace := by
  rw [txLeakageMatrix_mulVec_vec, star_vec_dotProduct_vec, Matrix.trace_mul_comm]
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    Complex.ofReal_sum, Finset.sum_mul]

/-- **Vectorized quadratic-form representation of the DC linearized objective** (`eq_V_opt_approx`,
Eq. (9)): the linearized objective equals the desired-signal log-determinant term minus the real
part of the vectorized leakage quadratic form
$\mathrm{vec}(\boldsymbol{V}_k)^H \boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k)$. -/
theorem dcLinearizedObjective_eq_p2SignalTerm_sub_quadForm {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (HHat : κ → Matrix r m ℂ)
    (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    dcLinearizedObjective k w HHat R_bar R V_k z_k =
      p2SignalTerm (w k) (R_bar k) (R k) -
        (star V_k.vec ⬝ᵥ (txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec)).re := by
  rw [dcLinearizedObjective_def, star_vec_dotProduct_txLeakageMatrix_mulVec_vec]

private theorem trace_mul_conjTranspose_add_re {m d : Type*} [Fintype m] [Fintype d]
    (G Delta : Matrix m d ℂ) :
    (G * Deltaᴴ + Delta * Gᴴ).trace.re = 2 * (Deltaᴴ * G).trace.re := by
  have h1 : (G * Deltaᴴ).trace = (Deltaᴴ * G).trace := Matrix.trace_mul_comm G Deltaᴴ
  have h2 : (Delta * Gᴴ).trace = star (Deltaᴴ * G).trace := by
    rw [Matrix.trace_mul_comm Delta Gᴴ, ← Matrix.trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [Matrix.trace_add, h1, h2, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private theorem userTransmitCov_perturbation {m d : Type*} [Fintype d]
    (V_k Delta : Matrix m d ℂ) (z_k : d → ℝ) (t : ℝ) :
    userTransmitCov (V_k + (t : ℂ) • Delta) z_k =
      userTransmitCov V_k z_k +
        t • (Delta * causalOuterMatrix z_k * V_kᴴ + V_k * causalOuterMatrix z_k * Deltaᴴ) +
        (t ^ 2) • (Delta * causalOuterMatrix z_k * Deltaᴴ) := by
  ext a b
  simp only [userTransmitCov_def, conjTranspose_add, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
  ring

private theorem hasDerivAt_const_add_linear_add_quad {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c₀ c₁ c₂ : E) :
    HasDerivAt (fun t : ℝ ↦ c₀ + t • c₁ + (t ^ 2) • c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • c₁) ((1 : ℝ) • c₁) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const c₁
  rw [one_smul] at h1
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • c₂)
      (((Nat.cast 2 : ℝ) * (0 : ℝ) ^ (2 - 1)) • c₂) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).smul_const c₂
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_smul] at h2
  have h12 := (h1.const_add c₀).add h2
  rw [add_zero] at h12
  exact h12

private theorem hasDerivAt_p2SignalTerm_dir {r m d zHatIdx : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype d] [Fintype zHatIdx]
    (w_k : zHatIdx → ℝ) (z_k : d → ℝ)
    {R_kbar : Matrix r r ℂ} (hRbar : R_kbar.PosDef)
    (H_k : Matrix r m ℂ) (V_k Delta : Matrix m d ℂ) :
    let V : ℝ → Matrix m d ℂ := fun t ↦ V_k + (t : ℂ) • Delta
    let R_k : ℝ → Matrix r r ℂ := fun t ↦ R_kbar + H_k * userTransmitCov (V t) z_k * H_kᴴ
    HasDerivAt (fun t : ℝ ↦ p2SignalTerm w_k R_kbar (R_k t))
      (2 * (((∑ zh : zHatIdx, w_k zh : ℝ) : ℂ) *
        (Deltaᴴ * (H_kᴴ * (R_k 0)⁻¹ * H_k * V_k * causalOuterMatrix z_k)).trace).re) 0 := by
  intro V R_k
  let Z : Matrix d d ℂ := causalOuterMatrix z_k
  let M₁ : Matrix r r ℂ := H_k * (Delta * Z * V_kᴴ + V_k * Z * Deltaᴴ) * H_kᴴ
  let M₂ : Matrix r r ℂ := H_k * (Delta * Z * Deltaᴴ) * H_kᴴ
  have hRk0 : R_k 0 = R_kbar + H_k * userTransmitCov V_k z_k * H_kᴴ := by
    simp [R_k, V]
  have hRk_eq : ∀ t : ℝ, R_k t = R_k 0 + t • M₁ + (t ^ 2) • M₂ := by
    intro t
    have hcov := userTransmitCov_perturbation V_k Delta z_k t
    ext a b
    simp only [R_k, V, hRk0, M₁, M₂, Z, hcov, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_pow]
    ring
  have hRk_deriv := (hasDerivAt_const_add_linear_add_quad (R_k 0) M₁ M₂).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun t ↦ hRk_eq t))
  have hRk_pd : ∀ t : ℝ, (R_k t).PosDef := fun t ↦
    hRbar.add_posSemidef ((posSemidef_userTransmitCov (V t) z_k).mul_mul_conjTranspose_same H_k)
  have hlog_det : HasDerivAt (fun t : ℝ ↦ Real.log (R_k t).det.re)
      (((R_k 0)⁻¹ * M₁).trace.re) 0 :=
    hasDerivAt_log_re_det_of_hermitian hRk_deriv (hRk_pd 0) (fun t ↦ (hRk_pd t).isHermitian)
  have hlog_ratio : HasDerivAt (fun t : ℝ ↦ Real.log (R_kbar⁻¹ * R_k t).det.re)
      (((R_k 0)⁻¹ * M₁).trace.re) 0 := by
    have hfun : (fun t : ℝ ↦ Real.log (R_kbar⁻¹ * R_k t).det.re) =
        fun t : ℝ ↦ Real.log (R_k t).det.re - Real.log R_kbar.det.re := by
      funext t
      exact log_re_det_inv_mul_eq_sub hRbar (hRk_pd t)
    rw [hfun]
    exact hlog_det.sub_const (Real.log R_kbar.det.re)
  let G_sig : Matrix m d ℂ := H_kᴴ * (R_k 0)⁻¹ * H_k * V_k * Z
  have hG_sig_H : G_sigᴴ = Z * V_kᴴ * H_kᴴ * (R_k 0)⁻¹ * H_k := by
    have hinvH : ((R_k 0)⁻¹)ᴴ = (R_k 0)⁻¹ := (hRk_pd 0).inv.isHermitian.eq
    have hZH : Zᴴ = Z := conjTranspose_causalOuterMatrix z_k
    simp only [G_sig, conjTranspose_mul, conjTranspose_conjTranspose, hinvH, hZH, Matrix.mul_assoc]
  have htrace_eq : ((R_k 0)⁻¹ * M₁).trace.re = 2 * (Deltaᴴ * G_sig).trace.re := by
    have htr1 : ((R_k 0)⁻¹ * (H_k * (Delta * Z * V_kᴴ) * H_kᴴ)).trace = (Delta * G_sigᴴ).trace := by
      calc
        ((R_k 0)⁻¹ * (H_k * (Delta * Z * V_kᴴ) * H_kᴴ)).trace
            = (((R_k 0)⁻¹ * (H_k * (Delta * Z * V_kᴴ))) * H_kᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (H_kᴴ * ((R_k 0)⁻¹ * (H_k * (Delta * Z * V_kᴴ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((H_kᴴ * (R_k 0)⁻¹ * H_k * Delta) * (Z * V_kᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Z * V_kᴴ) * (H_kᴴ * (R_k 0)⁻¹ * H_k * Delta)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Z * V_kᴴ * H_kᴴ * (R_k 0)⁻¹ * H_k * Delta).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Delta * (Z * V_kᴴ * H_kᴴ * (R_k 0)⁻¹ * H_k)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Delta * G_sigᴴ).trace := by rw [← hG_sig_H]
    have htr2 : ((R_k 0)⁻¹ * (H_k * (V_k * Z * Deltaᴴ) * H_kᴴ)).trace = (G_sig * Deltaᴴ).trace := by
      calc
        ((R_k 0)⁻¹ * (H_k * (V_k * Z * Deltaᴴ) * H_kᴴ)).trace
            = (((R_k 0)⁻¹ * (H_k * (V_k * Z * Deltaᴴ))) * H_kᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (H_kᴴ * ((R_k 0)⁻¹ * (H_k * (V_k * Z * Deltaᴴ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (G_sig * Deltaᴴ).trace := by
              simp only [G_sig, Matrix.mul_assoc]
    have hM1_split : (R_k 0)⁻¹ * M₁ =
        (R_k 0)⁻¹ * (H_k * (Delta * Z * V_kᴴ) * H_kᴴ) +
          (R_k 0)⁻¹ * (H_k * (V_k * Z * Deltaᴴ) * H_kᴴ) := by
      simp only [M₁, Matrix.mul_add, Matrix.add_mul]
    rw [hM1_split, Matrix.trace_add, htr1, htr2, add_comm, ← Matrix.trace_add,
      trace_mul_conjTranspose_add_re]
  have hscaled := hlog_ratio.const_mul (∑ zh : zHatIdx, w_k zh)
  have hval : (∑ zh : zHatIdx, w_k zh) * ((R_k 0)⁻¹ * M₁).trace.re =
      2 * (((∑ zh : zHatIdx, w_k zh : ℝ) : ℂ) * (Deltaᴴ * G_sig).trace).re := by
    rw [htrace_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← hval]
  simpa only [p2SignalTerm_def] using hscaled

private theorem hasDerivAt_dcLeakageTrace_dir {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (H : κ → Matrix r m ℂ) {R_bar R : κ → Matrix r r ℂ}
    (hRbar_herm : ∀ i ≠ k, (R_bar i).IsHermitian)
    (hR_herm : ∀ i ≠ k, (R i).IsHermitian)
    (V_k Delta : Matrix m d ℂ) :
    let V : ℝ → Matrix m d ℂ := fun t ↦ V_k + (t : ℂ) • Delta
    HasDerivAt
      (fun t : ℝ ↦
        (∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i * V t *
                causalOuterMatrix z_k * (V t)ᴴ).trace).re)
      (2 * (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
        V_k * causalOuterMatrix z_k)).trace.re) 0 := by
  intro V
  let Z : Matrix d d ℂ := causalOuterMatrix z_k
  let A_leak : Matrix m m ℂ :=
    ∑ i ∈ Finset.univ.erase k,
      ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
        ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)
  have hAleak_herm : A_leak.IsHermitian := by
    refine isHermitian_sum _ _ fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    exact isHermitian_ofReal_smul _
      (isHermitian_conjTranspose_mul_mul (H i) ((hRbar_herm i hik).inv.sub (hR_herm i hik).inv))
  have hfun :
      (fun t : ℝ ↦
        (∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i * V t *
                causalOuterMatrix z_k * (V t)ᴴ).trace).re) =
      fun t : ℝ ↦
        (A_leak * userTransmitCov V_k z_k).trace.re +
          t • (A_leak * (Delta * Z * V_kᴴ + V_k * Z * Deltaᴴ)).trace.re +
          (t ^ 2) • (A_leak * (Delta * Z * Deltaᴴ)).trace.re := by
    funext t
    have hsum_eq :
        (∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i * V t *
                causalOuterMatrix z_k * (V t)ᴴ).trace) =
          (A_leak * userTransmitCov (V t) z_k).trace := by
      simp only [A_leak, userTransmitCov_def, Matrix.smul_mul, trace_sum,
        trace_smul, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul, Matrix.mul_assoc]
    rw [hsum_eq]
    dsimp only [V]
    rw [userTransmitCov_perturbation]
    simp only [Z, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hderiv := hasDerivAt_const_add_linear_add_quad
    ((A_leak * userTransmitCov V_k z_k).trace.re)
    ((A_leak * (Delta * Z * V_kᴴ + V_k * Z * Deltaᴴ)).trace.re)
    ((A_leak * (Delta * Z * Deltaᴴ)).trace.re)
  let G_leak : Matrix m d ℂ := A_leak * V_k * Z
  have hG_leak_H : G_leakᴴ = Z * V_kᴴ * A_leak := by
    have hZH : Zᴴ = Z := conjTranspose_causalOuterMatrix z_k
    simp only [G_leak, conjTranspose_mul, hAleak_herm.eq, hZH, Matrix.mul_assoc]
  have htr_eq : (A_leak * (Delta * Z * V_kᴴ + V_k * Z * Deltaᴴ)).trace.re =
      2 * (Deltaᴴ * G_leak).trace.re := by
    have htr1 : (A_leak * (Delta * Z * V_kᴴ)).trace = (Delta * G_leakᴴ).trace := by
      calc
        (A_leak * (Delta * Z * V_kᴴ)).trace
            = ((A_leak * Delta) * (Z * V_kᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Z * V_kᴴ) * (A_leak * Delta)).trace := Matrix.trace_mul_comm _ _
        _ = ((Z * V_kᴴ * A_leak) * Delta).trace := by simp only [Matrix.mul_assoc]
        _ = (Delta * (Z * V_kᴴ * A_leak)).trace := Matrix.trace_mul_comm _ _
        _ = (Delta * G_leakᴴ).trace := by rw [← hG_leak_H]
    have htr2 : (A_leak * (V_k * Z * Deltaᴴ)).trace = (G_leak * Deltaᴴ).trace := by
      simp only [G_leak, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.trace_add, htr1, htr2, add_comm, ← Matrix.trace_add,
      trace_mul_conjTranspose_add_re]
  rw [hfun]
  dsimp only [G_leak, A_leak, Z] at htr_eq
  exact hderiv.congr_deriv htr_eq

/-- **First-order directional derivative of the DC linearized objective** (`theorem_gev`,
`eq_V_opt_approx` Eq. (9), `eq_gev` Eq. (10), lines 459–472): along a matrix perturbation
$\boldsymbol{V}(t) = \boldsymbol{V}_k + t \boldsymbol{\Delta}$ with
$\boldsymbol{R}_k(t) = \boldsymbol{R}_{\overline{k}} + \boldsymbol{H}_k \boldsymbol{V}(t)
\boldsymbol{z}_k \boldsymbol{z}_k^H \boldsymbol{V}(t)^H \boldsymbol{H}_k^H$, the derivative of
`dcLinearizedObjective` at $t = 0$ is
$$2\,\mathrm{Re}\,\mathrm{tr}\!\left(\boldsymbol{\Delta}^H \left[
\left(\sum_{\widehat{z}_k} w_{\widehat{z}_k}\right) \boldsymbol{H}_k^H \boldsymbol{R}_k(0)^{-1}
\boldsymbol{H}_k \boldsymbol{V}_k \boldsymbol{z}_k \boldsymbol{z}_k^H -
\left(\sum_{i \neq k}\sum_{\widehat{z}_i} w_{\widehat{z}_i}\boldsymbol{H}_i^H
(\boldsymbol{R}_{\overline{i}}^{-1} - \boldsymbol{R}_i^{-1})\boldsymbol{H}_i\right)
\boldsymbol{V}_k \boldsymbol{z}_k \boldsymbol{z}_k^H\right]\right).$$ -/
theorem hasDerivAt_dcLinearizedObjective_dir {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (H : κ → Matrix r m ℂ) {R_bar R : κ → Matrix r r ℂ}
    (hRbar : (R_bar k).PosDef)
    (hRbar_herm : ∀ i ≠ k, (R_bar i).IsHermitian)
    (hR_herm : ∀ i ≠ k, (R i).IsHermitian)
    (V_k Delta : Matrix m d ℂ) :
    let V : ℝ → Matrix m d ℂ := fun t ↦ V_k + (t : ℂ) • Delta
    let R_k : ℝ → Matrix r r ℂ := fun t ↦ R_bar k + H k * userTransmitCov (V t) z_k * (H k)ᴴ
    HasDerivAt
      (fun t : ℝ ↦
        dcLinearizedObjective k w H R_bar (fun i ↦ if i = k then R_k t else R i) (V t) z_k)
      (2 * (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * (R_k 0)⁻¹ * H k * V_k * causalOuterMatrix z_k)).trace -
        (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace).re) 0 := by
  intro V R_k
  have hSig := hasDerivAt_p2SignalTerm_dir (w k) z_k hRbar (H k) V_k Delta
  have hLeak := hasDerivAt_dcLeakageTrace_dir k w z_k H hRbar_herm hR_herm V_k Delta
  have hfun :
      (fun t : ℝ ↦
        dcLinearizedObjective k w H R_bar (fun i ↦ if i = k then R_k t else R i) (V t) z_k) =
      fun t : ℝ ↦
        p2SignalTerm (w k) (R_bar k) (R_k t) -
          (∑ i ∈ Finset.univ.erase k,
            ∑ zh : zHatIdx,
              (w i zh : ℂ) *
                ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i * V t *
                  causalOuterMatrix z_k * (V t)ᴴ).trace).re := by
    funext t
    rw [dcLinearizedObjective_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hsum :
        (∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((H i)ᴴ * ((R_bar i)⁻¹ - (if i = k then R_k t else R i)⁻¹) * H i * V t *
                causalOuterMatrix z_k * (V t)ᴴ).trace) =
        ∑ i ∈ Finset.univ.erase k,
          ∑ zh : zHatIdx,
            (w i zh : ℂ) *
              ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i * V t *
                causalOuterMatrix z_k * (V t)ᴴ).trace := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Finset.ne_of_mem_erase hi h))]
    rw [hsum]
  have hval :
      2 * (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * (R_k 0)⁻¹ * H k * V_k * causalOuterMatrix z_k)).trace).re -
        2 * (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace.re =
      2 * (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * (R_k 0)⁻¹ * H k * V_k * causalOuterMatrix z_k)).trace -
        (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace).re := by
    rw [Complex.sub_re]
    ring
  rw [hfun, ← hval]
  exact hSig.sub hLeak

/-- **First-order directional stationarity equivalence for Theorem 1** (`theorem_gev`, `eq_gev`,
lines 466–472): the directional derivative of the DC linearized objective (`eq_V_opt_approx`,
Eq. (9)) along $\boldsymbol{V}_k + t\boldsymbol{\Delta}$ vanishes at $t = 0$ for every complex
matrix direction $\boldsymbol{\Delta} \in \mathbb{C}^{M \times D}$ if and only if the matrix
stationarity equation of Equation (10) holds at $\boldsymbol{R}_k(0)$. -/
theorem hasDerivAt_dcLinearizedObjective_eq_zero_iff_stationarity {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (H : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ)
    (V_k : Matrix m d ℂ) :
    (∀ Delta : Matrix m d ℂ,
      2 * (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * (R_bar k + H k * userTransmitCov V_k z_k * (H k)ᴴ)⁻¹ *
            H k * V_k * causalOuterMatrix z_k)).trace -
        (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace).re = 0) ↔
      ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
          ((H k)ᴴ * (R_bar k + H k * userTransmitCov V_k z_k * (H k)ᴴ)⁻¹ *
            H k * V_k * causalOuterMatrix z_k) =
        (∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k := by
  let G : Matrix m d ℂ :=
    ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        ((H k)ᴴ * (R_bar k + H k * userTransmitCov V_k z_k * (H k)ᴴ)⁻¹ *
          H k * V_k * causalOuterMatrix z_k) -
      (∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
        V_k * causalOuterMatrix z_k
  have hdir : ∀ Delta : Matrix m d ℂ,
      (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * (R_bar k + H k * userTransmitCov V_k z_k * (H k)ᴴ)⁻¹ *
            H k * V_k * causalOuterMatrix z_k)).trace -
        (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace).re =
      (Deltaᴴ * G).trace.re := by
    intro Delta
    simp only [G, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  constructor
  · intro hAll
    have hG := hAll G
    rw [hdir G] at hG
    have htr0 : (Gᴴ * G).trace.re = 0 := by linarith
    have hsum0 : ∑ b : d, ∑ a : m, Complex.normSq (G a b) = 0 := by
      have hre : (Gᴴ * G).trace.re = ∑ b : d, ∑ a : m, Complex.normSq (G a b) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
          Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rwa [hre] at htr0
    have hG0 : G = 0 := by
      ext a b
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
        Finset.sum_nonneg (fun a _ ↦ Complex.normSq_nonneg (G a b)))] at hsum0
      have hb := hsum0 b (Finset.mem_univ b)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Complex.normSq_nonneg (G a b))] at hb
      exact Complex.normSq_eq_zero.mp (hb a (Finset.mem_univ a))
    exact sub_eq_zero.mp hG0
  · intro hStat Delta
    rw [hdir Delta]
    have hG0 : G = 0 := sub_eq_zero.mpr hStat
    rw [hG0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero]

/-- Generalized eigenvector characterization $\boldsymbol{v} = \mathrm{G.E.V}(\boldsymbol{S},
\boldsymbol{I})$ with generalized eigenvalue $\mu \in \mathbb{C}$ (`theorem_gev`, Eq. (8) and
Eq. (10)): $\boldsymbol{v} \neq 0$ and $\boldsymbol{S}\boldsymbol{v} = \mu \boldsymbol{I}
\boldsymbol{v}$. -/
def IsGeneralizedEigenvector {ι : Type*} [Fintype ι]
    (S I : Matrix ι ι ℂ) (mu : ℂ) (v : ι → ℂ) : Prop :=
  v ≠ 0 ∧ S *ᵥ v = mu • (I *ᵥ v)

theorem isGeneralizedEigenvector_def {ι : Type*} [Fintype ι]
    (S I : Matrix ι ι ℂ) (mu : ℂ) (v : ι → ℂ) :
    IsGeneralizedEigenvector S I mu v ↔ v ≠ 0 ∧ S *ᵥ v = mu • (I *ᵥ v) :=
  Iff.rfl

@[simp, grind =]
theorem isGeneralizedEigenvector_iff {ι : Type*} [Fintype ι]
    (S I : Matrix ι ι ℂ) (mu : ℂ) (v : ι → ℂ) :
    IsGeneralizedEigenvector S I mu v ↔ v ≠ 0 ∧ S *ᵥ v = mu • (I *ᵥ v) :=
  Iff.rfl

/-- A generalized eigenvector is non-zero. -/
theorem IsGeneralizedEigenvector.ne_zero {ι : Type*} [Fintype ι]
    {S I : Matrix ι ι ℂ} {mu : ℂ} {v : ι → ℂ}
    (h : IsGeneralizedEigenvector S I mu v) : v ≠ 0 :=
  h.1

/-- A generalized eigenvector satisfies $\boldsymbol{S}\boldsymbol{v} =
\mu \boldsymbol{I}\boldsymbol{v}$. -/
theorem IsGeneralizedEigenvector.mulVec_eq {ι : Type*} [Fintype ι]
    {S I : Matrix ι ι ℂ} {mu : ℂ} {v : ι → ℂ}
    (h : IsGeneralizedEigenvector S I mu v) : S *ᵥ v = mu • (I *ᵥ v) :=
  h.2

/-- Columnwise generalized eigenvector characterization
$\boldsymbol{W}_k = \mathrm{G.E.V}_{1:D}(\boldsymbol{S}_{r,k}, \boldsymbol{I}_{r,k})$ of Theorem 1
(`eq_gev_theorem`, Eq. (8), line 449): each of the $D$ columns of the receive combiner
$\boldsymbol{W}_k \in \mathbb{C}^{N \times D}$ is a generalized eigenvector of
$(\boldsymbol{S}_{r,k}, \boldsymbol{I}_{r,k})$. -/
def IsColumnwiseGEV {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℂ) (W : Matrix n d ℂ) : Prop :=
  ∀ j : d, IsGeneralizedEigenvector S I (mu j) (fun r ↦ W r j)

theorem isColumnwiseGEV_def {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℂ) (W : Matrix n d ℂ) :
    IsColumnwiseGEV S I mu W ↔
      ∀ j : d, IsGeneralizedEigenvector S I (mu j) (fun r ↦ W r j) :=
  Iff.rfl

@[simp, grind =]
theorem isColumnwiseGEV_iff {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℂ) (W : Matrix n d ℂ) :
    IsColumnwiseGEV S I mu W ↔
      ∀ j : d, IsGeneralizedEigenvector S I (mu j) (fun r ↦ W r j) :=
  Iff.rfl

/-- Dominant $D$ generalized eigenvector characterization
$\boldsymbol{W}_k = \mathrm{G.E.V}_{1:D}(\boldsymbol{S}, \boldsymbol{I})$ (Theorem 1,
`theorem_gev`, line 474):
1. $\boldsymbol{W}$ has $D$ generalized eigenvector columns with real generalized eigenvalues
   $\mu_j \in \mathbb{R}$,
2. the $D$ columns of $\boldsymbol{W}$ are linearly independent over $\mathbb{C}$,
3. every column has non-degenerate leakage action $\boldsymbol{I}\boldsymbol{w}_j \neq 0$, and
4. every generalized eigenvector $(\mu', \boldsymbol{v})$ with $\boldsymbol{I}\boldsymbol{v} \neq 0$
   that is $\boldsymbol{I}$-orthogonal to the columns of $\boldsymbol{W}$
   ($\boldsymbol{W}^H \boldsymbol{I}\boldsymbol{v} = 0$) satisfies $\mu' \le \mu_j$ for all $j$. -/
def IsDominantColumnwiseGEV {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℝ) (W : Matrix n d ℂ) : Prop :=
  IsColumnwiseGEV S I (fun j ↦ (mu j : ℂ)) W ∧
    LinearIndependent ℂ (fun j r ↦ W r j) ∧
    (∀ j : d, I *ᵥ (fun r ↦ W r j) ≠ 0) ∧
    ∀ (mu' : ℝ) (v : n → ℂ),
      IsGeneralizedEigenvector S I (mu' : ℂ) v → I *ᵥ v ≠ 0 →
        Wᴴ *ᵥ (I *ᵥ v) = 0 → ∀ j : d, mu' ≤ mu j

theorem isDominantColumnwiseGEV_def {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℝ) (W : Matrix n d ℂ) :
    IsDominantColumnwiseGEV S I mu W ↔
      IsColumnwiseGEV S I (fun j ↦ (mu j : ℂ)) W ∧
        LinearIndependent ℂ (fun j r ↦ W r j) ∧
        (∀ j : d, I *ᵥ (fun r ↦ W r j) ≠ 0) ∧
        ∀ (mu' : ℝ) (v : n → ℂ),
          IsGeneralizedEigenvector S I (mu' : ℂ) v → I *ᵥ v ≠ 0 →
            Wᴴ *ᵥ (I *ᵥ v) = 0 → ∀ j : d, mu' ≤ mu j :=
  Iff.rfl

@[simp, grind =]
theorem isDominantColumnwiseGEV_iff {n d : Type*} [Fintype n]
    (S I : Matrix n n ℂ) (mu : d → ℝ) (W : Matrix n d ℂ) :
    IsDominantColumnwiseGEV S I mu W ↔
      IsColumnwiseGEV S I (fun j ↦ (mu j : ℂ)) W ∧
        LinearIndependent ℂ (fun j r ↦ W r j) ∧
        (∀ j : d, I *ᵥ (fun r ↦ W r j) ≠ 0) ∧
        ∀ (mu' : ℝ) (v : n → ℂ),
          IsGeneralizedEigenvector S I (mu' : ℂ) v → I *ᵥ v ≠ 0 →
            Wᴴ *ᵥ (I *ᵥ v) = 0 → ∀ j : d, mu' ≤ mu j :=
  Iff.rfl

/-- A dominant columnwise generalized eigenvector is in particular a columnwise generalized
eigenvector. -/
theorem IsDominantColumnwiseGEV.isColumnwiseGEV {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℝ} {W : Matrix n d ℂ}
    (h : IsDominantColumnwiseGEV S I mu W) :
    IsColumnwiseGEV S I (fun j ↦ (mu j : ℂ)) W :=
  h.1

/-- The columns of a dominant columnwise generalized eigenvector are linearly independent. -/
theorem IsDominantColumnwiseGEV.linearIndependent {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℝ} {W : Matrix n d ℂ}
    (h : IsDominantColumnwiseGEV S I mu W) :
    LinearIndependent ℂ (fun j r ↦ W r j) :=
  h.2.1

/-- Every column of a dominant columnwise generalized eigenvector has non-zero leakage action. -/
theorem IsDominantColumnwiseGEV.leakage_mulVec_ne_zero {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℝ} {W : Matrix n d ℂ}
    (h : IsDominantColumnwiseGEV S I mu W) (j : d) :
    I *ᵥ (fun r ↦ W r j) ≠ 0 :=
  h.2.2.1 j

/-- Any non-degenerate generalized eigenvector $\boldsymbol{I}$-orthogonal to the columns of a
dominant columnwise generalized eigenvector has generalized eigenvalue bounded above by every
selected eigenvalue $\mu_j$. -/
theorem IsDominantColumnwiseGEV.le_of_isGeneralizedEigenvector {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℝ} {W : Matrix n d ℂ}
    (h : IsDominantColumnwiseGEV S I mu W) {mu' : ℝ} {v : n → ℂ}
    (hv : IsGeneralizedEigenvector S I (mu' : ℂ) v) (hIv : I *ᵥ v ≠ 0)
    (horth : Wᴴ *ᵥ (I *ᵥ v) = 0) (j : d) :
    mu' ≤ mu j :=
  h.2.2.2 mu' v hv hIv horth j

/-- For any non-zero scalar $c \neq 0$ and non-zero vector $\boldsymbol{v} \neq 0$, the scaled
stationarity equation $c (\boldsymbol{S}\boldsymbol{v}) = \boldsymbol{I}\boldsymbol{v}$ is
equivalent to `IsGeneralizedEigenvector S I c⁻¹ v`. -/
theorem eq_gev_iff_isGeneralizedEigenvector {ι : Type*} [Fintype ι]
    (S I : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) {v : ι → ℂ} (hv : v ≠ 0) :
    c • (S *ᵥ v) = I *ᵥ v ↔ IsGeneralizedEigenvector S I c⁻¹ v := by
  rw [isGeneralizedEigenvector_iff, and_iff_right hv]
  constructor
  · intro h
    rw [← h, inv_smul_smul₀ hc]
  · intro h
    rw [h, smul_inv_smul₀ hc]

/-- **Matrix-to-vectorized stationarity equivalence** (Theorem 1 proof, `eq_gev`, lines 466–472):
the matrix-form first-order stationarity equation for $\boldsymbol{V}_k$ holds if and only if the
vectorized Kronecker stationarity equation (10) holds. -/
theorem matrix_stationarity_iff_eq_gev {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ) :
    ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        ((HHat k)ᴴ * (R k)⁻¹ * HHat k * V_k * causalOuterMatrix z_k) =
      (∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) *
        V_k * causalOuterMatrix z_k ↔
      ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        (txSignalMatrix z_k (HHat k) (R k) *ᵥ V_k.vec) =
        txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec := by
  rw [txSignalMatrix_mulVec_vec, txLeakageMatrix_mulVec_vec, ← vec_smul, vec_inj]

/-- **Equivalence of Equation (10) with the transmit GEV characterization** (`eq_gev`, lines
468–473): for a non-zero transmit beamforming matrix $\boldsymbol{V}_k \neq 0$ and non-zero total
semantic weight $\sum_{\widehat{z}_k} w_{\widehat{z}_k} \neq 0$, the vectorized stationarity
condition (10) holds if and only if $\mathrm{vec}(\boldsymbol{V}_k)$ is a generalized eigenvector
of $(\boldsymbol{S}_{t,k}, \boldsymbol{I}_{t,k})$ with generalized eigenvalue
$(\sum_{\widehat{z}_k} w_{\widehat{z}_k})^{-1}$. -/
theorem eq_gev_iff_isGeneralizedEigenvector_tx {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ)
    {V_k : Matrix m d ℂ} (hV : V_k ≠ 0)
    (hw : ∑ zh : zHatIdx, w k zh ≠ 0) :
    ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        (txSignalMatrix z_k (HHat k) (R k) *ᵥ V_k.vec) =
      txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec ↔
      IsGeneralizedEigenvector
        (txSignalMatrix z_k (HHat k) (R k))
        (txLeakageMatrix k w z_k HHat R_bar R)
        (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ)⁻¹)
        V_k.vec :=
  eq_gev_iff_isGeneralizedEigenvector _ _
    (Complex.ofReal_ne_zero.mpr hw) (vec_eq_zero_iff.not.mpr hV)

/-- **Theorem 1 transmit GEV stationarity equivalence** (`theorem_gev`, `eq_gev`, lines 443–473):
for $\boldsymbol{V}_k \neq 0$ and $\sum_{\widehat{z}_k} w_{\widehat{z}_k} \neq 0$, the matrix
stationarity condition of the DC linearized objective (9) holds if and only if
$\mathrm{vec}(\boldsymbol{V}_k)$ is a generalized eigenvector of
$(\boldsymbol{S}_{t,k}, \boldsymbol{I}_{t,k})$ with generalized eigenvalue
$(\sum_{\widehat{z}_k} w_{\widehat{z}_k})^{-1}$. -/
theorem theorem_gev_tx_stationarity_iff {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ)
    {V_k : Matrix m d ℂ} (hV : V_k ≠ 0)
    (hw : ∑ zh : zHatIdx, w k zh ≠ 0) :
    ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        ((HHat k)ᴴ * (R k)⁻¹ * HHat k * V_k * causalOuterMatrix z_k) =
      (∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) *
        V_k * causalOuterMatrix z_k ↔
      IsGeneralizedEigenvector
        (txSignalMatrix z_k (HHat k) (R k))
        (txLeakageMatrix k w z_k HHat R_bar R)
        (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ)⁻¹)
        V_k.vec := by
  rw [matrix_stationarity_iff_eq_gev,
    eq_gev_iff_isGeneralizedEigenvector_tx k w z_k HHat R_bar R hV hw]

/-- **Full directional-derivative-to-GEV equivalence for Theorem 1** (`theorem_gev`, `eq_gev`,
lines 459–473): for $\boldsymbol{V}_k \neq 0$ and $\sum_{\widehat{z}_k} w_{\widehat{z}_k} \neq 0$,
the first-order directional derivative of `dcLinearizedObjective` vanishes in every complex matrix
direction $\boldsymbol{\Delta}$ if and only if $\mathrm{vec}(\boldsymbol{V}_k)$ is a generalized
eigenvector of $(\boldsymbol{S}_{t,k}, \boldsymbol{I}_{t,k})$ at $\boldsymbol{R}_k(0)$. -/
theorem hasDerivAt_dcLinearizedObjective_eq_zero_iff_isGeneralizedEigenvector
    {κ r m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (H : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ)
    {V_k : Matrix m d ℂ} (hV : V_k ≠ 0)
    (hw : ∑ zh : zHatIdx, w k zh ≠ 0) :
    let R_k0 : Matrix r r ℂ := R_bar k + H k * userTransmitCov V_k z_k * (H k)ᴴ
    let R' : κ → Matrix r r ℂ := fun i ↦ if i = k then R_k0 else R i
    (∀ Delta : Matrix m d ℂ,
      2 * (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) *
          (Deltaᴴ * ((H k)ᴴ * R_k0⁻¹ * H k * V_k * causalOuterMatrix z_k)).trace -
        (Deltaᴴ * ((∑ i ∈ Finset.univ.erase k,
          ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
            ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i)) *
          V_k * causalOuterMatrix z_k)).trace).re = 0) ↔
      IsGeneralizedEigenvector
        (txSignalMatrix z_k (H k) R_k0)
        (txLeakageMatrix k w z_k H R_bar R')
        (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ)⁻¹)
        V_k.vec := by
  intro R_k0 R'
  have hRk0_eq : R' k = R_k0 := ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))
  have hLeak_eq :
      (∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((H i)ᴴ * ((R_bar i)⁻¹ - (R' i)⁻¹) * H i)) =
      ∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((H i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * H i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hRi : R' i = R i := ite_eq_right_iff.mpr (fun h ↦ False.elim (Finset.ne_of_mem_erase hi h))
    rw [hRi]
  have hstat1 :=
    hasDerivAt_dcLinearizedObjective_eq_zero_iff_stationarity k w z_k H R_bar R V_k
  have hstat2 := theorem_gev_tx_stationarity_iff k w z_k H R_bar R' hV hw
  rw [hRk0_eq, hLeak_eq] at hstat2
  exact hstat1.trans hstat2

/-- **Theorem 1 receive combiner GEV stationarity equivalence** (`theorem_gev`, `eq_gev_theorem`,
Eq. (8), lines 449–451 and 475): for a receive combiner $\boldsymbol{W}_k \in \mathbb{C}^{N \times
D}$ with non-zero columns, the matrix generalized eigenvalue equation $\boldsymbol{S}_{r,k}
\boldsymbol{W}_k = \boldsymbol{I}_{r,k} \boldsymbol{W}_k \mathrm{diag}(\boldsymbol{\mu})$ holds
if and only if $\boldsymbol{W}_k$ is a columnwise generalized eigenvector of $(\boldsymbol{S}_{r,k},
\boldsymbol{I}_{r,k})$ with eigenvalues $\boldsymbol{\mu}$. -/
theorem theorem_gev_rx_stationarity_iff {κ n m d zHatIdx : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype n] [Fintype m] [Fintype d] [DecidableEq d]
    [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (mu : d → ℂ) {W_k : Matrix n d ℂ}
    (hCols : ∀ j : d, (fun r ↦ W_k r j) ≠ 0) :
    rxSignalMatrix HHat_k (V k) (z k) * W_k =
      rxLeakageMatrix k w_k HHat_k V z * W_k * Matrix.diagonal mu ↔
      IsColumnwiseGEV
        (rxSignalMatrix HHat_k (V k) (z k))
        (rxLeakageMatrix k w_k HHat_k V z)
        mu
        W_k := by
  rw [isColumnwiseGEV_iff]
  constructor
  · intro h j
    rw [isGeneralizedEigenvector_iff]
    refine ⟨hCols j, ?_⟩
    ext r
    have hr := congr_fun (congr_fun h r) j
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hr
  · intro h
    ext r j
    have hj := (h j).2
    have hr := congr_fun hj r
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hr

/-- **Generalized Rayleigh quotient numerator identity** (Theorem 1, lines 445–446): for any
generalized eigenvector $\boldsymbol{v}$ of $(\boldsymbol{S}, \boldsymbol{I})$ with generalized
eigenvalue $\mu$, the useful signal quadratic form $\boldsymbol{v}^H \boldsymbol{S} \boldsymbol{v}$
equals $\mu$ times the leakage quadratic form $\boldsymbol{v}^H \boldsymbol{I} \boldsymbol{v}$. -/
theorem rayleigh_numer_eq_mul_of_isGeneralizedEigenvector {ι : Type*} [Fintype ι]
    {S I : Matrix ι ι ℂ} {mu : ℂ} {v : ι → ℂ}
    (h : IsGeneralizedEigenvector S I mu v) :
    star v ⬝ᵥ (S *ᵥ v) = mu * (star v ⬝ᵥ (I *ᵥ v)) := by
  rw [h.2, dotProduct_smul, smul_eq_mul]

/-- **Generalized Rayleigh quotient signal-to-leakage ratio** (Theorem 1, lines 445–446): for any
generalized eigenvector $\boldsymbol{v}$ of $(\boldsymbol{S}, \boldsymbol{I})$ with non-zero
leakage quadratic form $\boldsymbol{v}^H \boldsymbol{I} \boldsymbol{v} \neq 0$, the ratio of the
useful signal power part $\boldsymbol{v}^H \boldsymbol{S} \boldsymbol{v}$ to the leakage power part
$\boldsymbol{v}^H \boldsymbol{I} \boldsymbol{v}$ equals the generalized eigenvalue $\mu$. -/
theorem rayleighQuotient_eq_of_isGeneralizedEigenvector {ι : Type*} [Fintype ι]
    {S I : Matrix ι ι ℂ} {mu : ℂ} {v : ι → ℂ}
    (h : IsGeneralizedEigenvector S I mu v)
    (hDenom : star v ⬝ᵥ (I *ᵥ v) ≠ 0) :
    (star v ⬝ᵥ (S *ᵥ v)) / (star v ⬝ᵥ (I *ᵥ v)) = mu := by
  rw [rayleigh_numer_eq_mul_of_isGeneralizedEigenvector h, mul_div_cancel_right₀ _ hDenom]

/-- **Columnwise receive generalized Rayleigh quotient ratio** (Theorem 1, lines 445–451): for any
columnwise generalized eigenvector $\boldsymbol{W}$ of $(\boldsymbol{S}, \boldsymbol{I})$ with
eigenvalues $\boldsymbol{\mu}$, every column $\boldsymbol{w}_j$ having non-zero leakage form
$\boldsymbol{w}_j^H \boldsymbol{I} \boldsymbol{w}_j \neq 0$ attains signal-to-leakage Rayleigh
quotient $\mu_j$. -/
theorem IsColumnwiseGEV.rayleighQuotient_eq {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℂ} {W : Matrix n d ℂ}
    (h : IsColumnwiseGEV S I mu W) (j : d)
    (hDenom : star (fun r ↦ W r j) ⬝ᵥ (I *ᵥ (fun r ↦ W r j)) ≠ 0) :
    (star (fun r ↦ W r j) ⬝ᵥ (S *ᵥ (fun r ↦ W r j))) /
      (star (fun r ↦ W r j) ⬝ᵥ (I *ᵥ (fun r ↦ W r j))) = mu j :=
  rayleighQuotient_eq_of_isGeneralizedEigenvector (h j) hDenom

/-- Every column of a dominant columnwise generalized eigenvector with non-zero leakage form
attains signal-to-leakage Rayleigh quotient $\mu_j$. -/
theorem IsDominantColumnwiseGEV.rayleighQuotient_eq {n d : Type*} [Fintype n]
    {S I : Matrix n n ℂ} {mu : d → ℝ} {W : Matrix n d ℂ}
    (h : IsDominantColumnwiseGEV S I mu W) (j : d)
    (hDenom : star (fun r ↦ W r j) ⬝ᵥ (I *ᵥ (fun r ↦ W r j)) ≠ 0) :
    (star (fun r ↦ W r j) ⬝ᵥ (S *ᵥ (fun r ↦ W r j))) /
      (star (fun r ↦ W r j) ⬝ᵥ (I *ᵥ (fun r ↦ W r j))) = (mu j : ℂ) :=
  h.1.rayleighQuotient_eq j hDenom

/-- **Zero semantic weight annihilates a user's transmit leakage contribution** (Section 3.2,
line 478): if an interfering user $i$ carries zero total semantic weight
($\sum_{\widehat{z}_i} w_{\widehat{z}_i} = 0$), then user $i$'s channel contributes zero to the
transmit leakage matrix $\boldsymbol{I}_{t,k}$. -/
theorem txLeakageMatrix_term_eq_zero_of_weight_sum_eq_zero
    {r m d zHatIdx : Type*} [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    {w_i : zHatIdx → ℝ} (hw : ∑ zh : zHatIdx, w_i zh = 0)
    (z_k : d → ℝ) (HHat_i : Matrix r m ℂ) (R_ibar R_i : Matrix r r ℂ) :
    (∑ zh : zHatIdx,
      (w_i zh : ℂ) •
        (causalOuterMatrix z_k ⊗ₖ (HHat_iᴴ * (R_ibar⁻¹ - R_i⁻¹) * HHat_i))) = 0 := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw, Complex.ofReal_zero, zero_smul]

/-- **Semantic null-space property on the transmit side** (Section 3.2, line 478): if
$\boldsymbol{V}_k$ lies in the null space of $\widehat{\boldsymbol{H}}_i$ for every interfering
user $i \neq k$ that has non-zero semantic weight ($\sum_{\widehat{z}_i} w_{\widehat{z}_i} \neq 0$),
then $\boldsymbol{V}_k$ lies in the null space of the semantically aware transmit leakage matrix
($\boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k) = 0$). -/
theorem txLeakageMatrix_mulVec_vec_eq_zero_of_active_channel_null
    {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ) (V_k : Matrix m d ℂ)
    (hNull : ∀ i ≠ k, ∑ zh : zHatIdx, w i zh ≠ 0 → HHat i * V_k = 0) :
    txLeakageMatrix k w z_k HHat R_bar R *ᵥ V_k.vec = 0 := by
  rw [txLeakageMatrix_mulVec_vec]
  have hSumZero :
      (∑ i ∈ Finset.univ.erase k,
        ((∑ zh : zHatIdx, w i zh : ℝ) : ℂ) •
          ((HHat i)ᴴ * ((R_bar i)⁻¹ - (R i)⁻¹) * HHat i)) * V_k = 0 := by
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    by_cases hw : ∑ zh : zHatIdx, w i zh = 0
    · simp [hw]
    · rw [Matrix.smul_mul, Matrix.mul_assoc, hNull i hik hw, Matrix.mul_zero, smul_zero]
  rw [hSumZero, Matrix.zero_mul, vec_zero]

/-- **Effective-channel nulling on the receive side** (Section 3.2, line 478): if the receive
combiner $\boldsymbol{W}_k$ nulls the effective interfering channels
$\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k \boldsymbol{V}_i = 0$ for all $i \neq k$, then the
combined receive leakage covariance $\boldsymbol{W}_k^H \boldsymbol{I}_{r,k} \boldsymbol{W}_k$
vanishes. -/
theorem conjTranspose_mul_rxLeakageMatrix_mul_eq_zero_of_effChannel_null
    {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w_k : zHatIdx → ℝ) (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (hNull : ∀ i ≠ k, W_kᴴ * HHat_k * V i = 0) :
    W_kᴴ * rxLeakageMatrix k w_k HHat_k V z * W_k = 0 := by
  rw [rxLeakageMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun zh _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, rxSignalMatrix_def]
  have hLeft : W_kᴴ * (HHat_k * V i * causalOuterMatrix (z i) * (V i)ᴴ * HHat_kᴴ) = 0 := by
    calc
      W_kᴴ * (HHat_k * V i * causalOuterMatrix (z i) * (V i)ᴴ * HHat_kᴴ)
        = (W_kᴴ * HHat_k * V i) * (causalOuterMatrix (z i) * (V i)ᴴ * HHat_kᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [hNull i hik, Matrix.zero_mul]
  rw [hLeft, Matrix.zero_mul, smul_zero]

end Theorem1ProofAndStationarity

end Papers.arxiv_2303_08017
