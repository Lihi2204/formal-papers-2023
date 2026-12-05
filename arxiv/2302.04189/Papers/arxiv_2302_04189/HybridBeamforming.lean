module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Physical Layer Security in Near-Field Communications",
   arXiv:2302.04189 (v1), https://arxiv.org/abs/2302.04189v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04189.FullyDigitalBeamforming

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Stage-II Hybrid Beamformer Design: Alternating Least Squares, Unit-Modulus BCD, and Convergence

This module formalizes Section III-B (Stage-II: Hybrid Beamformer Design), the Stage-II alternating
optimization (AO) convergence analysis of Section III-C, and a concrete joint non-vacuity witness
for *Physical Layer Security in Near-Field Communications* (`arXiv:2302.04189v1`):

1. **Hybrid approximation problem and digital baseband precoder design**:
   - The squared Frobenius approximation error
     $D_{\mathrm{E}}(\mathbf{P}, \mathbf{W}) =
     \lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2$
     (`hybridApproxError`) and its exact zero-error bridge to Stage-I secrecy capacity.
   - The closed-form least-squares digital baseband precoder
     $\mathbf{W}^* = (\mathbf{P}^H\mathbf{P})^{-1}\mathbf{P}^H\mathbf{W}_{\mathrm{FD}}$
     (`optimalDigitalPrecoder`), normal-equation orthogonality
     $\mathbf{P}^H(\mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W}^*) = \mathbf{0}$, Pythagorean
     error decomposition (`hybridApproxError_eq_add_digital`), global optimality
     (`hybridApproxError_optimalDigitalPrecoder_le`), and uniqueness
     (`hybridApproxError_eq_optimalDigitalPrecoder_iff`).
2. **Analog phase-shifter trace reformulation and entrywise unit-modulus BCD**:
   - Auxiliary matrices $\mathbf{X} = \mathbf{W}\mathbf{W}^H$,
     $\mathbf{Y} = \mathbf{W}_{\mathrm{FD}}\mathbf{W}^H$, and
     $\mathbf{\tilde{X}} = \mathbf{P}\mathbf{X}$, together with the trace objective
     $\Re\mathrm{Tr}(\mathbf{P}^H\mathbf{P}\mathbf{X}) - 2\Re\mathrm{Tr}(\mathbf{P}\mathbf{Y}^H)$
     (`analogTraceObjective`) and its exact equivalence with `hybridApproxError`
     (`hybridApproxError_eq_add_analogTraceObjective`).
   - Single-entry matrix updates (`updateEntry`), unit-modulus preservation, the entrywise complex
     coefficient $z_{i,j} = \mathbf{Y}_{[i,j]} - (\mathbf{\tilde{X}}_{[i,j]} -
     p_{i,j}\mathbf{X}_{[j,j]})$ (`analogCoordCoeff`), the exact single-entry coordinate expansion
     (`analogTraceObjective_updateEntry_eq`), the closed-form unit-modulus maximizer
     $p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$ (`optimalPhaseShift`), and coordinate
     optimality (`hybridApproxError_updateEntry_optimalPhaseShift_le`,
     `hybridApproxError_coordUpdate_le`).
3. **Stage-II AO monotonic convergence and joint non-vacuity**:
   - Monotonic descent of $D_{\mathrm{E}}(\mathbf{P}^m, \mathbf{W}^m)$ across each AO iteration
     (`ao_iteration_hybridApproxError_le`) and convergence of any AO iterate sequence to its
     infimum (`ao_sequence_tendsto`).
   - Concrete counterexamples documenting the source discrepancies in Eq. (24a) and line 343,
     and a joint
     intended-domain non-vacuity theorem (`nearField_twoStage_pls_nonvacuity`).

## Main declarations

- **Digital baseband precoder**: `hybridApproxError`, `optimalDigitalPrecoder`,
  `conjTranspose_mul_sub_optimalDigitalPrecoder_eq_zero`, `hybridApproxError_eq_add_digital`,
  `hybridApproxError_optimalDigitalPrecoder_le`, `hybridApproxError_eq_optimalDigitalPrecoder_iff`.
- **Analog phase-shifter BCD**: `analogAuxX`, `analogAuxY`, `analogAuxTildeX`,
  `analogTraceObjective`, `hybridApproxError_eq_add_analogTraceObjective`, `updateEntry`,
  `isUnitModulusMatrix_updateEntry`, `analogCoordCoeff`, `analogCoordCoeff_eq_sub_sum_erase`,
  `analogTraceObjective_updateEntry_eq`, `optimalPhaseShift`, `re_conj_mul_le_norm`,
  `re_conj_mul_optimalPhaseShift`, `re_conj_mul_eq_norm_iff`,
  `analogTraceObjective_updateEntry_optimalPhaseShift_le`,
  `hybridApproxError_updateEntry_optimalPhaseShift_le`, `hybridApproxError_coordUpdate_le`.
- **AO convergence, errata & non-vacuity**: `ao_iteration_hybridApproxError_le`,
  `ao_sequence_tendsto`, `errata_eq24a_printed_unconjugated_not_maximized_by_eq25`,
  `errata_line343_printed_Y_index_not_minimizer`, `nearField_twoStage_pls_nonvacuity`.

## Source correspondence

- `NF_PLS.tex` (`arXiv:2302.04189v1`), Section III-B, III-C & IV:
  - ,  & line 417 (Stage-II hybrid approximation error $D_{\mathrm{E}}$):
    `hybridApproxError`, `hybridApproxError_nonneg`, `hybridApproxError_eq_zero_iff`.
  -  (digital baseband precoder $\mathbf{W}^* =
    (\mathbf{P}^H\mathbf{P})^{-1}\mathbf{P}^H\mathbf{W}_{\mathrm{FD}}$):
    `optimalDigitalPrecoder`, `hybridApproxError_eq_add_digital`,
    `hybridApproxError_optimalDigitalPrecoder_le`,
    `hybridApproxError_eq_optimalDigitalPrecoder_iff`.
  - ,  (analog phase-shifter trace reformulation):
    `analogAuxX`, `analogAuxY`, `analogAuxTildeX`, `analogTraceObjective`,
    `hybridApproxError_eq_add_analogTraceObjective`.
  - ,  & line 343 (entrywise unit-modulus subproblem and closed-form
    phase-shift solution $p_{i,j}^* = z_{i,j} / \lvert z_{i,j} \rvert$):
    `analogCoordCoeff`, `analogTraceObjective_updateEntry_eq`, `optimalPhaseShift`,
    `re_conj_mul_le_norm`, `re_conj_mul_optimalPhaseShift`,
    `hybridApproxError_updateEntry_optimalPhaseShift_le`, `hybridApproxError_coordUpdate_le`.
  -  (Algorithm 1 Stage-II AO loop) & line 374 (AO monotonic convergence):
    `ao_iteration_hybridApproxError_le`, `ao_sequence_tendsto`.

## Formalization Notes

- In  (Eq. (23a), line 327), the linear trace term is printed as
  $-2\Re(\mathrm{Tr}(\mathbf{P}\mathbf{Y}))$ instead of
  $-2\Re(\mathrm{Tr}(\mathbf{P}\mathbf{Y}^H)) = -2\Re(\mathrm{Tr}(\mathbf{P}^H\mathbf{Y}))$; note
  that $\mathbf{P}$ and $\mathbf{Y} = \mathbf{W}_{\mathrm{FD}}\mathbf{W}^H$ both have dimension
  $M \times M_{\mathrm{R}}$.
- In  (Eq. (24a), line 335) and  (Eq. (25), line 341), Eq. (24a) prints
  $\max_{\lvert p_{i,j} \rvert = 1} \Re(z_{i,j} p_{i,j})$ while Eq. (25) gives
  $p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$. The phase $p_{i,j}^* =
  \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$ maximizes $\Re(\overline{z_{i,j}}\, p_{i,j}) =
  \Re(z_{i,j} \overline{p_{i,j}})$ (which is the true coordinate subproblem of Problem (23)),
  whereas for the unconjugated $\Re(z_{i,j} p_{i,j})$ printed in Eq. (24a), $p_{i,j}^* = \jmath$ at
  $z_{i,j} = \jmath$ gives $-1 < +1$; see
  `errata_eq24a_printed_unconjugated_not_maximized_by_eq25`.
- On line 343, the first term of $z_{i,j}$ is printed as $\mathbf{Y}_{[j,j]}$ instead of
  $\mathbf{Y}_{[i,j]}$; see `errata_line343_printed_Y_index_not_minimizer` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04189

open Matrix
open scoped ComplexOrder Matrix

/-! ### 1. Stage-II Hybrid Approximation Objective and Digital Baseband Precoder -/

section DigitalBasebandPrecoder

/-- The **Stage-II hybrid beamforming Frobenius approximation error**
$D_{\mathrm{E}}(\mathbf{P}, \mathbf{W}) =
\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2$. -/
noncomputable def hybridApproxError {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) : ℝ :=
  frobeniusNormSq (W_FD - P * W)

theorem hybridApproxError_def {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P W = frobeniusNormSq (W_FD - P * W) :=
  rfl

/-- The hybrid approximation error is always nonnegative. -/
theorem hybridApproxError_nonneg {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    0 ≤ hybridApproxError W_FD P W :=
  frobeniusNormSq_nonneg (W_FD - P * W)

/-- The hybrid approximation error vanishes if and only if $\mathbf{P}\mathbf{W} =
\mathbf{W}_{\mathrm{FD}}$. -/
@[simp]
theorem hybridApproxError_eq_zero_iff {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P W = 0 ↔ P * W = W_FD := by
  rw [hybridApproxError_def, frobeniusNormSq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- When the Stage-II hybrid approximation error vanishes, the hybrid architecture achieves the
exact Stage-I fully-digital secrecy capacity. -/
theorem secrecyCapacityHybrid_eq_of_hybridApproxError_eq_zero
    {mU mE m mR k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype mR] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    {W_FD : Matrix m k ℂ} {P : Matrix m mR ℂ} {W : Matrix mR k ℂ}
    (herr : hybridApproxError W_FD P W = 0) :
    secrecyCapacityHybrid σ H_BU H_BE P W = secrecyCapacity σ H_BU H_BE W_FD := by
  rw [secrecyCapacityHybrid_def, (hybridApproxError_eq_zero_iff W_FD P W).mp herr]

/-- The **closed-form least-squares digital baseband precoder**
$\mathbf{W}^* = (\mathbf{P}^H\mathbf{P})^{-1}\mathbf{P}^H\mathbf{W}_{\mathrm{FD}}$. -/
noncomputable def optimalDigitalPrecoder {m mR k : Type*} [Fintype m] [Fintype mR]
    [DecidableEq mR]
    (P : Matrix m mR ℂ) (W_FD : Matrix m k ℂ) : Matrix mR k ℂ :=
  (Pᴴ * P)⁻¹ * Pᴴ * W_FD

theorem optimalDigitalPrecoder_def {m mR k : Type*} [Fintype m] [Fintype mR]
    [DecidableEq mR]
    (P : Matrix m mR ℂ) (W_FD : Matrix m k ℂ) :
    optimalDigitalPrecoder P W_FD = (Pᴴ * P)⁻¹ * Pᴴ * W_FD :=
  rfl

/-- **Normal equation for the digital baseband precoder**: when $\mathbf{P}^H\mathbf{P}$ is
invertible, $(\mathbf{P}^H\mathbf{P})\mathbf{W}^* = \mathbf{P}^H\mathbf{W}_{\mathrm{FD}}$. -/
theorem mul_optimalDigitalPrecoder {m mR k : Type*} [Fintype m] [Fintype mR]
    [DecidableEq mR]
    {P : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det) (W_FD : Matrix m k ℂ) :
    (Pᴴ * P) * optimalDigitalPrecoder P W_FD = Pᴴ * W_FD := by
  rw [optimalDigitalPrecoder_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Pᴴ * P).mul_nonsing_inv hP, Matrix.one_mul]

/-- **Normal-equation residual orthogonality**: when $\mathbf{P}^H\mathbf{P}$ is invertible, the
least-squares residual $\mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W}^*$ is orthogonal to the
column space of $\mathbf{P}$:
$\mathbf{P}^H(\mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W}^*) = \mathbf{0}$. -/
theorem conjTranspose_mul_sub_optimalDigitalPrecoder_eq_zero
    {m mR k : Type*} [Fintype m] [Fintype mR] [DecidableEq mR]
    {P : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det) (W_FD : Matrix m k ℂ) :
    Pᴴ * (W_FD - P * optimalDigitalPrecoder P W_FD) = 0 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_optimalDigitalPrecoder hP, sub_self]

/-- **Pythagorean completion of squares for the digital baseband precoder subproblem**: when
$\mathbf{P}^H\mathbf{P}$ is invertible, for every digital precoder $\mathbf{W}$,
$\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2 =
\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W}^* \rVert_{\mathrm{F}}^2 +
\lVert \mathbf{P}(\mathbf{W} - \mathbf{W}^*) \rVert_{\mathrm{F}}^2$. -/
theorem hybridApproxError_eq_add_digital
    {m mR k : Type*} [Fintype m] [Fintype mR] [DecidableEq mR] [Fintype k]
    {P : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det)
    (W_FD : Matrix m k ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P W =
      hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD) +
        frobeniusNormSq (P * (W - optimalDigitalPrecoder P W_FD)) := by
  set W_opt := optimalDigitalPrecoder P W_FD
  set R := W_FD - P * W_opt
  set Δ := W - W_opt
  have horth : Pᴴ * R = 0 := conjTranspose_mul_sub_optimalDigitalPrecoder_eq_zero hP W_FD
  have horth' : Rᴴ * P = 0 := by
    rw [← conjTranspose_conjTranspose P, ← conjTranspose_mul, horth, conjTranspose_zero]
  have hsplit : W_FD - P * W = R - P * Δ := by
    dsimp [R, Δ]; rw [Matrix.mul_sub]; abel
  simp only [hybridApproxError_def, frobeniusNormSq_eq_re_trace_conjTranspose_mul]
  rw [hsplit]
  have hexpand :
      (R - P * Δ)ᴴ * (R - P * Δ) = Rᴴ * R + (P * Δ)ᴴ * (P * Δ) := by
    have h1 : (P * Δ)ᴴ * R = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, horth, Matrix.mul_zero]
    have h2 : Rᴴ * (P * Δ) = 0 := by
      rw [← Matrix.mul_assoc, horth', Matrix.zero_mul]
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, h1, h2, sub_zero]
    abel
  rw [hexpand, trace_add, map_add]

/-- **Global least-squares optimality of $\mathbf{W}^*$ (Eq. (22))**: for fixed $\mathbf{P}$ with
invertible $\mathbf{P}^H\mathbf{P}$, $\mathbf{W}^* =
(\mathbf{P}^H\mathbf{P})^{-1}\mathbf{P}^H\mathbf{W}_{\mathrm{FD}}$ minimizes
$\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2$ over all digital
baseband precoders $\mathbf{W}$. -/
theorem hybridApproxError_optimalDigitalPrecoder_le
    {m mR k : Type*} [Fintype m] [Fintype mR] [DecidableEq mR] [Fintype k]
    {P : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det)
    (W_FD : Matrix m k ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD) ≤
      hybridApproxError W_FD P W := by
  rw [hybridApproxError_eq_add_digital hP W_FD W]
  linarith [frobeniusNormSq_nonneg (P * (W - optimalDigitalPrecoder P W_FD))]

/-- **Uniqueness of the optimal digital baseband precoder $\mathbf{W}^*$**: when
$\mathbf{P}^H\mathbf{P}$ is invertible,
$\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2 =
\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W}^* \rVert_{\mathrm{F}}^2$ holds if and only
if $\mathbf{W} = \mathbf{W}^*$. -/
theorem hybridApproxError_eq_optimalDigitalPrecoder_iff
    {m mR k : Type*} [Fintype m] [Fintype mR] [DecidableEq mR] [Fintype k]
    {P : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det)
    (W_FD : Matrix m k ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P W =
      hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD) ↔
      W = optimalDigitalPrecoder P W_FD := by
  rw [hybridApproxError_eq_add_digital hP W_FD W, add_eq_left, frobeniusNormSq_eq_zero_iff]
  constructor
  · intro h0
    have hmul : (Pᴴ * P)⁻¹ * (Pᴴ * (P * (W - optimalDigitalPrecoder P W_FD))) = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.mul_zero]
    rw [← Matrix.mul_assoc Pᴴ P, ← Matrix.mul_assoc (Pᴴ * P)⁻¹,
      (Pᴴ * P).nonsing_inv_mul hP, Matrix.one_mul] at hmul
    exact sub_eq_zero.mp hmul
  · rintro rfl
    rw [sub_self, Matrix.mul_zero]

end DigitalBasebandPrecoder

/-! ### 2. Analog Phase Shifter Design: Trace Reformulation and Entrywise Unit-Modulus BCD -/

section AnalogPhaseShifter

/-- The auxiliary Gram matrix $\mathbf{X} = \mathbf{W}\mathbf{W}^H \in
\mathbb{C}^{M_{\mathrm{R}} \times M_{\mathrm{R}}}$ in the analog phase-shifter subproblem. -/
def analogAuxX {mR k : Type*} [Fintype k] (W : Matrix mR k ℂ) : Matrix mR mR ℂ :=
  W * Wᴴ

/-- The auxiliary cross-correlation matrix
$\mathbf{Y} = \mathbf{W}_{\mathrm{FD}}\mathbf{W}^H \in \mathbb{C}^{M \times M_{\mathrm{R}}}$ in the
analog phase-shifter subproblem. -/
def analogAuxY {m mR k : Type*} [Fintype k]
    (W_FD : Matrix m k ℂ) (W : Matrix mR k ℂ) : Matrix m mR ℂ :=
  W_FD * Wᴴ

/-- The auxiliary product matrix $\mathbf{\tilde{X}} = \mathbf{P}\mathbf{X} \in
\mathbb{C}^{M \times M_{\mathrm{R}}}$ in the entrywise analog phase-shifter update. -/
def analogAuxTildeX {m mR k : Type*} [Fintype mR] [Fintype k]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) : Matrix m mR ℂ :=
  P * analogAuxX W

/-- The auxiliary matrix $\mathbf{X} = \mathbf{W}\mathbf{W}^H$ is positive semidefinite. -/
theorem posSemidef_analogAuxX {mR k : Type*} [Finite mR] [Fintype k] (W : Matrix mR k ℂ) :
    (analogAuxX W).PosSemidef :=
  posSemidef_self_mul_conjTranspose W

/-- The auxiliary matrix $\mathbf{X} = \mathbf{W}\mathbf{W}^H$ is Hermitian. -/
theorem isHermitian_analogAuxX {mR k : Type*} [Finite mR] [Fintype k] (W : Matrix mR k ℂ) :
    (analogAuxX W).IsHermitian :=
  (posSemidef_analogAuxX W).isHermitian

/-- The **repaired analog phase-shifter trace objective** (Problem (23a)):
$\Re\mathrm{Tr}(\mathbf{P}^H\mathbf{P}\mathbf{X}) - 2\Re\mathrm{Tr}(\mathbf{P}\mathbf{Y}^H)$. -/
noncomputable def analogTraceObjective {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) : ℝ :=
  RCLike.re (Pᴴ * P * analogAuxX W).trace - 2 * RCLike.re (P * (analogAuxY W_FD W)ᴴ).trace

/-- **Exact equivalence between Problem (21) and Problem (23)**: for any $\mathbf{W}_{\mathrm{FD}},
\mathbf{P}, \mathbf{W}$,
$\lVert \mathbf{W}_{\mathrm{FD}} - \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2 =
\lVert \mathbf{W}_{\mathrm{FD}} \rVert_{\mathrm{F}}^2 +
\mathrm{analogTraceObjective}(\mathbf{W}_{\mathrm{FD}}, \mathbf{P}, \mathbf{W})$. -/
theorem hybridApproxError_eq_add_analogTraceObjective
    {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    hybridApproxError W_FD P W =
      frobeniusNormSq W_FD + analogTraceObjective W_FD P W := by
  simp only [hybridApproxError_def, frobeniusNormSq_def, analogTraceObjective,
    analogAuxX, analogAuxY]
  have hexp :
      (W_FD - P * W) * (W_FD - P * W)ᴴ =
        W_FD * W_FDᴴ - P * W * W_FDᴴ - W_FD * (P * W)ᴴ + P * W * (P * W)ᴴ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hquad :
      (P * W * (P * W)ᴴ).trace = (Pᴴ * P * (W * Wᴴ)).trace := by
    calc (P * W * (P * W)ᴴ).trace
        = (P * (W * Wᴴ * Pᴴ)).trace := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = ((W * Wᴴ * Pᴴ) * P).trace := trace_mul_comm _ _
      _ = ((W * Wᴴ) * (Pᴴ * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (Pᴴ * P * (W * Wᴴ)).trace := trace_mul_comm _ _
  have hlin1 : (P * (W_FD * Wᴴ)ᴴ).trace = (P * W * W_FDᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hlin2 : RCLike.re (W_FD * (P * W)ᴴ).trace = RCLike.re (P * W * W_FDᴴ).trace := by
    have hconj : (W_FD * (P * W)ᴴ).trace = star (P * W * W_FDᴴ).trace := by
      rw [← trace_conjTranspose]
      congr 1
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj]
    exact Complex.conj_re _
  rw [hexp, trace_add, trace_sub, trace_sub, hquad, hlin1, map_add, map_sub, map_sub, hlin2]
  ring

/-- Single-entry matrix update replacing the $(i, j)$-th entry of $\mathbf{P}$ by $p$. -/
def updateEntry {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (P : Matrix m mR ℂ) (i : m) (j : mR) (p : ℂ) : Matrix m mR ℂ :=
  Matrix.of fun r a ↦ if r = i ∧ a = j then p else P r a

@[simp]
theorem updateEntry_self {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (P : Matrix m mR ℂ) (i : m) (j : mR) (p : ℂ) :
    updateEntry P i j p i j = p := by
  simp [updateEntry]

@[simp]
theorem updateEntry_ne_row {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (P : Matrix m mR ℂ) {i r : m} (hr : r ≠ i) (j a : mR) (p : ℂ) :
    updateEntry P i j p r a = P r a := by
  simp [updateEntry, hr]

@[simp]
theorem updateEntry_ne_col {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (P : Matrix m mR ℂ) (i r : m) {j a : mR} (ha : a ≠ j) (p : ℂ) :
    updateEntry P i j p r a = P r a := by
  simp [updateEntry, ha]

/-- Updating entry $(i, j)$ of a unit-modulus matrix with $p \in \mathcal{P}$ preserves
`IsUnitModulusMatrix`. -/
theorem isUnitModulusMatrix_updateEntry {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    {P : Matrix m mR ℂ} (hP : IsUnitModulusMatrix P)
    (i : m) (j : mR) {p : ℂ} (hp : p ∈ unitModulusSet) :
    IsUnitModulusMatrix (updateEntry P i j p) := by
  intro r a
  by_cases hr : r = i
  · subst hr
    by_cases ha : a = j
    · subst ha; simpa using hp
    · rw [updateEntry_ne_col P r r ha p]; exact hP r a
  · rw [updateEntry_ne_row P hr j a p]; exact hP r a

/-- The **repaired entrywise complex coefficient**
$z_{i,j} = \mathbf{Y}_{[i,j]} - (\mathbf{\tilde{X}}_{[i,j]} - p_{i,j}\mathbf{X}_{[j,j]})$ for the
analog phase-shifter subproblem with respect to $p_{i,j}$. -/
def analogCoordCoeff {m mR k : Type*} [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) : ℂ :=
  analogAuxY W_FD W i j - (analogAuxTildeX P W i j - P i j * analogAuxX W j j)

/-- Expressing $z_{i,j}$ by removing the $a = j$ term from the sum
$\mathbf{\tilde{X}}_{[i,j]} = \sum_a P_{i,a}\mathbf{X}_{[a,j]}$ shows that $z_{i,j}$ depends only
on the entries of $\mathbf{P}$ other than $P_{i,j}$. -/
theorem analogCoordCoeff_eq_sub_sum_erase
    {m mR k : Type*} [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) :
    analogCoordCoeff W_FD P W i j =
      analogAuxY W_FD W i j - ∑ a ∈ Finset.univ.erase j, P i a * analogAuxX W a j := by
  rw [analogCoordCoeff, analogAuxTildeX, Matrix.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]

/-- Updating entry $(i, j)$ of $\mathbf{P}$ leaves `analogCoordCoeff` at $(i, j)$ invariant. -/
@[simp]
theorem analogCoordCoeff_updateEntry_self
    {m mR k : Type*} [DecidableEq m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) (p : ℂ) :
    analogCoordCoeff W_FD (updateEntry P i j p) W i j = analogCoordCoeff W_FD P W i j := by
  rw [analogCoordCoeff_eq_sub_sum_erase, analogCoordCoeff_eq_sub_sum_erase]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [updateEntry_ne_col P i i (Finset.ne_of_mem_erase ha) p]

private def singleBasis {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (i : m) (j : mR) : Matrix m mR ℂ :=
  Matrix.of fun r a ↦ if r = i ∧ a = j then 1 else 0

private theorem updateEntry_eq_updateEntry_zero_add_smul
    {m mR : Type*} [DecidableEq m] [DecidableEq mR]
    (P : Matrix m mR ℂ) (i : m) (j : mR) (p : ℂ) :
    updateEntry P i j p = updateEntry P i j 0 + p • singleBasis i j := by
  ext r a
  by_cases hr : r = i
  · subst hr
    by_cases ha : a = j
    · subst ha; simp [updateEntry, singleBasis]
    · simp [updateEntry, singleBasis, ha]
  · simp [updateEntry, singleBasis, hr]

private theorem trace_conjTranspose_singleBasis_mul
    {m mR : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR]
    (i : m) (j : mR) (B : Matrix m mR ℂ) :
    ((singleBasis i j)ᴴ * B).trace = B i j := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [singleBasis]
    · intro r _ hri; simp [singleBasis, hri]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro a _ haj
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [singleBasis, haj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem trace_singleBasis_mul_conjTranspose
    {m mR : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR]
    (i : m) (j : mR) (B : Matrix m mR ℂ) :
    (singleBasis i j * Bᴴ).trace = star (B i j) := by
  rw [← star_involutive (singleBasis i j * Bᴴ).trace, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm,
    trace_conjTranspose_singleBasis_mul]

/-- **Exact single-entry coordinate decomposition of the analog phase-shifter objective**: for any
matrix $\mathbf{P}$, indices $(i, j)$, and candidate entry $p \in \mathbb{C}$,
$\mathrm{analogTraceObjective}(\mathbf{W}_{\mathrm{FD}}, \mathrm{updateEntry}(\mathbf{P}, i, j, p),
\mathbf{W}) = \mathrm{analogTraceObjective}(\mathbf{W}_{\mathrm{FD}},
\mathrm{updateEntry}(\mathbf{P}, i, j, 0), \mathbf{W}) + \lVert p \rVert^2 \Re(\mathbf{X}_{[j,j]}) -
2\Re(\overline{z_{i,j}}\, p)$. -/
theorem analogTraceObjective_updateEntry_eq
    {m mR k : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) (p : ℂ) :
    analogTraceObjective W_FD (updateEntry P i j p) W =
      analogTraceObjective W_FD (updateEntry P i j 0) W +
        ‖p‖ ^ 2 * RCLike.re (analogAuxX W j j) -
        2 * RCLike.re (star (analogCoordCoeff W_FD P W i j) * p) := by
  let P₀ := updateEntry P i j 0
  have hP : updateEntry P i j p = P₀ + p • singleBasis i j :=
    updateEntry_eq_updateEntry_zero_add_smul P i j p
  have hz₀ :
      analogCoordCoeff W_FD P W i j =
        analogAuxY W_FD W i j - analogAuxTildeX P₀ W i j := by
    have hz := (analogCoordCoeff_updateEntry_self W_FD P W i j 0).symm
    change analogCoordCoeff W_FD P W i j =
      analogAuxY W_FD W i j - (analogAuxTildeX P₀ W i j - P₀ i j * analogAuxX W j j) at hz
    have hP₀ij : P₀ i j = 0 := updateEntry_self P i j 0
    rw [hP₀ij, zero_mul, sub_zero] at hz
    exact hz
  have hEX : (singleBasis i j * analogAuxX W) i j = analogAuxX W j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [singleBasis]
    · intro a _ haj; simp [singleBasis, haj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have htr_E_P₀X :
      ((singleBasis i j)ᴴ * (P₀ * analogAuxX W)).trace = analogAuxTildeX P₀ W i j :=
    trace_conjTranspose_singleBasis_mul i j (P₀ * analogAuxX W)
  have htr_P₀_EX :
      (P₀ᴴ * (singleBasis i j * analogAuxX W)).trace = star (analogAuxTildeX P₀ W i j) := by
    have h1 :
        (P₀ᴴ * (singleBasis i j * analogAuxX W)).trace =
          star (((singleBasis i j)ᴴ * (P₀ * analogAuxX W)).trace) := by
      rw [← trace_conjTranspose]
      have hXh : (analogAuxX W)ᴴ = analogAuxX W := isHermitian_analogAuxX W
      calc (P₀ᴴ * (singleBasis i j * analogAuxX W)).trace
          = ((P₀ᴴ * singleBasis i j) * analogAuxX W).trace := by rw [Matrix.mul_assoc]
        _ = (analogAuxX W * (P₀ᴴ * singleBasis i j)).trace := trace_mul_comm _ _
        _ = (((singleBasis i j)ᴴ * (P₀ * analogAuxX W))ᴴ).trace := by
            congr 1
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, hXh, Matrix.mul_assoc]
    rw [h1, htr_E_P₀X]
  have htr_E_EX :
      ((singleBasis i j)ᴴ * (singleBasis i j * analogAuxX W)).trace = analogAuxX W j j := by
    rw [trace_conjTranspose_singleBasis_mul, hEX]
  have htr_EY :
      (singleBasis i j * (analogAuxY W_FD W)ᴴ).trace = star (analogAuxY W_FD W i j) :=
    trace_singleBasis_mul_conjTranspose i j (analogAuxY W_FD W)
  have hquad :
      RCLike.re ((P₀ + p • singleBasis i j)ᴴ * (P₀ + p • singleBasis i j) *
          analogAuxX W).trace =
        RCLike.re (P₀ᴴ * P₀ * analogAuxX W).trace +
          2 * RCLike.re (star (analogAuxTildeX P₀ W i j) * p) +
          ‖p‖ ^ 2 * RCLike.re (analogAuxX W j j) := by
    have hexp :
        (P₀ + p • singleBasis i j)ᴴ * (P₀ + p • singleBasis i j) * analogAuxX W =
          P₀ᴴ * P₀ * analogAuxX W +
            star p • ((singleBasis i j)ᴴ * (P₀ * analogAuxX W)) +
            p • (P₀ᴴ * (singleBasis i j * analogAuxX W)) +
            (p * star p) • ((singleBasis i j)ᴴ * (singleBasis i j * analogAuxX W)) := by
      simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
      abel
    rw [hexp, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul,
      htr_E_P₀X, htr_P₀_EX, htr_E_EX, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hconj_re :
        (star p * analogAuxTildeX P₀ W i j).re =
          (star (analogAuxTildeX P₀ W i j) * p).re := by
      have h : star p * analogAuxTildeX P₀ W i j =
          (starRingEnd ℂ) (star (analogAuxTildeX P₀ W i j) * p) := by
        simp [mul_comm]
      rw [h, Complex.conj_re]
    have hnorm : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      change p * (starRingEnd ℂ) p = ((‖p‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, map_add, map_add, map_add]
    change (P₀ᴴ * P₀ * analogAuxX W).trace.re +
        (star p * analogAuxTildeX P₀ W i j).re +
        (p * star (analogAuxTildeX P₀ W i j)).re +
        (((‖p‖ ^ 2 : ℝ) : ℂ) * analogAuxX W j j).re =
      (P₀ᴴ * P₀ * analogAuxX W).trace.re +
        2 * (star (analogAuxTildeX P₀ W i j) * p).re +
        ‖p‖ ^ 2 * (analogAuxX W j j).re
    rw [hconj_re, mul_comm p (star (analogAuxTildeX P₀ W i j)),
      Complex.mul_re ((‖p‖ ^ 2 : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hlin :
      RCLike.re ((P₀ + p • singleBasis i j) * (analogAuxY W_FD W)ᴴ).trace =
        RCLike.re (P₀ * (analogAuxY W_FD W)ᴴ).trace +
          RCLike.re (star (analogAuxY W_FD W i j) * p) := by
    rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, htr_EY, smul_eq_mul,
      map_add, mul_comm p (star (analogAuxY W_FD W i j))]
  have hcoeff :
      RCLike.re (star (analogCoordCoeff W_FD P W i j) * p) =
        RCLike.re (star (analogAuxY W_FD W i j) * p) -
          RCLike.re (star (analogAuxTildeX P₀ W i j) * p) := by
    have hsub :
        star (analogCoordCoeff W_FD P W i j) * p =
          star (analogAuxY W_FD W i j) * p - star (analogAuxTildeX P₀ W i j) * p := by
      rw [hz₀, star_sub, sub_mul]
    rw [hsub, map_sub]
  simp only [analogTraceObjective]
  rw [hP, hquad, hlin, hcoeff]
  ring

/-- The **closed-form optimal unit-modulus phase shift**
$p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$ (defaulting to $1 \in \mathcal{P}$ when
$z_{i,j} = 0$). -/
noncomputable def optimalPhaseShift (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem optimalPhaseShift_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    optimalPhaseShift z = z / (‖z‖ : ℂ) := by
  simp [optimalPhaseShift, hz]

@[simp]
theorem optimalPhaseShift_zero : optimalPhaseShift 0 = 1 := by
  simp [optimalPhaseShift]

/-- The optimal phase shift `optimalPhaseShift z` always has unit modulus. -/
@[simp]
theorem norm_optimalPhaseShift (z : ℂ) : ‖optimalPhaseShift z‖ = 1 := by
  by_cases hz : z = 0
  · simp [optimalPhaseShift, hz]
  · rw [optimalPhaseShift_of_ne_zero hz, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- The optimal phase shift `optimalPhaseShift z` always belongs to the phase-shift set
$\mathcal{P}$. -/
theorem optimalPhaseShift_mem_unitModulusSet (z : ℂ) :
    optimalPhaseShift z ∈ unitModulusSet :=
  (mem_unitModulusSet_iff_norm_eq_one _).mpr (norm_optimalPhaseShift z)

/-- **Cauchy-Schwarz upper bound on the unit circle**: for any $z \in \mathbb{C}$ and unit-modulus
$p \in \mathbb{C}$ ($\lVert p \rVert = 1$), $\Re(\overline{z}\, p) \le \lVert z \rVert$. -/
theorem re_conj_mul_le_norm (z : ℂ) {p : ℂ} (hp : ‖p‖ = 1) :
    RCLike.re (star z * p) ≤ ‖z‖ := by
  calc RCLike.re (star z * p)
      ≤ ‖star z * p‖ := Complex.re_le_norm (star z * p)
    _ = ‖z‖ := by rw [norm_mul, norm_star, hp, mul_one]

/-- Evaluating $\Re(\overline{z}\, p)$ at $p = \mathrm{optimalPhaseShift}(z)$ achieves the maximum
value $\lVert z \rVert$. -/
theorem re_conj_mul_optimalPhaseShift (z : ℂ) :
    RCLike.re (star z * optimalPhaseShift z) = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      change (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [optimalPhaseShift_of_ne_zero hz, mul_div_assoc', hzz, ← Complex.ofReal_div]
    change ((‖z‖ ^ 2 / ‖z‖ : ℝ) : ℂ).re = ‖z‖
    rw [Complex.ofReal_re, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]

/-- For any unit-modulus $p$ ($\lVert p \rVert = 1$),
$\Re(\overline{z}\, p) \le \Re(\overline{z}\, \mathrm{optimalPhaseShift}(z))$. -/
theorem re_conj_mul_le_optimalPhaseShift (z : ℂ) {p : ℂ} (hp : ‖p‖ = 1) :
    RCLike.re (star z * p) ≤ RCLike.re (star z * optimalPhaseShift z) := by
  rw [re_conj_mul_optimalPhaseShift]
  exact re_conj_mul_le_norm z hp

/-- **Uniqueness of the unit-modulus maximizer**: for $z \ne 0$ and $\lVert p \rVert = 1$,
$\Re(\overline{z}\, p) = \lVert z \rVert$ holds if and only if
$p = \mathrm{optimalPhaseShift}(z) = \frac{z}{\lvert z \rvert}$. -/
theorem re_conj_mul_eq_norm_iff {z p : ℂ} (hz : z ≠ 0) (hp : ‖p‖ = 1) :
    RCLike.re (star z * p) = ‖z‖ ↔ p = optimalPhaseShift z := by
  constructor
  · intro hre
    have h_eq : ∀ q : ℂ, ‖q‖ = 1 → RCLike.re (star z * q) = ‖z‖ →
        star z * q = (‖z‖ : ℂ) := by
      intro q hq hreq
      have hnorm_w : ‖star z * q‖ = ‖z‖ := by
        rw [norm_mul, norm_star, hq, mul_one]
      have hsq : (star z * q).re * (star z * q).re + (star z * q).im * (star z * q).im =
          ‖z‖ ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_w]
      have hreq' : (star z * q).re = ‖z‖ := hreq
      rw [hreq', ← sq] at hsq
      have him_sq : (star z * q).im * (star z * q).im = 0 := by linarith
      have him : (star z * q).im = 0 := mul_self_eq_zero.mp him_sq
      exact Complex.ext hreq him
    have h1 := h_eq p hp hre
    have h2 := h_eq (optimalPhaseShift z) (norm_optimalPhaseShift z)
      (re_conj_mul_optimalPhaseShift z)
    exact mul_left_cancel₀ (star_ne_zero.mpr hz) (h1.trans h2.symm)
  · rintro rfl
    exact re_conj_mul_optimalPhaseShift z

/-- **Coordinate optimality of $p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$ for Problem
(23)**: for any matrix $\mathbf{P}$, indices $(i, j)$, and unit-modulus candidate $p \in
\mathcal{P}$, updating $(i, j)$ to `optimalPhaseShift (analogCoordCoeff W_FD P W i j)` minimizes
`analogTraceObjective`. -/
theorem analogTraceObjective_updateEntry_optimalPhaseShift_le
    {m mR k : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) {p : ℂ} (hp : p ∈ unitModulusSet) :
    analogTraceObjective W_FD
      (updateEntry P i j (optimalPhaseShift (analogCoordCoeff W_FD P W i j))) W ≤
      analogTraceObjective W_FD (updateEntry P i j p) W := by
  have hp_norm : ‖p‖ = 1 := (mem_unitModulusSet_iff_norm_eq_one p).mp hp
  have hopt_norm : ‖optimalPhaseShift (analogCoordCoeff W_FD P W i j)‖ = 1 :=
    norm_optimalPhaseShift _
  rw [analogTraceObjective_updateEntry_eq W_FD P W i j
      (optimalPhaseShift (analogCoordCoeff W_FD P W i j)),
    analogTraceObjective_updateEntry_eq W_FD P W i j p, hp_norm, hopt_norm]
  linarith [re_conj_mul_le_optimalPhaseShift (analogCoordCoeff W_FD P W i j) hp_norm]

/-- **Coordinate optimality of $p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert}$ for Problem
(21)**: for any matrix $\mathbf{P}$, indices $(i, j)$, and unit-modulus candidate $p \in
\mathcal{P}$, updating $(i, j)$ to `optimalPhaseShift (analogCoordCoeff W_FD P W i j)` minimizes
the Frobenius approximation error `hybridApproxError`. -/
theorem hybridApproxError_updateEntry_optimalPhaseShift_le
    {m mR k : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (i : m) (j : mR) {p : ℂ} (hp : p ∈ unitModulusSet) :
    hybridApproxError W_FD
      (updateEntry P i j (optimalPhaseShift (analogCoordCoeff W_FD P W i j))) W ≤
      hybridApproxError W_FD (updateEntry P i j p) W := by
  rw [hybridApproxError_eq_add_analogTraceObjective,
    hybridApproxError_eq_add_analogTraceObjective]
  linarith [analogTraceObjective_updateEntry_optimalPhaseShift_le W_FD P W i j hp]

/-- **Stage-II BCD single-entry descent**: for any unit-modulus analog precoder $\mathbf{P}$ and
indices $(i, j)$, updating $P_{i,j} \mapsto p_{i,j}^* =
\mathrm{optimalPhaseShift}(z_{i,j})$ monotonically decreases `hybridApproxError` while preserving
`IsUnitModulusMatrix`. -/
theorem hybridApproxError_coordUpdate_le
    {m mR k : Type*} [Fintype m] [DecidableEq m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) {P : Matrix m mR ℂ} (hP : IsUnitModulusMatrix P)
    (W : Matrix mR k ℂ) (i : m) (j : mR) :
    hybridApproxError W_FD
      (updateEntry P i j (optimalPhaseShift (analogCoordCoeff W_FD P W i j))) W ≤
      hybridApproxError W_FD P W := by
  have hself : updateEntry P i j (P i j) = P := by
    ext r a
    by_cases hr : r = i
    · subst hr
      by_cases ha : a = j
      · subst ha; simp
      · simp [ha]
    · simp [hr]
  simpa only [hself] using
    hybridApproxError_updateEntry_optimalPhaseShift_le W_FD P W i j (hP i j)

end AnalogPhaseShifter

/-! ### 3. Stage-II AO Monotonic Convergence, Source Discrepancy Counterexamples, and Non-Vacuity -/

section AOConvergenceAndErrata

/-- **Stage-II AO full-iteration monotonic descent**: in each iteration of the Stage-II alternating
optimization loop of Algorithm 1, updating the digital baseband precoder $\mathbf{W}^{m+1} =
(\mathbf{P}^m{}^H\mathbf{P}^m)^{-1}\mathbf{P}^m{}^H\mathbf{W}_{\mathrm{FD}}$ via Eq. (22) followed
by any analog precoder update $\mathbf{P}^{m+1}$ with non-increasing Frobenius error (such as a
sweep of coordinate updates via Eq. (25)) satisfies
$0 \le D_{\mathrm{E}}(\mathbf{P}^{m+1}, \mathbf{W}^{m+1}) \le
D_{\mathrm{E}}(\mathbf{P}^m, \mathbf{W}^{m+1}) \le D_{\mathrm{E}}(\mathbf{P}^m, \mathbf{W}^m)$. -/
theorem ao_iteration_hybridApproxError_le
    {m mR k : Type*} [Fintype m] [Fintype mR] [DecidableEq mR] [Fintype k]
    (W_FD : Matrix m k ℂ) {P P' : Matrix m mR ℂ} (hP : IsUnit (Pᴴ * P).det)
    (W : Matrix mR k ℂ)
    (hP_step : hybridApproxError W_FD P' (optimalDigitalPrecoder P W_FD) ≤
      hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD)) :
    hybridApproxError W_FD P' (optimalDigitalPrecoder P W_FD) ≤
      hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD) ∧
    hybridApproxError W_FD P (optimalDigitalPrecoder P W_FD) ≤
      hybridApproxError W_FD P W :=
  ⟨hP_step, hybridApproxError_optimalDigitalPrecoder_le hP W_FD W⟩

/-- **Stage-II AO objective sequence convergence**: for any sequence of AO iterates
$\{(\mathbf{P}^n, \mathbf{W}^n)\}_{n \in \mathbb{N}}$ whose Frobenius approximation error is
non-increasing ($D_{\mathrm{E}}(\mathbf{P}^{n+1}, \mathbf{W}^{n+1}) \le
D_{\mathrm{E}}(\mathbf{P}^n, \mathbf{W}^n)$ for all $n$), the error sequence converges to its
nonnegative infimum $\inf_n D_{\mathrm{E}}(\mathbf{P}^n, \mathbf{W}^n) \ge 0$. -/
theorem ao_sequence_tendsto
    {m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (W_FD : Matrix m k ℂ) (P_seq : ℕ → Matrix m mR ℂ) (W_seq : ℕ → Matrix mR k ℂ)
    (h_step : ∀ n, hybridApproxError W_FD (P_seq (n + 1)) (W_seq (n + 1)) ≤
      hybridApproxError W_FD (P_seq n) (W_seq n)) :
    Filter.Tendsto (fun n ↦ hybridApproxError W_FD (P_seq n) (W_seq n))
      Filter.atTop (nhds (⨅ n, hybridApproxError W_FD (P_seq n) (W_seq n))) := by
  have hant : Antitone (fun n ↦ hybridApproxError W_FD (P_seq n) (W_seq n)) :=
    antitone_nat_of_succ_le h_step
  have hbdd : BddBelow (Set.range fun n ↦ hybridApproxError W_FD (P_seq n) (W_seq n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hybridApproxError_nonneg W_FD (P_seq n) (W_seq n)⟩
  exact tendsto_atTop_ciInf hant hbdd

/-- **Counterexample to the unconjugated product printed in Eq. (24a)**: for $z_{i,j} = \jmath \ne
0$, Eq. (25) gives $p_{i,j}^* = \frac{z_{i,j}}{\lvert z_{i,j} \rvert} = \jmath \in \mathcal{P}$,
for which the unconjugated objective $\Re(z_{i,j} p_{i,j}^*)$ printed in Eq. (24a) equals $-1$,
strictly smaller than $\Re(z_{i,j} p) = +1$ at $p = -\jmath \in \mathcal{P}$ (whereas $p_{i,j}^*$
maximizes the conjugated objective $\Re(\overline{z_{i,j}}\, p_{i,j}) = +1$). -/
theorem errata_eq24a_printed_unconjugated_not_maximized_by_eq25 :
    ∃ z p : ℂ, z ≠ 0 ∧ p ∈ unitModulusSet ∧
      RCLike.re (z * optimalPhaseShift z) < RCLike.re (z * p) ∧
      RCLike.re (star z * p) < RCLike.re (star z * optimalPhaseShift z) := by
  refine ⟨Complex.I, -Complex.I, Complex.I_ne_zero, ?_, ?_, ?_⟩
  · rw [mem_unitModulusSet_iff_norm_eq_one, norm_neg, Complex.norm_I]
  · have hopt : optimalPhaseShift Complex.I = Complex.I := by
      rw [optimalPhaseShift_of_ne_zero Complex.I_ne_zero, Complex.norm_I,
        Complex.ofReal_one, div_one]
    rw [hopt]
    simp
  · have hopt : optimalPhaseShift Complex.I = Complex.I := by
      rw [optimalPhaseShift_of_ne_zero Complex.I_ne_zero, Complex.norm_I,
        Complex.ofReal_one, div_one]
    rw [hopt]
    simp

/-- **Counterexample to the misprinted $\mathbf{Y}_{[j,j]}$ index on line 343**: on a system with
$M = 2, M_{\mathrm{R}} = 2, K = 1$, $\mathbf{W}_{\mathrm{FD}} = [1, -1]^T$,
$\mathbf{P} = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix} \in \mathcal{P}^{2 \times 2}$, and
$\mathbf{W} = [1, 0]^T$, updating entry $(i, j) = (1, 0)$ using the misprinted coefficient
$z_{1,0}^{\text{printed}} = \mathbf{Y}_{[0,0]} - (\mathbf{\tilde{X}}_{[1,0]} -
p_{1,0}\mathbf{X}_{[0,0]}) = 1$ yields $p_{1,0}^{\text{printed}} = 1$ with Frobenius error $4$,
strictly larger than the repaired update using $z_{1,0} = \mathbf{Y}_{[1,0]} -
(\mathbf{\tilde{X}}_{[1,0]} - p_{1,0}\mathbf{X}_{[0,0]}) = -1$, which yields $p_{1,0}^* = -1$ with
Frobenius error $0$. -/
theorem errata_line343_printed_Y_index_not_minimizer :
    ∃ (W_FD : Matrix (Fin 2) (Fin 1) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
      (W : Matrix (Fin 2) (Fin 1) ℂ),
      IsUnitModulusMatrix P ∧
      let i : Fin 2 := 1
      let j : Fin 2 := 0
      let z_printed : ℂ :=
        analogAuxY W_FD W j j - (analogAuxTildeX P W i j - P i j * analogAuxX W j j)
      let z_repaired : ℂ := analogCoordCoeff W_FD P W i j
      hybridApproxError W_FD (updateEntry P i j (optimalPhaseShift z_repaired)) W <
        hybridApproxError W_FD (updateEntry P i j (optimalPhaseShift z_printed)) W := by
  let W_FD : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![-1]]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  refine ⟨W_FD, P, W, ?_, ?_⟩
  · rw [isUnitModulusMatrix_iff_norm_eq_one]
    intro r a
    fin_cases r <;> fin_cases a <;> simp [P]
  · dsimp [analogCoordCoeff, analogAuxY, analogAuxTildeX, analogAuxX]
    have hY00 : (W_FD * Wᴴ) 0 0 = 1 := by
      simp [W_FD, W, Matrix.mul_apply]
    have hY10 : (W_FD * Wᴴ) 1 0 = -1 := by
      simp [W_FD, W, Matrix.mul_apply]
    have hX : (P * (W * Wᴴ)) 1 0 - P 1 0 * (W * Wᴴ) 0 0 = 0 := by
      simp [P, W, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    rw [hY00, hY10, hX, sub_zero, sub_zero]
    have hopt1 : optimalPhaseShift 1 = 1 := by
      rw [optimalPhaseShift_of_ne_zero one_ne_zero, norm_one, Complex.ofReal_one, div_one]
    have hopt_neg1 : optimalPhaseShift (-1) = -1 := by
      rw [optimalPhaseShift_of_ne_zero (neg_ne_zero.mpr one_ne_zero), norm_neg, norm_one,
        Complex.ofReal_one, div_one]
    rw [hopt1, hopt_neg1]
    have herr0 : hybridApproxError W_FD (updateEntry P 1 0 (-1)) W = 0 := by
      rw [hybridApproxError_eq_zero_iff]
      ext r a
      fin_cases r <;> fin_cases a <;>
        simp [W_FD, P, W, updateEntry, Matrix.mul_apply, Fin.sum_univ_two]
    have herr_pos : 0 < hybridApproxError W_FD (updateEntry P 1 0 1) W := by
      refine lt_of_le_of_ne (hybridApproxError_nonneg _ _ _) fun h0 ↦ ?_
      have heq := (hybridApproxError_eq_zero_iff W_FD (updateEntry P 1 0 1) W).mp h0.symm
      have h10 := congrFun (congrFun heq 1) 0
      simp [W_FD, P, W, updateEntry, Matrix.mul_apply, Fin.sum_univ_two] at h10
      norm_num at h10
    linarith

/-- **Joint intended-domain non-vacuity witness**: a concrete near-field MIMO secure transmission
system with $M = 2$ BS antennas, $M_{\mathrm{R}} = 1$ RF chain, $M_{\mathrm{U}} = 1$ legitimate
user antenna, $M_{\mathrm{E}} = 1$ eavesdropper antenna, and $K = 1$ data stream satisfying all
standing physical and optimization hypotheses simultaneously:
1. Positive Rayleigh distance $d_{\mathrm{R}} > 0$;
2. Unit-modulus analog precoder $\mathbf{P} \in \mathcal{P}^{2 \times 1}$ with invertible Gram
   matrix $\mathbf{P}^H\mathbf{P} \succ \mathbf{0}$;
3. Feasible hybrid beamformer $(\mathbf{P}, \mathbf{W}) \in
   \mathrm{HybridFeasibleSet}(P_{\max})$ and Stage-I beamformer
   $\mathbf{W}_{\mathrm{FD}} = \mathbf{P}\mathbf{W} \in
   \mathrm{FullyDigitalFeasibleSet}(P_{\max})$ with zero Stage-II projection loss;
4. Strictly positive secrecy capacity $C_{\mathrm{s}}(\mathbf{P}\mathbf{W}) > 0$;
5. Positive-definite WMMSE weight matrices $\mathbf{V}_{\mathrm{U}}^*, \mathbf{V}_{\mathrm{E}}^*
   \succ \mathbf{0}$ and regularized Lagrangian matrix $\mathbf{\Phi}(\mu) \succ \mathbf{0}$. -/
theorem nearField_twoStage_pls_nonvacuity :
    ∃ (D₁ D₂ lam σ P_max μ : ℝ)
      (H_BU H_BE : Matrix (Fin 1) (Fin 2) ℂ)
      (P : Matrix (Fin 2) (Fin 1) ℂ)
      (W : Matrix (Fin 1) (Fin 1) ℂ),
      0 < rayleighDistance D₁ D₂ lam ∧
      0 < σ ∧ 0 < P_max ∧ 0 < μ ∧
      IsUnitModulusMatrix P ∧
      IsUnit (Pᴴ * P).det ∧
      (P, W) ∈ HybridFeasibleSet P_max ∧
      P * W ∈ FullyDigitalFeasibleSet P_max ∧
      hybridApproxError (P * W) P (optimalDigitalPrecoder P (P * W)) = 0 ∧
      0 < secrecyCapacityHybrid σ H_BU H_BE P W ∧
      (optimalWeightU (normalizedChannel σ H_BU)
        (optimalReceiverFilter (normalizedChannel σ H_BU) (P * W)) (P * W)).PosDef ∧
      (optimalWeightE (normalizedChannel σ H_BE) (P * W)).PosDef ∧
      (lagrangianQuadMatrix (normalizedChannel σ H_BU) (normalizedChannel σ H_BE)
        (optimalReceiverFilter (normalizedChannel σ H_BU) (P * W))
        (optimalWeightU (normalizedChannel σ H_BU)
          (optimalReceiverFilter (normalizedChannel σ H_BU) (P * W)) (P * W))
        (optimalWeightE (normalizedChannel σ H_BE) (P * W)) μ).PosDef := by
  let H_BU : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
  let H_BE : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, -1]]
  let P : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let W : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hUnitP : IsUnitModulusMatrix P := by
    rw [isUnitModulusMatrix_iff_norm_eq_one]
    intro r a; fin_cases r <;> fin_cases a <;> simp [P]
  have hPhP : Pᴴ * P = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hDetP : IsUnit (Pᴴ * P).det := by
    rw [hPhP]
    simp [isUnit_iff_ne_zero]
  have hFrob : frobeniusNormSq (P * W) ≤ 2 := by
    rw [frobeniusNormSq_eq_sum_norm_sq]
    simp [P, W, Fin.sum_univ_two]
    norm_num
  refine ⟨1, 1, 1, 1, 2, 1, H_BU, H_BE, P, W,
    rayleighDistance_pos (by norm_num) zero_lt_one,
    zero_lt_one, zero_lt_two, zero_lt_one,
    hUnitP, hDetP, ⟨hFrob, hUnitP⟩, hFrob, ?_, ?_,
    posDef_optimalWeightU _ _ _,
    posDef_optimalWeightE _ _,
    posDef_lagrangianQuadMatrix
      (posDef_optimalWeightU _ _ _).posSemidef
      (posDef_optimalWeightE _ _).posSemidef zero_lt_one _ _ _⟩
  · have hle := hybridApproxError_optimalDigitalPrecoder_le hDetP (P * W) W
    have h0 : hybridApproxError (P * W) P W = 0 :=
      (hybridApproxError_eq_zero_iff (P * W) P W).mpr rfl
    linarith [hybridApproxError_nonneg (P * W) P (optimalDigitalPrecoder P (P * W))]
  · rw [secrecyCapacityHybrid_def, secrecyCapacity_def, lt_max_iff]
    left
    rw [secrecyRate_def]
    have hCE : mutualInformation 1 H_BE (P * W) = 0 := by
      rw [mutualInformation_def]
      have hBE0 : H_BE * (P * W) = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [H_BE, P, W, Matrix.mul_apply, Fin.sum_univ_two]
      have hprod0 : H_BE * (P * W) * (P * W)ᴴ * H_BEᴴ = 0 := by
        rw [hBE0, Matrix.zero_mul, Matrix.zero_mul]
      rw [hprod0, smul_zero, add_zero, det_one, RCLike.one_re, Real.logb_one]
    have hCU : 0 < mutualInformation 1 H_BU (P * W) := by
      rw [mutualInformation_def]
      have hBU2 : H_BU * (P * W) = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j
        simp [H_BU, P, W, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      have hBU_prod :
          H_BU * (P * W) * (P * W)ᴴ * H_BUᴴ =
            (H_BU * (P * W)) * (H_BU * (P * W))ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      have hBU_det :
          RCLike.re (1 + ((1⁻¹ : ℝ) : ℂ) ^ 2 • (H_BU * (P * W) * (P * W)ᴴ * H_BUᴴ)).det = 5 := by
        rw [hBU_prod, hBU2]
        have hmat :
            (1 + ((1⁻¹ : ℝ) : ℂ) ^ 2 •
              (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
                ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ)) =
              (5 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j; fin_cases i; fin_cases j
          simp
          norm_num
        rw [hmat]
        simp
      rw [hBU_det]
      exact Real.logb_pos one_lt_two (by norm_num)
    linarith

end AOConvergenceAndErrata

end Papers.arxiv_2302_04189
