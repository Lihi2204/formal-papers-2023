/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.PetrovGalerkin

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Moment Closures, Multilevel ROM Coupling, and Offline–Online Algorithms

This module formalizes under standard Lean axioms Section 8 and the zeroth
moment snapshot construction from Section 6 (lines 1058–1084) of Coale
and Anistratov (`arXiv:2308.15375v1`):

1. **Zeroth-Moment Snapshot Matrix & Discrete Closure Operators**: snapshot matrix
   `phiSnapshotMatrix` ($\mathbf{\Phi} = [\boldsymbol{\phi}_h^1 \dots \boldsymbol{\phi}_h^N]$),
   discrete Eddington tensor operator `discreteEddingtonOp` ($\mathcal{H}_h$), discrete boundary
   factor operator `discreteBoundaryFactorOp` ($\mathcal{B}_h$), discrete incoming flux
   `discreteInflowFluxOp`, FV grid extractors (`fvEddingtonGridOfCorner`, `fvInflowGridOfCorner`,
   `fvBoundaryGridOfModes`, `fvBoundaryGridOfPod`, `fvBoundaryGridOfHo`), symmetry, positive
   semidefiniteness, unit trace, and unit-interval bounds.
2. **POD Closure Expansions & Note 3 Disproof**: offline closure modes `podEddingtonMode`
   ($\boldsymbol{\mathfrak{h}}_\ell = \mathcal{H}_h \boldsymbol{u}_\ell$) and
   `podBoundaryMode` ($\boldsymbol{b}_\ell = \mathcal{B}_h \boldsymbol{u}_\ell$), repaired rank-$k$
   expansions `podEddingtonExpansion` and `podBoundaryExpansion`, exact linearity
   `discreteEddingtonOp_podExpansion` and `discreteBoundaryFactorOp_podExpansion`, weighted
   $\mathbf{W}$-norm Lipschitz error bounds, and `erratum3_constCoeff_podClosure_ne_exactMoment`
   disproving the constant-index coefficient $\lambda_k^n$ printed in Eq. (98) and
   Eq. (99).
3. **Discrete Multilevel Operator Equations & Coupled ROM System**: operator-form predicates
   `SatisfiesDiscreteMultigroupLOQDOp`, `SatisfiesDiscreteGreyLOQDOp`, and
   `SatisfiesDiscreteGreyMEBOp`, two-way equivalences with 2D FV LOQD (`CornerBalance`), discrete
   cellwise total energy conservation, and
   coupled time-step systems `SatisfiesLowOrderFVStep`, `SatisfiesROMTimeStep`, and
   `SatisfiesFOMTimeStep` with edge-resolved inflows `(I_inPlus, I_inMinus)` linking
   temperature-dependent opacities, Planckians, POD/FOM closures, and Stage-2 grey moments.
4. **Offline–Online Algorithms 1–3 & Exact Reproduction**: `OfflineRomData` (with full
   `G * (X + X_f)` zeroth-moment matrix `Φ` and outer `+`/`-` boundary modes `bndModesPlus`,
   `bndModesMinus`) and `computeOfflineRom`, coupled outer state
   transition `IsROMOuterStep` and NBTE solve `romNBTEUpdate`,
   single-iteration (`s_max = 1`) and fixed-point characterizations, and FOM–ROM exactness +
   uniqueness on `range(U_k)` (a non-degenerate `G = 2`, `M = 4`, `0 < k ≤ 2` coupled SCB+FV ROM
   witness is verified in `Papers.arxiv_2308_15375.ROMWitness`).

## Main declarations

- Snapshot & discrete closures: `Papers.arxiv_2308_15375.phiSnapshotMatrix`,
  `Papers.arxiv_2308_15375.discreteEddingtonOp`,
  `Papers.arxiv_2308_15375.discreteBoundaryFactorOp`,
  `Papers.arxiv_2308_15375.discreteInflowFluxOp`,
  `Papers.arxiv_2308_15375.fvEddingtonGridOfCorner`,
  `Papers.arxiv_2308_15375.fvInflowGridOfCorner`,
  `Papers.arxiv_2308_15375.isSymm_discreteEddingtonOp`,
  `Papers.arxiv_2308_15375.posSemidef_discreteEddingtonOp`,
  `Papers.arxiv_2308_15375.trace_discreteEddingtonOp_eq_one`,
  `Papers.arxiv_2308_15375.discreteBoundaryFactorOp_nonneg_and_le_one`.
- POD closure expansions & Note 3: `Papers.arxiv_2308_15375.podModeVec`,
  `Papers.arxiv_2308_15375.podEddingtonMode`, `Papers.arxiv_2308_15375.podBoundaryMode`,
  `Papers.arxiv_2308_15375.podEddingtonExpansion`,
  `Papers.arxiv_2308_15375.podBoundaryExpansion`,
  `Papers.arxiv_2308_15375.fvBoundaryGridOfModes`,
  `Papers.arxiv_2308_15375.fvBoundaryGridOfPod`, `Papers.arxiv_2308_15375.fvBoundaryGridOfHo`,
  `Papers.arxiv_2308_15375.discreteEddingtonOp_podExpansion`,
  `Papers.arxiv_2308_15375.discreteBoundaryFactorOp_podExpansion`,
  `Papers.arxiv_2308_15375.abs_discreteBoundaryFactorOp_sub_le_qNorm`,
  `Papers.arxiv_2308_15375.abs_discreteEddingtonOp_sub_le_qNorm`,
  `Papers.arxiv_2308_15375.erratum3_constCoeff_podClosure_ne_exactMoment`.
- Multilevel ROM equations & Algorithms 1–3:
  `Papers.arxiv_2308_15375.SatisfiesDiscreteMultigroupLOQDOp`,
  `Papers.arxiv_2308_15375.SatisfiesDiscreteGreyLOQDOp`,
  `Papers.arxiv_2308_15375.SatisfiesDiscreteGreyMEBOp`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupFVLOQD_iff_operator_form`,
  `Papers.arxiv_2308_15375.satisfiesGreyFVLOQD_iff_operator_form`,
  `Papers.arxiv_2308_15375.discrete_fv_total_energy_conservation`,
  `Papers.arxiv_2308_15375.SatisfiesLowOrderFVStep`,
  `Papers.arxiv_2308_15375.SatisfiesROMTimeStep`,
  `Papers.arxiv_2308_15375.SatisfiesFOMTimeStep`, `Papers.arxiv_2308_15375.OfflineRomData`,
  `Papers.arxiv_2308_15375.computeOfflineRom`, `Papers.arxiv_2308_15375.ROMOuterState`,
  `Papers.arxiv_2308_15375.romNBTEUpdate`, `Papers.arxiv_2308_15375.IsROMOuterStep`,
  `Papers.arxiv_2308_15375.satisfiesROMTimeStep_iff_fixedPoint_isROMOuterStep`,
  `Papers.arxiv_2308_15375.rom_reproduces_fom_of_mem_podRange`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 6 (lines 1058–1084): `phiSnapshotMatrix`,
    `discreteQuadSumOp` integration with Section 8.
  - Section 8 (lines 1167–1383): Eq. (97)–Eq. (104), and
    Algorithm 3.

## Source notes

- Section 8 (Eq. (98) and Eq. (99), lines 1187 and 1190): the printed expansions
  use fixed coefficient $\lambda_k^n$ instead of the summation index $\lambda_\ell^n$.
  `erratum3_constCoeff_podClosure_ne_exactMoment` constructs an explicit normalized `G = 1, M = 4,
  k = 2` counterexample on a `W`-orthonormal basis, while `discreteEddingtonOp_podExpansion` and
  `discreteBoundaryFactorOp_podExpansion` prove exact consistency of the repaired $\lambda_\ell^n$
  expansions.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

/-! ### 1. Zeroth-Moment Snapshots and Discrete Angular Closure Operators -/

section DiscreteMomentOperators

variable {G M X C N : ℕ}

/-- Data matrix `\Phi \in \mathbb{R}^{p \times N}` of multigroup zeroth-moment snapshots across `N`
time steps (Section 6, line 1079). -/
@[expose] def phiSnapshotMatrix {p : ℕ} (φ_hist : Fin N → Fin p → ℝ) : Matrix (Fin p) (Fin N) ℝ :=
  Matrix.of fun r n ↦ φ_hist n r

theorem phiSnapshotMatrix_def {p : ℕ} (φ_hist : Fin N → Fin p → ℝ) :
    phiSnapshotMatrix φ_hist = Matrix.of fun r n ↦ φ_hist n r := by rfl

@[simp, grind =]
theorem phiSnapshotMatrix_apply {p : ℕ} (φ_hist : Fin N → Fin p → ℝ) (r : Fin p) (n : Fin N) :
    phiSnapshotMatrix φ_hist r n = φ_hist n r := by rfl

/-- Discrete Eddington tensor moment operator `\mathcal{H}_h` (Eq. (98), line 1200):
component `(g, i, \alpha, \mu, \nu)` is
`\sum_{m=1}^M w_m \Omega_{m,\mu} \Omega_{m,\nu} u_{g,m,i,\alpha}`. -/
def discreteEddingtonOp (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν ↦ ∑ m : Fin M, w m * (Ω m).ofLp μ * (Ω m).ofLp ν * u (g, m, i, α)

theorem discreteEddingtonOp_def (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp w Ω u g i α =
      Matrix.of fun μ ν ↦ ∑ m : Fin M, w m * (Ω m).ofLp μ * (Ω m).ofLp ν * u (g, m, i, α) :=
  by rfl

@[simp, grind =]
theorem discreteEddingtonOp_apply (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C)
    (μ ν : Fin 3) :
    discreteEddingtonOp w Ω u g i α μ ν =
      ∑ m : Fin M, w m * (Ω m).ofLp μ * (Ω m).ofLp ν * u (g, m, i, α) := by rfl

/-- Discrete boundary-factor moment operator `\mathcal{B}_h` (Eq. (99), line 1201):
component `(g, i, \alpha)` equals
`\sum_{m=1}^M w_m |n_{\Gamma,i,\alpha} \cdot \Omega_m| u_{g,m,i,\alpha}`. -/
def discreteBoundaryFactorOp (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) : ℝ :=
  ∑ m : Fin M, w m * |⟪nΓ i α, Ω m⟫_ℝ| * u (g, m, i, α)

theorem discreteBoundaryFactorOp_def (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp w Ω nΓ u g i α =
      ∑ m : Fin M, w m * |⟪nΓ i α, Ω m⟫_ℝ| * u (g, m, i, α) := by rfl

@[simp, grind =] theorem discreteBoundaryFactorOp_zero (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp (G := G) (X := X) (C := C) w Ω nΓ 0 g i α = 0 := by
  simp [discreteBoundaryFactorOp_def]

@[simp, grind =] theorem discreteEddingtonOp_zero (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp (G := G) (X := X) (C := C) w Ω 0 g i α = 0 := by
  ext μ ν; simp [discreteEddingtonOp_apply]

/-- Additivity of `discreteEddingtonOp`. -/
theorem discreteEddingtonOp_add (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp w Ω (u + v) g i α =
      discreteEddingtonOp w Ω u g i α + discreteEddingtonOp w Ω v g i α := by
  ext μ ν; simp only [discreteEddingtonOp_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Homogeneity of `discreteEddingtonOp`. -/
theorem discreteEddingtonOp_smul (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (a : ℝ) (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp w Ω (a • u) g i α = a • discreteEddingtonOp w Ω u g i α := by
  ext μ ν; simp only [discreteEddingtonOp_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Finite superposition law for `discreteEddingtonOp`. -/
theorem discreteEddingtonOp_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u : ι → (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp w Ω (∑ l ∈ s, c l • u l) g i α =
      ∑ l ∈ s, c l • discreteEddingtonOp w Ω (u l) g i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, discreteEddingtonOp_add, discreteEddingtonOp_smul, ih]

/-- Additivity of `discreteBoundaryFactorOp`. -/
theorem discreteBoundaryFactorOp_add (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (u v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp w Ω nΓ (u + v) g i α =
      discreteBoundaryFactorOp w Ω nΓ u g i α + discreteBoundaryFactorOp w Ω nΓ v g i α := by
  simp only [discreteBoundaryFactorOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of `discreteBoundaryFactorOp`. -/
theorem discreteBoundaryFactorOp_smul (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp w Ω nΓ (a • u) g i α =
      a * discreteBoundaryFactorOp w Ω nΓ u g i α := by
  simp only [discreteBoundaryFactorOp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Finite superposition law for `discreteBoundaryFactorOp`. -/
theorem discreteBoundaryFactorOp_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (u : ι → (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp w Ω nΓ (∑ l ∈ s, c l • u l) g i α =
      ∑ l ∈ s, c l * discreteBoundaryFactorOp w Ω nΓ (u l) g i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, discreteBoundaryFactorOp_add, discreteBoundaryFactorOp_smul, ih]

/-- Symmetry of `discreteEddingtonOp w Ω u g i α`. -/
theorem isSymm_discreteEddingtonOp (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    (discreteEddingtonOp w Ω u g i α).IsSymm := by
  ext μ ν; simp only [Matrix.transpose_apply, discreteEddingtonOp_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Positive semidefiniteness of `discreteEddingtonOp w Ω u g i α` when `0 ≤ w m` and `0 ≤ u`. -/
theorem posSemidef_discreteEddingtonOp {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) {g : Fin G} {i : Fin X} {α : Fin C}
    {u : (Fin G × Fin M × Fin X × Fin C) → ℝ} (hu : ∀ m, 0 ≤ u (g, m, i, α)) :
    (discreteEddingtonOp w Ω u g i α).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_discreteEddingtonOp w Ω u g i α
  · simp only [Finsupp.sum, star_trivial, discreteEddingtonOp_apply]
    have hpull : (∑ μ ∈ x.support, ∑ ν ∈ x.support, x μ *
        (∑ m : Fin M, w m * (Ω m).ofLp μ * (Ω m).ofLp ν * u (g, m, i, α)) * x ν) =
        ∑ m : Fin M, (w m * u (g, m, i, α)) * (∑ μ ∈ x.support, x μ * (Ω m).ofLp μ) ^ 2 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      conv_lhs => enter [2, μ]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hpull]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hw m) (hu m))
      (sq_nonneg _)

/-- Trace of `discreteEddingtonOp` equals `discreteQuadSumOp` when `∀ m, ‖Ω m‖ = 1`. -/
theorem trace_discreteEddingtonOp {w : Fin M → ℝ} {Ω : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hΩ : ∀ m, ‖Ω m‖ = 1) (u : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    (discreteEddingtonOp w Ω u g i α).trace = discreteQuadSumOp w u g i α := by
  simp only [Matrix.trace, Matrix.diag_apply, discreteEddingtonOp_apply]
  rw [Finset.sum_comm, discreteQuadSumOp_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsq : ∑ μ : Fin 3, (Ω m).ofLp μ * (Ω m).ofLp μ = 1 := by
    have h1 : ⟪Ω m, Ω m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hΩ m, one_pow]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial] using h1
  calc (∑ μ : Fin 3, w m * (Ω m).ofLp μ * (Ω m).ofLp μ * u (g, m, i, α))
      = w m * (∑ μ : Fin 3, (Ω m).ofLp μ * (Ω m).ofLp μ) * u (g, m, i, α) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
    _ = w m * u (g, m, i, α) := by rw [hsq, mul_one]

/-- Unit trace `tr(ℋ_h u) = 1` when `∀ m, ‖Ω m‖ = 1` and `discreteQuadSumOp w u g i α = 1`. -/
theorem trace_discreteEddingtonOp_eq_one {w : Fin M → ℝ} {Ω : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hΩ : ∀ m, ‖Ω m‖ = 1) {g : Fin G} {i : Fin X} {α : Fin C}
    {u : (Fin G × Fin M × Fin X × Fin C) → ℝ} (hsum : discreteQuadSumOp w u g i α = 1) :
    (discreteEddingtonOp w Ω u g i α).trace = 1 := (trace_discreteEddingtonOp hΩ u g i α).trans hsum

/-- Unit-interval bounds `0 ≤ ℬ_h u ≤ 1` when `0 ≤ w m`, `0 ≤ u`, `‖Ω m‖ = 1`, `‖nΓ i α‖ ≤ 1`,
and `discreteQuadSumOp w u g i α = 1`. -/
theorem discreteBoundaryFactorOp_nonneg_and_le_one {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (hΩ : ∀ m, ‖Ω m‖ = 1)
    {nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3)} {g : Fin G} {i : Fin X} {α : Fin C}
    (hn : ‖nΓ i α‖ ≤ 1) {u : (Fin G × Fin M × Fin X × Fin C) → ℝ}
    (hu : ∀ m, 0 ≤ u (g, m, i, α)) (hsum : discreteQuadSumOp w u g i α = 1) :
    0 ≤ discreteBoundaryFactorOp w Ω nΓ u g i α ∧
      discreteBoundaryFactorOp w Ω nΓ u g i α ≤ 1 := by
  rw [discreteBoundaryFactorOp_def]
  refine ⟨Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hw m) (abs_nonneg _)) (hu m), ?_⟩
  calc ∑ m : Fin M, w m * |⟪nΓ i α, Ω m⟫_ℝ| * u (g, m, i, α)
      ≤ ∑ m : Fin M, w m * 1 * u (g, m, i, α) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hle : |⟪nΓ i α, Ω m⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm (nΓ i α) (Ω m)).trans (by rw [hΩ m, mul_one]; exact hn)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (hw m)) (hu m)
    _ = discreteQuadSumOp w u g i α := by
          rw [discreteQuadSumOp_apply]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = 1 := hsum

/-- Corner-to-FV Eddington grid extractor mapping corner discrete Eddington tensors on a
rectangular `4`-corner cell to `FVEddingtonGrid` coefficients. -/
noncomputable def fvEddingtonGridOfCorner (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (g : Fin G) (i : Fin X) : FVEddingtonGrid where
  fxxCell := (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 0 0
  fyyCell := (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 1 1
  fxxL := (1 / 2 : ℝ) * (f g i 2 0 0 + f g i 3 0 0)
  fxyL := (1 / 2 : ℝ) * (f g i 2 0 1 + f g i 3 0 1)
  fxxR := (1 / 2 : ℝ) * (f g i 0 0 0 + f g i 1 0 0)
  fxyR := (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 1 0 1)
  fyyB := (1 / 2 : ℝ) * (f g i 0 1 1 + f g i 3 1 1)
  fxyB := (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 3 0 1)
  fyyT := (1 / 2 : ℝ) * (f g i 1 1 1 + f g i 2 1 1)
  fxyT := (1 / 2 : ℝ) * (f g i 1 0 1 + f g i 2 0 1)

theorem fvEddingtonGridOfCorner_def (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (g : Fin G) (i : Fin X) :
    fvEddingtonGridOfCorner f g i =
      { fxxCell := (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 0 0
        fyyCell := (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 1 1
        fxxL := (1 / 2 : ℝ) * (f g i 2 0 0 + f g i 3 0 0)
        fxyL := (1 / 2 : ℝ) * (f g i 2 0 1 + f g i 3 0 1)
        fxxR := (1 / 2 : ℝ) * (f g i 0 0 0 + f g i 1 0 0)
        fxyR := (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 1 0 1)
        fyyB := (1 / 2 : ℝ) * (f g i 0 1 1 + f g i 3 1 1)
        fxyB := (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 3 0 1)
        fyyT := (1 / 2 : ℝ) * (f g i 1 1 1 + f g i 2 1 1)
        fxyT := (1 / 2 : ℝ) * (f g i 1 0 1 + f g i 2 0 1) } := by rfl

@[simp, grind =] theorem fvEddingtonGridOfCorner_fxxCell
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxxCell = (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 0 0 := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fyyCell
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fyyCell = (1 / 4 : ℝ) * ∑ α : Fin 4, f g i α 1 1 := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxxL
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxxL = (1 / 2 : ℝ) * (f g i 2 0 0 + f g i 3 0 0) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxyL
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxyL = (1 / 2 : ℝ) * (f g i 2 0 1 + f g i 3 0 1) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxxR
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxxR = (1 / 2 : ℝ) * (f g i 0 0 0 + f g i 1 0 0) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxyR
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxyR = (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 1 0 1) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fyyB
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fyyB = (1 / 2 : ℝ) * (f g i 0 1 1 + f g i 3 1 1) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxyB
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxyB = (1 / 2 : ℝ) * (f g i 0 0 1 + f g i 3 0 1) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fyyT
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fyyT = (1 / 2 : ℝ) * (f g i 1 1 1 + f g i 2 1 1) := by rfl
@[simp, grind =] theorem fvEddingtonGridOfCorner_fxyT
    (f : Fin G → Fin X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin G) (i : Fin X) :
    (fvEddingtonGridOfCorner f g i).fxyT = (1 / 2 : ℝ) * (f g i 1 0 1 + f g i 2 0 1) := by rfl

/-- Canonical 3D Cartesian `x`-direction unit normal `e_x = (1, 0, 0)`. -/
def fvUnitX : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvUnitX`. -/
theorem fvUnitX_def : fvUnitX = EuclideanSpace.single 0 1 := by rfl

/-- Canonical 3D Cartesian `y`-direction unit normal `e_y = (0, 1, 0)`. -/
def fvUnitY : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvUnitY`. -/
theorem fvUnitY_def : fvUnitY = EuclideanSpace.single 1 1 := by rfl

/-- Discrete quadrature incoming half-range boundary flux
`F_{g,i,\alpha}^{\mathrm{in}}(n) = \sum_{\langle n, \Omega_m \rangle < 0}
  w_m \langle n, \Omega_m \rangle I_{g,m,i,\alpha}^{\mathrm{in}}`. -/
def discreteInflowFluxOp (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (n_face : EuclideanSpace ℝ (Fin 3)) (I_in : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) : ℝ :=
  ∑ m : Fin M, if ⟪n_face, Ω m⟫_ℝ < 0 then w m * ⟪n_face, Ω m⟫_ℝ * I_in g m i α else 0

/-- Definitional expansion of `Papers.arxiv_2308_15375.discreteInflowFluxOp`. -/
theorem discreteInflowFluxOp_def (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (n_face : EuclideanSpace ℝ (Fin 3)) (I_in : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteInflowFluxOp w Ω n_face I_in g i α =
      ∑ m : Fin M, if ⟪n_face, Ω m⟫_ℝ < 0 then w m * ⟪n_face, Ω m⟫_ℝ * I_in g m i α else 0 :=
  by rfl

/-- Corner-to-FV incoming boundary flux grid averaged over the two corners forming each face,
separating outer `+` (`{2: L, 0: R, 3: B, 1: T}`) and `-` (`{3: L, 1: R, 0: B, 2: T}`) edges. -/
def fvInflowGridOfCorner (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin 4 → ℝ) (g : Fin G) (i : Fin X) :
    FVInflowGrid where
  inL := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω (-fvUnitX) I_inPlus g i 2 +
    discreteInflowFluxOp w Ω (-fvUnitX) I_inMinus g i 3)
  inR := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω fvUnitX I_inPlus g i 0 +
    discreteInflowFluxOp w Ω fvUnitX I_inMinus g i 1)
  inB := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω (-fvUnitY) I_inMinus g i 0 +
    discreteInflowFluxOp w Ω (-fvUnitY) I_inPlus g i 3)
  inT := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω fvUnitY I_inPlus g i 1 +
    discreteInflowFluxOp w Ω fvUnitY I_inMinus g i 2)

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvInflowGridOfCorner`. -/
theorem fvInflowGridOfCorner_def (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin 4 → ℝ) (g : Fin G) (i : Fin X) :
    fvInflowGridOfCorner w Ω I_inPlus I_inMinus g i =
      { inL := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω (-fvUnitX) I_inPlus g i 2 +
          discreteInflowFluxOp w Ω (-fvUnitX) I_inMinus g i 3)
        inR := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω fvUnitX I_inPlus g i 0 +
          discreteInflowFluxOp w Ω fvUnitX I_inMinus g i 1)
        inB := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω (-fvUnitY) I_inMinus g i 0 +
          discreteInflowFluxOp w Ω (-fvUnitY) I_inPlus g i 3)
        inT := (1 / 2 : ℝ) * (discreteInflowFluxOp w Ω fvUnitY I_inPlus g i 1 +
          discreteInflowFluxOp w Ω fvUnitY I_inMinus g i 2) } := by rfl

end DiscreteMomentOperators

/-! ### 2. POD Closure Modes, Linear Expansions, Error Bounds, and Note 3 -/

section PodClosuresAndErratum3

variable {G M X C k : ℕ}

/-- Column vector `u_\ell` extracted from a phase-space POD basis matrix `U_k`. -/
def podModeVec (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (l : Fin k) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ := fun p ↦ U_k p l

@[simp, grind =]
theorem podModeVec_apply (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ)
    (l : Fin k) (p : Fin G × Fin M × Fin X × Fin C) : podModeVec U_k l p = U_k p l := by rfl

/-- Offline POD Eddington tensor mode `\mathfrak{h}_\ell = \mathcal{H}_h u_\ell`
(Section 8, line 1194). -/
def podEddingtonMode (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (l : Fin k)
    (g : Fin G) (i : Fin X) (α : Fin C) : Matrix (Fin 3) (Fin 3) ℝ :=
  discreteEddingtonOp w Ω (podModeVec U_k l) g i α

/-- Offline POD boundary factor mode `b_\ell = \mathcal{B}_h u_\ell` (Section 8, line 1196). -/
def podBoundaryMode (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (l : Fin k)
    (g : Fin G) (i : Fin X) (α : Fin C) : ℝ :=
  discreteBoundaryFactorOp w Ω nΓ (podModeVec U_k l) g i α

/-- Repaired rank-`k` POD expansion of the discrete Eddington tensor
`\sum_{\ell=1}^k \lambda_\ell^n \mathfrak{h}_\ell` (repairing Eq. (98)). -/
def podEddingtonExpansion (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ l : Fin k, Λ l • podEddingtonMode w Ω U_k l g i α

/-- Repaired rank-`k` POD expansion of the discrete boundary factor
`\sum_{\ell=1}^k \lambda_\ell^n b_\ell` (repairing Eq. (99)). -/
def podBoundaryExpansion (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) : ℝ :=
  ∑ l : Fin k, Λ l * podBoundaryMode w Ω nΓ U_k l g i α

/-- Printed constant-coefficient formula `\sum_{\ell=1}^k \lambda_k^n \mathfrak{h}_\ell` in
Eq. (98) (line 1187 of `arXiv:2308.15375v1`). -/
def paperConstCoeffEddingtonExpansion (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (hk : 0 < k) (g : Fin G) (i : Fin X) (α : Fin C) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ l : Fin k, Λ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ • podEddingtonMode w Ω U_k l g i α

/-- Printed constant-coefficient formula `\sum_{\ell=1}^k \lambda_k^n b_\ell` in
Eq. (99) (line 1190 of `arXiv:2308.15375v1`). -/
def paperConstCoeffBoundaryExpansion (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (hk : 0 < k) (g : Fin G) (i : Fin X) (α : Fin C) : ℝ :=
  ∑ l : Fin k, Λ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ * podBoundaryMode w Ω nΓ U_k l g i α

private lemma mulVec_eq_sum_smul_podModeVec
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ) :
    U_k *ᵥ Λ = ∑ l : Fin k, Λ l • podModeVec U_k l := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    podModeVec_apply, mul_comm]

/-- **Exact algebraic consistency of the repaired POD Eddington expansion**:
`\mathcal{H}_h(\mathbf{U}_k \boldsymbol{\Lambda}^n)` equals
`\sum_{\ell=1}^k \lambda_\ell^n \mathfrak{h}_\ell`. -/
theorem discreteEddingtonOp_podExpansion (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteEddingtonOp w Ω (U_k *ᵥ Λ) g i α = podEddingtonExpansion w Ω U_k Λ g i α := by
  rw [mulVec_eq_sum_smul_podModeVec, discreteEddingtonOp_finset_sum]
  rfl

/-- **Exact algebraic consistency of the repaired POD boundary-factor expansion**:
`\mathcal{B}_h(\mathbf{U}_k \boldsymbol{\Lambda}^n) = \sum_{\ell=1}^k \lambda_\ell^n b_\ell`. -/
theorem discreteBoundaryFactorOp_podExpansion (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteBoundaryFactorOp w Ω nΓ (U_k *ᵥ Λ) g i α =
      podBoundaryExpansion w Ω nΓ U_k Λ g i α := by
  rw [mulVec_eq_sum_smul_podModeVec, discreteBoundaryFactorOp_finset_sum]
  rfl

/-- **Exact closure reproduction on `range(U_k)`**: whenever `Ibar = U_k *ᵥ Λ`, the POD
expansions reproduce the exact discrete Eddington tensor and boundary factor identically. -/
theorem podClosure_exact_of_mem_range (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ)
    {Ibar : (Fin G × Fin M × Fin X × Fin C) → ℝ} {Λ : Fin k → ℝ} (h : Ibar = U_k *ᵥ Λ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    podEddingtonExpansion w Ω U_k Λ g i α = discreteEddingtonOp w Ω Ibar g i α ∧
      podBoundaryExpansion w Ω nΓ U_k Λ g i α = discreteBoundaryFactorOp w Ω nΓ Ibar g i α := by
  subst h
  exact ⟨(discreteEddingtonOp_podExpansion w Ω U_k Λ g i α).symm,
    (discreteBoundaryFactorOp_podExpansion w Ω nΓ U_k Λ g i α).symm⟩

/-- Canonical 3D outer `+`-edge unit normals `(e_x, e_y, -e_x, -e_y)` on rectangular corners. -/
@[expose] def rectNormalPlus3D : Fin X → Fin 4 → EuclideanSpace ℝ (Fin 3)
  | _, 0 => fvUnitX | _, 1 => fvUnitY | _, 2 => -fvUnitX | _, 3 => -fvUnitY

/-- Canonical 3D outer `-`-edge unit normals `(-e_y, e_x, e_y, -e_x)` on rectangular corners. -/
@[expose] def rectNormalMinus3D : Fin X → Fin 4 → EuclideanSpace ℝ (Fin 3)
  | _, 0 => -fvUnitY | _, 1 => fvUnitX | _, 2 => fvUnitY | _, 3 => -fvUnitX

/-- Reconstruct an FV boundary factor grid directly from precomputed `+`/`-` boundary mode tables
(`L = {2+, 3-}`, `R = {0+, 1-}`, `B = {3+, 0-}`, `T = {1+, 2-}`). -/
def fvBoundaryGridOfModes (Λ : Fin k → ℝ) (bPlus bMinus : Fin k → Fin G → Fin X → Fin 4 → ℝ)
    (g : Fin G) (i : Fin X) : FVBoundaryGrid where
  βL := (1 / 2 : ℝ) * (∑ l : Fin k, Λ l * bPlus l g i 2 + ∑ l : Fin k, Λ l * bMinus l g i 3)
  βR := (1 / 2 : ℝ) * (∑ l : Fin k, Λ l * bPlus l g i 0 + ∑ l : Fin k, Λ l * bMinus l g i 1)
  βB := (1 / 2 : ℝ) * (∑ l : Fin k, Λ l * bMinus l g i 0 + ∑ l : Fin k, Λ l * bPlus l g i 3)
  βT := (1 / 2 : ℝ) * (∑ l : Fin k, Λ l * bPlus l g i 1 + ∑ l : Fin k, Λ l * bMinus l g i 2)

/-- Corner-to-FV boundary factor grid averaged from the POD boundary expansion
`podBoundaryExpansion` (`L = {2, 3}`, `R = {0, 1}`, `B = {0, 3}`, `T = {1, 2}`). -/
def fvBoundaryGridOfPod (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin 4) (Fin k) ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) : FVBoundaryGrid where
  βL := (1 / 2 : ℝ) * (podBoundaryExpansion w Ω (fun _ _ ↦ -fvUnitX) U_k Λ g i 2 +
    podBoundaryExpansion w Ω (fun _ _ ↦ -fvUnitX) U_k Λ g i 3)
  βR := (1 / 2 : ℝ) * (podBoundaryExpansion w Ω (fun _ _ ↦ fvUnitX) U_k Λ g i 0 +
    podBoundaryExpansion w Ω (fun _ _ ↦ fvUnitX) U_k Λ g i 1)
  βB := (1 / 2 : ℝ) * (podBoundaryExpansion w Ω (fun _ _ ↦ -fvUnitY) U_k Λ g i 0 +
    podBoundaryExpansion w Ω (fun _ _ ↦ -fvUnitY) U_k Λ g i 3)
  βT := (1 / 2 : ℝ) * (podBoundaryExpansion w Ω (fun _ _ ↦ fvUnitY) U_k Λ g i 1 +
    podBoundaryExpansion w Ω (fun _ _ ↦ fvUnitY) U_k Λ g i 2)

/-- `fvBoundaryGridOfModes` with `podBoundaryMode` on `rectNormalPlus3D`/`rectNormalMinus3D`
equals `fvBoundaryGridOfPod` identically. -/
theorem fvBoundaryGridOfModes_eq_fvBoundaryGridOfPod (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin 4) (Fin k) ℝ) (Λ : Fin k → ℝ) :
    fvBoundaryGridOfModes Λ (podBoundaryMode w Ω (rectNormalPlus3D (X := X)) U_k)
        (podBoundaryMode w Ω (rectNormalMinus3D (X := X)) U_k) =
      fvBoundaryGridOfPod w Ω U_k Λ := by
  ext g i <;> rfl

/-- Corner-to-FV boundary factor grid averaged from full-order discrete boundary factors
`discreteBoundaryFactorOp` (`L = {2, 3}`, `R = {0, 1}`, `B = {0, 3}`, `T = {1, 2}`). -/
def fvBoundaryGridOfHo (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (Ibar : (Fin G × Fin M × Fin X × Fin 4) → ℝ) (g : Fin G) (i : Fin X) : FVBoundaryGrid where
  βL := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitX) Ibar g i 2 +
    discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitX) Ibar g i 3)
  βR := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitX) Ibar g i 0 +
    discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitX) Ibar g i 1)
  βB := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitY) Ibar g i 0 +
    discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitY) Ibar g i 3)
  βT := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitY) Ibar g i 1 +
    discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitY) Ibar g i 2)

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvBoundaryGridOfHo`. -/
theorem fvBoundaryGridOfHo_def (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (Ibar : (Fin G × Fin M × Fin X × Fin 4) → ℝ) (g : Fin G) (i : Fin X) :
    fvBoundaryGridOfHo w Ω Ibar g i =
      { βL := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitX) Ibar g i 2 +
          discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitX) Ibar g i 3)
        βR := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitX) Ibar g i 0 +
          discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitX) Ibar g i 1)
        βB := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitY) Ibar g i 0 +
          discreteBoundaryFactorOp w Ω (fun _ _ ↦ -fvUnitY) Ibar g i 3)
        βT := (1 / 2 : ℝ) * (discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitY) Ibar g i 1 +
          discreteBoundaryFactorOp w Ω (fun _ _ ↦ fvUnitY) Ibar g i 2) } := by rfl

/-- Whenever `Ibar = U_k *ᵥ Λ`, `fvBoundaryGridOfPod` matches `fvBoundaryGridOfHo` identically. -/
theorem fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin 4) (Fin k) ℝ)
    {Ibar : (Fin G × Fin M × Fin X × Fin 4) → ℝ} {Λ : Fin k → ℝ} (h : Ibar = U_k *ᵥ Λ) :
    fvBoundaryGridOfPod w Ω U_k Λ = fvBoundaryGridOfHo w Ω Ibar := by
  subst h
  ext g i <;> simp only [fvBoundaryGridOfPod, fvBoundaryGridOfHo,
    discreteBoundaryFactorOp_podExpansion]

private lemma abs_sum_mul_le_qNorm {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α) (c : Fin M → ℝ)
    (e : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    |∑ m : Fin M, w m * c m * e (g, m, i, α)| ≤
      Real.sqrt ((∑ m : Fin M, w m * c m ^ 2) / S i α) *
        Matrix.qNorm (scbWeightMatrix G w S) e := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin M))
    (fun m ↦ |c m| * Real.sqrt (w m)) (fun m ↦ Real.sqrt (w m) * |e (g, m, i, α)|)
  have hnorm_sum : |∑ m : Fin M, w m * c m * e (g, m, i, α)| ≤
      ∑ m : Fin M, |c m| * Real.sqrt (w m) * (Real.sqrt (w m) * |e (g, m, i, α)|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_pos (hw m)]
    calc w m * |c m| * |e (g, m, i, α)|
        = |c m| * (Real.sqrt (w m) * Real.sqrt (w m)) * |e (g, m, i, α)| := by
            rw [Real.mul_self_sqrt (hw m).le]; ring
      _ = |c m| * Real.sqrt (w m) * (Real.sqrt (w m) * |e (g, m, i, α)|) := by ring
  have hc_sum : ∑ m : Fin M, (|c m| * Real.sqrt (w m)) ^ 2 = ∑ m : Fin M, w m * c m ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (hw m).le, mul_comm]
  have he_le : ∑ m : Fin M, (Real.sqrt (w m) * |e (g, m, i, α)|) ^ 2 ≤
      Matrix.qNormSq (scbWeightMatrix G w S) e / S i α := by
    have hq : S i α * ∑ m : Fin M, w m * e (g, m, i, α) ^ 2 ≤
        Matrix.qNormSq (scbWeightMatrix G w S) e := by
      rw [Matrix.qNormSq_def, qInner_scbWeightMatrix_eq_sum]
      have hterm : ∀ g' m i' α', 0 ≤ e (g', m, i', α') * e (g', m, i', α') * S i' α' :=
        fun g' m i' α' ↦ mul_nonneg (mul_self_nonneg _) (hS i' α').le
      calc S i α * ∑ m : Fin M, w m * e (g, m, i, α) ^ 2
          = ∑ m : Fin M, w m * (e (g, m, i, α) * e (g, m, i, α) * S i α) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ ∑ m : Fin M, w m * ∑ i' : Fin X, ∑ α' : Fin C,
              e (g, m, i', α') * e (g, m, i', α') * S i' α' :=
              Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
                ((Finset.single_le_sum (fun α' _ ↦ hterm g m i α') (Finset.mem_univ α)).trans
                  (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun α' _ ↦
                    hterm g m i' α') (Finset.mem_univ i))) (hw m).le
        _ ≤ ∑ g' : Fin G, ∑ m : Fin M, w m * ∑ i' : Fin X, ∑ α' : Fin C,
              e (g', m, i', α') * e (g', m, i', α') * S i' α' :=
              Finset.single_le_sum (fun g' _ ↦ Finset.sum_nonneg fun m' _ ↦ mul_nonneg
                (hw m').le (Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun α' _ ↦
                  hterm g' m' i' α')) (Finset.mem_univ g)
    have hrew : ∑ m : Fin M, (Real.sqrt (w m) * |e (g, m, i, α)|) ^ 2 =
        ∑ m : Fin M, w m * e (g, m, i, α) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hw m).le, sq_abs]
    rw [hrew, le_div_iff₀ (hS i α), mul_comm]; exact hq
  have hsqrt_le := Real.sqrt_le_sqrt he_le
  have hc_nn : 0 ≤ ∑ m : Fin M, w m * c m ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m).le (sq_nonneg _)
  have hcomb : Real.sqrt (∑ m : Fin M, w m * c m ^ 2) *
      Real.sqrt (Matrix.qNormSq (scbWeightMatrix G w S) e / S i α) =
      Real.sqrt ((∑ m : Fin M, w m * c m ^ 2) / S i α) *
        Matrix.qNorm (scbWeightMatrix G w S) e := by
    rw [Real.sqrt_div hc_nn, Real.sqrt_div (Matrix.qNormSq_nonneg
      (posDef_scbWeightMatrix G hw hS).posSemidef e), Matrix.qNorm_def]; ring
  calc |∑ m : Fin M, w m * c m * e (g, m, i, α)|
      ≤ ∑ m : Fin M, |c m| * Real.sqrt (w m) * (Real.sqrt (w m) * |e (g, m, i, α)|) := hnorm_sum
    _ ≤ Real.sqrt (∑ m : Fin M, (|c m| * Real.sqrt (w m)) ^ 2) *
          Real.sqrt (∑ m : Fin M, (Real.sqrt (w m) * |e (g, m, i, α)|) ^ 2) := hcs
    _ ≤ Real.sqrt (∑ m : Fin M, w m * c m ^ 2) *
          Real.sqrt (Matrix.qNormSq (scbWeightMatrix G w S) e / S i α) := by
          rw [hc_sum]; exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ = Real.sqrt ((∑ m : Fin M, w m * c m ^ 2) / S i α) *
          Matrix.qNorm (scbWeightMatrix G w S) e := hcomb

/-- **Weighted `W`-norm Lipschitz bound for the discrete Eddington tensor**: entrywise error
between `\mathcal{H}_h(Ibar)` and `\mathcal{H}_h(\mathbf{U}_k \boldsymbol{\Lambda})` is bounded
by `sqrt((∑_m w_m) / S_{i,\alpha}) * ‖Ibar - U_k Λ‖_W` when `∀ m, ‖Ω m‖ ≤ 1`. -/
theorem abs_discreteEddingtonOp_sub_le_qNorm {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α)
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (hΩ : ∀ m, ‖Ω m‖ ≤ 1)
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ)
    (Ibar : (Fin G × Fin M × Fin X × Fin C) → ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) (μ ν : Fin 3) :
    |discreteEddingtonOp w Ω Ibar g i α μ ν -
        podEddingtonExpansion w Ω U_k Λ g i α μ ν| ≤
      Real.sqrt ((∑ m : Fin M, w m) / S i α) *
        Matrix.qNorm (scbWeightMatrix G w S) (Ibar - U_k *ᵥ Λ) := by
  rw [← discreteEddingtonOp_podExpansion]
  have hsub : discreteEddingtonOp w Ω Ibar g i α μ ν -
      discreteEddingtonOp w Ω (U_k *ᵥ Λ) g i α μ ν =
      ∑ m : Fin M, w m * ((Ω m).ofLp μ * (Ω m).ofLp ν) * (Ibar - U_k *ᵥ Λ) (g, m, i, α) := by
    simp only [discreteEddingtonOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsub]
  refine (abs_sum_mul_le_qNorm hw hS (fun m ↦ (Ω m).ofLp μ * (Ω m).ofLp ν)
    (Ibar - U_k *ᵥ Λ) g i α).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (hS i α).le)) (Matrix.qNorm_nonneg _ _))
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h1 : (Ω m).ofLp μ ^ 2 ≤ 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (Ω m) μ).trans (hΩ m)) 2
  have h2 : (Ω m).ofLp ν ^ 2 ≤ 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (Ω m) ν).trans (hΩ m)) 2
  have hsq : ((Ω m).ofLp μ * (Ω m).ofLp ν) ^ 2 ≤ 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg ((Ω m).ofLp μ), sq_nonneg ((Ω m).ofLp ν)]
  exact (mul_le_mul_of_nonneg_left hsq (hw m).le).trans_eq (mul_one _)

/-- **Weighted `W`-norm Lipschitz bound for the discrete boundary factor**: error between
`\mathcal{B}_h(Ibar)` and `\mathcal{B}_h(\mathbf{U}_k \boldsymbol{\Lambda})` is bounded by
`sqrt((∑_m w_m) / S_{i,\alpha}) * ‖Ibar - U_k Λ‖_W` when `∀ m, ‖Ω m‖ ≤ 1` and `‖nΓ i α‖ ≤ 1`. -/
theorem abs_discreteBoundaryFactorOp_sub_le_qNorm {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α)
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (hΩ : ∀ m, ‖Ω m‖ ≤ 1)
    {nΓ : Fin X → Fin C → EuclideanSpace ℝ (Fin 3)}
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ)
    (Ibar : (Fin G × Fin M × Fin X × Fin C) → ℝ) (Λ : Fin k → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) (hn : ‖nΓ i α‖ ≤ 1) :
    |discreteBoundaryFactorOp w Ω nΓ Ibar g i α -
        podBoundaryExpansion w Ω nΓ U_k Λ g i α| ≤
      Real.sqrt ((∑ m : Fin M, w m) / S i α) *
        Matrix.qNorm (scbWeightMatrix G w S) (Ibar - U_k *ᵥ Λ) := by
  rw [← discreteBoundaryFactorOp_podExpansion]
  have hsub : discreteBoundaryFactorOp w Ω nΓ Ibar g i α -
      discreteBoundaryFactorOp w Ω nΓ (U_k *ᵥ Λ) g i α =
      ∑ m : Fin M, w m * |⟪nΓ i α, Ω m⟫_ℝ| * (Ibar - U_k *ᵥ Λ) (g, m, i, α) := by
    simp only [discreteBoundaryFactorOp_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  refine (abs_sum_mul_le_qNorm hw hS (fun m ↦ |⟪nΓ i α, Ω m⟫_ℝ|)
    (Ibar - U_k *ᵥ Λ) g i α).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (hS i α).le)) (Matrix.qNorm_nonneg _ _))
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hin : |⟪nΓ i α, Ω m⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm (nΓ i α) (Ω m)).trans (by nlinarith [hn, hΩ m, norm_nonneg (Ω m)])
  have hsq : |⟪nΓ i α, Ω m⟫_ℝ| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hin 2
  exact (mul_le_mul_of_nonneg_left hsq (hw m).le).trans_eq (mul_one _)

/-- **Counterexample to the printed `\lambda_k^n` closure expansions (Eqs. (98)–(99), Section 8
lines 1187 and 1190)**: on a concrete `G = 1, M = 4, X = 1, C = 4, k = 2` rectangular SCB phase
space with positive weights `∑ m, w m = 4π`, unit 3D directions `‖Ω m‖ = 1`, unit normal
`‖nΓ 0 α‖ = 1`, `W`-orthonormal basis `U_2`, and strictly positive normalized state
`Ibar = U_2 *ᵥ Λ` (`discreteQuadSumOp w Ibar = 1`), the repaired expansions
`podEddingtonExpansion` and `podBoundaryExpansion` match `discreteEddingtonOp w Ω Ibar` and
`discreteBoundaryFactorOp w Ω nΓ Ibar` identically, whereas `paperConstCoeffEddingtonExpansion` and
`paperConstCoeffBoundaryExpansion` strictly differ from the exact moments. -/
theorem erratum3_constCoeff_podClosure_ne_exactMoment :
    ∃ (w : Fin 4 → ℝ) (Ω : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (nΓ : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 3))
      (U_2 : Matrix (Fin 1 × Fin 4 × Fin 1 × Fin 4) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      let mesh := rectCornerCellMesh 1 1 1 1
      let W := scbWeightMatrix 1 w mesh.area
      let Ibar := U_2 *ᵥ Λ
      (∀ m, 0 < w m) ∧ (∑ m : Fin 4, w m = 4 * Real.pi) ∧ (∀ m, ‖Ω m‖ = 1) ∧
      (∀ i α, ‖nΓ i α‖ = 1) ∧ Matrix.IsQOrthonormal W U_2 ∧
      (∀ p, 0 < Ibar p) ∧ (∀ g i α, discreteQuadSumOp w Ibar g i α = 1) ∧
      podEddingtonExpansion w Ω U_2 Λ 0 0 0 = discreteEddingtonOp w Ω Ibar 0 0 0 ∧
      podBoundaryExpansion w Ω nΓ U_2 Λ 0 0 0 = discreteBoundaryFactorOp w Ω nΓ Ibar 0 0 0 ∧
      paperConstCoeffEddingtonExpansion w Ω U_2 Λ (by decide) 0 0 0 ≠
        discreteEddingtonOp w Ω Ibar 0 0 0 ∧
      paperConstCoeffBoundaryExpansion w Ω nΓ U_2 Λ (by decide) 0 0 0 ≠
        discreteBoundaryFactorOp w Ω nΓ Ibar 0 0 0 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let w : Fin 4 → ℝ := fun _ ↦ Real.pi
  let Ω : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e0, -e0, e1, -e1]
  let nΓ : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ e0
  let c₀ : ℝ := (2 * Real.sqrt Real.pi)⁻¹
  let U_2 : Matrix (Fin 1 × Fin 4 × Fin 1 × Fin 4) (Fin 2) ℝ :=
    Matrix.of fun p l ↦ if l = 0 then c₀ else if p.2.1.1 < 2 then c₀ else -c₀
  let Λ : Fin 2 → ℝ := ![(2 * Real.sqrt Real.pi)⁻¹, (4 * Real.sqrt Real.pi)⁻¹]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hcsq : c₀ * c₀ = (4 * Real.pi)⁻¹ := by
    dsimp [c₀]; rw [← mul_inv]
    have h4 : 2 * Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) = 4 * Real.pi := by
      nlinarith [hsqrt_sq]
    rw [h4]
  have hw_pos : ∀ m : Fin 4, 0 < w m := fun _ ↦ hpi
  have hw_sum : ∑ m : Fin 4, w m = 4 * Real.pi := by simp [w]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hΩ_norm : ∀ m : Fin 4, ‖Ω m‖ = 1 := fun m ↦ by fin_cases m <;> simp [Ω, e0, e1]
  have hn_norm : ∀ i α, ‖nΓ i α‖ = 1 := fun _ _ ↦ he0_norm
  have hU_orth : Matrix.IsQOrthonormal
      (scbWeightMatrix 1 w (rectCornerCellMesh 1 1 1 1).area) U_2 := by
    rw [Matrix.isQOrthonormal_def]; ext a b
    have hmul : (U_2ᵀ * scbWeightMatrix 1 w (rectCornerCellMesh 1 1 1 1).area * U_2) a b =
        Matrix.qInner (scbWeightMatrix 1 w (rectCornerCellMesh 1 1 1 1).area)
          (fun p ↦ U_2 p a) (fun p ↦ U_2 p b) := by
      rw [Matrix.qInner_def, Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Matrix.transpose_apply]; rfl
    rw [hmul, qInner_scbWeightMatrix_eq_sum]
    have harea : ∀ (i : Fin 1) (α : Fin 4),
        (rectCornerCellMesh 1 1 1 1).area i α = (1 / 4 : ℝ) := fun _ _ ↦ by
      change (1 : ℝ) * 1 / 4 = 1 / 4; norm_num
    let u₂ : Fin 2 → Fin 4 → ℝ := fun l m ↦ if l = 0 then c₀ else if m.1 < 2 then c₀ else -c₀
    have hsum : (∑ g : Fin 1, ∑ m : Fin 4, w m * ∑ i : Fin 1, ∑ α : Fin 4,
        U_2 (g, m, i, α) a * U_2 (g, m, i, α) b * (rectCornerCellMesh 1 1 1 1).area i α) =
        ∑ m : Fin 4, Real.pi * (u₂ a m * u₂ b m) := by
      rw [Fin.sum_univ_one]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fin.sum_univ_one, Fin.sum_univ_four]
      have hUeq : ∀ α : Fin 4, U_2 (0, m, 0, α) a * U_2 (0, m, 0, α) b *
          (rectCornerCellMesh 1 1 1 1).area 0 α = u₂ a m * u₂ b m * (1 / 4 : ℝ) := fun α ↦ by
        rw [harea 0 α]; dsimp [U_2, u₂]
      simp_rw [hUeq]; dsimp [w]; ring
    rw [hsum, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [u₂, hcsq] <;> field_simp [hpi.ne'] <;> ring
  have hIbar_eval : ∀ (m : Fin 4) (g : Fin 1) (i : Fin 1) (α : Fin 4),
      (U_2 *ᵥ Λ) (g, m, i, α) =
        if m.1 < 2 then 3 * (8 * Real.pi)⁻¹ else (8 * Real.pi)⁻¹ := fun m g i α ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U_2, Λ, c₀, Matrix.of_apply]
    fin_cases m <;> simp <;> field_simp [hsqrt_pi.ne', hpi.ne'] <;>
      simp_rw [Real.sq_sqrt hpi.le] <;> ring
  have hIbar_pos : ∀ p, 0 < (U_2 *ᵥ Λ) p := fun ⟨g, m, i, α⟩ ↦ by
    rw [hIbar_eval]; split_ifs <;> positivity
  have hIbar_norm : ∀ g i α, discreteQuadSumOp w (U_2 *ᵥ Λ) g i α = 1 := fun g i α ↦ by
    rw [discreteQuadSumOp_apply, Fin.sum_univ_four]; simp_rw [hIbar_eval]; simp [w]
    field_simp [hpi.ne']; ring
  have hrep_ed : podEddingtonExpansion w Ω U_2 Λ 0 0 0 =
      discreteEddingtonOp w Ω (U_2 *ᵥ Λ) 0 0 0 :=
    (discreteEddingtonOp_podExpansion w Ω U_2 Λ 0 0 0).symm
  have hrep_bf : podBoundaryExpansion w Ω nΓ U_2 Λ 0 0 0 =
      discreteBoundaryFactorOp w Ω nΓ (U_2 *ᵥ Λ) 0 0 0 :=
    (discreteBoundaryFactorOp_podExpansion w Ω nΓ U_2 Λ 0 0 0).symm
  have hexact_bf : discreteBoundaryFactorOp w Ω nΓ (U_2 *ᵥ Λ) 0 0 0 = 3 / 4 := by
    rw [discreteBoundaryFactorOp_def, Fin.sum_univ_four]; simp_rw [hIbar_eval]
    simp [Ω, nΓ, e0, e1, w, EuclideanSpace.inner_single_left]; field_simp [hpi.ne']; ring
  have hpaper_bf : paperConstCoeffBoundaryExpansion w Ω nΓ U_2 Λ (by decide) 0 0 0 = 1 / 2 := by
    rw [paperConstCoeffBoundaryExpansion, Fin.sum_univ_two, podBoundaryMode, podBoundaryMode,
      discreteBoundaryFactorOp_def, discreteBoundaryFactorOp_def, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp [Λ, U_2, c₀, Ω, nΓ, e0, e1, w, EuclideanSpace.inner_single_left]
    field_simp [hsqrt_pi.ne', hpi.ne']; rw [Real.sq_sqrt hpi.le]; ring
  have hexact_ed00 : discreteEddingtonOp w Ω (U_2 *ᵥ Λ) 0 0 0 0 0 = 3 / 4 := by
    rw [discreteEddingtonOp_apply, Fin.sum_univ_four]; simp_rw [hIbar_eval]
    simp [Ω, e0, e1, w]; field_simp [hpi.ne']; ring
  have hpaper_ed00 :
      paperConstCoeffEddingtonExpansion w Ω U_2 Λ (by decide) 0 0 0 0 0 = 1 / 2 := by
    rw [paperConstCoeffEddingtonExpansion, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, podEddingtonMode, podEddingtonMode, discreteEddingtonOp_apply,
      discreteEddingtonOp_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Λ, U_2, c₀, Ω, e0, e1, w, smul_eq_mul]
    field_simp [hsqrt_pi.ne', hpi.ne']; rw [Real.sq_sqrt hpi.le]; ring
  refine ⟨w, Ω, nΓ, U_2, Λ, hw_pos, hw_sum, hΩ_norm, hn_norm, hU_orth, hIbar_pos, hIbar_norm,
    hrep_ed, hrep_bf, ?_, ?_⟩
  · intro heq; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) heq
    linarith [hpaper_ed00, hexact_ed00]
  · linarith [hpaper_bf, hexact_bf]

end PodClosuresAndErratum3

/-! ### 3. Discrete Multilevel ROM Equations and Offline–Online Algorithms -/

section MultilevelROMCoupling

variable {G M X C k : ℕ}

/-- Discretized multigroup LOQD operator equation (Eq. (102), Section 8 line 1208):
`(\Delta t^n)^{-1} (\varphi_{h,g}^n - \varphi_{h,g}^{n-1}) + \mathcal{M}_{h,g}^n` applied to
`\varphi_{h,g}^n` equals `q_{h,g}^n`. -/
def SatisfiesDiscreteMultigroupLOQDOp {ι : Type*} (dt : ℝ)
    (M_h : Fin G → (ι → ℝ) → (ι → ℝ)) (q_h φ_prev φ_curr : Fin G → ι → ℝ) : Prop :=
  ∀ g : Fin G, (1 / dt) • (φ_curr g - φ_prev g) + M_h g (φ_curr g) = q_h g

/-- Discretized effective grey LOQD operator equation (Eq. (103), Section 8 line 1214):
`(\Delta t^n)^{-1} (\hat{\varphi}_h^n - \hat{\varphi}_h^{n-1}) + \hat{\mathcal{M}}_h^n` applied
to `\hat{\varphi}_h^n` equals `\hat{q}_h^n`. -/
def SatisfiesDiscreteGreyLOQDOp {ι : Type*} (dt : ℝ)
    (Mhat_h : (ι → ℝ) → (ι → ℝ)) (qhat_h φHat_prev φHat_curr : ι → ℝ) : Prop :=
  (1 / dt) • (φHat_curr - φHat_prev) + Mhat_h φHat_curr = qhat_h

/-- Discretized effective grey MEB operator equation (Eq. (104), Section 8 line 1219):
`(\Delta t^n)^{-1} (\varepsilon_h(T^n) - \varepsilon_h(T^{n-1}))` equals
`\mathcal{P}_h^n \hat{\varphi}_h^n + \tilde{q}_h^n`. -/
@[expose] def SatisfiesDiscreteGreyMEBOp {ι : Type*} (dt : ℝ) (ε_h : (Fin X → ℝ) → (Fin X → ℝ))
    (P_h : (ι → ℝ) → (Fin X → ℝ)) (qtilde_h T_prev T_curr : Fin X → ℝ)
    (φHat_curr : ι → ℝ) : Prop :=
  (1 / dt) • (ε_h T_curr - ε_h T_prev) = P_h φHat_curr + qtilde_h

/-- Embed 2D FV cell unknowns into the 5-component time-evolved state vector
`(E_{i,c}, F_{x,i,R}, F_{x,i,L}, F_{y,i,T}, F_{y,i,B})` on `Fin X × Fin 5`. -/
def fvMomentState (U : Fin X → FVCellUnknowns) : (Fin X × Fin 5) → ℝ :=
  fun p ↦ ![ (U p.1).energyCell, (U p.1).fluxXR, (U p.1).fluxXL,
    (U p.1).fluxYT, (U p.1).fluxYB ] p.2

theorem fvMomentState_def (U : Fin X → FVCellUnknowns) :
    fvMomentState U = fun p ↦ ![ (U p.1).energyCell, (U p.1).fluxXR, (U p.1).fluxXL,
      (U p.1).fluxYT, (U p.1).fluxYB ] p.2 := by rfl

@[simp, grind =] theorem fvMomentState_zero (U : Fin X → FVCellUnknowns) (i : Fin X) :
    fvMomentState U (i, 0) = (U i).energyCell := by rfl
@[simp, grind =] theorem fvMomentState_one (U : Fin X → FVCellUnknowns) (i : Fin X) :
    fvMomentState U (i, 1) = (U i).fluxXR := by rfl
@[simp, grind =] theorem fvMomentState_two (U : Fin X → FVCellUnknowns) (i : Fin X) :
    fvMomentState U (i, 2) = (U i).fluxXL := by rfl
@[simp, grind =] theorem fvMomentState_three (U : Fin X → FVCellUnknowns) (i : Fin X) :
    fvMomentState U (i, 3) = (U i).fluxYT := by rfl
@[simp, grind =] theorem fvMomentState_four (U : Fin X → FVCellUnknowns) (i : Fin X) :
    fvMomentState U (i, 4) = (U i).fluxYB := by rfl

/-- 2D FV multigroup spatial-absorption operator `\mathcal{M}_{h,g}^n` compatible with
`SatisfiesMultigroupFVLOQD`. -/
def fvMultigroupLOQDOp (c dx dy : ℝ) (κ_g : Fin X → ℝ) (F_ed_g : Fin X → FVEddingtonGrid)
    (U_curr : Fin X → FVCellUnknowns) (x : Fin X × Fin 5) : ℝ :=
  let i := x.1
  match x.2 with
  | 0 => ((U_curr i).fluxXR - (U_curr i).fluxXL) / dx +
      ((U_curr i).fluxYT - (U_curr i).fluxYB) / dy + c * κ_g i * (U_curr i).energyCell
  | 1 => c ^ 2 * (((F_ed_g i).fxxR * (U_curr i).energyR -
      (F_ed_g i).fxxCell * (U_curr i).energyCell) / (dx / 2) +
      ((F_ed_g i).fxyT * (U_curr i).energyT - (F_ed_g i).fxyB * (U_curr i).energyB) / dy) +
      c * κ_g i * (U_curr i).fluxXR
  | 2 => c ^ 2 * (((F_ed_g i).fxxCell * (U_curr i).energyCell -
      (F_ed_g i).fxxL * (U_curr i).energyL) / (dx / 2) +
      ((F_ed_g i).fxyT * (U_curr i).energyT - (F_ed_g i).fxyB * (U_curr i).energyB) / dy) +
      c * κ_g i * (U_curr i).fluxXL
  | 3 => c ^ 2 * (((F_ed_g i).fxyR * (U_curr i).energyR -
      (F_ed_g i).fxyL * (U_curr i).energyL) / dx +
      ((F_ed_g i).fyyT * (U_curr i).energyT -
      (F_ed_g i).fyyCell * (U_curr i).energyCell) / (dy / 2)) +
      c * κ_g i * (U_curr i).fluxYT
  | 4 => c ^ 2 * (((F_ed_g i).fxyR * (U_curr i).energyR -
      (F_ed_g i).fxyL * (U_curr i).energyL) / dx +
      ((F_ed_g i).fyyCell * (U_curr i).energyCell -
      (F_ed_g i).fyyB * (U_curr i).energyB) / (dy / 2)) +
      c * κ_g i * (U_curr i).fluxYB

/-- 2D FV multigroup source vector `\mathbf{q}_{h,g}^n` in Eq. (102). -/
def fvMultigroupLOQDSource (κ_g B_g : Fin X → ℝ) (x : Fin X × Fin 5) : ℝ :=
  if x.2 = 0 then 4 * Real.pi * κ_g x.1 * B_g x.1 else 0

private lemma forall_fin_five_iff (P : Fin 5 → Prop) :
    (∀ j : Fin 5, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by fin_cases j <;> assumption⟩

/-- **Two-way equivalence (Eq. (102) ↔ `SatisfiesMultigroupFVLOQD`)** for `c ≠ 0`,
`dt ≠ 0`. -/
theorem satisfiesMultigroupFVLOQD_iff_operator_form {G Nx Ny : ℕ} {c dt dx dy : ℝ}
    (hc : c ≠ 0) (hdt : dt ≠ 0) (κ B : Fin G → Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in : Fin G → Fin (Nx * Ny) → FVInflowGrid) :
    SatisfiesMultigroupFVLOQD Nx Ny c dt dx dy κ B U_prev U_curr F_ed β F_in ↔
      SatisfiesDiscreteMultigroupLOQDOp dt
        (fun g φ ↦ fvMultigroupLOQDOp c dx dy (κ g) (F_ed g)
          (fun i ↦ { U_curr g i with
            energyCell := φ (i, 0), fluxXR := φ (i, 1), fluxXL := φ (i, 2),
            fluxYT := φ (i, 3), fluxYB := φ (i, 4) }))
        (fun g ↦ fvMultigroupLOQDSource (κ g) (B g))
        (fun g ↦ fvMomentState (U_prev g)) (fun g ↦ fvMomentState (U_curr g)) ∧
        SatisfiesFVFaceContinuity U_curr ∧
        SatisfiesMultigroupFVBoundaryBC c U_curr β F_in := by
  rw [satisfiesMultigroupFVLOQD_def]; refine and_congr_left' ?_
  have hdef : SatisfiesMultigroupFVLOQDCellEqs c dt dx dy κ B U_prev U_curr F_ed ↔
      ∀ g i, _ := Iff.rfl
  have hne : (1 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 0 := by decide
  rw [hdef, SatisfiesDiscreteMultigroupLOQDOp]
  simp only [funext_iff, Prod.forall, forall_fin_five_iff, Fin.isValue, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fvMomentState_zero, fvMomentState_one,
    fvMomentState_two, fvMomentState_three, fvMomentState_four, fvMultigroupLOQDOp,
    fvMultigroupLOQDSource, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
  refine forall₂_congr fun g i ↦ ?_
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (· / dt) h0; field_simp [hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h1; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h2; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h3; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h4; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (dt * ·) h0; field_simp [hdt] at this ⊢; linarith
  · have := congrArg (· / c) h1; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h2; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h3; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h4; field_simp [hc, hdt] at this ⊢; linarith

/-- 2D FV effective grey LOQD operator `\hat{\mathcal{M}}_h^n`. -/
def fvGreyLOQDOp (c dx dy : ℝ) (κE κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin X → ℝ)
    (F_ed : Fin X → FVEddingtonGrid) (U_curr : Fin X → FVCellUnknowns) (x : Fin X × Fin 5) : ℝ :=
  let i := x.1
  match x.2 with
  | 0 => ((U_curr i).fluxXR - (U_curr i).fluxXL) / dx +
      ((U_curr i).fluxYT - (U_curr i).fluxYB) / dy + c * κE i * (U_curr i).energyCell
  | 1 => c ^ 2 * (((F_ed i).fxxR * (U_curr i).energyR -
      (F_ed i).fxxCell * (U_curr i).energyCell) / (dx / 2) +
      ((F_ed i).fxyT * (U_curr i).energyT - (F_ed i).fxyB * (U_curr i).energyB) / dy) +
      c * κFxR i * (U_curr i).fluxXR + c * ηxR i * (U_curr i).energyCell
  | 2 => c ^ 2 * (((F_ed i).fxxCell * (U_curr i).energyCell -
      (F_ed i).fxxL * (U_curr i).energyL) / (dx / 2) +
      ((F_ed i).fxyT * (U_curr i).energyT - (F_ed i).fxyB * (U_curr i).energyB) / dy) +
      c * κFxL i * (U_curr i).fluxXL + c * ηxL i * (U_curr i).energyCell
  | 3 => c ^ 2 * (((F_ed i).fxyR * (U_curr i).energyR -
      (F_ed i).fxyL * (U_curr i).energyL) / dx +
      ((F_ed i).fyyT * (U_curr i).energyT -
      (F_ed i).fyyCell * (U_curr i).energyCell) / (dy / 2)) +
      c * κFyT i * (U_curr i).fluxYT + c * ηyT i * (U_curr i).energyCell
  | 4 => c ^ 2 * (((F_ed i).fxyR * (U_curr i).energyR -
      (F_ed i).fxyL * (U_curr i).energyL) / dx +
      ((F_ed i).fyyCell * (U_curr i).energyCell -
      (F_ed i).fyyB * (U_curr i).energyB) / (dy / 2)) +
      c * κFyB i * (U_curr i).fluxYB + c * ηyB i * (U_curr i).energyCell

/-- 2D FV effective grey LOQD source `\hat{\mathbf{q}}_h^n` in Eq. (103). -/
def fvGreyLOQDSource (κB srcB : Fin X → ℝ) (x : Fin X × Fin 5) : ℝ :=
  if x.2 = 0 then 4 * Real.pi * κB x.1 * srcB x.1 else 0

/-- **Two-way equivalence (Eq. (103) ↔ `SatisfiesGreyFVLOQD`)** for `c ≠ 0`, `dt ≠ 0`. -/
theorem satisfiesGreyFVLOQD_iff_operator_form {Nx Ny : ℕ} {c dt dx dy : ℝ}
    (hc : c ≠ 0) (hdt : dt ≠ 0)
    (κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin (Nx * Ny) → FVBoundaryGrid) (F_in : Fin (Nx * Ny) → FVInflowGrid)
    (srcB : Fin (Nx * Ny) → ℝ) :
    SatisfiesGreyFVLOQD Nx Ny c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
        U_prev U_curr F_ed β F_in srcB ↔
      SatisfiesDiscreteGreyLOQDOp dt
        (fun φ ↦ fvGreyLOQDOp c dx dy κE κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT F_ed
          (fun i ↦ { U_curr i with
            energyCell := φ (i, 0), fluxXR := φ (i, 1), fluxXL := φ (i, 2),
            fluxYT := φ (i, 3), fluxYB := φ (i, 4) }))
        (fvGreyLOQDSource κB srcB) (fvMomentState U_prev) (fvMomentState U_curr) ∧
        SatisfiesGreyFVFaceContinuity U_curr ∧
        SatisfiesGreyFVBoundaryBC c U_curr β F_in := by
  rw [satisfiesGreyFVLOQD_def]; refine and_congr_left' ?_
  have hdef : SatisfiesGreyFVLOQDCellEqs c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
      U_prev U_curr F_ed srcB ↔ ∀ i, _ := Iff.rfl
  have hne : (1 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 0 := by decide
  rw [hdef, SatisfiesDiscreteGreyLOQDOp]
  simp only [funext_iff, Prod.forall, forall_fin_five_iff, Fin.isValue, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fvMomentState_zero, fvMomentState_one,
    fvMomentState_two, fvMomentState_three, fvMomentState_four, fvGreyLOQDOp, fvGreyLOQDSource,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
  refine forall_congr' fun i ↦ ?_
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (· / dt) h0; field_simp [hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h1; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h2; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h3; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (c * ·) h4; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (dt * ·) h0; field_simp [hdt] at this ⊢; linarith
  · have := congrArg (· / c) h1; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h2; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h3; field_simp [hc, hdt] at this ⊢; linarith
  · have := congrArg (· / c) h4; field_simp [hc, hdt] at this ⊢; linarith

/-- **Discrete cellwise total energy conservation** combining Eq. (103) and
Eq. (104) when `4π srcB i = c aR T_curr i ^ 4`. -/
theorem discrete_fv_total_energy_conservation {Nx Ny : ℕ} {c aR dt dx dy : ℝ} (hdt : dt ≠ 0)
    {κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin (Nx * Ny) → ℝ}
    {U_prev U_curr : Fin (Nx * Ny) → FVCellUnknowns}
    {F_ed : Fin (Nx * Ny) → FVEddingtonGrid}
    {β : Fin (Nx * Ny) → FVBoundaryGrid} {F_in : Fin (Nx * Ny) → FVInflowGrid}
    {srcB T_prev T_curr : Fin (Nx * Ny) → ℝ} {ε : ℝ → ℝ}
    (hloqd : SatisfiesGreyFVLOQD Nx Ny c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
      U_prev U_curr F_ed β F_in srcB)
    (hmeb : SatisfiesDiscreteGreyMEBOp dt (fun T i ↦ ε (T i))
      (fun φ i ↦ c * κE i * φ (i, 0)) (fun i ↦ -(c * κB i * aR * T_curr i ^ 4))
      T_prev T_curr (fvMomentState U_curr))
    (hPlanck : ∀ i, 4 * Real.pi * srcB i = c * aR * T_curr i ^ 4) (i : Fin (Nx * Ny)) :
    (ε (T_curr i) - ε (T_prev i)) / dt + ((U_curr i).energyCell - (U_prev i).energyCell) / dt +
      (((U_curr i).fluxXR - (U_curr i).fluxXL) / dx +
        ((U_curr i).fluxYT - (U_curr i).fluxYB) / dy) = 0 := by
  rw [satisfiesGreyFVLOQD_def] at hloqd
  have he := (hloqd.1 i).1; have hm := congrFun hmeb i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, fvMomentState_zero] at hm
  have he_div : ((U_curr i).energyCell - (U_prev i).energyCell) / dt +
      (((U_curr i).fluxXR - (U_curr i).fluxXL) / dx +
        ((U_curr i).fluxYT - (U_curr i).fluxYB) / dy) + c * κE i * (U_curr i).energyCell =
      κB i * (4 * Real.pi * srcB i) := by
    have h1 := congrArg (· / dt) he; field_simp [hdt] at h1 ⊢; linarith
  rw [hPlanck i] at he_div
  have hm_div : (ε (T_curr i) - ε (T_prev i)) / dt =
      c * κE i * (U_curr i).energyCell - κB i * (c * aR * T_curr i ^ 4) := by
    field_simp [hdt] at hm ⊢; linarith
  linarith

/-- Coupled low-order 2D Cartesian FV multilevel system (converged Algorithm 1 inner loop:
Stefan–Boltzmann emission law, multigroup FV LOQD, spectrum-averaged effective grey FV LOQD,
and discrete effective grey MEB). -/
structure SatisfiesLowOrderFVStep {G Nx Ny : ℕ} (c aR dt dx dy : ℝ)
    (κ_fn B_fn : Fin G → ℝ → ℝ) (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed_curr : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β_curr : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in_fv : Fin G → Fin (Nx * Ny) → FVInflowGrid)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ) : Prop where
  /-- Stefan–Boltzmann total Planckian consistency `4π ∑_g B_g(T) = c a_R T^4` per cell. -/
  planck_sb :
    ∀ i : Fin (Nx * Ny), 4 * Real.pi * ∑ g : Fin G, B_fn g (T_curr i) = c * aR * T_curr i ^ 4
  /-- Complete multigroup 2D Cartesian FV LOQD system (cells, continuity, boundary conditions). -/
  fv_mloqd :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    SatisfiesMultigroupFVLOQD Nx Ny c dt dx dy κ B U_fv_prev U_fv_curr F_ed_curr β_curr F_in_fv
  /-- Effective grey 2D Cartesian FV LOQD system with exact Stage-2 spectrum-averaged closures. -/
  fv_gloqd :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_prev g i)
    let U_grey_curr := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_curr g i)
    let κFxL := fvGreyOpacityFlux κ (fun g i ↦ (U_fv_curr g i).fluxXL)
    let κFxR := fvGreyOpacityFlux κ (fun g i ↦ (U_fv_curr g i).fluxXR)
    let κFyB := fvGreyOpacityFlux κ (fun g i ↦ (U_fv_curr g i).fluxYB)
    let κFyT := fvGreyOpacityFlux κ (fun g i ↦ (U_fv_curr g i).fluxYT)
    SatisfiesGreyFVLOQD Nx Ny c dt dx dy
      (fvGreyOpacityE κ U_fv_curr) (fvGreyOpacityB κ B) κFxL κFxR κFyB κFyT
      (fvGreyCompensation κ κFxL (fun g i ↦ (U_fv_curr g i).fluxXL) U_fv_curr)
      (fvGreyCompensation κ κFxR (fun g i ↦ (U_fv_curr g i).fluxXR) U_fv_curr)
      (fvGreyCompensation κ κFyB (fun g i ↦ (U_fv_curr g i).fluxYB) U_fv_curr)
      (fvGreyCompensation κ κFyT (fun g i ↦ (U_fv_curr g i).fluxYT) U_fv_curr)
      U_grey_prev U_grey_curr (fvGreyEddingtonGrid U_fv_curr F_ed_curr)
      (fvGreyBoundaryGrid U_fv_curr β_curr) (fvGreyInflowGrid F_in_fv)
      (fun i ↦ ∑ g, B g i)
  /-- Discrete effective grey MEB equation coupled to `T_curr` and grey radiation energy. -/
  grey_meb :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    SatisfiesDiscreteGreyMEBOp dt (fun T i ↦ ε (T i))
      (fun φ i ↦ c * fvGreyOpacityE κ U_fv_curr i * φ (i, 0))
      (fun i ↦ -(c * fvGreyOpacityB κ B i * aR * T_curr i ^ 4))
      T_prev T_curr (fvMomentState (fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_curr g i)))

/-- Full coupled discrete ROM time-step hierarchy on a 2D `Nx × Ny` rectangular `4`-corner SCB/FV
grid (Section 8, Eq. (97)–Eq. (104)), coupling temperature-dependent opacities,
Planckians, `φ_h = c E_h`, POD Eddington and boundary closures, and Stage-2 grey moments.
(High-order snapshot matrix `Φ` for independent-grid discretization is stored in `OfflineRomData`.)
-/
structure SatisfiesROMTimeStep {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) : Prop where
  /-- Petrov–Galerkin projected NBTE evaluated at `T_curr` and `c E_fv`. -/
  nbte_proj :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let φ_cell_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
    let φ_cell_curr := fun g i ↦ c * (U_fv_curr g i).energyCell
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
    let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
    let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
    let Qbar_h :=
      nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_cell_curr B) φ_cell_curr I_inPlus I_inMinus
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ
  /-- Coupled low-order 2D FV multilevel system closed by POD Eddington & boundary expansions. -/
  lowOrder :
    SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε

/-- Full-order discrete FOM time-step hierarchy on a 2D `Nx × Ny` rectangular `4`-corner SCB/FV
grid (Algorithm 2). -/
structure SatisfiesFOMTimeStep {G M Nx Ny : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns) : Prop where
  /-- Full-order discrete NBTE operator equation at `T_curr`, `c E_fv`. -/
  nbte_fom :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let φ_cell_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
    let φ_cell_curr := fun g i ↦ c * (U_fv_curr g i).energyCell
    SatisfiesDiscreteNBTEOp mesh c dt (fun m ↦ projDir2D (Ω m)) κ
      (normCellPlanck φ_cell_curr B) φ_cell_prev φ_cell_curr I_inPlus I_inMinus
      Ibar_prev Ibar_curr
  /-- Coupled low-order 2D FV multilevel system closed by exact FOM Eddington & boundary ops. -/
  lowOrder :
    SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α))
      (fvBoundaryGridOfHo w Ω Ibar_curr) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε

/-- Offline ROM artifact package generated by Algorithm 3 (Steps 3–9),
storing `Φ ∈ ℝ^{G(X + X_f) × N}`, thin SVD, `U_k`, `eddModes`, and `+`/`-` `bndModes`. -/
structure OfflineRomData (G M X X_f C N : ℕ) where
  /-- Truncation rank `k` selected for tolerance `ξ`. -/
  rank : ℕ
  /-- Upper bound `rank ≤ min (G * M * X * C) N` on the truncation rank. -/
  rank_le : rank ≤ min (G * M * X * C) N
  /-- High-order zeroth-moment snapshot matrix `\Phi \in \mathbb{R}^{G (X + X_f) \times N}`. -/
  phiSnapshots : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ
  /-- Ordered compact thin SVD of the weighted snapshot matrix. -/
  svd : Matrix.CompactSVD (G * M * X * C) N (min (G * M * X * C) N)
  /-- Weighted POD phase-space basis matrix `U_k`. -/
  basis : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin rank) ℝ
  /-- Precomputed offline POD Eddington tensor modes `𝔗_ℓ = ℋ_h u_ℓ`. -/
  eddModes : Fin rank → Fin G → Fin X → Fin C → Matrix (Fin 3) (Fin 3) ℝ
  /-- Precomputed offline POD outer `+`-edge boundary factor modes `b_ℓ^+ = ℬ_h^+ u_ℓ`. -/
  bndModesPlus : Fin rank → Fin G → Fin X → Fin C → ℝ
  /-- Precomputed offline POD outer `-`-edge boundary factor modes `b_ℓ^- = ℬ_h^- u_ℓ`. -/
  bndModesMinus : Fin rank → Fin G → Fin X → Fin C → ℝ

/-- Repaired **Algorithm 3 (Steps 3–9)** using Volkwein's
`\mathbf{W}^{1/2}\mathbf{A}\mathbf{H}^{1/2}` scaling and `\mathbf{W}^{-1/2}\hat{\mathbf{U}}_k`
basis transformation, together with `Φ` and precomputed `+`/`-` POD moment closure modes. -/
@[expose] noncomputable def computeOfflineRom {G M X X_f C N : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓPlus nΓMinus : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (dt_snap : Fin N → ℝ) (A : Matrix (Fin (G * M * X * C)) (Fin N) ℝ)
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ) (ξ : ℝ) : OfflineRomData G M X X_f C N :=
  let dx := scbWeightDiagFlat G w S
  let Ahat := weightedSnapshotMatrix dx dt_snap A
  let D := Matrix.canonicalThinSVD Ahat
  let k := minimalPodRank D.s ξ
  let hk : k ≤ min (G * M * X * C) N := minimalPodRank_le_rank D.s ξ
  let U_k := scbPodBasisMatrix G w S (D.U.submatrix id (Fin.castLE hk))
  { rank := k
    rank_le := hk
    phiSnapshots := phiSnapshotMatrix φ_hist
    svd := D
    basis := U_k
    eddModes := podEddingtonMode w Ω U_k
    bndModesPlus := podBoundaryMode w Ω nΓPlus U_k
    bndModesMinus := podBoundaryMode w Ω nΓMinus U_k }

/-- **Offline stage verification**: `computeOfflineRom` yields `\Phi`, a `scbWeightMatrix`-
orthonormal basis `basis` satisfying `podRelFrobErrorSq svd.s rank ≤ ξ ^ 2`, and matching
`podEddingtonMode` / `+`/`-` `podBoundaryMode` identically. -/
theorem computeOfflineRom_spec {G M X X_f C N : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (nΓPlus nΓMinus : Fin X → Fin C → EuclideanSpace ℝ (Fin 3))
    (dt_snap : Fin N → ℝ) (A : Matrix (Fin (G * M * X * C)) (Fin N) ℝ)
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ) (ξ : ℝ) :
    let off := computeOfflineRom (G := G) w S Ω nΓPlus nΓMinus dt_snap A φ_hist ξ
    let Ahat := weightedSnapshotMatrix (scbWeightDiagFlat G w S) dt_snap A
    off.svd.IsOrderedThinSVD Ahat ∧
      Matrix.IsQOrthonormal (scbWeightMatrix G w S) off.basis ∧
      podRelFrobErrorSq off.svd.s off.rank ≤ ξ ^ 2 ∧
      off.phiSnapshots = phiSnapshotMatrix φ_hist ∧
      off.eddModes = podEddingtonMode w Ω off.basis ∧
      off.bndModesPlus = podBoundaryMode w Ω nΓPlus off.basis ∧
      off.bndModesMinus = podBoundaryMode w Ω nΓMinus off.basis := by
  intro off Ahat
  have hthin : off.svd.IsOrderedThinSVD Ahat := Matrix.isOrderedThinSVD_canonicalThinSVD Ahat
  have hsvd := ((Matrix.CompactSVD.isOrderedThinSVD_iff off.svd Ahat).mp hthin).1
  exact ⟨hthin, isQOrthonormal_scbPodBasisMatrix_trunc hw hS hsvd off.rank_le,
    podRelFrobErrorSq_minimalPodRank_le off.svd.s ξ, rfl, rfl, rfl, rfl⟩

/-- Reconstructing the FV boundary grid from precomputed offline `bndModesPlus`/`bndModesMinus` on
`rectNormalPlus3D`/`rectNormalMinus3D` equals `fvBoundaryGridOfPod` identically. -/
theorem fvBoundaryGridOfModes_computeOfflineRom {G M X X_f N : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin 4 → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (dt_snap : Fin N → ℝ) (A : Matrix (Fin (G * M * X * 4)) (Fin N) ℝ)
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ) (ξ : ℝ)
    (Λ : Fin (computeOfflineRom (G := G) w S Ω rectNormalPlus3D rectNormalMinus3D
      dt_snap A φ_hist ξ).rank → ℝ) :
    let off := computeOfflineRom (G := G) w S Ω rectNormalPlus3D rectNormalMinus3D
      dt_snap A φ_hist ξ
    fvBoundaryGridOfModes Λ off.bndModesPlus off.bndModesMinus =
      fvBoundaryGridOfPod w Ω off.basis Λ :=
  fvBoundaryGridOfModes_eq_fvBoundaryGridOfPod w Ω _ Λ

/-- Coupled online ROM outer-iteration state `(\Lambda^{n(s)}, U_{\mathrm{fv}}^{n(s)}, T^{n(s)})`
in Algorithm 1. -/
@[ext]
structure ROMOuterState (G Nx Ny k : ℕ) where
  /-- POD expansion coordinate vector `\Lambda^{n(s)}`. -/
  coords : Fin k → ℝ
  /-- Multigroup 2D FV radiation energy and flux grid unknowns `U_{\mathrm{fv}}^{n(s)}`. -/
  fvUnknowns : Fin G → Fin (Nx * Ny) → FVCellUnknowns
  /-- Cell-average material temperature `T^{n(s)}`. -/
  temp : Fin (Nx * Ny) → ℝ

/-- Closed-form Petrov–Galerkin NBTE outer solve (Algorithm 1, lines 1269–1272) driven
by the current temperature estimate `T_in` and normalized moment `c E_{\mathrm{fv,in}}`. -/
@[expose] noncomputable def romNBTEUpdate {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4)
    (c dt : ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (U_fv_prev U_fv_in : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (T_in : Fin (Nx * Ny) → ℝ) : Fin k → ℝ :=
  let κ := fun g i ↦ κ_fn g (T_in i)
  let B := fun g i ↦ B_fn g (T_in i)
  let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
  let φ_in := fun g i ↦ c * (U_fv_in g i).energyCell
  let Ω₂ := fun m ↦ projDir2D (Ω m)
  let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
  let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_prev φ_in
  let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_in
  let Qbar_h := nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_in B) φ_in I_inPlus I_inMinus
  pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k

/-- One full coupled outer-inner iteration step of **Algorithm 1**
transforming `(Λ, U_fv, T)` into `(Λ', U_fv', T')`: for `s = 0` it holds closures fixed and
solves the coupled inner LOQD + grey MEB system; for `s > 0` it solves the PG-NBTE at `(U_fv, T)`,
updates POD Eddington and boundary closures, and solves the coupled inner LOQD + grey MEB system
for `(U_fv', T')`. -/
def IsROMOuterStep {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (s : ℕ) (state_in state_out : ROMOuterState G Nx Ny k) : Prop :=
  (if s = 0 then state_out.coords = state_in.coords
   else
     let κ := fun g i ↦ κ_fn g (state_in.temp i)
     let B := fun g i ↦ B_fn g (state_in.temp i)
     let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
     let φ_in := fun g i ↦ c * (state_in.fvUnknowns g i).energyCell
     let Ω₂ := fun m ↦ projDir2D (Ω m)
     let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
     let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_prev φ_in
     let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_in
     let Qbar_h := nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_in B) φ_in I_inPlus I_inMinus
     SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h
       Ibar_prev U_k state_out.coords) ∧
  SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev state_out.fvUnknowns
    (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k state_out.coords g i α))
    (fvBoundaryGridOfPod w Ω U_k state_out.coords) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
    T_prev state_out.temp ε

/-- For `s > 0` with `W.PosDef`, `IsUnit (T_h + Lbar_h)`, and `W`-orthonormal `U_k`, any
Algorithm 1 transition produces `state_out.coords = romNBTEUpdate ... state_in`. -/
theorem isROMOuterStep_coords_eq_romNBTEUpdate {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ} (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) {s : ℕ} (hs : 0 < s) {state_in state_out : ROMOuterState G Nx Ny k}
    (hTL : IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt +
      nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (state_in.temp i))
        (fun g i ↦ c * (state_in.fvUnknowns g i).energyCell)))
    (hstep : IsROMOuterStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      T_prev U_fv_prev ε s state_in state_out) :
    state_out.coords = romNBTEUpdate mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      U_fv_prev state_in.fvUnknowns state_in.temp := by
  have hproj := hstep.1
  simp only [hs.ne', ↓reduceIte] at hproj
  exact (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords _ _ _
    (isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU) _).mp hproj

/-- For `s ≥ 1` (`s_max = 1`) on a single-cell 4-corner SCB mesh, `romNBTEUpdate` together with
any converged `(U_fv_out, T_out)` forms a valid step. -/
theorem romOuterStep_single_outer_iter {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (hw_mesh : mesh.IsWellFormed)
    (hnp : ∀ i α, mesh.neighborPlus i α = none) (hnm : ∀ i α, mesh.neighborMinus i α = none)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {c dt : ℝ} (aR dx dy : ℝ) (hc : 0 < c) (hdt : 0 < dt)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal (scbWeightMatrix G w mesh.area) U_k)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) {s : ℕ} (hs : 0 < s) (state_in : ROMOuterState G Nx Ny k)
    (hκ : ∀ g i, 0 ≤ κ_fn g (state_in.temp i))
    {U_fv_out : Fin G → Fin (Nx * Ny) → FVCellUnknowns} {T_out : Fin (Nx * Ny) → ℝ}
    (hlo :
      let Λ_next := romNBTEUpdate mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus
        (scbWeightMatrix G w mesh.area) U_k Ibar_prev U_fv_prev
        state_in.fvUnknowns state_in.temp
      SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_out
        (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ_next g i α))
        (fvBoundaryGridOfPod w Ω U_k Λ_next)
        (fvInflowGridOfCorner w Ω I_inPlus I_inMinus) T_prev T_out ε) :
    let W := scbWeightMatrix G w mesh.area
    let Λ_next := romNBTEUpdate mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      U_fv_prev state_in.fvUnknowns state_in.temp
    IsROMOuterStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      T_prev U_fv_prev ε s state_in ⟨Λ_next, U_fv_out, T_out⟩ := by
  intro W Λ_next
  refine ⟨?_, hlo⟩
  simp only [hs.ne', ↓reduceIte]
  have hW : W.PosDef := posDef_scbWeightMatrix G hw hw_mesh.area_pos
  have hTL := isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell mesh hw_mesh hc hdt
    (fun m ↦ projDir2D (Ω m)) (fun g i ↦ κ_fn g (state_in.temp i)) hκ
    (fun g i ↦ c * (state_in.fvUnknowns g i).energyCell) hnp hnm
  exact (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords _ _ _
    (isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU) _).mpr rfl

/-- **Coupled Fixed-Point Equivalence for Algorithm 1** (`s > 0`):
a coupled ROM state `(Λ, U_fv, T)` satisfies `SatisfiesROMTimeStep` if and only if it is a
fixed point of `IsROMOuterStep`. -/
theorem satisfiesROMTimeStep_iff_fixedPoint_isROMOuterStep {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) {s : ℕ} (hs : 0 < s) (state : ROMOuterState G Nx Ny k) :
    SatisfiesROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        T_prev state.temp ε U_fv_prev state.fvUnknowns state.coords ↔
      IsROMOuterStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        T_prev U_fv_prev ε s state state := by
  simp only [IsROMOuterStep, hs.ne', ↓reduceIte]
  exact ⟨fun h ↦ ⟨h.nbte_proj, h.lowOrder⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Exact FOM–ROM Consistency and Uniqueness on `range(U_k)`**: if a FOM solution `Ibar_curr`
lies in the column space of a `W`-orthonormal basis `U_k` (`Ibar_curr = U_k *ᵥ Λ`) with `W.PosDef`
and invertible `T_h + Lbar_h`, then `Λ` is the unique Petrov–Galerkin solution and unique ROM
coordinate vector, gives zero NBTE residual, reproduces the exact discrete Eddington tensor and
boundary factor, and solves `SatisfiesROMTimeStep` with identical temperature and FV moments. -/
theorem rom_reproduces_fom_of_mem_podRange {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) {c aR dt dx dy : ℝ} {w : Fin M → ℝ}
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (nΓ : Fin (Nx * Ny) → Fin 4 → EuclideanSpace ℝ (Fin 3))
    {κ_fn B_fn : Fin G → ℝ → ℝ}
    {I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ}
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    {Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ}
    {T_prev T_curr : Fin (Nx * Ny) → ℝ} {ε : ℝ → ℝ}
    {U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns}
    (hTL : IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt +
      nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (T_curr i)) (fun g i ↦ c * (U_fv_curr g i).energyCell)))
    (hfom : SatisfiesFOMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
      Ibar_prev Ibar_curr T_prev T_curr ε U_fv_prev U_fv_curr)
    {Λ : Fin k → ℝ} (hmem : Ibar_curr = U_k *ᵥ Λ) :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
    let φ_curr := fun g i ↦ c * (U_fv_curr g i).energyCell
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
    let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_prev φ_curr
    let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_curr
    let Qbar_h := nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_curr B) φ_curr I_inPlus I_inMinus
    SatisfiesROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ ∧
      nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) = 0 ∧
      (∀ g i α, podEddingtonExpansion w Ω U_k Λ g i α =
        discreteEddingtonOp w Ω Ibar_curr g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓ U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓ Ibar_curr g i α) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
          T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ' → Λ' = Λ) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
          Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ' → Λ' = Λ) := by
  intro κ B φ_prev φ_curr Ω₂ T_h Tbar_h Lbar_h Qbar_h
  have hres0 : nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [← hmem, nbteResidual_scb_eq_zero_iff]; exact hfom.nbte_fom
  have hproj : SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ := by
    rw [satisfiesProjectedNBTE_iff, hres0, Matrix.mulVec_zero]
  have hlo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε := by
    have hed_eq : fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α) =
        fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α) := by
      ext g i <;> simp only [fvEddingtonGridOfCorner,
        (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i _).1]
    have hbf_eq := fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range w Ω U_k hmem
    rw [hed_eq, hbf_eq]
    exact hfom.lowOrder
  have huniq_proj : ∀ Λ' : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ' → Λ' = Λ := fun Λ' hΛ' ↦
    ((existsUnique_satisfiesProjectedNBTE Tbar_h Qbar_h Ibar_prev hW hTL hU).unique hΛ' hproj)
  refine ⟨⟨hproj, hlo⟩, hres0,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).2,
    huniq_proj, fun Λ' hΛ' ↦ huniq_proj Λ' hΛ'.nbte_proj⟩

end MultilevelROMCoupling

attribute [nolint defsWithUnderscore] phiSnapshotMatrix discreteEddingtonOp discreteBoundaryFactorOp
  fvEddingtonGridOfCorner fvUnitX fvUnitY discreteInflowFluxOp fvInflowGridOfCorner podModeVec
  podEddingtonMode podBoundaryMode podEddingtonExpansion podBoundaryExpansion
  paperConstCoeffEddingtonExpansion paperConstCoeffBoundaryExpansion rectNormalPlus3D
  rectNormalMinus3D fvBoundaryGridOfModes fvBoundaryGridOfPod fvBoundaryGridOfHo
  SatisfiesDiscreteMultigroupLOQDOp SatisfiesDiscreteGreyLOQDOp SatisfiesDiscreteGreyMEBOp
  fvMomentState fvMultigroupLOQDOp fvMultigroupLOQDSource fvGreyLOQDOp fvGreyLOQDSource
  OfflineRomData.rank OfflineRomData.phiSnapshots OfflineRomData.svd OfflineRomData.basis
  OfflineRomData.eddModes OfflineRomData.bndModesPlus OfflineRomData.bndModesMinus computeOfflineRom
  ROMOuterState.coords ROMOuterState.fvUnknowns ROMOuterState.temp romNBTEUpdate IsROMOuterStep

end Papers.arxiv_2308_15375
