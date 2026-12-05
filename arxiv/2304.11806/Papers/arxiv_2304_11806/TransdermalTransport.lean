module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random
   Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of
   Alcohol", arXiv:2304.11806 (v1), https://arxiv.org/abs/2304.11806. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11806.ParabolicSystems
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Interval.Density
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Application to the Transdermal Transport of Alcohol

Formalizes Section 6 (`\label{sec:6}`, lines 664–788) of Asserian, Luczak, and Rosen
(`arXiv:2304.11806v1`):
- The Gelfand triple `V = H^1(0, 1) ↪ H = L^2(0, 1) ↪ V^* = H^{-1}(0, 1)` realized via
  `TauCeti.W1p volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2` and `Lp ℝ 2 (volume.restrict (Set.Ioo 0 1))`,
  together with bounded boundary trace functionals `φ ↦ φ(0)` and `φ ↦ φ(1)` (`main.tex:669`).
- Weak parabolic system operators (`main.tex:673-678`): the Robin-type diffusion bilinear form
  `a(q; φ, ψ) = ∫₀¹ q₁ φ'(η) ψ'(η) dη + φ(0) ψ(0)`, the dermal-boundary input operator
  `⟨B(q) u, ψ⟩_{V^*,V} = q₂ u₀ ψ(1)`, and the surface-concentration output operator
  `C(q) ψ = ψ(0)`.
- Verification of assumptions **C1–C3** and uniform operator-norm continuity of `B(q)` and `C(q)`
  on any compact parameter subset `Q ⊆ ℝ₊ × ℝ₊` (`main.tex:679`).
- Uniform-mesh linear spline ("hat" / "chapeau") subspaces `V^N`, linear independence,
  verification of **C4** (`GalerkinApproxC4`) under standard Lean axioms (`main.tex:688`),
  and deduction of **B1** (`transdermal_galerkin_satisfies_B1`).
- Tikhonov-regularized 2D grid objective (`main.tex:724`), cross-validation error functionals
  `RMSE_i`, `NRMSE_i`, and `NRMSE_{mean}` (`main.tex:777-788`), and a joint non-vacuity witness
  on `Q = [1/2, 2] × [1/2, 2]`.

## Main declarations

* `Papers.«arxiv-2304.11806».TransdermalH` / `TransdermalV` / `transdermalEmbed`: Sobolev Gelfand
  triple `H^1(0, 1) ↪ L^2(0, 1) ↪ H^{-1}(0, 1)`.
* `Papers.«arxiv-2304.11806».transdermalEvalZeroL` / `transdermalEvalOneL`: Boundary trace
  functionals `φ ↦ φ(0)` and `φ ↦ φ(1)` on `H^1(0, 1)`.
* `Papers.«arxiv-2304.11806».transdermalForm` / `transdermalInputOp` / `transdermalOutputOp`:
  Weak form `a(q; ·, ·)`, input operator `B(q)`, and output operator `C`.
* `Papers.«arxiv-2304.11806».transdermal_satisfies_C1` / `transdermal_satisfies_C2` /
  `transdermal_satisfies_C3`: Verification of **C1–C3** on compact `Q ⊆ ℝ₊ × ℝ₊`.
* `Papers.«arxiv-2304.11806».hatBasis` / `hatBasisW1p` / `linearSplineSubspace`: Uniform-mesh
  linear spline basis and finite-dimensional subspaces `V^N`.
* `Papers.«arxiv-2304.11806».transdermal_satisfies_C4`: Verification of **C4** for `V^N`.
* `Papers.«arxiv-2304.11806».transdermal_galerkin_satisfies_B1`: Verification of **B1** for the
  linear-spline Galerkin discretization.
* `Papers.«arxiv-2304.11806».regularizedGridLoss`: Tikhonov-regularized 2D grid least-squares
  objective (`main.tex:724`).
* `Papers.«arxiv-2304.11806».rmse` / `nrmse` / `nrmseMean`: Cross-validation error metrics.
* `Papers.«arxiv-2304.11806».transdermal_nonvacuity_witness`: Simultaneous realization of **C1–C4**
  and **B1** on `Q = [1/2, 2] × [1/2, 2]`.

## Source correspondence

* Section 6 (`\label{sec:6}`, lines 664–788) and equations `(\ref{eq.1})`–`(\ref{eq.5})`
  (lines 165–172) of `main.tex` (`arXiv:2304.11806v1`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators InnerProductSpace Interval

namespace Papers.arxiv_2304_11806

section GelfandTripleAndTraces

/-- The open unit interval `(0, 1)` representing dimensionless epidermal depth `η ∈ (0, 1)`
(`main.tex:166, 669`). -/
abbrev unitIntervalOpen : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The state Hilbert space `H = L^2(0, 1)` (`main.tex:669`). -/
abbrev TransdermalH : Type :=
  Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The variational Sobolev Hilbert space `V = H^1(0, 1)` (`main.tex:669`). -/
abbrev TransdermalV : Type :=
  TauCeti.W1p volume unitIntervalOpen 2

/-- The canonical dense continuous embedding `ι : V →L[ℝ] H` mapping `φ ∈ H^1(0, 1)` to its
`L^2(0, 1)` equivalence class (`main.tex:669`). -/
@[expose] def transdermalEmbed : TransdermalV →L[ℝ] TransdermalH :=
  TauCeti.W1p.valueL

@[simp]
theorem transdermalEmbed_apply (φ : TransdermalV) :
    transdermalEmbed φ = TauCeti.W1p.value φ :=
  TauCeti.W1p.valueL_apply φ

/-- The Gelfand embedding `ι : H^1(0, 1) →L[ℝ] L^2(0, 1)` is injective. -/
theorem injective_transdermalEmbed : Function.Injective transdermalEmbed := by
  intro φ ψ h
  simp only [transdermalEmbed_apply] at h
  exact TauCeti.W1p.ext_value h

/-- The Gelfand embedding `ι : H^1(0, 1) →L[ℝ] L^2(0, 1)` has dense range (already via
`H^1_0(0, 1)`). -/
theorem denseRange_transdermalEmbed : DenseRange transdermalEmbed := by
  have h0 : DenseRange (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)) :=
    TauCeti.W1p0.denseRange_valueL_two
  refine h0.mono ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨(u : TransdermalV), ?_⟩
  rw [transdermalEmbed_apply, TauCeti.W1p0.valueL_apply]

/-- `H^1(0, 1) ↪ L^2(0, 1) ↪ H^{-1}(0, 1)` forms a Gelfand triple (`main.tex:669`). -/
theorem transdermal_gelfandTriple :
    Function.Injective transdermalEmbed ∧
      Function.Injective transdermalEmbed.gelfandDual ∧
      ∀ (h : TransdermalH) (ψ : TransdermalV),
        transdermalEmbed.gelfandDual h ψ = ⟪h, transdermalEmbed ψ⟫_ℝ :=
  gelfandTriple_embeddings injective_transdermalEmbed denseRange_transdermalEmbed

private lemma unitInterval_trace_const_eq_two :
    (((1 - (0 : ℝ))⁻¹ + 1) *
      (ENNReal.ofReal (1 - (0 : ℝ)) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) = 2 := by
  norm_num

/-- Continuous boundary evaluation `φ ↦ φ(0)` at the skin surface `η = 0` (`main.tex:671-677`). -/
@[expose] def transdermalEvalZeroL : TransdermalV →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨0, left_mem_Icc.2 zero_le_one⟩
      map_add' := fun φ ψ ↦ by
        rw [map_add, ContinuousMap.add_apply]
      map_smul' := fun c φ ↦ by
        rw [map_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
    2
    fun φ ↦ by
      have h1 :
          ‖TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨0, left_mem_Icc.2 zero_le_one⟩‖ ≤
            ‖TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      have h2 := TauCeti.W1p.norm_intervalRepresentativeL_le (p := 2) zero_lt_one φ
      rw [unitInterval_trace_const_eq_two] at h2
      exact h1.trans h2

/-- Continuous boundary evaluation `φ ↦ φ(1)` at the epidermal-dermal interface `η = 1`
(`main.tex:676`). -/
@[expose] def transdermalEvalOneL : TransdermalV →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨1, right_mem_Icc.2 zero_le_one⟩
      map_add' := fun φ ψ ↦ by
        rw [map_add, ContinuousMap.add_apply]
      map_smul' := fun c φ ↦ by
        rw [map_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
    2
    fun φ ↦ by
      have h1 :
          ‖TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨1, right_mem_Icc.2 zero_le_one⟩‖ ≤
            ‖TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      have h2 := TauCeti.W1p.norm_intervalRepresentativeL_le (p := 2) zero_lt_one φ
      rw [unitInterval_trace_const_eq_two] at h2
      exact h1.trans h2

@[simp]
theorem transdermalEvalZeroL_apply (φ : TransdermalV) :
    transdermalEvalZeroL φ =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨0, left_mem_Icc.2 zero_le_one⟩ := rfl

@[simp]
theorem transdermalEvalOneL_apply (φ : TransdermalV) :
    transdermalEvalOneL φ =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨1, right_mem_Icc.2 zero_le_one⟩ := rfl

/-- Operator norm bound `‖φ ↦ φ(0)‖ ≤ 2` from the 1D Sobolev embedding `H^1(0, 1) ↪ C([0, 1])`. -/
theorem norm_transdermalEvalZeroL_le : ‖transdermalEvalZeroL‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- Operator norm bound `‖φ ↦ φ(1)‖ ≤ 2` from the 1D Sobolev embedding `H^1(0, 1) ↪ C([0, 1])`. -/
theorem norm_transdermalEvalOneL_le : ‖transdermalEvalOneL‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- Pointwise trace bound `|φ(0)| ≤ 2 ‖φ‖_{H^1(0, 1)}`. -/
theorem abs_transdermalEvalZeroL_le (φ : TransdermalV) :
    |transdermalEvalZeroL φ| ≤ 2 * ‖φ‖ := by
  simpa [Real.norm_eq_abs] using
    (transdermalEvalZeroL.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right norm_transdermalEvalZeroL_le (norm_nonneg φ))

/-- Pointwise trace bound `|φ(1)| ≤ 2 ‖φ‖_{H^1(0, 1)}`. -/
theorem abs_transdermalEvalOneL_le (φ : TransdermalV) :
    |transdermalEvalOneL φ| ≤ 2 * ‖φ‖ := by
  simpa [Real.norm_eq_abs] using
    (transdermalEvalOneL.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right norm_transdermalEvalOneL_le (norm_nonneg φ))

end GelfandTripleAndTraces

section WeakOperatorsAndHypothesesC1C3

/-- Weak spatial derivative operator `φ ↦ φ'` from `H^1(0, 1)` to `L^2(0, 1)`. -/
@[expose] def transdermalGradL : TransdermalV →L[ℝ] TransdermalH :=
  TauCeti.W1p.gradientL

/-- The parameter-dependent weak bilinear form `a(q; φ, ψ)` (`main.tex:675`):
`a(q; φ, ψ) = ∫₀¹ q₁ φ'(η) ψ'(η) dη + φ(0) ψ(0)`. -/
@[expose] def transdermalForm (q : ℝ × ℝ) : TransdermalV →L[ℝ] TransdermalV →L[ℝ] ℝ :=
  q.1 • (transdermalGradL.gelfandDual.comp transdermalGradL) +
    transdermalEvalZeroL.smulRight transdermalEvalZeroL

@[simp]
theorem transdermalForm_apply (q : ℝ × ℝ) (φ ψ : TransdermalV) :
    transdermalForm q φ ψ =
      q.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
        (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ +
        transdermalEvalZeroL φ * transdermalEvalZeroL ψ := by
  simp only [transdermalForm, transdermalGradL, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [TauCeti.W1p.gradientL_apply φ, TauCeti.W1p.gradientL_apply ψ]

/-- Integral representation of `transdermalForm` matching `main.tex:675`:
`a(q; φ, ψ) = ∫ η in (0, 1), q₁ φ'(η) ψ'(η) + φ(0) ψ(0)`. -/
theorem transdermalForm_eq_setIntegral (q : ℝ × ℝ) (φ ψ : TransdermalV) :
    transdermalForm q φ ψ =
      (∫ η in Set.Ioo (0 : ℝ) 1,
        q.1 * ((TauCeti.W1p.gradient φ : TransdermalH) η *
          (TauCeti.W1p.gradient ψ : TransdermalH) η)) +
        transdermalEvalZeroL φ * transdermalEvalZeroL ψ := by
  rw [transdermalForm_apply, L2.inner_def]
  change (q.1 * ∫ η : ℝ in Set.Ioo (0 : ℝ) 1,
      ⟪(TauCeti.W1p.gradient φ : TransdermalH) η,
        (TauCeti.W1p.gradient ψ : TransdermalH) η⟫_ℝ) +
    transdermalEvalZeroL φ * transdermalEvalZeroL ψ = _
  rw [← integral_const_mul (r := q.1)
    (f := fun η : ℝ ↦
      ⟪(TauCeti.W1p.gradient φ : TransdermalH) η,
        (TauCeti.W1p.gradient ψ : TransdermalH) η⟫_ℝ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  simp [mul_comm]

/-- The parameter-dependent boundary input operator `B(q) : ℝ^1 →L[ℝ] V^*` (`main.tex:676`):
`⟨B(q) u, ψ⟩_{V^*,V} = q₂ u₀ ψ(1)`. -/
@[expose] def transdermalInputOp (q : ℝ × ℝ) : (Fin 1 → ℝ) →L[ℝ] StrongDual ℝ TransdermalV :=
  (q.2 • ContinuousLinearMap.proj (0 : Fin 1)).smulRight transdermalEvalOneL

@[simp]
theorem transdermalInputOp_apply (q : ℝ × ℝ) (u : Fin 1 → ℝ) (ψ : TransdermalV) :
    transdermalInputOp q u ψ = q.2 * u 0 * transdermalEvalOneL ψ := by
  simp [transdermalInputOp, mul_assoc]

/-- The skin-surface TAC output operator `C ψ = ψ(0)` (`main.tex:677`). -/
@[expose] def transdermalOutputOp : TransdermalV →L[ℝ] ℝ :=
  transdermalEvalZeroL

@[simp]
theorem transdermalOutputOp_apply (ψ : TransdermalV) :
    transdermalOutputOp ψ = transdermalEvalZeroL ψ := rfl

/-- Constant-in-`q` output operator family `C(q) = C` (`main.tex:677`). -/
@[expose] def transdermalOutputOpParam (_q : ℝ × ℝ) : TransdermalV →L[ℝ] ℝ :=
  transdermalOutputOp

@[simp]
theorem transdermalOutputOpParam_apply (q : ℝ × ℝ) (ψ : TransdermalV) :
    transdermalOutputOpParam q ψ = transdermalEvalZeroL ψ := rfl

/-- Explicit boundedness constant `α₀ = q₁_max + 4` for `transdermalForm` whenever
`0 ≤ q.1.1 ≤ q₁_max` on `Q_set` (`main.tex:591-594, 679`). -/
theorem transdermalForm_boundedC1 {Q_set : Set (ℝ × ℝ)} {q₁_max : ℝ}
    (hq_nn : ∀ q : Q_set, 0 ≤ q.1.1) (hq_le : ∀ q : Q_set, q.1.1 ≤ q₁_max) :
    ∀ (q : Q_set) (φ ψ : TransdermalV),
      |transdermalForm q.1 φ ψ| ≤ (q₁_max + 4) * ‖φ‖ * ‖ψ‖ := by
  intro q φ ψ
  rw [transdermalForm_apply]
  have h1 :
      |q.1.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
        (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ| ≤
      q₁_max * ‖φ‖ * ‖ψ‖ := by
    rw [abs_mul, abs_of_nonneg (hq_nn q)]
    have hinner :
        |⟪(TauCeti.W1p.gradient φ : TransdermalH),
          (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ| ≤
        ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ *
          ‖(TauCeti.W1p.gradient ψ : TransdermalH)‖ :=
      abs_real_inner_le_norm _ _
    have hgrad :
        ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ *
          ‖(TauCeti.W1p.gradient ψ : TransdermalH)‖ ≤ ‖φ‖ * ‖ψ‖ :=
      mul_le_mul (TauCeti.W1p.norm_gradient_le φ) (TauCeti.W1p.norm_gradient_le ψ)
        (norm_nonneg _) (norm_nonneg _)
    calc q.1.1 * |⟪(TauCeti.W1p.gradient φ : TransdermalH),
            (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ|
        ≤ q.1.1 * (‖φ‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (hinner.trans hgrad) (hq_nn q)
      _ ≤ q₁_max * (‖φ‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_right (hq_le q) (by positivity)
      _ = q₁_max * ‖φ‖ * ‖ψ‖ := by ring
  have h2 : |transdermalEvalZeroL φ * transdermalEvalZeroL ψ| ≤ 4 * ‖φ‖ * ‖ψ‖ := by
    rw [abs_mul]
    calc |transdermalEvalZeroL φ| * |transdermalEvalZeroL ψ|
        ≤ (2 * ‖φ‖) * (2 * ‖ψ‖) :=
          mul_le_mul (abs_transdermalEvalZeroL_le φ) (abs_transdermalEvalZeroL_le ψ)
            (abs_nonneg _) (by positivity)
      _ = 4 * ‖φ‖ * ‖ψ‖ := by ring
  calc |q.1.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
          (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ +
          transdermalEvalZeroL φ * transdermalEvalZeroL ψ|
      ≤ |q.1.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
          (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ| +
          |transdermalEvalZeroL φ * transdermalEvalZeroL ψ| := abs_add_le _ _
    _ ≤ q₁_max * ‖φ‖ * ‖ψ‖ + 4 * ‖φ‖ * ‖ψ‖ := add_le_add h1 h2
    _ = (q₁_max + 4) * ‖φ‖ * ‖ψ‖ := by ring

/-- **Verification of C1** (`main.tex:679`): on any compact subset `Q_set ⊆ ℝ₊ × ℝ₊`,
`transdermalForm` satisfies uniform boundedness **C1**. -/
theorem transdermal_satisfies_C1 (Q_set : Set (ℝ × ℝ)) [CompactSpace Q_set]
    (hQ_pos : ∀ q : Q_set, 0 < q.1.1 ∧ 0 < q.1.2) :
    ∃ α₀ : ℝ, ∀ (q : Q_set) (φ ψ : TransdermalV),
      |transdermalForm q.1 φ ψ| ≤ α₀ * ‖φ‖ * ‖ψ‖ := by
  have hcont : Continuous (fun q : Q_set ↦ q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0 + 4, transdermalForm_boundedC1 (fun q ↦ (hQ_pos q).1.le) fun q ↦ ?_⟩
  have hq : |q.1.1| ≤ M := by simpa [Real.norm_eq_abs] using hM q (Set.mem_univ q)
  exact (le_abs_self _).trans (hq.trans (le_max_left _ _))

/-- Explicit Gårding coercivity constants `λ₀ = μ₀ = q₁_min > 0` for `transdermalForm` whenever
`0 < q₁_min ≤ q.1.1` on `Q_set` (`main.tex:595-598, 679`). -/
theorem transdermalForm_coerciveC2 {Q_set : Set (ℝ × ℝ)} {q₁_min : ℝ}
    (hq_pos : 0 < q₁_min) (hq_ge : ∀ q : Q_set, q₁_min ≤ q.1.1) :
    0 < q₁_min ∧ ∀ (q : Q_set) (φ : TransdermalV),
      q₁_min * ‖φ‖ ^ 2 ≤ transdermalForm q.1 φ φ + q₁_min * ‖transdermalEmbed φ‖ ^ 2 := by
  refine ⟨hq_pos, fun q φ ↦ ?_⟩
  rw [transdermalForm_apply, transdermalEmbed_apply, real_inner_self_eq_norm_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hgrad :
      q₁_min * ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ ^ 2 ≤
        q.1.1 * ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hq_ge q) (sq_nonneg _)
  have hbdry : 0 ≤ transdermalEvalZeroL φ * transdermalEvalZeroL φ := mul_self_nonneg _
  have hdist :
      q₁_min * (‖TauCeti.W1p.value φ‖ ^ 2 + ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ ^ 2) =
        q₁_min * ‖TauCeti.W1p.value φ‖ ^ 2 +
          q₁_min * ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ ^ 2 := by ring
  linarith

/-- **Verification of C2** (`main.tex:679`): on any compact subset `Q_set ⊆ ℝ₊ × ℝ₊`,
`transdermalForm` satisfies Gårding coercivity **C2** with respect to `transdermalEmbed`. -/
theorem transdermal_satisfies_C2 (Q_set : Set (ℝ × ℝ)) [CompactSpace Q_set]
    (hQ_pos : ∀ q : Q_set, 0 < q.1.1 ∧ 0 < q.1.2) :
    ∃ lam₀ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (q : Q_set) (φ : TransdermalV),
      μ₀ * ‖φ‖ ^ 2 ≤ transdermalForm q.1 φ φ + lam₀ * ‖transdermalEmbed φ‖ ^ 2 := by
  by_cases hne : Nonempty Q_set
  · have hcont : Continuous (fun q : Q_set ↦ q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    obtain ⟨q_min, _, hq_min⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    refine ⟨q_min.1.1, q_min.1.1, transdermalForm_coerciveC2 (hQ_pos q_min).1 fun q ↦ ?_⟩
    exact hq_min (Set.mem_univ q)
  · refine ⟨1, 1, zero_lt_one, fun q ↦ False.elim (hne ⟨q⟩)⟩

/-- **Verification of C3** (`main.tex:599, 679`): `q ↦ transdermalForm q.1` is globally
`1`-Lipschitz in the bilinear operator norm on any `Q_set : Set (ℝ × ℝ)`. -/
theorem transdermal_satisfies_C3 (Q_set : Set (ℝ × ℝ)) :
    ∀ (q₁ q₂ : Q_set) (φ ψ : TransdermalV),
      |transdermalForm q₁.1 φ ψ - transdermalForm q₂.1 φ ψ| ≤ dist q₁ q₂ * ‖φ‖ * ‖ψ‖ := by
  intro q₁ q₂ φ ψ
  simp only [transdermalForm_apply]
  have heq :
      (q₁.1.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
          (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ +
          transdermalEvalZeroL φ * transdermalEvalZeroL ψ) -
        (q₂.1.1 * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
          (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ +
          transdermalEvalZeroL φ * transdermalEvalZeroL ψ) =
      (q₁.1.1 - q₂.1.1) * ⟪(TauCeti.W1p.gradient φ : TransdermalH),
        (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ := by ring
  rw [heq, abs_mul, ← Real.dist_eq]
  have hdist : dist q₁.1.1 q₂.1.1 ≤ dist q₁ q₂ :=
    le_max_left (dist q₁.1.1 q₂.1.1) (dist q₁.1.2 q₂.1.2)
  have hinner :
      |⟪(TauCeti.W1p.gradient φ : TransdermalH),
        (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ| ≤
      ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ *
        ‖(TauCeti.W1p.gradient ψ : TransdermalH)‖ :=
    abs_real_inner_le_norm _ _
  have hgrad :
      ‖(TauCeti.W1p.gradient φ : TransdermalH)‖ *
        ‖(TauCeti.W1p.gradient ψ : TransdermalH)‖ ≤ ‖φ‖ * ‖ψ‖ :=
    mul_le_mul (TauCeti.W1p.norm_gradient_le φ) (TauCeti.W1p.norm_gradient_le ψ)
      (norm_nonneg _) (norm_nonneg _)
  calc dist q₁.1.1 q₂.1.1 *
          |⟪(TauCeti.W1p.gradient φ : TransdermalH),
            (TauCeti.W1p.gradient ψ : TransdermalH)⟫_ℝ|
      ≤ dist q₁ q₂ * (‖φ‖ * ‖ψ‖) :=
        mul_le_mul hdist (hinner.trans hgrad) (abs_nonneg _) dist_nonneg
    _ = dist q₁ q₂ * ‖φ‖ * ‖ψ‖ := by ring

/-- Parameter-Lipschitz bound `‖A^N(q₁) - A^N(q₂)‖ ≤ dist q₁ q₂` for the Galerkin semidiscrete
operator induced by `transdermalForm` on any finite-dimensional subspace `W ≤ H^1(0, 1)`. -/
theorem norm_transdermalGalerkinOperatorA_sub_le
    (W : Submodule ℝ TransdermalV) [FiniteDimensional ℝ W]
    (Q_set : Set (ℝ × ℝ)) (q₁ q₂ : Q_set) :
    ‖galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₁ -
        galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₂‖ ≤
      dist q₁ q₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun w₁ ↦ ?_
  set d :=
    (galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₁ -
      galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₂) w₁
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0, norm_zero]
    positivity
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have hinner :
        ⟪d, d⟫_ℝ =
          transdermalForm q₂.1 (w₁ : TransdermalV) (d : TransdermalV) -
            transdermalForm q₁.1 (w₁ : TransdermalV) (d : TransdermalV) := by
      have h1 :
          ⟪(galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₁ w₁ : TransdermalV),
            (d : TransdermalV)⟫_ℝ =
          -transdermalForm q₁.1 (w₁ : TransdermalV) (d : TransdermalV) :=
        inner_galerkinOperatorA_eq W _ q₁ w₁ d
      have h2 :
          ⟪(galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₂ w₁ : TransdermalV),
            (d : TransdermalV)⟫_ℝ =
          -transdermalForm q₂.1 (w₁ : TransdermalV) (d : TransdermalV) :=
        inner_galerkinOperatorA_eq W _ q₂ w₁ d
      have hcoe :
          (d : TransdermalV) =
            (galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₁ w₁ : TransdermalV) -
              (galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1) q₂ w₁ : TransdermalV) :=
        rfl
      rw [Submodule.coe_inner (x := d) (y := d)]
      nth_rw 1 [hcoe]
      rw [inner_sub_left, h1, h2]
      ring
    have hmul : ‖d‖ * ‖d‖ ≤ (dist q₁ q₂ * ‖w₁‖) * ‖d‖ := by
      calc ‖d‖ * ‖d‖ = ⟪d, d⟫_ℝ := (real_inner_self_eq_norm_mul_norm d).symm
        _ = transdermalForm q₂.1 (w₁ : TransdermalV) (d : TransdermalV) -
              transdermalForm q₁.1 (w₁ : TransdermalV) (d : TransdermalV) := hinner
        _ ≤ |transdermalForm q₂.1 (w₁ : TransdermalV) (d : TransdermalV) -
              transdermalForm q₁.1 (w₁ : TransdermalV) (d : TransdermalV)| := le_abs_self _
        _ ≤ dist q₂ q₁ * ‖(w₁ : TransdermalV)‖ * ‖(d : TransdermalV)‖ :=
              transdermal_satisfies_C3 Q_set q₂ q₁ (w₁ : TransdermalV) (d : TransdermalV)
        _ = (dist q₁ q₂ * ‖w₁‖) * ‖d‖ := by
              rw [dist_comm, Submodule.norm_coe, Submodule.norm_coe]
    exact le_of_mul_le_mul_right hmul hd_pos

/-- Continuity of `q ↦ A^N(q)` for `transdermalForm` on any `Q_set : Set (ℝ × ℝ)`. -/
theorem continuous_transdermalGalerkinOperatorA
    (W : Submodule ℝ TransdermalV) [FiniteDimensional ℝ W] (Q_set : Set (ℝ × ℝ)) :
    Continuous (galerkinOperatorA W (fun q : Q_set ↦ transdermalForm q.1)) := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_transdermalGalerkinOperatorA_sub_le W Q_set q q₀).trans_lt hq

/-- Lipschitz bound `‖B(q₁) - B(q₂)‖ ≤ 2 ‖q₁ - q₂‖` in the uniform operator norm
(`main.tex:679`). -/
theorem norm_transdermalInputOp_sub_le (q₁ q₂ : ℝ × ℝ) :
    ‖transdermalInputOp q₁ - transdermalInputOp q₂‖ ≤ 2 * dist q₁ q₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  simp only [sub_apply, transdermalInputOp_apply, Real.norm_eq_abs]
  have heq : q₁.2 * u 0 * transdermalEvalOneL ψ - q₂.2 * u 0 * transdermalEvalOneL ψ =
      (q₁.2 - q₂.2) * u 0 * transdermalEvalOneL ψ := by ring
  rw [heq, abs_mul, abs_mul, ← Real.dist_eq]
  have hdist : dist q₁.2 q₂.2 ≤ dist q₁ q₂ :=
    le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)
  have hu0 : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  calc dist q₁.2 q₂.2 * |u 0| * |transdermalEvalOneL ψ|
      ≤ dist q₁ q₂ * ‖u‖ * (2 * ‖ψ‖) := by
        gcongr
        exact abs_transdermalEvalOneL_le ψ
    _ = 2 * dist q₁ q₂ * ‖u‖ * ‖ψ‖ := by ring

/-- Continuity of `q ↦ B(q)` in the uniform operator topology (`main.tex:679`). -/
theorem continuous_transdermalInputOp : Continuous transdermalInputOp := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_transdermalInputOp_sub_le q q₀).trans_lt (by linarith)

/-- Continuity of `q ↦ C(q)` in the uniform operator topology (`main.tex:679`). -/
theorem continuous_transdermalOutputOpParam : Continuous transdermalOutputOpParam :=
  continuous_const

end WeakOperatorsAndHypothesesC1C3

section LinearSplinesAndHypothesisC4

/-- Uniform spatial mesh node `η_j = j / M` on `[0, 1]` (`main.tex:688`). -/
@[expose] def meshNode (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (j : ℝ) / (M : ℝ)

@[simp]
theorem meshNode_zero (M : ℕ) : meshNode M 0 = 0 := by
  simp [meshNode]

theorem meshNode_last {M : ℕ} (hM : 1 ≤ M) :
    meshNode M ⟨M, Nat.lt_succ_self M⟩ = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [meshNode, div_self hM0]

/-- Standard linear spline ("hat" / "chapeau") basis function `φ_j^M(t) = max(1 - |M t - j|, 0)`
on the uniform mesh `{0, 1/M, ..., 1}` (`main.tex:688`). -/
@[expose] def hatBasis (M : ℕ) (j : Fin (M + 1)) (t : ℝ) : ℝ :=
  max (1 - |(M : ℝ) * t - (j : ℝ)|) 0

theorem hatBasis_nonneg (M : ℕ) (j : Fin (M + 1)) (t : ℝ) :
    0 ≤ hatBasis M j t :=
  le_max_right _ _

/-- Kronecker delta property at its own mesh node: `φ_j^M(j / M) = 1` for `M ≥ 1`. -/
theorem hatBasis_self {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    hatBasis M j (meshNode M j) = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [hatBasis, meshNode, mul_div_cancel₀ _ hM0]

/-- Kronecker delta property at distinct mesh nodes: `φ_j^M(i / M) = 0` for `i ≠ j` and `M ≥ 1`. -/
theorem hatBasis_of_ne {M : ℕ} (hM : 1 ≤ M) {i j : Fin (M + 1)} (hij : i ≠ j) :
    hatBasis M j (meshNode M i) = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [hatBasis, meshNode, mul_div_cancel₀ _ hM0, max_eq_right_iff, sub_nonpos]
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hge : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.2 (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- Global `M`-Lipschitz continuity of the hat basis function `φ_j^M`. -/
theorem lipschitzWith_hatBasis (M : ℕ) (j : Fin (M + 1)) :
    LipschitzWith (M : ℝ≥0) (hatBasis M j) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  calc |hatBasis M j t₁ - hatBasis M j t₂|
      ≤ |(1 - |(M : ℝ) * t₁ - (j : ℝ)|) - (1 - |(M : ℝ) * t₂ - (j : ℝ)|)| :=
        abs_max_zero_sub_max_zero_le _ _
    _ = |(|(M : ℝ) * t₂ - (j : ℝ)| - |(M : ℝ) * t₁ - (j : ℝ)|)| := by
        congr 1; ring
    _ ≤ |((M : ℝ) * t₂ - (j : ℝ)) - ((M : ℝ) * t₁ - (j : ℝ))| :=
        abs_le.2 ⟨by
          have h := abs_sub_abs_le_abs_sub ((M : ℝ) * t₁ - (j : ℝ)) ((M : ℝ) * t₂ - (j : ℝ))
          rw [abs_sub_comm ((M : ℝ) * t₁ - (j : ℝ))] at h
          linarith,
          abs_sub_abs_le_abs_sub ((M : ℝ) * t₂ - (j : ℝ)) ((M : ℝ) * t₁ - (j : ℝ))⟩
    _ = |(M : ℝ) * (t₁ - t₂)| := by
        rw [← abs_neg]
        congr 1; ring
    _ = (M : ℝ) * |t₁ - t₂| := by
        rw [abs_mul, Nat.abs_cast]

private lemma exists_w1p_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    ∃ u : TransdermalV,
      (∀ t : Set.Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u t = g t.1) ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g ∧
      (TauCeti.W1p.gradient u : TransdermalH) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv g := by
  have hac : AbsolutelyContinuousOnInterval g 0 1 :=
    (hg.lipschitzOnWith (s := Set.uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  have hmem_deriv : MemLp (deriv g) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound (measurable_deriv g).aestronglyMeasurable (K : ℝ)
      (Filter.Eventually.of_forall fun _ ↦ norm_deriv_le_of_lipschitz hg)
  obtain ⟨u, hu_val, hu_grad⟩ := hac.exists_w1p_value_gradient_ae_eq (p := 2) hmem_deriv
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ g t.1, hg.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one u = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one u w).2
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    exact ht
  refine ⟨u, fun t ↦ congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) hrep, hu_val, ?_⟩
  exact hu_grad

/-- The `j`-th linear spline hat function lifted into `TransdermalV = H^1(0, 1)`
(`main.tex:688`). -/
def hatBasisW1p (M : ℕ) (j : Fin (M + 1)) : TransdermalV :=
  (exists_w1p_of_lipschitzWith (lipschitzWith_hatBasis M j)).choose

theorem intervalRepresentativeL_hatBasisW1p (M : ℕ) (j : Fin (M + 1))
    (t : Set.Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (hatBasisW1p M j) t =
      hatBasis M j t.1 :=
  (exists_w1p_of_lipschitzWith (lipschitzWith_hatBasis M j)).choose_spec.1 t

/-- Linear independence of the `M + 1` linear spline hat functions `{φ_0^M, ..., φ_M^M}` in
`H^1(0, 1)` for every `M ≥ 1` (`main.tex:688`). -/
theorem linearIndependent_hatBasisW1p {M : ℕ} (hM : 1 ≤ M) :
    LinearIndependent ℝ (hatBasisW1p M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hi_mem : meshNode M i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, ?_⟩
    rw [meshNode, div_le_one hM_pos]
    exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have heval := congrArg
    (fun φ : TransdermalV ↦
      TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨meshNode M i, hi_mem⟩) hc
  simp only [map_sum, map_smul, map_zero, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, ContinuousMap.zero_apply, smul_eq_mul,
    intervalRepresentativeL_hatBasisW1p] at heval
  rw [Finset.sum_eq_single i] at heval
  · simpa [hatBasis_self hM i] using heval
  · intro j _ hji
    simp [hatBasis_of_ne hM hji.symm]
  · intro hi_not
    exact absurd (Finset.mem_univ i) hi_not

/-- Finite-dimensional Galerkin subspace `V^N ⊆ H^1(0, 1)` spanned by the `max N 1 + 1` uniform
linear spline hat functions (`main.tex:688`). -/
def linearSplineSubspace (N : ℕ) : Submodule ℝ TransdermalV :=
  Submodule.span ℝ (Set.range (hatBasisW1p (max N 1)))

instance instFiniteDimensional_linearSplineSubspace (N : ℕ) :
    FiniteDimensional ℝ (linearSplineSubspace N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Dimension `dim(V^N) = N + 1` for `N ≥ 1` (`main.tex:688`). -/
theorem finrank_linearSplineSubspace (N : ℕ) :
    Module.finrank ℝ (linearSplineSubspace N) = max N 1 + 1 := by
  rw [linearSplineSubspace,
    finrank_span_eq_card (linearIndependent_hatBasisW1p (le_max_right N 1))]
  simp

private def piecewiseLinearInterp (M : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (M + 1), f (meshNode M j) * hatBasis M j t

private def piecewiseLinearInterpW1p (M : ℕ) (f : ℝ → ℝ) : TransdermalV :=
  ∑ j : Fin (M + 1), f (meshNode M j) • hatBasisW1p M j

private lemma piecewiseLinearInterpW1p_mem (N : ℕ) (f : ℝ → ℝ) :
    piecewiseLinearInterpW1p (max N 1) f ∈ linearSplineSubspace N :=
  Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma intervalRepresentativeL_piecewiseLinearInterpW1p (M : ℕ) (f : ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (piecewiseLinearInterpW1p M f) t =
      piecewiseLinearInterp M f t.1 := by
  simp only [piecewiseLinearInterpW1p, piecewiseLinearInterp, map_sum, map_smul,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    intervalRepresentativeL_hatBasisW1p]

private lemma value_piecewiseLinearInterpW1p_ae (M : ℕ) (f : ℝ → ℝ) :
    TauCeti.W1p.value (piecewiseLinearInterpW1p M f) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      piecewiseLinearInterp M f := by
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) zero_lt_one
    (piecewiseLinearInterpW1p M f)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
    intervalRepresentativeL_piecewiseLinearInterpW1p]

private lemma lipschitzWith_piecewiseLinearInterp (M : ℕ) (f : ℝ → ℝ) :
    LipschitzWith ((∑ j : Fin (M + 1), ‖f (meshNode M j)‖₊) * (M : ℝ≥0))
      (piecewiseLinearInterp M f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  simp only [piecewiseLinearInterp, Real.dist_eq]
  calc |∑ j : Fin (M + 1), f (meshNode M j) * hatBasis M j t₁ -
          ∑ j : Fin (M + 1), f (meshNode M j) * hatBasis M j t₂|
      = |∑ j : Fin (M + 1), f (meshNode M j) * (hatBasis M j t₁ - hatBasis M j t₂)| := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin (M + 1), |f (meshNode M j) * (hatBasis M j t₁ - hatBasis M j t₂)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (M + 1), ‖f (meshNode M j)‖ * ((M : ℝ) * |t₁ - t₂|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hj := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_hatBasis M j) t₁ t₂
        simpa [Real.dist_eq, NNReal.coe_natCast] using hj
    _ = (∑ j : Fin (M + 1), ‖f (meshNode M j)‖ * (M : ℝ)) * |t₁ - t₂| := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
    _ = ↑((∑ j : Fin (M + 1), ‖f (meshNode M j)‖₊) * (M : ℝ≥0)) * |t₁ - t₂| := by
        congr 1
        simp [NNReal.coe_mul, NNReal.coe_sum, coe_nnNorm, Finset.sum_mul]

private lemma gradient_piecewiseLinearInterpW1p_ae (M : ℕ) (f : ℝ → ℝ) :
    (TauCeti.W1p.gradient (piecewiseLinearInterpW1p M f) : TransdermalH) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (piecewiseLinearInterp M f) := by
  obtain ⟨u, hu_rep, _, hu_grad⟩ :=
    exists_w1p_of_lipschitzWith (lipschitzWith_piecewiseLinearInterp M f)
  have heq : piecewiseLinearInterpW1p M f = u := by
    apply TauCeti.W1p.intervalRepresentativeL_injective (p := 2) zero_lt_one
    ext t
    rw [intervalRepresentativeL_piecewiseLinearInterpW1p, hu_rep]
  rwa [heq]

private lemma piecewiseLinearInterp_eq_affine {M : ℕ} (hM : 1 ≤ M) (f : ℝ → ℝ) (k : Fin M)
    {t : ℝ} (ht1 : meshNode M k.castSucc ≤ t) (ht2 : t ≤ meshNode M k.succ) :
    piecewiseLinearInterp M f t =
      f (meshNode M k.castSucc) +
        (M : ℝ) * (f (meshNode M k.succ) - f (meshNode M k.castSucc)) *
          (t - meshNode M k.castSucc) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hMt_lo : (k : ℝ) ≤ (M : ℝ) * t := by
    rw [meshNode, Fin.val_castSucc, div_le_iff₀ hM_pos] at ht1
    linarith
  have hMt_hi : (M : ℝ) * t ≤ (k : ℝ) + 1 := by
    rw [meshNode, Fin.val_succ, Nat.cast_add, Nat.cast_one, le_div_iff₀ hM_pos] at ht2
    linarith
  have hzero : ∀ j : Fin (M + 1), j ≠ k.castSucc → j ≠ k.succ → hatBasis M j t = 0 := by
    intro j hj1 hj2
    simp only [hatBasis, max_eq_right_iff, sub_nonpos]
    have hne1 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj1 (Fin.ext h)
    have hne2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj2 (Fin.ext h)
    by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hgt : (k : ℕ) + 1 < (j : ℕ) := by omega
      have hge : (k : ℝ) + 2 ≤ (j : ℝ) := by
        have : (k : ℕ) + 2 ≤ (j : ℕ) := hgt
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hhat1 : hatBasis M k.castSucc t = 1 - ((M : ℝ) * t - (k : ℝ)) := by
    rw [hatBasis, Fin.val_castSucc, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  have hhat2 : hatBasis M k.succ t = (M : ℝ) * t - (k : ℝ) := by
    rw [hatBasis, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  have hk_ne : k.castSucc ≠ k.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsub : ({k.castSucc, k.succ} : Finset (Fin (M + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [piecewiseLinearInterp, ← Finset.sum_subset hsub (fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hzero j hj.1 hj.2])]
  rw [Finset.sum_pair hk_ne, hhat1, hhat2]
  simp only [meshNode, Fin.val_castSucc]
  field_simp [hM_pos.ne']
  ring

private lemma deriv_piecewiseLinearInterp_eq_slope {M : ℕ} (hM : 1 ≤ M) (f : ℝ → ℝ) (k : Fin M)
    {t : ℝ} (ht : t ∈ Set.Ioo (meshNode M k.castSucc) (meshNode M k.succ)) :
    deriv (piecewiseLinearInterp M f) t =
      (M : ℝ) * (f (meshNode M k.succ) - f (meshNode M k.castSucc)) := by
  let L : ℝ → ℝ := fun s ↦
    f (meshNode M k.castSucc) +
      (M : ℝ) * (f (meshNode M k.succ) - f (meshNode M k.castSucc)) *
        (s - meshNode M k.castSucc)
  have hev : piecewiseLinearInterp M f =ᶠ[𝓝 t] L := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact piecewiseLinearInterp_eq_affine hM f k hs.1.le hs.2.le
  rw [hev.deriv_eq]
  have hderiv :
      HasDerivAt L ((M : ℝ) * (f (meshNode M k.succ) - f (meshNode M k.castSucc)) * 1) t :=
    ((hasDerivAt_id t).sub_const _).const_mul _ |>.const_add _
  simpa using hderiv.deriv

private lemma exists_subinterval_of_not_mem_mesh {M : ℕ} (hM : 1 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hnot : t ∉ Set.range (meshNode M)) :
    ∃ k : Fin M, t ∈ Set.Ioo (meshNode M k.castSucc) (meshNode M k.succ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hMt_pos : 0 < (M : ℝ) * t := mul_pos hM_pos ht.1
  have hMt_lt : (M : ℝ) * t < (M : ℝ) := by
    simpa using mul_lt_mul_of_pos_left ht.2 hM_pos
  set k : ℕ := ⌊(M : ℝ) * t⌋₊
  have hk_lt : k < M := (Nat.floor_lt hMt_pos.le).2 hMt_lt
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ (M : ℝ) * t := Nat.floor_le hMt_pos.le
    have hne : t ≠ meshNode M ⟨k, Nat.lt_succ_of_lt hk_lt⟩ := fun h ↦ hnot ⟨_, h.symm⟩
    rw [meshNode, Fin.val_castSucc, div_lt_iff₀ hM_pos]
    refine lt_of_le_of_ne (by linarith) fun heq ↦ hne ?_
    rw [meshNode]
    dsimp
    rw [eq_div_iff hM_pos.ne']
    linarith
  · have hlt : (M : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [meshNode, Fin.val_succ, Nat.cast_add, Nat.cast_one, lt_div_iff₀ hM_pos]
    linarith

private lemma meshNode_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    meshNode M j ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hM : M = 0
  · subst hM
    simp [meshNode]
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, ?_⟩
    rw [meshNode, div_le_one hM_pos]
    exact_mod_cast Nat.lt_succ_iff.mp j.isLt

private lemma meshNode_sub_eq {M : ℕ} (hM : 1 ≤ M) (k : Fin M) :
    meshNode M k.succ - meshNode M k.castSucc = 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  simp only [meshNode, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hM_pos.ne']
  ring

private lemma contDiff_deriv_of_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.2 fun n ↦
    (contDiff_succ_iff_deriv.1 (contDiff_infty.1 hf (n + 1))).2.2

private lemma value_norm_sq_le_const_of_ae_le (w : TransdermalV) {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖TauCeti.W1p.value w t‖ ≤ C) :
    ‖TauCeti.W1p.value w‖ ^ 2 ≤ C ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq w]
  have hmeas_one : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Ioo]
  calc ∫ t in Set.Ioo (0 : ℝ) 1, (TauCeti.W1p.value w t) ^ 2
      ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, C ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) ?_
        filter_upwards [hae] with t ht
        rw [Real.norm_eq_abs] at ht
        exact sq_le_sq.2 (by rwa [abs_of_nonneg hC])
    _ = C ^ 2 := by simp [hmeas_one]

private lemma gradient_norm_sq_le_const_of_ae_le (w : TransdermalV) {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖(TauCeti.W1p.gradient w : TransdermalH) t‖ ≤ C) :
    ‖(TauCeti.W1p.gradient w : TransdermalH)‖ ^ 2 ≤ C ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
  have hmeas_one : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Ioo]
  calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖(TauCeti.W1p.gradient w : TransdermalH) t‖ ^ 2
      ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, C ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) ?_
        filter_upwards [hae] with t ht
        exact sq_le_sq.2 (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC]
          exact ht)
    _ = C ^ 2 := by simp [hmeas_one]

private lemma tendsto_piecewiseLinearInterpW1p_of_contDiff
    {u_f : TransdermalV} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hu_val : TauCeti.W1p.value u_f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f) :
    Tendsto (fun N ↦ piecewiseLinearInterpW1p (max N 1) f) atTop (𝓝 u_f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hdf_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := contDiff_deriv_of_contDiff_infty hf
  have hdf1 : ContDiff ℝ 1 (deriv f) := hdf_smooth.of_le (by simp)
  have hdf_diff : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (contDiff_deriv_of_contDiff_infty hdf_smooth).continuous
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hddf_cont.continuousOn
  set K : ℝ := max C₂ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv f) x‖ ≤ K := fun x hx ↦
    (hC₂ x hx).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf1.continuous.continuousOn
  set K₁ : ℝ := max C₁ 0
  have hK₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ K₁ := fun x hx ↦
    (hC₁ x hx).trans (le_max_left _ _)
  have hac_f : AbsolutelyContinuousOnInterval f 0 1 := by
    have hlip : LipschitzOnWith ⟨K₁, le_max_right _ _⟩ f (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf_diff z)
        hK₁ (convex_Icc 0 1) hy hx
    exact hlip.absolutelyContinuousOnInterval
  have hmem_df : MemLp (deriv f) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound hdf1.continuous.aestronglyMeasurable K₁ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hK₁ x (Ioo_subset_Icc_self hx)
  obtain ⟨v, hv_val, hv_grad⟩ := hac_f.exists_w1p_value_gradient_ae_eq (p := 2) hmem_df
  have huv : u_f = v := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    exact hu_val.trans hv_val.symm
  have hu_grad :
      (TauCeti.W1p.gradient u_f : TransdermalH) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv f := by
    rw [huv]
    exact hv_grad
  have hpointwise : ∀ {M : ℕ} (hM : 1 ≤ M) {t : ℝ},
      t ∈ Set.Ioo (0 : ℝ) 1 → t ∉ Set.range (meshNode M) →
      |deriv (piecewiseLinearInterp M f) t - deriv f t| ≤ K / (M : ℝ) ∧
        |piecewiseLinearInterp M f t - f t| ≤ K / (M : ℝ) := by
    intro M hM t ht hnot
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    obtain ⟨k, htk⟩ := exists_subinterval_of_not_mem_mesh hM ht hnot
    set a := meshNode M k.castSucc
    set b := meshNode M k.succ
    have hab : a < b := htk.1.trans htk.2
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := meshNode_mem_Icc M k.castSucc
    have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := meshNode_mem_Icc M k.succ
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hba : b - a = 1 / (M : ℝ) := meshNode_sub_eq hM k
    obtain ⟨ξ, hξ_oo, hξ_slope⟩ :=
      exists_deriv_eq_slope f hab hf1.continuous.continuousOn hf_diff.differentiableOn
    have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha_Icc.1.trans hξ_oo.1.le, hξ_oo.2.le.trans hb_Icc.2⟩
    have hslope_eq : deriv (piecewiseLinearInterp M f) t = deriv f ξ := by
      rw [deriv_piecewiseLinearInterp_eq_slope hM f k htk, hξ_slope, hba]
      dsimp [a, b]
      field_simp [hM_pos.ne']
    have hξt_dist : |ξ - t| ≤ 1 / (M : ℝ) := by
      rw [abs_le]
      constructor
      · linarith [hξ_oo.1, htk.2, hba]
      · linarith [hξ_oo.2, htk.1, hba]
    have hderiv_err : |deriv (piecewiseLinearInterp M f) t - deriv f t| ≤ K / (M : ℝ) := by
      rw [hslope_eq]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdf_diff x)
        hK (convex_Icc 0 1) ht_Icc hξ_Icc
      simpa [Real.norm_eq_abs, div_eq_mul_inv] using
        hmv.trans (mul_le_mul_of_nonneg_left hξt_dist hK_nn)
    refine ⟨hderiv_err, ?_⟩
    let g_err : ℝ → ℝ := fun s ↦ piecewiseLinearInterp M f s - f s
    have hg_at_a : g_err a = 0 := by
      dsimp [g_err, a]
      rw [piecewiseLinearInterp_eq_affine hM f k le_rfl (by dsimp [a, b] at hab; exact hab.le)]
      simp
    have hg_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ g_err s := by
      intro s hs
      let L : ℝ → ℝ := fun r ↦
        f a + (M : ℝ) * (f b - f a) * (r - a)
      have hev : piecewiseLinearInterp M f =ᶠ[𝓝 s] L := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact piecewiseLinearInterp_eq_affine hM f k hr.1.le hr.2.le
      have hdiff_interp : DifferentiableAt ℝ (piecewiseLinearInterp M f) s :=
        (((differentiableAt_id.sub_const a).const_mul _).const_add _).congr_of_eventuallyEq hev
      exact hdiff_interp.sub (hf_diff s)
    have hg_deriv_bound : ∀ s ∈ Set.Ioo a b, ‖deriv g_err s‖ ≤ K / (M : ℝ) := by
      intro s hs
      obtain ⟨ξs, hξs_oo, hξs_slope⟩ :=
        exists_deriv_eq_slope f hab hf1.continuous.continuousOn hf_diff.differentiableOn
      have hξs_Icc : ξs ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ha_Icc.1.trans hξs_oo.1.le, hξs_oo.2.le.trans hb_Icc.2⟩
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ha_Icc.1.trans hs.1.le, hs.2.le.trans hb_Icc.2⟩
      have hslope_s : deriv (piecewiseLinearInterp M f) s = deriv f ξs := by
        rw [deriv_piecewiseLinearInterp_eq_slope hM f k hs, hξs_slope, hba]
        dsimp [a, b]
        field_simp [hM_pos.ne']
      have hξs_dist : |ξs - s| ≤ 1 / (M : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hξs_oo.1, hξs_oo.2, hs.1, hs.2, hba]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdf_diff x)
        hK (convex_Icc 0 1) hs_Icc hξs_Icc
      let L : ℝ → ℝ := fun r ↦
        f a + (M : ℝ) * (f b - f a) * (r - a)
      have hev : piecewiseLinearInterp M f =ᶠ[𝓝 s] L := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact piecewiseLinearInterp_eq_affine hM f k hr.1.le hr.2.le
      have hdiff_interp : DifferentiableAt ℝ (piecewiseLinearInterp M f) s :=
        (((differentiableAt_id.sub_const a).const_mul _).const_add _).congr_of_eventuallyEq hev
      have hg_deriv_eq : deriv g_err s = deriv (piecewiseLinearInterp M f) s - deriv f s :=
        deriv_sub hdiff_interp (hf_diff s)
      rw [Real.norm_eq_abs, hg_deriv_eq, hslope_s]
      simpa [Real.norm_eq_abs, div_eq_mul_inv] using
        hmv.trans (mul_le_mul_of_nonneg_left hξs_dist hK_nn)
    have hg_cont : Continuous g_err :=
      (lipschitzWith_piecewiseLinearInterp M f).continuous.sub hf1.continuous
    have hs_tendsto : Tendsto (fun n : ℕ ↦ a + (t - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ ↦ (t - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hbound_seq :
        ∀ n : ℕ, |g_err t - g_err (a + (t - a) / ((n : ℝ) + 2))| ≤ K / (M : ℝ) := by
      intro n
      set s := a + (t - a) / ((n : ℝ) + 2)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hta_pos : 0 < t - a := sub_pos.2 htk.1
      have hdiv_pos : 0 < (t - a) / ((n : ℝ) + 2) := div_pos hta_pos hn_pos
      have hdiv_lt : (t - a) / ((n : ℝ) + 2) < t - a := by
        rw [div_lt_iff₀ hn_pos]
        nlinarith
      have hs_oo : s ∈ Set.Ioo a b := by
        dsimp [s]
        exact ⟨by linarith, by linarith [htk.2]⟩
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv_bound
        (convex_Ioo a b) hs_oo htk
      have hst_dist : |t - s| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [htk.1, htk.2, hs_oo.1, hs_oo.2, hba,
          show 1 / (M : ℝ) ≤ 1 by rw [div_le_one hM_pos]; exact hM_ge_one]
      calc |g_err t - g_err s|
          ≤ (K / (M : ℝ)) * |t - s| := by simpa [Real.norm_eq_abs] using hmv
        _ ≤ (K / (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hst_dist (by positivity)
        _ = K / (M : ℝ) := mul_one _
    have hlim_bound : |g_err t - g_err a| ≤ K / (M : ℝ) :=
      le_of_tendsto'
        ((continuous_abs.comp (continuous_const.sub hg_cont)).continuousAt.tendsto.comp hs_tendsto)
        hbound_seq
    simpa [g_err, hg_at_a] using hlim_bound
  have hnorm_bound :
      ∀ N : ℕ, ‖piecewiseLinearInterpW1p (max N 1) f - u_f‖ ^ 2 ≤
        2 * (K / ((max N 1 : ℕ) : ℝ)) ^ 2 := by
    intro N
    set M := max N 1
    have hM : 1 ≤ M := le_max_right N 1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    have hnot_mesh : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), t ∉ Set.range (meshNode M) :=
      ae_restrict_of_ae ((Set.finite_range (meshNode M)).countable.ae_notMem volume)
    have hae_val :
        ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          ‖(TauCeti.W1p.value (piecewiseLinearInterpW1p M f - u_f) : TransdermalH) t‖ ≤
            K / (M : ℝ) := by
      filter_upwards [TauCeti.W1p.value_sub_ae (piecewiseLinearInterpW1p M f) u_f,
        value_piecewiseLinearInterpW1p_ae M f, hu_val,
        ae_restrict_mem measurableSet_Ioo, hnot_mesh] with t hsub h1 h2 ht hnot
      rw [Pi.sub_apply] at hsub
      rw [hsub, h1, h2, Real.norm_eq_abs]
      exact (hpointwise hM ht hnot).2
    have hae_grad :
        ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          ‖(TauCeti.W1p.gradient (piecewiseLinearInterpW1p M f - u_f) : TransdermalH) t‖ ≤
            K / (M : ℝ) := by
      have hgsub := TauCeti.W1p.gradient_sub (piecewiseLinearInterpW1p M f) u_f
      filter_upwards [Lp.coeFn_sub
          (TauCeti.W1p.gradient (piecewiseLinearInterpW1p M f) : TransdermalH)
          (TauCeti.W1p.gradient u_f : TransdermalH),
        gradient_piecewiseLinearInterpW1p_ae M f, hu_grad,
        ae_restrict_mem measurableSet_Ioo, hnot_mesh] with t hsub h1 h2 ht hnot
      rw [hgsub, hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
      exact (hpointwise hM ht hnot).1
    have hv_sq :
        ‖TauCeti.W1p.value (piecewiseLinearInterpW1p M f - u_f)‖ ^ 2 ≤
          (K / (M : ℝ)) ^ 2 :=
      value_norm_sq_le_const_of_ae_le _ (by positivity) hae_val
    have hg_sq :
        ‖(TauCeti.W1p.gradient (piecewiseLinearInterpW1p M f - u_f) : TransdermalH)‖ ^ 2 ≤
          (K / (M : ℝ)) ^ 2 :=
      gradient_norm_sq_le_const_of_ae_le _ (by positivity) hae_grad
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hM_tendsto : Tendsto (fun N : ℕ ↦ ((max N 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun N ↦ le_max_left N 1) tendsto_id)
  have hK_div : Tendsto (fun N : ℕ ↦ K / ((max N 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_tendsto
  have hrhs : Tendsto (fun N : ℕ ↦ 2 * (K / ((max N 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hK_div.pow 2)
  have hsq_tendsto :
      Tendsto (fun N : ℕ ↦ ‖piecewiseLinearInterpW1p (max N 1) f - u_f‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ sq_nonneg _) hnorm_bound
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Verification of C4** (`main.tex:600, 688`): the uniform-mesh linear spline subspaces
`V^N = linearSplineSubspace N` are dense in `V = H^1(0, 1)` as `N → ∞`. -/
theorem transdermal_satisfies_C4 : GalerkinApproxC4 linearSplineSubspace := by
  rw [galerkinApproxC4_iff_norm]
  intro x
  classical
  have hdense :
      Dense {u : TransdermalV |
        ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
          TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f} :=
    TauCeti.W1p.dense_contDiff_representatives_Ioo (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have happrox : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ v ∈ linearSplineSubspace N, ‖x - v‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨u_f, hu_dist, hu_mem⟩ :=
      Metric.dense_iff.mp hdense x (1 / (2 * ((k : ℝ) + 1))) (by positivity)
    rcases hu_mem with ⟨f, hf, hu_val⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hu_dist
    have hlim := Metric.tendsto_atTop.mp (tendsto_piecewiseLinearInterpW1p_of_contDiff hf hu_val)
      (1 / (2 * ((k : ℝ) + 1))) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hlim
    refine ⟨N₀, fun N hN ↦ ⟨piecewiseLinearInterpW1p (max N 1) f,
      piecewiseLinearInterpW1p_mem N f, ?_⟩⟩
    have hN_dist := hN₀ N hN
    rw [dist_eq_norm, norm_sub_rev] at hN_dist
    have hsub :
        x - piecewiseLinearInterpW1p (max N 1) f =
          (x - u_f) + (u_f - piecewiseLinearInterpW1p (max N 1) f) :=
      (sub_add_sub_cancel _ _ _).symm
    calc ‖x - piecewiseLinearInterpW1p (max N 1) f‖
        = ‖(x - u_f) + (u_f - piecewiseLinearInterpW1p (max N 1) f)‖ := by rw [hsub]
      _ ≤ ‖x - u_f‖ + ‖u_f - piecewiseLinearInterpW1p (max N 1) f‖ := norm_add_le _ _
      _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add hu_dist hN_dist
      _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
  choose N₀ hN₀ using happrox
  let N_thresh : ℕ → ℕ := Nat.rec (N₀ 0) fun k acc ↦ max (acc + 1) (N₀ (k + 1))
  have hN_strict : StrictMono N_thresh :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k : ℕ, N₀ k ≤ N_thresh k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hchoice : ∀ N : ℕ, ∃ v ∈ linearSplineSubspace N,
      ∀ k : ℕ, N_thresh k ≤ N → ‖x - v‖ < 1 / ((k : ℝ) + 1) := by
    intro N
    rcases lt_or_ge N (N_thresh 0) with h0 | h0
    · exists (0 : TransdermalV)
      exact ⟨Submodule.zero_mem _, fun k hk ↦
        absurd ((hN_strict.monotone (Nat.zero_le k)).trans hk) (not_le.2 h0)⟩
    · have hex : ∃ k : ℕ, N_thresh k ≤ N ∧ N < N_thresh (k + 1) := by
        have h_unbdd : ∃ m : ℕ, N < N_thresh m :=
          ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hN_strict.id_le (N + 1))⟩
        let m := @Nat.find (fun n ↦ N < N_thresh n) (Classical.decPred _) h_unbdd
        have hm_lt : N < N_thresh m :=
          @Nat.find_spec (fun n ↦ N < N_thresh n) (Classical.decPred _) h_unbdd
        have hm_pos : 0 < m :=
          Nat.pos_of_ne_zero fun hm0 ↦ by
            have h0' := hm_lt
            rw [hm0] at h0'
            omega
        refine ⟨m - 1, ?_, ?_⟩
        · by_contra hnot
          have hfind := @Nat.find_min (fun n ↦ N < N_thresh n) (Classical.decPred _) h_unbdd
            (m - 1) (Nat.sub_lt hm_pos zero_lt_one)
          exact hfind (Nat.not_le.mp hnot)
        · rwa [Nat.sub_add_cancel hm_pos]
      rcases hex with ⟨k, hk_le, hk_lt⟩
      obtain ⟨v, hv_mem, hv_bound⟩ := hN₀ k N ((hN_ge k).trans hk_le)
      refine ⟨v, hv_mem, fun j hj ↦ ?_⟩
      have hjk : j ≤ k := by
        by_contra hnot
        have hle : N_thresh (k + 1) ≤ N_thresh j := hN_strict.monotone (Nat.not_le.mp hnot)
        omega
      refine hv_bound.trans_le ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hk_le_real : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hjk
      exact div_le_div_of_nonneg_left zero_le_one hj_pos hk_le_real
  choose xN hxN_mem hxN_bound using hchoice
  refine ⟨xN, hxN_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨N_thresh k, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (hxN_bound N k hN).trans ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  rw [div_lt_iff₀ hε] at hk
  nlinarith

/-- **Verification of B1 for the transdermal transport Galerkin scheme** (`main.tex:688`):
for any compact parameter subset `Q_set ⊆ ℝ₊ × ℝ₊` and linear spline discretization `V^N`, the
approximating least-squares objective `P ↦ J^N_{n,m}(y; P)` is continuous on
`(LevyProkhorov (ProbabilityMeasure Q_set), ρ)`. -/
theorem transdermal_galerkin_satisfies_B1
    (Q_set : Set (ℝ × ℝ)) [CompactSpace Q_set]
    {m n : ℕ} (yData : Fin m → Fin n → ℝ)
    (τ : ℝ) (x₀ : Fin m → TransdermalH) (u : Fin m → ℕ → Fin 1 → ℝ) (N : ℕ) :
    let yN : Fin n → Fin m → ℕ → Q_set → ℝ :=
      fun k i N' q ↦ galerkinDiscreteOutput (linearSplineSubspace N')
        (fun p : Q_set ↦ transdermalForm p.1)
        (fun p : Q_set ↦ transdermalInputOp p.1)
        (fun p : Q_set ↦ transdermalOutputOpParam p.1)
        τ (galerkinProjH (linearSplineSubspace N') transdermalEmbed
          injective_transdermalEmbed (x₀ i)) (u i) k.val q
    Continuous (uniformGridLoss yData (fun i k P ↦ expectedOutput (yN k i N) P)) := by
  intro yN
  have hyN_cont : ∀ N' k i, Continuous (yN k i N') := by
    intro N' k i
    have hcont : Continuous (fun q : Q_set ↦
        galerkinOperatorC (linearSplineSubspace N')
          (fun p : Q_set ↦ transdermalOutputOpParam p.1) q
          (discreteState
            (linearDiscreteStep
              (galerkinOperatorA (linearSplineSubspace N') (fun p : Q_set ↦ transdermalForm p.1))
              (galerkinOperatorB (linearSplineSubspace N') (fun p : Q_set ↦ transdermalInputOp p.1))
              τ)
            (galerkinProjH (linearSplineSubspace N') transdermalEmbed
              injective_transdermalEmbed (x₀ i)) (u i) q k.val)) :=
      (continuous_galerkinOperatorC (linearSplineSubspace N')
        (continuous_transdermalOutputOpParam.comp continuous_subtype_val)).clm_apply
        (continuous_discreteState_linearDiscreteStep
          (continuous_transdermalGalerkinOperatorA (linearSplineSubspace N') Q_set)
          (continuous_galerkinOperatorB (linearSplineSubspace N')
            (continuous_transdermalInputOp.comp continuous_subtype_val))
          τ _ (u i) k.val)
    have heq : yN k i N' = fun q : Q_set ↦
        galerkinOperatorC (linearSplineSubspace N')
          (fun p : Q_set ↦ transdermalOutputOpParam p.1) q
          (discreteState
            (linearDiscreteStep
              (galerkinOperatorA (linearSplineSubspace N') (fun p : Q_set ↦ transdermalForm p.1))
              (galerkinOperatorB (linearSplineSubspace N') (fun p : Q_set ↦ transdermalInputOp p.1))
              τ)
            (galerkinProjH (linearSplineSubspace N') transdermalEmbed
              injective_transdermalEmbed (x₀ i)) (u i) q k.val) := by
      ext q
      rfl
    rw [heq]
    exact hcont
  exact satisfies_B1 yData yN hyN_cont N

end LinearSplinesAndHypothesisC4

section RegularizedObjectiveAndValidationMetrics

/-- Tikhonov-regularized 2D uniform-grid least-squares objective functional (`main.tex:724`):
`‖y - H D_p‖_F^2 + w₁ ∑ |p_{j₁+1, j₂} - p_{j₁, j₂}|^2 + w₂ ∑ |p_{j₁, j₂+1} - p_{j₁, j₂}|^2`. -/
@[expose] def regularizedGridLoss (w₁ w₂ : ℝ) {m n M₁ M₂ : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBar : Fin m → Fin n → (Fin M₁ → Fin M₂ → ℝ) → ℝ)
    (p : Fin M₁ → Fin M₂ → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ k : Fin n, (yData i k - yBar i k p) ^ 2) +
    w₁ * (∑ j₁ : Fin (M₁ - 1), ∑ j₂ : Fin M₂,
      (p ⟨j₁.1 + 1, by omega⟩ j₂ - p ⟨j₁.1, by omega⟩ j₂) ^ 2) +
    w₂ * (∑ j₁ : Fin M₁, ∑ j₂ : Fin (M₂ - 1),
      (p j₁ ⟨j₂.1 + 1, by omega⟩ - p j₁ ⟨j₂.1, by omega⟩) ^ 2)

theorem regularizedGridLoss_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {m n M₁ M₂ : ℕ} (yData : Fin m → Fin n → ℝ)
    (yBar : Fin m → Fin n → (Fin M₁ → Fin M₂ → ℝ) → ℝ)
    (p : Fin M₁ → Fin M₂ → ℝ) :
    0 ≤ regularizedGridLoss w₁ w₂ yData yBar p := by
  unfold regularizedGridLoss
  have h1 : 0 ≤ ∑ i : Fin m, ∑ k : Fin n, (yData i k - yBar i k p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 :
      0 ≤ w₁ * (∑ j₁ : Fin (M₁ - 1), ∑ j₂ : Fin M₂,
        (p ⟨j₁.1 + 1, by omega⟩ j₂ - p ⟨j₁.1, by omega⟩ j₂) ^ 2) :=
    mul_nonneg hw₁ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 :
      0 ≤ w₂ * (∑ j₁ : Fin M₁, ∑ j₂ : Fin (M₂ - 1),
        (p j₁ ⟨j₂.1 + 1, by omega⟩ - p j₁ ⟨j₂.1, by omega⟩) ^ 2) :=
    mul_nonneg hw₂ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Root-mean-square error `RMSE_i = √((1/n) ∑_{k=1}^n (y_{k,i} - ŷ_{k,i})^2)`
(`main.tex:781`). -/
@[expose] def rmse {n : ℕ} (yMeas yEst : Fin n → ℝ) : ℝ :=
  Real.sqrt ((1 / (n : ℝ)) * ∑ k : Fin n, (yMeas k - yEst k) ^ 2)

theorem rmse_nonneg {n : ℕ} (yMeas yEst : Fin n → ℝ) :
    0 ≤ rmse yMeas yEst :=
  Real.sqrt_nonneg _

@[simp]
theorem rmse_self {n : ℕ} (yMeas : Fin n → ℝ) :
    rmse yMeas yMeas = 0 := by
  simp [rmse]

theorem rmse_symm {n : ℕ} (yMeas yEst : Fin n → ℝ) :
    rmse yMeas yEst = rmse yEst yMeas := by
  simp only [rmse]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Sample peak-to-peak range `max_k y_{k,i} - min_k y_{k,i}` used to normalize `RMSE_i`
(`main.tex:777`). -/
@[expose] def sampleRange {n : ℕ} (yMeas : Fin n → ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Fin n) then
    (Finset.univ.image yMeas).max' (Finset.univ_nonempty.image _) -
      (Finset.univ.image yMeas).min' (Finset.univ_nonempty.image _)
  else 0

theorem sampleRange_nonneg {n : ℕ} (yMeas : Fin n → ℝ) :
    0 ≤ sampleRange yMeas := by
  classical
  unfold sampleRange
  split_ifs with h
  · have hsub :
        (Finset.univ.image yMeas).min' (Finset.univ_nonempty.image _) ≤
          (Finset.univ.image yMeas).max' (Finset.univ_nonempty.image _) :=
      Finset.min'_le _ _ (Finset.max'_mem _ _)
    linarith
  · exact le_rfl

/-- Normalized root-mean-square error `NRMSE_i = RMSE_i / (max_k y_{k,i} - min_k y_{k,i})`
(`main.tex:777`). -/
@[expose] def nrmse {n : ℕ} (yMeas yEst : Fin n → ℝ) : ℝ :=
  rmse yMeas yEst / sampleRange yMeas

theorem nrmse_nonneg {n : ℕ} (yMeas yEst : Fin n → ℝ) :
    0 ≤ nrmse yMeas yEst :=
  div_nonneg (rmse_nonneg yMeas yEst) (sampleRange_nonneg yMeas)

@[simp]
theorem nrmse_self {n : ℕ} (yMeas : Fin n → ℝ) :
    nrmse yMeas yMeas = 0 := by
  simp [nrmse]

/-- Mean normalized root-mean-square error across `m` cross-validation folds
`NRMSE_{mean} = (1/m) ∑_{i=1}^m NRMSE_i` (`main.tex:787`). -/
@[expose] def nrmseMean {m n : ℕ} (yMeas yEst : Fin m → Fin n → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, nrmse (yMeas i) (yEst i)

theorem nrmseMean_nonneg {m n : ℕ} (yMeas yEst : Fin m → Fin n → ℝ) :
    0 ≤ nrmseMean yMeas yEst :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ nrmse_nonneg (yMeas i) (yEst i))

@[simp]
theorem nrmseMean_self {m n : ℕ} (yMeas : Fin m → Fin n → ℝ) :
    nrmseMean yMeas yMeas = 0 := by
  simp [nrmseMean]

end RegularizedObjectiveAndValidationMetrics

section NonVacuityWitness

/-- Concrete compact parameter box `Q = [1/2, 2] × [1/2, 2] ⊆ ℝ₊ × ℝ₊`. -/
@[expose] def transdermalParameterBox : Set (ℝ × ℝ) :=
  Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2

instance instCompactSpace_transdermalParameterBox : CompactSpace transdermalParameterBox :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

theorem transdermalParameterBox_nonempty : Nonempty transdermalParameterBox :=
  ⟨⟨(1, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩

theorem transdermalParameterBox_pos (q : transdermalParameterBox) :
    0 < q.1.1 ∧ 0 < q.1.2 :=
  ⟨by linarith [q.2.1.1], by linarith [q.2.2.1]⟩

/-- **Section 6 Non-Vacuity Witness**: on the nonempty compact parameter box
`Q = [1/2, 2] × [1/2, 2]`, the transdermal ethanol transport system satisfies **C1** (`α₀ = 6`),
**C2** (`λ₀ = μ₀ = 1/2`), **C3** (Lipschitz constant `1`), **C4** (linear spline density with
`dim(V^N) = N + 1` for `N ≥ 1`), uniform operator continuity of `B(q)` and `C(q)`, and **B1**
for the Galerkin least-squares objective simultaneously. -/
theorem transdermal_nonvacuity_witness
    {m n : ℕ} (yData : Fin m → Fin n → ℝ)
    (τ : ℝ) (x₀ : Fin m → TransdermalH) (u : Fin m → ℕ → Fin 1 → ℝ) :
    Nonempty transdermalParameterBox ∧
      (∀ (q : transdermalParameterBox) (φ ψ : TransdermalV),
        |transdermalForm q.1 φ ψ| ≤ 6 * ‖φ‖ * ‖ψ‖) ∧
      (∀ (q : transdermalParameterBox) (φ : TransdermalV),
        (1 / 2 : ℝ) * ‖φ‖ ^ 2 ≤
          transdermalForm q.1 φ φ + (1 / 2 : ℝ) * ‖transdermalEmbed φ‖ ^ 2) ∧
      (∀ (q₁ q₂ : transdermalParameterBox) (φ ψ : TransdermalV),
        |transdermalForm q₁.1 φ ψ - transdermalForm q₂.1 φ ψ| ≤ dist q₁ q₂ * ‖φ‖ * ‖ψ‖) ∧
      GalerkinApproxC4 linearSplineSubspace ∧
      (∀ N : ℕ, Module.finrank ℝ (linearSplineSubspace N) = max N 1 + 1) ∧
      Continuous (fun q : transdermalParameterBox ↦ transdermalInputOp q.1) ∧
      Continuous (fun q : transdermalParameterBox ↦ transdermalOutputOpParam q.1) ∧
      ∀ N : ℕ, Continuous (uniformGridLoss yData
        (fun i k P ↦ expectedOutput
          (galerkinDiscreteOutput (linearSplineSubspace N)
            (fun p : transdermalParameterBox ↦ transdermalForm p.1)
            (fun p : transdermalParameterBox ↦ transdermalInputOp p.1)
            (fun p : transdermalParameterBox ↦ transdermalOutputOpParam p.1)
            τ (galerkinProjH (linearSplineSubspace N) transdermalEmbed
              injective_transdermalEmbed (x₀ i)) (u i) k.val) P)) := by
  refine ⟨transdermalParameterBox_nonempty, ?_, ?_, ?_, transdermal_satisfies_C4,
    finrank_linearSplineSubspace,
    continuous_transdermalInputOp.comp continuous_subtype_val,
    continuous_transdermalOutputOpParam.comp continuous_subtype_val, ?_⟩
  · simpa [show (2 : ℝ) + 4 = 6 by norm_num] using
      transdermalForm_boundedC1 (Q_set := transdermalParameterBox) (q₁_max := 2)
        (fun q ↦ (transdermalParameterBox_pos q).1.le) (fun q ↦ q.2.1.2)
  · exact (transdermalForm_coerciveC2 (Q_set := transdermalParameterBox) (q₁_min := 1 / 2)
      (by norm_num) (fun q ↦ q.2.1.1)).2
  · exact transdermal_satisfies_C3 transdermalParameterBox
  · intro N
    exact transdermal_galerkin_satisfies_B1 transdermalParameterBox yData τ x₀ u N

end NonVacuityWitness

end Papers.arxiv_2304_11806
