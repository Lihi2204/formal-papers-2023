module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2310_07817.WeakCondMeanCentered

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Weak Conditional Fréchet Mean, Optimality, and Global Linear Equivalence

Formalizes Sections 3.1–3.2 and Figure 1 of Bhattacharjee, Li, and Xue (`draft3.tex`, lines
462–563, `\eqref{model}` lines 667–670): explicit scalar weak conditional expectation
(`weakCondExpAt_real_eq`, `weakCondExpAt_real_eq_rangeInv`),
weak conditional Fréchet objective and minimizers (`weakFrechetObj`, `IsWeakCondFrechetMeanAt`,
`IsWeakCondFrechetMean`, `weakFrechetObj_eq_weakCondExpAt`), `condExpKernel` recovery
(`weakFrechetObj_ae_eq_condExp_dist_sq`, `ae_continuous_weakFrechetObj`,
`isWeakCondFrechetMeanAt_iff_ae_condExpKernel`),
$L^2$-optimality (`eLp_sq_sub_weakCondExp_le`, `eLp_sq_sub_weakCondExp_le_add_const`),
Hilbert-space response equivalence and four-way summary
(`weakFrechetObj_hilbert_sub_eq_norm_sq`, `isWeakCondFrechetMeanAt_hilbert_iff`,
`weakFrechetObj_hilbert_sub_eq_norm_sq_ae`, `isWeakCondFrechetMeanAt_hilbert_iff_ae`,
`condMean_fourWay_summary`), and global linear Fréchet equivalence
(`weakFrechetObj_linearKernel_eq_globalLinear`).

## Formalization Notes
* Theorem 5 (`\label{theorem:global linear frechet}`, line 556) omits $c \ge 0$ in
  $\kappa_X(x_1, x_2) = c + x_1^\top x_2$ (see `README.md#formalization-notes`, Item 2, and
  `not_posSemidef_linearKernel_of_neg` in `ErrataRates.lean`).
* Minor source notation typos corrected quietly: `\eqref{eq:weak:cond:fr:mean:fina_form}` (line
  489) swaps `X` and `x` (`\eqref{model}`, line 669, gives the intended formula), and
  `\label{theorem:weak frechet c mean and weak c mean}` and `\label{corollary:summary}` write
  $R_{UX}$ for $R_{YX}^{(c)}$.
-/

public section
noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 1. Explicit Scalar Formula -/
section ExplicitScalar
variable {Ω Ω_X : Type*} [MeasurableSpace Ω] (M : Type*) [NormedAddCommGroup M]
  [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- **Explicit scalar weak conditional expectation**:
`weakCondExpAt R_c X U P x = E[U] + ⟪k(·, x) - μ_X, R_c 1⟫_M`. -/
theorem weakCondExpAt_real_eq (R_c : ℝ →L[ℝ] M) {X : Ω → Ω_X} (U : Ω → ℝ) {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P) (x : Ω_X) :
    weakCondExpAt R_c X U P x =
      (∫ ω, U ω ∂P) + ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P, R_c 1⟫_ℝ := by
  have h := inner_weakCondExpAt R_c U hker x 1
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h
  rw [h, ← RKHS.inner_kerFun_one_real M (R_c 1) x,
    ← RKHS.inner_featureMean M hker (R_c 1), add_sub_assoc, ← inner_sub_right, real_inner_comm]

/-- **Explicit scalar weak conditional expectation via the Moore–Penrose range inverse**. -/
theorem weakCondExpAt_real_eq_rangeInv {X : Ω → Ω_X} {U : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (RKHS.kerFun M (X ω) 1 - RKHS.featureMean M X P) (U ω)) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : ℝ →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) {R_c : ℝ →L[ℝ] M}
    (hsol : RKHS.centeredCovOp M X P (R_c 1) = RKHS.centeredCrossCovOp M X U P 1)
    (hmem : R_c 1 ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure) (x : Ω_X) :
    weakCondExpAt R_c X U P x = (∫ ω, U ω ∂P) + ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
      ContinuousLinearMap.selfAdjointRangeInvFun (RKHS.centeredCovOp M X P) hself
        (∫ ω, U ω • (RKHS.kerFun M (X ω) 1 - RKHS.featureMean M X P) ∂P)⟫_ℝ := by
  have hy : RKHS.centeredCrossCovOp M X U P 1 ∈
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M) := hran ⟨(1 : ℝ), rfl⟩
  have h1 : centeredRegOp M X U P hself hran 1 = ContinuousLinearMap.selfAdjointRangeInvFun
      (RKHS.centeredCovOp M X P) hself (RKHS.centeredCrossCovOp M X U P 1) := by
    rw [ContinuousLinearMap.selfAdjointRangeInvFun_of_mem _ hself hy]
    exact ContinuousLinearMap.eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq _ hself ⟨_, hy⟩
      (centeredRegOp_mem_closure M X U P hself hran 1)
      (centeredCovOp_apply_centeredRegOp M X U P hself hran 1)
  rw [weakCondExpAt_real_eq M R_c U hker x, eq_centeredRegOp_of_mem_closure_of_apply_eq M X U P
    hself hran hmem hsol, h1, RKHS.centeredCrossCovOp_real_apply_one M hker hcross]

private lemma weakCondExp_real_eq (R_c : ℝ →L[ℝ] M) {X : Ω → Ω_X} (U : Ω → ℝ) {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P) : weakCondExp R_c X U P =
      fun ω ↦ R_c 1 (X ω) + ((∫ ω', U ω' ∂P) - ∫ ω', R_c 1 (X ω') ∂P) := by
  funext ω; have h := inner_weakCondExpAt R_c U hker (X ω) 1
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h; rw [weakCondExp_apply, h]; ring
end ExplicitScalar

/-! ### 2. Weak Conditional Fréchet Objective and Mean -/
section WeakFrechetDef
variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y] (M : Type*)
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

section WeakFrechetVars
variable (X : Ω → Ω_X) (Y : Ω → Ω_Y) (P : Measure Ω)
  (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
    LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))

/-- **Weak conditional Fréchet objective**:
`E[d(Y, y)²] + ⟪k(·, x) - μ_X, Σ_XX† Σ_{X d(Y, y)²} 1⟫_M`. -/
def weakFrechetObj (x : Ω_X) (y : Ω_Y) : ℝ := (∫ ω, dist (Y ω) y ^ 2 ∂P) +
  ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
    centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1⟫_ℝ
theorem weakFrechetObj_def (x : Ω_X) (y : Ω_Y) : weakFrechetObj M X Y P hself hran x y =
    (∫ ω, dist (Y ω) y ^ 2 ∂P) + ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
      centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1⟫_ℝ := by rfl

/-- Pointwise **weak conditional Fréchet mean** at `x : Ω_X`. -/
def IsWeakCondFrechetMeanAt (x : Ω_X) (y₀ : Ω_Y) : Prop :=
  IsMinOn (weakFrechetObj M X Y P hself hran x) Set.univ y₀
theorem isWeakCondFrechetMeanAt_def (x : Ω_X) (y₀ : Ω_Y) : IsWeakCondFrechetMeanAt M X Y P hself
    hran x y₀ = IsMinOn (weakFrechetObj M X Y P hself hran x) Set.univ y₀ := by rfl
@[simp, grind =] theorem isWeakCondFrechetMeanAt_iff (x : Ω_X) (y₀ : Ω_Y) :
    IsWeakCondFrechetMeanAt M X Y P hself hran x y₀ ↔ ∀ y : Ω_Y,
      weakFrechetObj M X Y P hself hran x y₀ ≤ weakFrechetObj M X Y P hself hran x y := by
  rw [isWeakCondFrechetMeanAt_def, isMinOn_univ_iff]

/-- **Weak conditional Fréchet mean regression function** `f : Ω_X → Ω_Y`. -/
def IsWeakCondFrechetMean (f : Ω_X → Ω_Y) : Prop :=
  ∀ x : Ω_X, IsWeakCondFrechetMeanAt M X Y P hself hran x (f x)
theorem isWeakCondFrechetMean_def (f : Ω_X → Ω_Y) : IsWeakCondFrechetMean M X Y P hself hran f =
    ∀ x : Ω_X, IsWeakCondFrechetMeanAt M X Y P hself hran x (f x) := by rfl
@[simp, grind =] theorem isWeakCondFrechetMean_iff (f : Ω_X → Ω_Y) : IsWeakCondFrechetMean M X Y
    P hself hran f ↔ ∀ x : Ω_X, IsWeakCondFrechetMeanAt M X Y P hself hran x (f x) := by rfl
end WeakFrechetVars

/-- Identification of `weakFrechetObj` with `weakCondExpAt` for a bounded centered regression
operator solving the normal equation in `(range Σ_XX).topologicalClosure`. -/
theorem weakFrechetObj_eq_weakCondExpAt {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) (x : Ω_X) (y : Ω_Y)
    {R_c : ℝ →L[ℝ] M} (hsol : RKHS.centeredCovOp M X P (R_c 1) =
      RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P 1)
    (hmem : R_c 1 ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure) :
    weakFrechetObj M X Y P hself hran x y =
      weakCondExpAt R_c X (fun ω ↦ dist (Y ω) y ^ 2) P x := by
  rw [weakCondExpAt_real_eq M R_c (fun ω ↦ dist (Y ω) y ^ 2) hker x,
    eq_centeredRegOp_of_mem_closure_of_apply_eq M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y)
      hmem hsol, weakFrechetObj_def]
end WeakFrechetDef

/-! ### 3. Recovery of the Conditional Fréchet Mean -/
section ConditionalFrechetRecovery
variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y]
  (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- **Recovery of the conditional Fréchet objective**: when `P[d(Y, y)² | comap X]` lies in
`(rkhsL2SubspaceModConst M X P).topologicalClosure`, `weakFrechetObj` at `(X ω, y)` equals
`P[d(Y, y)² | comap X]` a.e. -/
theorem weakFrechetObj_ae_eq_condExp_dist_sq {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X)
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (y : Ω_Y)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P)
    (hU : Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y' : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y' ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hL2 : MemLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hmem : hL2.toLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    (fun ω ↦ weakFrechetObj M X Y P hself hran (X ω) y) =ᵐ[P]
      P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M
    (aestronglyMeasurable_kerFun_comp M P hX hmeas_ker) hdiag
  let R_c := ContinuousLinearMap.toSpanSingleton ℝ
    (centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1)
  have hRc1 : R_c 1 = centeredRegOp M X _ P hself (hran y) 1 := by simp [R_c]
  have hsol : RKHS.centeredCovOp M X P (R_c 1) =
      RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P 1 :=
    hRc1 ▸ centeredCovOp_apply_centeredRegOp M X _ P hself (hran y) 1
  revert hL2 hmem; rw [show (fun ω ↦ dist (Y ω) y ^ 2) = fun ω ↦ ⟪(1 : ℝ), dist (Y ω) y ^ 2⟫_ℝ
    from funext fun _ ↦ (mul_one _).symm]; intro hL2 hmem
  filter_upwards [centeredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag
    (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hcross) hU
    (R_c := R_c.toLinearMap) (1 : ℝ) hsol hL2 hmem] with ω hω
  have h_in := inner_weakCondExpAt R_c (fun ω ↦ dist (Y ω) y ^ 2) hker (X ω) 1
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h_in
  rw [weakFrechetObj_eq_weakCondExpAt M hker hself hran (X ω) y hsol
    (hRc1 ▸ centeredRegOp_mem_closure M X _ P hself (hran y) 1), h_in]
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, coe_coe] using hω

private lemma continuous_integral_dist_sq_of_integrable [MeasurableSpace Ω_Y] [BorelSpace Ω_Y]
    {Y : Ω → Ω_Y} (hY : Measurable Y) {κ : Measure Ω} [IsProbabilityMeasure κ]
    {y₀ : Ω_Y} (hint : Integrable (fun ω' ↦ dist (Y ω') y₀ ^ 2) κ) :
    Continuous (fun y : Ω_Y ↦ ∫ ω', dist (Y ω') y ^ 2 ∂κ) := by
  rw [continuous_iff_continuousAt]; refine fun y₁ ↦ tendsto_integral_filter_of_dominated_convergence
    (fun ω' ↦ 2 * dist (Y ω') y₀ ^ 2 + 2 * (dist y₀ y₁ + 1) ^ 2)
    (Filter.Eventually.of_forall fun _ ↦ (((continuous_id.dist continuous_const).pow 2).measurable
      |>.comp hY).stronglyMeasurable.aestronglyMeasurable)
    (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy ↦ Filter.Eventually.of_forall
      fun ω' ↦ by
        have hd : dist (Y ω') y ≤ dist (Y ω') y₀ + (dist y₀ y₁ + 1) := by
          linarith [dist_triangle (Y ω') y₀ y, dist_triangle_right y₀ y y₁, hy.le]
        have hnn : 0 ≤ dist (Y ω') y := dist_nonneg; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (dist (Y ω') y₀ - (dist y₀ y₁ + 1))]⟩)
    ((hint.const_mul 2).add (integrable_const _))
    (Filter.Eventually.of_forall fun _ ↦ ((continuous_const.dist continuous_id).pow 2).continuousAt)

/-- Under the weak conditional Fréchet recovery assumptions on a pseudometric space `Ω_Y`,
the weak conditional Fréchet objective `y ↦ weakFrechetObj ... (X ω) y` is almost surely
continuous. -/
theorem ae_continuous_weakFrechetObj [StandardBorelSpace Ω]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X)
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : ∀ y : Ω_Y,
      Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P)
    (hU : ∀ y : Ω_Y, Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hL2 : ∀ y : Ω_Y,
      MemLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hdense : lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∀ᵐ ω ∂P, Continuous (weakFrechetObj M X Y P hself hran (X ω)) := by
  rcases isEmpty_or_nonempty Ω_Y with hEmpty | _
  · exact Filter.Eventually.of_forall fun _ ↦ continuous_iff_continuousAt.mpr fun y ↦ hEmpty.elim y
  let y₀ : Ω_Y := Classical.arbitrary Ω_Y
  let Φ : Ω → M := fun ω ↦ RKHS.kerFun M (X ω) 1 - RKHS.featureMean M X P
  have hΦ_sm : StronglyMeasurable Φ := (hmeas_ker.comp_measurable hX).sub stronglyMeasurable_const
  let M₀ : Submodule ℝ M := (Submodule.span ℝ (Set.range Φ)).topologicalClosure
  have hM₀_closed : IsClosed (M₀ : Set M) := Submodule.isClosed_topologicalClosure _
  have : SeparableSpace M₀ := hΦ_sm.isSeparable_range.span.closure.separableSpace
  have : SecondCountableTopology M₀ := UniformSpace.secondCountable_of_separable M₀
  have : CompleteSpace M₀ := hM₀_closed.completeSpace_coe
  let mM₀ : MeasurableSpace M₀ := borel M₀
  have bmM₀ : BorelSpace M₀ := ⟨rfl⟩
  let Φ₀ : Ω → M₀ := fun ω ↦ M₀.orthogonalProjectionOnto (Φ ω)
  have hΦ₀_coe : ∀ ω : Ω, (Φ₀ ω : M) = Φ ω := fun ω ↦ by
    have hmem : Φ ω ∈ M₀ := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, rfl⟩)
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Φ ω, hmem⟩)
  have hΦ₀_m : Measurable Φ₀ :=
    (M₀.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hΦ_sm).measurable
  let L (y : Ω_Y) (v : M₀) : ℝ :=
    (∫ ω, dist (Y ω) y ^ 2 ∂P) +
      ⟪(v : M), centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1⟫_ℝ
  have hL_eq : ∀ ω y, weakFrechetObj M X Y P hself hran (X ω) y = L y (Φ₀ ω) := fun ω y ↦ by
    dsimp only [L]; rw [weakFrechetObj_def, hΦ₀_coe]
  have hL_cont : ∀ y : Ω_Y, Continuous (L y) := fun y ↦
    continuous_const.add (continuous_subtype_val.inner continuous_const)
  let B (N : ℕ) : Set Ω :=
    {ω | P[fun ω' ↦ dist (Y ω') y₀ ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ≤
      (N : ℝ)}
  have hB_meas (N : ℕ) : MeasurableSet (B N) := by
    change MeasurableSet
      (P[fun ω' ↦ dist (Y ω') y₀ ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ⁻¹'
        Set.Iic (N : ℝ))
    exact (stronglyMeasurable_condExp.mono hX.comap_le).measurable measurableSet_Iic
  have hB_union : (⋃ N : ℕ, B N) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    exact exists_nat_ge _
  have hker_int : ∀ y : Ω_Y, (fun ω ↦ weakFrechetObj M X Y P hself hran (X ω) y) =ᵐ[P]
      fun ω ↦ ∫ ω', dist (Y ω') y ^ 2 ∂condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω := fun y ↦ by
    have hmem := hdense (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr (hL2 y).coeFn_toLp.symm))
    exact (weakFrechetObj_ae_eq_condExp_dist_sq M hX hmeas_ker hdiag y (hcross y) (hU y)
      hself hran (hL2 y) hmem).trans (condExp_ae_eq_integral_condExpKernel hX.comap_le (hU y))
  have hce_y₀ : P[fun ω' ↦ dist (Y ω') y₀ ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] =ᵐ[P]
      fun ω ↦ ∫ ω', dist (Y ω') y₀ ^ 2 ∂condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω :=
    condExp_ae_eq_integral_condExpKernel hX.comap_le (hU y₀)
  have hN_cont : ∀ N : ℕ,
      ∀ᵐ ω ∂(P.restrict (B N)), Continuous (weakFrechetObj M X Y P hself hran (X ω)) := by
    intro N
    let μN : Measure M₀ := (P.restrict (B N)).map Φ₀
    have hΦ_supp : ∀ᵐ ω ∂(P.restrict (B N)), Φ₀ ω ∈ μN.support := by
      have hnull : P.restrict (B N) (Φ₀ ⁻¹' μN.supportᶜ) = 0 := by
        rw [← Measure.map_apply hΦ₀_m Measure.isClosed_support.isOpen_compl.measurableSet]
        exact Measure.measure_compl_support
      exact ae_iff.mpr hnull
    have hbound_supp : ∀ (y₁ y₂ : Ω_Y), ∀ v ∈ μN.support,
        |L y₁ v - L y₂ v| ≤ dist y₁ y₂ * ((N : ℝ) + 1 + dist y₁ y₀ + dist y₂ y₀) := by
      intro y₁ y₂
      let C : ℝ := (N : ℝ) + 1 + dist y₁ y₀ + dist y₂ y₀
      let F : Set M₀ := {v : M₀ | |L y₁ v - L y₂ v| ≤ dist y₁ y₂ * C}
      have hF_closed : IsClosed F :=
        isClosed_le ((hL_cont y₁).sub (hL_cont y₂)).abs continuous_const
      have hF_ae_P : ∀ᵐ ω ∂(P.restrict (B N)), Φ₀ ω ∈ F := by
        have h1 := ae_restrict_of_ae (s := B N) (hker_int y₁)
        have h2 := ae_restrict_of_ae (s := B N) (hker_int y₂)
        have h0 := ae_restrict_of_ae (s := B N) hce_y₀
        have hi0 := ae_restrict_of_ae (s := B N)
          ((hU y₀).condExpKernel_ae (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›))
        have hi1 := ae_restrict_of_ae (s := B N)
          ((hU y₁).condExpKernel_ae (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›))
        have hi2 := ae_restrict_of_ae (s := B N)
          ((hU y₂).condExpKernel_ae (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›))
        have hmemB : ∀ᵐ ω ∂(P.restrict (B N)), ω ∈ B N := ae_restrict_mem (hB_meas N)
        filter_upwards [h1, h2, h0, hi0, hi1, hi2, hmemB] with ω hw1 hw2 hw0 hk0 hk1 hk2 hωB
        change |L y₁ (Φ₀ ω) - L y₂ (Φ₀ ω)| ≤ dist y₁ y₂ * C
        rw [← hL_eq ω y₁, ← hL_eq ω y₂, hw1, hw2, ← integral_sub hk1 hk2]
        let κ := condExpKernel P (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω
        have hN_le : ∫ ω', dist (Y ω') y₀ ^ 2 ∂κ ≤ (N : ℝ) := by
          rw [← hw0]; exact hωB
        have hdom_int : Integrable
            (fun ω' ↦ dist y₁ y₂ * (dist (Y ω') y₀ ^ 2 + 1 + dist y₁ y₀ + dist y₂ y₀)) κ :=
          ((hk0.add (integrable_const _)).add (integrable_const _)).add (integrable_const _)
            |>.const_mul _
        have hpt : ∀ ω', ‖dist (Y ω') y₁ ^ 2 - dist (Y ω') y₂ ^ 2‖ ≤
            dist y₁ y₂ * (dist (Y ω') y₀ ^ 2 + 1 + dist y₁ y₀ + dist y₂ y₀) := fun ω' ↦ by
          rw [Real.norm_eq_abs, show dist (Y ω') y₁ ^ 2 - dist (Y ω') y₂ ^ 2 =
            (dist (Y ω') y₁ - dist (Y ω') y₂) * (dist (Y ω') y₁ + dist (Y ω') y₂) by ring, abs_mul,
            abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
          have hd_diff : |dist (Y ω') y₁ - dist (Y ω') y₂| ≤ dist y₁ y₂ := by
            rw [dist_comm (Y ω') y₁, dist_comm (Y ω') y₂]; exact abs_dist_sub_le y₁ y₂ (Y ω')
          have hd_sum : dist (Y ω') y₁ + dist (Y ω') y₂ ≤
              dist (Y ω') y₀ ^ 2 + 1 + dist y₁ y₀ + dist y₂ y₀ := by
            have ht1 : dist (Y ω') y₁ ≤ dist (Y ω') y₀ + dist y₁ y₀ := by
              rw [dist_comm y₁ y₀]; exact dist_triangle _ _ _
            have ht2 : dist (Y ω') y₂ ≤ dist (Y ω') y₀ + dist y₂ y₀ := by
              rw [dist_comm y₂ y₀]; exact dist_triangle _ _ _
            nlinarith [sq_nonneg (dist (Y ω') y₀ - 1)]
          exact mul_le_mul hd_diff hd_sum (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono (hk1.sub hk2).norm hdom_int hpt).trans ?_)
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
        have hlin : ∫ ω', (dist (Y ω') y₀ ^ 2 + 1 + dist y₁ y₀ + dist y₂ y₀) ∂κ =
            (∫ ω', dist (Y ω') y₀ ^ 2 ∂κ) + (1 + dist y₁ y₀ + dist y₂ y₀) := by
          have hk01 : Integrable (fun ω' ↦ dist (Y ω') y₀ ^ 2 + 1) κ :=
            hk0.add (integrable_const _)
          have hk012 : Integrable (fun ω' ↦ dist (Y ω') y₀ ^ 2 + 1 + dist y₁ y₀) κ :=
            hk01.add (integrable_const _)
          rw [integral_add hk012 (integrable_const _), integral_add hk01 (integrable_const _),
            integral_add hk0 (integrable_const _), integral_const, integral_const, integral_const,
            probReal_univ, one_smul, one_smul, one_smul]
          ring
        rw [hlin]; dsimp only [C]; linarith
      have hF_ae : F ∈ ae μN := by
        rw [mem_ae_iff]; dsimp only [μN]
        rw [Measure.map_apply hΦ₀_m hF_closed.measurableSet.compl]
        exact ae_iff.mp hF_ae_P
      exact Measure.support_subset_of_isClosed hF_closed hF_ae
    filter_upwards [hΦ_supp] with ω hω
    have hfun_eq : weakFrechetObj M X Y P hself hran (X ω) = fun y ↦ L y (Φ₀ ω) :=
      funext (hL_eq ω)
    rw [hfun_eq, continuous_iff_continuousAt]
    intro y₁
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : ℝ := (N : ℝ) + 1 + dist y₁ y₀ + (dist y₁ y₀ + 1)
    have hK_pos : 0 < K := by positivity
    refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun {y₂} hy₂ ↦ ?_⟩
    have hy₂_1 : dist y₂ y₁ < 1 := hy₂.trans_le (min_le_left _ _)
    have hy₂_ε : dist y₂ y₁ < ε / K := hy₂.trans_le (min_le_right _ _)
    have htri : dist y₂ y₀ ≤ dist y₁ y₀ + 1 := by
      linarith [dist_triangle y₂ y₁ y₀, hy₂_1]
    have hbd := hbound_supp y₂ y₁ (Φ₀ ω) hω
    change |L y₂ (Φ₀ ω) - L y₁ (Φ₀ ω)| < ε
    calc |L y₂ (Φ₀ ω) - L y₁ (Φ₀ ω)|
        ≤ dist y₂ y₁ * ((N : ℝ) + 1 + dist y₂ y₀ + dist y₁ y₀) := hbd
      _ ≤ dist y₂ y₁ * K := by
          refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
          dsimp only [K]; linarith
      _ < (ε / K) * K := mul_lt_mul_of_pos_right hy₂_ε hK_pos
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'
  have hnull_all : P {ω | ¬ Continuous (weakFrechetObj M X Y P hself hran (X ω))} = 0 := by
    let E : Set Ω := {ω | ¬ Continuous (weakFrechetObj M X Y P hself hran (X ω))}
    have hE_eq : E = ⋃ N : ℕ, E ∩ B N := by
      rw [← Set.inter_iUnion, hB_union, Set.inter_univ]
    rw [show {ω | ¬ Continuous (weakFrechetObj M X Y P hself hran (X ω))} = E from rfl, hE_eq]
    refine measure_iUnion_null fun N ↦ ?_
    have hrest : P.restrict (B N) E = 0 := ae_iff.mp (hN_cont N)
    rwa [Measure.restrict_apply₀' (hB_meas N).nullMeasurableSet] at hrest
  exact ae_iff.mpr hnull_all

/-- **Equivalence of weak and strong conditional Fréchet means** on a standard Borel probability
space with separable Borel `Ω_Y`, when `M` is dense in `L²(P_X)` modulo constants. -/
theorem isWeakCondFrechetMeanAt_iff_ae_condExpKernel [StandardBorelSpace Ω] [SeparableSpace Ω_Y]
    [MeasurableSpace Ω_Y] [BorelSpace Ω_Y] {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y)
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : ∀ y : Ω_Y,
      Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P)
    (hU : ∀ y : Ω_Y, Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hL2 : ∀ y : Ω_Y,
      MemLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hdense : lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∀ᵐ ω ∂P, ∀ y₀ : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ ↔
      IsMinOn (fun y ↦ ∫ ω', dist (Y ω') y ^ 2 ∂
        ProbabilityTheory.condExpKernel P (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω)
        Set.univ y₀ := by
  rcases isEmpty_or_nonempty Ω_Y with hEmpty | _
  · exact Filter.Eventually.of_forall fun _ y₀ ↦ hEmpty.elim y₀
  have hcont := ae_continuous_weakFrechetObj M hX hmeas_ker hdiag hcross hU hself hran hL2 hdense
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Ω_Y
  have hD_ae : ∀ᵐ ω ∂P, ∀ d ∈ D, weakFrechetObj M X Y P hself hran (X ω) d = ∫ ω',
      dist (Y ω') d ^ 2 ∂ProbabilityTheory.condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω := by
    refine (ae_ball_iff hD_count).mpr fun d _ ↦ ?_
    have hmem := hdense (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr (hL2 d).coeFn_toLp.symm))
    filter_upwards [weakFrechetObj_ae_eq_condExp_dist_sq M hX hmeas_ker hdiag d (hcross d) (hU d)
      hself hran (hL2 d) hmem, condExp_ae_eq_integral_condExpKernel
      (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) (μ := P) hX.comap_le (hU d)]
      with ω h1 h2; exact h1.trans h2
  filter_upwards [hcont, hD_ae, (hU (Classical.arbitrary Ω_Y)).condExpKernel_ae] with ω hco hD hk
    y₀; rw [isWeakCondFrechetMeanAt_def, Continuous.ext_on hD_dense hco
    (continuous_integral_dist_sq_of_integrable hY hk) hD]
end ConditionalFrechetRecovery

/-! ### 4. $L^2$-Optimality of Weak Conditional Expectation -/
section L2Optimality
private lemma l2_inner_add_const_eq {Ω Ω_X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (φ ψ : Lp ℝ 2 P) {X : Ω → Ω_X} {f : Ω_X → ℝ} {d : ℝ} {g : Ω → ℝ}
    (hφ : (φ : Ω → ℝ) =ᵐ[P] fun ω ↦ f (X ω) + d) (hψ : (ψ : Ω → ℝ) =ᵐ[P] g)
    (hf : MemLp (fun ω ↦ f (X ω)) 2 P) (hg : MemLp g 2 P) :
    ⟪φ, ψ⟫_ℝ = (∫ ω, f (X ω) * g ω ∂P) + d * ∫ ω, g ω ∂P := by
  have hfg : Integrable (fun ω ↦ f (X ω) * g ω) P := hf.integrable_mul hg
  have hdg : Integrable (fun ω ↦ d * g ω) P := (hg.integrable one_le_two).const_mul d
  have hcg : ∫ ω, ⟪φ ω, ψ ω⟫_ℝ ∂P = ∫ ω, (f (X ω) + d) * g ω ∂P := integral_congr_ae (by
    filter_upwards [hφ, hψ] with ω h1 h2; rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm])
  rw [L2.inner_def, hcg, show (fun ω ↦ (f (X ω) + d) * g ω) = fun ω ↦ f (X ω) * g ω + d * g ω
    from funext fun _ ↦ add_mul _ _ _, integral_add hfg hdg, integral_const_mul]

variable {Ω Ω_X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X] (M : Type*)
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
variable {X : Ω → Ω_X} {U : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
  (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
  (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
  (hU : Integrable U P) {R_c : ℝ →L[ℝ] M}
  (hsol : RKHS.centeredCovOp M X P (R_c 1) = RKHS.centeredCrossCovOp M X U P 1)
  (hL2 : MemLp (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
include hX hmeas_ker hdiag hcross hU hsol hL2

private lemma condExp_sub_weakCondExp_mem_orthogonal
    (hw_memLp : MemLp (weakCondExp R_c X U P) 2 P) :
    hL2.toLp (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) -
      hw_memLp.toLp (weakCondExp R_c X U P) ∈
        ((rkhsL2SubspaceModConst M X P).topologicalClosure)ᗮ := by
  have hmeas_X := aestronglyMeasurable_kerFun_comp M P hX hmeas_ker
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas_X hdiag
  set c₀ : ℝ := (∫ ω', U ω' ∂P) - ∫ ω', R_c 1 (X ω') ∂P
  have hR_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag (R_c 1)
  have hR_int := hR_memLp.integrable one_le_two; have hw_eq := weakCondExp_real_eq M R_c U hker_int
  have hmean_w : ∫ ω, weakCondExp R_c X U P ω ∂P = ∫ ω, U ω ∂P := by
    rw [hw_eq, integral_add hR_int (integrable_const c₀), integral_const, probReal_univ, one_smul]
    dsimp only [c₀]; ring
  rw [(rkhsL2SubspaceModConst M X P).orthogonal_closure, Submodule.mem_orthogonal]
  intro φ hφ; obtain ⟨f, d, hfφ⟩ := (mem_rkhsL2SubspaceModConst_iff M X P φ).mp hφ
  have hf_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag f
  have hf_int := hf_memLp.integrable one_le_two
  have hfR_int : Integrable (fun ω ↦ f (X ω) * R_c 1 (X ω)) P := hf_memLp.integrable_mul hR_memLp
  have hfU_int : Integrable (fun ω ↦ f (X ω) * U ω) P := by
    simpa [RCLike.inner_apply, conj_trivial] using
      integrable_comp_mul_inner M hX hmeas_ker hU.aestronglyMeasurable hcross f 1
  have hinner_w := l2_inner_add_const_eq φ (hw_memLp.toLp _) hfφ
    (by filter_upwards [hw_memLp.coeFn_toLp] with ω hω; rw [hω, hw_eq]) hf_memLp
    (show MemLp (fun ω ↦ R_c 1 (X ω) + c₀) 2 P from hR_memLp.add (memLp_const c₀))
  rw [show (fun ω ↦ f (X ω) * (R_c 1 (X ω) + c₀)) = fun ω ↦ f (X ω) * R_c 1 (X ω) + f (X ω) * c₀
      from funext fun _ ↦ mul_add _ _ _, integral_add hfR_int (hf_int.mul_const c₀),
    integral_mul_const, ← hw_eq, hmean_w] at hinner_w
  have hinner_e := l2_inner_add_const_eq φ (hL2.toLp _) hfφ hL2.coeFn_toLp hf_memLp hL2
  have hfe : ∫ ω, f (X ω) * P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P =
      ∫ ω, f (X ω) * U ω ∂P := by
    simpa [RCLike.inner_apply, conj_trivial] using
      integral_mul_condExp_inner M hX hmeas_ker hcross hU f 1
  rw [hfe, integral_condExp hX.comap_le] at hinner_e
  have hcov := congrArg (fun v : M ↦ ⟪f, v⟫_ℝ) hsol
  rw [RKHS.inner_centeredCovOp M hker_int (RKHS.integrable_rankOne_kerFun_centered_self M
      hmeas_X hdiag) f (R_c 1), RKHS.inner_centeredCrossCovOp M hker_int hU
    (RKHS.integrable_rankOne_kerFun_centered_cross M hmeas_X hdiag hcross hU) f 1,
    integral_sub_mean_mul_sub_mean hf_int hR_int hfR_int,
    integral_sub_mean_mul_sub_mean hf_int (by simpa using hU) (by simpa using hfU_int)] at hcov
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at hcov
  rw [inner_sub_right, hinner_e, hinner_w]; dsimp only [c₀] at *; linarith

/-- **Best $L^2(P)$-approximation optimality of weak conditional expectation**: for any `φ` in
the $L^2(P)$-closure of `rkhsL2SubspaceModConst M X P`,
`E[(E[U | X] - E[U \bbar X])²] ≤ E[(E[U | X] - φ)²]`. -/
theorem eLp_sq_sub_weakCondExp_le
    {φ : Lp ℝ 2 P} (hφ : φ ∈ (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∫ ω, (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω -
        weakCondExp R_c X U P ω) ^ 2 ∂P ≤
      ∫ ω, (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω - φ ω) ^ 2 ∂P := by
  have hw_eq := weakCondExp_real_eq M R_c U (RKHS.integrable_kerFun_one_of_integrable_kernel_diag M
    (aestronglyMeasurable_kerFun_comp M P hX hmeas_ker) hdiag)
  set c₀ : ℝ := (∫ ω', U ω' ∂P) - ∫ ω', R_c 1 (X ω') ∂P
  have hw_memLp : MemLp (weakCondExp R_c X U P) 2 P := hw_eq ▸
    (memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag (R_c 1)).add (memLp_const c₀)
  set K := (rkhsL2SubspaceModConst M X P).topologicalClosure
  set eLp := hL2.toLp (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›])
  set wLp := hw_memLp.toLp (weakCondExp R_c X U P)
  have hw_K : wLp ∈ K := Submodule.le_topologicalClosure _ ((mem_rkhsL2SubspaceModConst_iff M X P
    wLp).mpr ⟨R_c 1, c₀, by filter_upwards [hw_memLp.coeFn_toLp] with ω hω; rw [hω, hw_eq]⟩)
  have horth := ((Submodule.mem_orthogonal _ _).mp (condExp_sub_weakCondExp_mem_orthogonal M hX
    hmeas_ker hdiag hcross hU hsol hL2 hw_memLp)) (wLp - φ) (K.sub_mem hw_K hφ)
  have hpyth : ‖eLp - φ‖ ^ 2 = ‖eLp - wLp‖ ^ 2 + ‖wLp - φ‖ ^ 2 := by
    have h0 : ⟪eLp - wLp, wLp - φ⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    rw [show eLp - φ = (eLp - wLp) + (wLp - φ) by abel, norm_add_sq_real, h0, mul_zero, add_zero]
  have hsq_eq {ψ : Lp ℝ 2 P} {g : Ω → ℝ} (hg : (ψ : Ω → ℝ) =ᵐ[P] g) : ‖eLp - ψ‖ ^ 2 =
      ∫ ω, (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω - g ω) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub eLp ψ, hL2.coeFn_toLp, hg] with ω hsub he hψ
    rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hψ]; dsimp only [eLp]; rw [he, ← sq]
  rw [← hsq_eq hw_memLp.coeFn_toLp, ← hsq_eq Filter.EventuallyEq.rfl, hpyth]
  linarith [sq_nonneg ‖wLp - φ‖]

/-- Concrete `f (X ω) + c` specialization of `eLp_sq_sub_weakCondExp_le`. -/
theorem eLp_sq_sub_weakCondExp_le_add_const (f : M) (c : ℝ) :
    ∫ ω, (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω -
        weakCondExp R_c X U P ω) ^ 2 ∂P ≤
      ∫ ω, (P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω - (f (X ω) + c)) ^ 2 ∂P := by
  have hfc_memLp : MemLp (fun ω ↦ f (X ω) + c) 2 P :=
    (memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag f).add (memLp_const c)
  refine (eLp_sq_sub_weakCondExp_le M hX hmeas_ker hdiag hcross hU hsol hL2
    (Submodule.le_topologicalClosure _ ((mem_rkhsL2SubspaceModConst_iff M X P
      (hfc_memLp.toLp (fun ω ↦ f (X ω) + c))).mpr ⟨f, c, hfc_memLp.coeFn_toLp⟩))).trans_eq
    (integral_congr_ae ?_); filter_upwards [hfc_memLp.coeFn_toLp] with ω hω; rw [hω]
end L2Optimality

/-! ### 5. Hilbert-Space Response Equivalence and Four-Way Summary -/
section HilbertResponse
variable {Ω Ω_X H_Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H_Y] (M : Type*)
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

private lemma integrable_rankOne_kerFun_sub_featureMean {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {X : Ω → Ω_X} {W : Ω → V} {P : Measure Ω}
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hmeasW : AEStronglyMeasurable W P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖W ω‖) P)
    (hW : Integrable W P) : Integrable (fun ω ↦
      InnerProductSpace.rankOne ℝ (RKHS.kerFun M (X ω) 1 - RKHS.featureMean M X P) (W ω)) P := by
  set mX := RKHS.featureMean M X P
  refine (hcross.add (hW.norm.const_mul ‖mX‖)).mono' ((InnerProductSpace.rankOne ℝ (E := M)
    (F := V)).aestronglyMeasurable_comp₂ (hmeas.sub aestronglyMeasurable_const) hmeasW)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖RKHS.kerFun M (X ω) 1 - mX‖ ≤ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) + ‖mX‖ := by
    simpa [RKHS.norm_kerFun_one] using norm_sub_le (RKHS.kerFun M (X ω) 1) mX
  rw [InnerProductSpace.norm_rankOne]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (W ω))).trans_eq (add_mul _ _ _)

private lemma integrable_hilbert_moments {X : Ω → Ω_X} {Y : Ω → H_Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (hY2 : MemLp Y 2 P)
    (hcross_sq : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖Y ω‖ ^ 2) P)
    (y : H_Y) : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖Y ω‖) P ∧
      Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P ∧
      Integrable (fun ω ↦ dist (Y ω) y ^ 2) P ∧ Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
  have hker_memLp : MemLp (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm (by simpa only [← RKHS.norm_kerFun_one] using hmeas.norm)]
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M _)] using hdiag
  have hdist_int : Integrable (fun ω ↦ dist (Y ω) y ^ 2) P := by
    simpa only [dist_eq_norm, Pi.sub_apply] using
      (memLp_two_iff_integrable_sq_norm
        (hY2.sub (memLp_const y)).aestronglyMeasurable).mp (hY2.sub (memLp_const y))
  refine ⟨hker_memLp.integrable_mul hY2.norm, ((hcross_sq.const_mul 2).add
    ((hker_memLp.integrable one_le_two).const_mul (2 * ‖y‖ ^ 2))).mono'
      (hker_memLp.aestronglyMeasurable.mul hdist_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_), hdist_int,
    (memLp_two_iff_integrable_sq_norm hY2.aestronglyMeasurable).mp hY2⟩
  have hle : dist (Y ω) y ^ 2 ≤ 2 * ‖Y ω‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    rw [dist_eq_norm]
    nlinarith [norm_sub_le (Y ω) y, sq_nonneg (‖Y ω‖ - ‖y‖), norm_nonneg (Y ω - y)]
  have hm := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (RKHS.kernel M (X ω) (X ω) 1))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  dsimp only [Pi.add_apply]; linarith

variable [InnerProductSpace ℝ H_Y]

private lemma centeredCrossCovOp_dist_sq_eq {X : Ω → Ω_X} {Y : Ω → H_Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (hY2 : MemLp Y 2 P)
    (hcross_sq : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖Y ω‖ ^ 2) P)
    (y : H_Y) : RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P 1 =
      RKHS.centeredCrossCovOp M X (fun ω ↦ ‖Y ω‖ ^ 2) P 1 -
        (2 : ℝ) • RKHS.centeredCrossCovOp M X Y P y := by
  obtain ⟨hcross_Y, hcross_dist, hdist_int, hY_sq⟩ :=
    integrable_hilbert_moments M hmeas hdiag hY2 hcross_sq y
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  have hcc_dist := integrable_rankOne_kerFun_sub_featureMean M hmeas hdist_int.aestronglyMeasurable
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hcross_dist) hdist_int
  have hcc_sq := integrable_rankOne_kerFun_sub_featureMean M hmeas hY_sq.aestronglyMeasurable
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hcross_sq) hY_sq
  have hcc_Y := integrable_rankOne_kerFun_sub_featureMean M hmeas hY2.aestronglyMeasurable hcross_Y
    (hY2.integrable one_le_two)
  rw [RKHS.centeredCrossCovOp_real_apply_one M hker hcc_dist,
    RKHS.centeredCrossCovOp_real_apply_one M hker hcc_sq,
    RKHS.centeredCrossCovOp_eq_uncentered_right M hker hcc_Y,
    ContinuousLinearMap.integral_apply hcc_Y y]
  set mX := RKHS.featureMean M X P
  have h0 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    ((apply ℝ M (1 : ℝ)).integrable_comp hcc_sq).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [apply_apply, rankOne_apply, RCLike.inner_apply, conj_trivial, one_mul])
  have h1 : Integrable (fun ω ↦ (2 * ⟪Y ω, y⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    (((apply ℝ M y).integrable_comp hcc_Y).smul (2 : ℝ)).congr (Filter.Eventually.of_forall
      fun ω ↦ by dsimp only [Pi.smul_apply]; rw [apply_apply, rankOne_apply, smul_smul])
  have h01 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) -
      (2 * ⟪Y ω, y⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) P := h0.sub h1
  have h2 : Integrable (fun ω ↦ ‖y‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    (hker.sub (integrable_const mX)).smul (‖y‖ ^ 2)
  have hz : ∫ ω, ‖y‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) ∂P = 0 := by
    rw [integral_smul, integral_sub hker (integrable_const mX), integral_const, probReal_univ,
      one_smul]; dsimp only [mX]; rw [← RKHS.featureMean_def, sub_self, smul_zero]
  rw [show (fun ω ↦ dist (Y ω) y ^ 2 • (RKHS.kerFun M (X ω) 1 - mX)) = fun ω ↦
      (‖Y ω‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) -
        (2 * ⟪Y ω, y⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) +
        ‖y‖ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) from funext fun ω ↦ by
      rw [dist_eq_norm, norm_sub_sq_real, add_smul, sub_smul],
    integral_add h01 h2, integral_sub h0 h1, hz, add_zero, ← integral_smul (2 : ℝ)]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [rankOne_apply, smul_smul]))

private lemma isMinOn_iff_eq_of_sub_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {m y₀ : E} (h : ∀ z, F z - F m = ‖z - m‖ ^ 2) : IsMinOn F Set.univ y₀ ↔ y₀ = m := by
  rw [isMinOn_univ_iff]; exact ⟨fun hm ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [hm m, h y₀]) (sq_nonneg _)))), fun he z ↦ by
      rw [he]; linarith [h z, sq_nonneg ‖z - m‖]⟩

variable [CompleteSpace H_Y]

private lemma integral_dist_sq_eq_sub_inner {Y : Ω → H_Y} {κ : Measure Ω} [IsProbabilityMeasure κ]
    (hY : Integrable Y κ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) κ) (z : H_Y) :
    ∫ ω, dist (Y ω) z ^ 2 ∂κ = (∫ ω, ‖Y ω‖ ^ 2 ∂κ) - 2 * ⟪∫ ω, Y ω ∂κ, z⟫_ℝ + ‖z‖ ^ 2 := by
  have hYz : Integrable (fun ω ↦ 2 * ⟪Y ω, z⟫_ℝ) κ := (hY.inner_const z).const_mul 2
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, z⟫_ℝ) κ := hY_sq.sub hYz
  have hin : ∫ ω, ⟪Y ω, z⟫_ℝ ∂κ = ⟪∫ ω, Y ω ∂κ, z⟫_ℝ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using ((innerSL ℝ z).integral_comp_comm hY)
  rw [show (fun ω ↦ dist (Y ω) z ^ 2) = fun ω ↦ (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, z⟫_ℝ) + ‖z‖ ^ 2 from
    funext fun ω ↦ by rw [dist_eq_norm, norm_sub_sq_real], integral_add hsub (integrable_const _),
    integral_sub hY_sq hYz, integral_const_mul, integral_const, probReal_univ, one_smul, hin]

private lemma weakCondExp_eq_proj_ae [SeparableSpace H_Y] {X : Ω → Ω_X} (Y : Ω → H_Y)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (R_XY : H_Y →L[ℝ] M) :
    ∃ R_proj : H_Y →L[ℝ] M,
      (∀ α : H_Y, RKHS.centeredCovOp M X P (R_proj α) = RKHS.centeredCovOp M X P (R_XY α)) ∧
      (∀ α : H_Y,
        R_proj α ∈ (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure) ∧
      weakCondExp R_XY X Y P =ᵐ[P] weakCondExp R_proj X Y P := by
  set K := (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure
  have : CompleteSpace K := (LinearMap.range
    (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).isClosed_topologicalClosure.completeSpace_coe
  let R_proj := K.starProjection.comp R_XY
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  have hcov_eq (α : H_Y) :
      RKHS.centeredCovOp M X P (R_proj α) = RKHS.centeredCovOp M X P (R_XY α) := by
    have hd : R_XY α - R_proj α ∈ LinearMap.ker (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M) := by
      rw [ContinuousLinearMap.ker_eq_orthogonal_range_of_isSelfAdjoint hself,
        ← Submodule.orthogonal_closure]; exact Submodule.sub_starProjection_mem_orthogonal (R_XY α)
    rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hd; exact hd.symm
  refine ⟨R_proj, hcov_eq, fun α ↦ K.starProjection_apply_mem (R_XY α),
    ae_eq_of_forall_inner_ae_eq fun d ↦ ?_⟩
  set v : M := R_XY d - R_proj d
  have hv_meas : AEStronglyMeasurable (fun ω ↦ v (X ω)) P := ((innerSL ℝ v).continuous
    |>.comp_aestronglyMeasurable hmeas).congr (Filter.Eventually.of_forall fun ω ↦
      RKHS.inner_kerFun_one_real M v (X ω))
  have hv_memLp : MemLp (fun ω ↦ v (X ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hv_meas]
    refine (hdiag.const_mul (‖v‖ ^ 2)).mono' (hv_meas.norm.pow 2) (Filter.Eventually.of_forall
      fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← RKHS.inner_kerFun_one_real M v (X ω),
      ← RKHS.norm_sq_kerFun_one M (X ω), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) _ _) 2
  have hv_int : Integrable (fun ω ↦ (v (X ω) - ∫ ω', v (X ω') ∂P) ^ 2) P := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
      (hv_memLp.sub (memLp_const _)).aestronglyMeasurable).mp (hv_memLp.sub (memLp_const _))
  have h0 : ∫ ω, (v (X ω) - ∫ ω', v (X ω') ∂P) ^ 2 ∂P = 0 := by
    have h := RKHS.inner_centeredCovOp M hker
      (RKHS.integrable_rankOne_kerFun_centered_self M hmeas hdiag) v v
    simp_rw [← sq] at h; rw [← h, show RKHS.centeredCovOp M X P v = 0 by
      rw [map_sub, hcov_eq d, sub_self], inner_zero_right]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv_int).mp h0] with ω hω
  have hsub := sq_eq_zero_iff.mp hω
  rw [← RKHS.inner_featureMean M hker v, show v = R_XY d - R_proj d from rfl, inner_sub_left,
    RKHS.inner_featureMean M hker, RKHS.inner_featureMean M hker, RKHS.coe_sub, Pi.sub_apply]
    at hsub
  simp only [weakCondExp_apply, inner_weakCondExpAt R_XY Y hker (X ω) d,
    inner_weakCondExpAt R_proj Y hker (X ω) d]; linarith

section HilbertTheorems
variable {X : Ω → Ω_X} {Y : Ω → H_Y} {P : Measure Ω} [IsProbabilityMeasure P]
  (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
  (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (hY2 : MemLp Y 2 P)
  (hcross_sq : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖Y ω‖ ^ 2) P)
  (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : H_Y,
    LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) {R_XY : H_Y →L[ℝ] M}
  (hsol : ∀ α : H_Y, RKHS.centeredCovOp M X P (R_XY α) = RKHS.centeredCrossCovOp M X Y P α)
include hmeas hdiag hY2 hcross_sq hself hran hsol

/-- **Hilbert-space variance identity for `weakFrechetObj`**:
`weakFrechetObj M X Y P hself hran x y - weakFrechetObj M X Y P hself hran x (E[Y \bbar X = x]) =
‖y - E[Y \bbar X = x]‖²`. -/
theorem weakFrechetObj_hilbert_sub_eq_norm_sq (hmem : ∀ α : H_Y,
      R_XY α ∈ (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) (y : H_Y) : weakFrechetObj M X Y P hself hran x y -
      weakFrechetObj M X Y P hself hran x (weakCondExpAt R_XY X Y P x) =
      ‖y - weakCondExpAt R_XY X Y P x‖ ^ 2 := by
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  obtain ⟨_, _, _, hY_sq⟩ := integrable_hilbert_moments M hmeas hdiag hY2 hcross_sq y
  set m : H_Y := weakCondExpAt R_XY X Y P x
  set g₀ : M := centeredRegOp M X (fun ω ↦ dist (Y ω) 0 ^ 2) P hself (hran 0) 1
  have hval (z : H_Y) : weakFrechetObj M X Y P hself hran x z = ((∫ ω, ‖Y ω‖ ^ 2 ∂P) +
      ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P, g₀⟫_ℝ) + ‖z‖ ^ 2 - 2 * ⟪m, z⟫_ℝ := by
    have hreg : centeredRegOp M X (fun ω ↦ dist (Y ω) z ^ 2) P hself (hran z) 1 =
        g₀ - (2 : ℝ) • R_XY z := by
      symm; refine eq_centeredRegOp_of_mem_closure_of_apply_eq M X (fun ω ↦ dist (Y ω) z ^ 2) P
        hself (hran z) (Submodule.sub_mem _ (centeredRegOp_mem_closure M X _ P hself (hran 0) 1)
          (Submodule.smul_mem _ 2 (hmem z))) ?_
      rw [map_sub, map_smul, centeredCovOp_apply_centeredRegOp, hsol z]
      simpa [dist_zero_right] using
        (centeredCrossCovOp_dist_sq_eq M hmeas hdiag hY2 hcross_sq z).symm
    have hm_inner : ⟪m, z⟫_ℝ = ⟪∫ ω, Y ω ∂P, z⟫_ℝ +
        ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P, R_XY z⟫_ℝ := by
      dsimp only [m]; rw [weakCondExpAt_eq_add_adjoint_sub_featureMean R_XY Y hker x,
        inner_add_left, adjoint_inner_left]
    rw [weakFrechetObj_def, hreg, inner_sub_right, real_inner_smul_right,
      integral_dist_sq_eq_sub_inner (hY2.integrable one_le_two) hY_sq z, hm_inner]; ring
  rw [hval y, hval m, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm y m]; ring

/-- **Pointwise equivalence of weak conditional Fréchet mean and weak conditional mean** on a
Hilbert space. -/
theorem isWeakCondFrechetMeanAt_hilbert_iff (hmem : ∀ α : H_Y,
      R_XY α ∈ (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (x : Ω_X) (y₀ : H_Y) : IsWeakCondFrechetMeanAt M X Y P hself hran x y₀ ↔
      y₀ = weakCondExpAt R_XY X Y P x := isMinOn_iff_eq_of_sub_eq_norm_sq
  (weakFrechetObj_hilbert_sub_eq_norm_sq M hmeas hdiag hY2 hcross_sq hself hran hsol hmem x)

/-- **Almost-sure Hilbert-space variance identity** without closure assumption. -/
theorem weakFrechetObj_hilbert_sub_eq_norm_sq_ae [SeparableSpace H_Y] :
    ∀ᵐ ω ∂P, ∀ y : H_Y, weakFrechetObj M X Y P hself hran (X ω) y -
        weakFrechetObj M X Y P hself hran (X ω) (weakCondExp R_XY X Y P ω) =
        ‖y - weakCondExp R_XY X Y P ω‖ ^ 2 := by
  obtain ⟨R_proj, hcov_eq, hmem, hae⟩ := weakCondExp_eq_proj_ae M Y hmeas hdiag hself R_XY
  filter_upwards [hae] with ω hω y; rw [hω, weakCondExp_apply]
  exact weakFrechetObj_hilbert_sub_eq_norm_sq M hmeas hdiag hY2 hcross_sq hself hran
    (fun α ↦ (hcov_eq α).trans (hsol α)) hmem (X ω) y

/-- **Almost-sure equivalence of weak conditional Fréchet mean and weak conditional mean**
without closure assumption. -/
theorem isWeakCondFrechetMeanAt_hilbert_iff_ae [SeparableSpace H_Y] :
    ∀ᵐ ω ∂P, ∀ y₀ : H_Y, IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ ↔
      y₀ = weakCondExp R_XY X Y P ω := by
  filter_upwards [weakFrechetObj_hilbert_sub_eq_norm_sq_ae M hmeas hdiag hY2 hcross_sq hself hran
    hsol] with ω hω y₀; exact isMinOn_iff_eq_of_sub_eq_norm_sq hω
end HilbertTheorems

/-- **Four-way summary diagram** (Corollary 5 / Figure 1): for a separable real Hilbert space
response, both vertical equivalences (`E_\oplus(Y|X) = E(Y|X)` and `E_\oplus(Y \bbar X) =
E(Y \bbar X)`) hold a.s., and when `M` is dense in `L²(P_X)` modulo constants both horizontal
equivalences (`E(Y \bbar X) = E(Y|X)` and `E_\oplus(Y \bbar X) = E_\oplus(Y|X)`) hold a.s. -/
theorem condMean_fourWay_summary [StandardBorelSpace Ω] [MeasurableSpace Ω_X] [SeparableSpace H_Y]
    {X : Ω → Ω_X} {Y : Ω → H_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (hY2 : MemLp Y 2 P)
    (hcross_sq : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖Y ω‖ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : H_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) {R_XY : H_Y →L[ℝ] M}
    (hsol : ∀ α : H_Y, RKHS.centeredCovOp M X P (R_XY α) = RKHS.centeredCrossCovOp M X Y P α) :
    (∀ᵐ ω ∂P, ∀ y₀ : H_Y,
      IsMinOn (fun y ↦ ∫ ω', dist (Y ω') y ^ 2 ∂ProbabilityTheory.condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω) Set.univ y₀ ↔
        y₀ = P[Y | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω) ∧
    (∀ᵐ ω ∂P, ∀ y₀ : H_Y,
      IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ ↔ y₀ = weakCondExp R_XY X Y P ω) ∧
    (lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
        (rkhsL2SubspaceModConst M X P).topologicalClosure →
      weakCondExp R_XY X Y P =ᵐ[P] P[Y | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∧
    (lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
        (rkhsL2SubspaceModConst M X P).topologicalClosure →
      ∀ᵐ ω ∂P, ∀ y₀ : H_Y, IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ ↔
        IsMinOn (fun y ↦ ∫ ω', dist (Y ω') y ^ 2 ∂ProbabilityTheory.condExpKernel P
          (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω) Set.univ y₀) := by
  have hmeas_X := aestronglyMeasurable_kerFun_comp M P hX hmeas_ker
  have hY_int : Integrable Y P := hY2.integrable one_le_two
  obtain ⟨hcross_Y, _, _, hY_sq⟩ := integrable_hilbert_moments M hmeas_X hdiag hY2 hcross_sq 0
  have hleft : ∀ᵐ ω ∂P, ∀ y₀ : H_Y,
      IsMinOn (fun y ↦ ∫ ω', dist (Y ω') y ^ 2 ∂ProbabilityTheory.condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω) Set.univ y₀ ↔
        y₀ = P[Y | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω := by
    filter_upwards [condExp_ae_eq_integral_condExpKernel hX.comap_le hY_int,
      hY_int.condExpKernel_ae, hY_sq.condExpKernel_ae] with ω hωY hkY hkSq y₀
    refine isMinOn_iff_eq_of_sub_eq_norm_sq fun z ↦ ?_
    rw [integral_dist_sq_eq_sub_inner hkY hkSq z, integral_dist_sq_eq_sub_inner hkY hkSq _, hωY,
      norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm z (∫ ω', Y ω' ∂_)]
    ring
  have hright :=
    isWeakCondFrechetMeanAt_hilbert_iff_ae M hmeas_X hdiag hY2 hcross_sq hself hran hsol
  have hhoriz : lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
      (rkhsL2SubspaceModConst M X P).topologicalClosure → weakCondExp R_XY X Y P =ᵐ[P]
        P[Y | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] :=
    fun hdense ↦ weakCondExp_ae_eq_condExp M hX hmeas_ker hdiag hcross_Y hY_int hsol fun α ↦ by
      have hL2 : MemLp (P[fun ω ↦ ⟪α, Y ω⟫_ℝ |
          MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P :=
        ((innerSL ℝ α).comp_memLp' hY2).condExp one_le_two
      exact ⟨hL2, hdense (mem_lpMeas_iff_aestronglyMeasurable.mpr
        (stronglyMeasurable_condExp.aestronglyMeasurable.congr hL2.coeFn_toLp.symm))⟩
  refine ⟨hleft, hright, hhoriz, fun hdense ↦ ?_⟩
  filter_upwards [hleft, hright, hhoriz hdense] with ω hL hR hEq y₀; rw [hR, hL, hEq]
end HilbertResponse

/-! ### 6. Equivalence with Global Linear Fréchet Regression -/
section GlobalLinearEquivalence
variable {Ω Ω_Y : Type*} {p : ℕ} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y] (M : Type*)
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]

private def linearIsometryOfInnerEq {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (f : E → N) (hf : ∀ x y, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ) : E →ₗᵢ[ℝ] N where
  toFun := f
  map_add' a b := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, hf]; ring
  map_smul' r a := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    simp only [RingHom.id_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hf]; ring
  norm_map' a := by
    change ‖f a‖ = ‖a‖; rw [← Real.sqrt_sq (norm_nonneg (f a)), ← Real.sqrt_sq (norm_nonneg a),
      ← real_inner_self_eq_norm_sq, hf, real_inner_self_eq_norm_sq]

private def affineLinearKernelIsometry {c : ℝ}
    (hk : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin p), RKHS.kernel M x₁ x₂ 1 = c + ⟪x₁, x₂⟫_ℝ) :
    EuclideanSpace ℝ (Fin p) →ₗᵢ[ℝ] M :=
  linearIsometryOfInnerEq (fun x ↦ RKHS.kerFun M x 1 - RKHS.kerFun M 0 1) fun x₁ x₂ ↦ by
    simp only [inner_sub_left, inner_sub_right, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hk,
      inner_zero_left, inner_zero_right]; rw [real_inner_comm x₂ x₁]; ring

/-- **Equivalence with global linear Fréchet regression**: on `EuclideanSpace ℝ (Fin p)` with
constant-shifted linear kernel `RKHS.kernel M x₁ x₂ 1 = c + ⟪x₁, x₂⟫_ℝ`, `MemLp X 2 P`, and
invertible `Sigma_X` representing `Cov(X)`, `weakFrechetObj` equals
`∫ ω, (1 + ⟪x - E[X], Sigma_X⁻¹ (X ω - E[X])⟫) * dist (Y ω) y ^ 2 ∂P`. -/
theorem weakFrechetObj_linearKernel_eq_globalLinear {c : ℝ}
    (hk : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin p), RKHS.kernel M x₁ x₂ 1 = c + ⟪x₁, x₂⟫_ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX2 : MemLp X 2 P) (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y' : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y' ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (Sigma_X : EuclideanSpace ℝ (Fin p) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (hSigma : ∀ u v : EuclideanSpace ℝ (Fin p),
      ⟪u, Sigma_X v⟫_ℝ = ∫ ω, ⟪u, X ω - ∫ ω', X ω' ∂P⟫_ℝ * ⟪v, X ω - ∫ ω', X ω' ∂P⟫_ℝ ∂P)
    (x : EuclideanSpace ℝ (Fin p)) (y : Ω_Y) (hU : Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P) :
    weakFrechetObj M X Y P hself hran x y = ∫ ω,
      (1 + ⟪x - ∫ ω', X ω' ∂P, Sigma_X.symm (X ω - ∫ ω', X ω' ∂P)⟫_ℝ) * dist (Y ω) y ^ 2 ∂P := by
  have hc : 0 ≤ c := by
    simpa [hk] using RKHS.kernel_diag_one_nonneg M (0 : EuclideanSpace ℝ (Fin p))
  let φ := affineLinearKernelIsometry M hk
  have hφ (z : EuclideanSpace ℝ (Fin p)) : φ z = RKHS.kerFun M z 1 - RKHS.kerFun M 0 1 := rfl
  have hX_meas := hX2.aestronglyMeasurable; have hX_int := hX2.integrable one_le_two
  have hmeas_ker : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P :=
    ((aestronglyMeasurable_const (b := RKHS.kerFun M 0 1)).add (φ.continuous
      |>.comp_aestronglyMeasurable hX_meas)).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, hφ, add_sub_cancel])
  have hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P := ((integrable_const c).add
    ((memLp_two_iff_integrable_sq_norm hX_meas).mp hX2)).congr (Filter.Eventually.of_forall
      fun ω ↦ by dsimp only [Pi.add_apply]; rw [hk, real_inner_self_eq_norm_sq])
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas_ker hdiag
  set μX := ∫ ω', X ω' ∂P
  have hmX_eq : RKHS.featureMean M X P = RKHS.kerFun M 0 1 + φ μX := by
    have hφ_int : Integrable (fun ω ↦ φ (X ω)) P := φ.toContinuousLinearMap.integrable_comp hX_int
    have hφ_comm : ∫ ω, φ (X ω) ∂P = φ μX := φ.toContinuousLinearMap.integral_comp_comm hX_int
    rw [RKHS.featureMean_def, show (fun ω ↦ RKHS.kerFun M (X ω) 1) = fun ω ↦ RKHS.kerFun M 0 1 +
      φ (X ω) from funext fun ω ↦ by rw [hφ, add_sub_cancel], integral_add (integrable_const _)
      hφ_int, integral_const, probReal_univ, one_smul, hφ_comm]
  have hsub_eq (z : EuclideanSpace ℝ (Fin p)) : RKHS.kerFun M z 1 - RKHS.featureMean M X P =
      φ (z - μX) := by rw [hmX_eq, map_sub, hφ z, hφ μX]; abel
  have hcov_φ (v : EuclideanSpace ℝ (Fin p)) : RKHS.centeredCovOp M X P (φ v) = φ (Sigma_X v) := by
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_centeredCovOp M hker (RKHS.integrable_rankOne_kerFun_centered_self M hmeas_ker
      hdiag) f (φ v)]
    change _ = ⟪f, φ.toContinuousLinearMap (Sigma_X v)⟫_ℝ
    rw [← adjoint_inner_left, hSigma _ v]; refine integral_congr_ae (Filter.Eventually.of_forall
      fun ω ↦ ?_)
    have heval (g : M) : g (X ω) - ∫ ω', g (X ω') ∂P = ⟪g, φ (X ω - μX)⟫_ℝ := by
      rw [← RKHS.inner_kerFun_one_real M g (X ω), ← RKHS.inner_featureMean M hker g,
        ← inner_sub_right, hsub_eq]
    dsimp only; rw [heval f, heval (φ v), φ.inner_map_map,
      ← (adjoint_inner_left φ.toContinuousLinearMap (X ω - μX) f).symm]; rfl
  set U : Ω → ℝ := fun ω ↦ dist (Y ω) y ^ 2; set b : EuclideanSpace ℝ (Fin p) :=
    ∫ ω, U ω • (X ω - μX) ∂P
  have hb_int : Integrable (fun ω ↦ U ω • (X ω - μX)) P := by
    refine (hcross.add (hU.const_mul ‖μX‖)).mono' (hU.aestronglyMeasurable.smul
      (hX_meas.sub aestronglyMeasurable_const)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hX_le : ‖X ω‖ ≤ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) := by
      rw [hk, real_inner_self_eq_norm_sq]; exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left hc))
    have hle := mul_le_mul_of_nonneg_right ((norm_sub_le (X ω) μX).trans
      (add_le_add hX_le le_rfl)) (sq_nonneg (dist (Y ω) y))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; linarith
  have hcc_U := integrable_rankOne_kerFun_sub_featureMean M hmeas_ker hU.aestronglyMeasurable
    (by simpa [U, Real.norm_of_nonneg (sq_nonneg _)] using hcross) hU
  have hcross_eq : RKHS.centeredCrossCovOp M X U P 1 = φ b := by
    rw [RKHS.centeredCrossCovOp_real_apply_one M hker hcc_U]; simp_rw [hsub_eq, ← map_smul φ]
    simpa only [LinearIsometry.coe_toContinuousLinearMap] using
      φ.toContinuousLinearMap.integral_comp_comm hb_int
  have hreg_eq : centeredRegOp M X U P hself (hran y) 1 = φ (Sigma_X.symm b) := by
    symm; refine eq_centeredRegOp_of_mem_closure_of_apply_eq M X U P hself (hran y)
      (Submodule.le_topologicalClosure _ ⟨φ (Sigma_X.symm (Sigma_X.symm b)), by
        rw [coe_coe, hcov_φ, Sigma_X.apply_symm_apply]⟩) (by
        rw [hcov_φ, Sigma_X.apply_symm_apply, hcross_eq])
  have hsymm (u v : EuclideanSpace ℝ (Fin p)) : ⟪u, Sigma_X.symm v⟫_ℝ = ⟪Sigma_X.symm u, v⟫_ℝ := by
    have h1 := hSigma (Sigma_X.symm v) (Sigma_X.symm u)
    have h2 := hSigma (Sigma_X.symm u) (Sigma_X.symm v)
    simp only [Sigma_X.apply_symm_apply] at h1 h2
    rw [real_inner_comm (Sigma_X.symm v) u, h1,
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _), ← h2]
  set α := Sigma_X.symm (x - μX)
  have h_ig (ω : Ω) : ⟪α, U ω • (X ω - μX)⟫_ℝ = ⟪x - μX, Sigma_X.symm (X ω - μX)⟫_ℝ * U ω := by
    rw [real_inner_smul_right, ← hsymm (x - μX)]; ring
  have hcomp_int : Integrable (fun ω ↦ ⟪x - μX, Sigma_X.symm (X ω - μX)⟫_ℝ * U ω) P :=
    ((innerSL ℝ α).integrable_comp hb_int).congr (Filter.Eventually.of_forall h_ig)
  have hcomp_eq : ⟪x - μX, Sigma_X.symm b⟫_ℝ =
      ∫ ω, ⟪x - μX, Sigma_X.symm (X ω - μX)⟫_ℝ * U ω ∂P := by
    have hc := (innerSL ℝ α).integral_comp_comm hb_int; simp only [innerSL_apply_apply] at hc
    rw [hsymm, ← hc]; exact integral_congr_ae (Filter.Eventually.of_forall h_ig)
  rw [weakFrechetObj_def, hreg_eq, hsub_eq, φ.inner_map_map, hcomp_eq, ← integral_add hU hcomp_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; ring)
end GlobalLinearEquivalence

end Papers.arxiv_2310_07817
