module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolf Mirotin, "Some remarks on the
   solution of the cell growth equation", arXiv:2307.03255 (v1), https://arxiv.org/abs/2307.03255v1,
   DOI: https://doi.org/10.1098/rspa.2023.0534. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Ergodic
public import Papers.arxiv_2307_03255.ExistenceUniqueness

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Large-Time Cesàro and Resolvent Asymptotics for the Cell Growth Equation

Section 3 of A. R. Mirotin, *Some remarks on the solution of the cell growth equation*
(`arXiv:2307.03255v1`). For a Banach space $X$, a locally Bochner-integrable trajectory
$f \in L^1_{\mathrm{loc}}(\mathbb{R}_+, X)$ converges to $y \in X$ in the sense of Cesàro as
$t \to \infty$ when
$$C\text{-}\lim_{t \to \infty} f(t) := \lim_{t \to \infty} \frac{1}{t} \int_0^t f(s)\,ds = y$$
in the norm of $X$. On $X = L^1(\mathbb{R})$ with $b \ge 0$ and $\alpha > 0$, the exponentially
rescaled family $T(t) := e^{-b \alpha t} S(t)$ is a contraction $C_0$-semigroup with generator
$B := G - b \alpha I$ satisfying condition (4.5) of Arendt et al. ($(0, \infty) \subseteq \rho(B)$
and $\sup_{\lambda > 0} \|\lambda R(\lambda, B)\| \le 1$). For every initial state
$u_0 \in \mathrm{Ker}\, B + \overline{\mathrm{Ran}\, B}$, Proposition 4.3.1 of Arendt et al. and
the spectral-shift resolvent identity yield a unique asymptotic profile $y \in L^1(\mathbb{R})$
such that
$$C\text{-}\lim_{t \to \infty} e^{-b \alpha t} u(\cdot, t) = y
  = \lim_{\lambda \downarrow 0} \lambda R(\lambda, G - b \alpha I) u_0
  = \lim_{\lambda \downarrow 0} \lambda R(\lambda + b \alpha, G) u_0.$$

We also establish the general Banach-space exponential-shift theorem (`mutatis mutandis` remark at
the end of Section 3) together with specializations to $L^p(\mathbb{R})$ ($1 \le p < \infty$) and
$C_{\mathrm{ub}}(\mathbb{R})$, conservation of integral mass $\int_{\mathbb{R}} y =
\int_{\mathbb{R}} u_0$ on $L^1(\mathbb{R})$, and an explicit non-degenerate Hall–Wake steady-state
Dirichlet-series eigenfunction witness at $g = 1, b = 1, \alpha = 2$.

## Main declarations

* `cesaroMean`, `HasCesaroLimit`, `HasCesaroLimit.unique`,
  `hasCesaroLimit_realOperator_iff`: vector-valued Cesàro averages and Cesàro convergence on
  $L^1_{\mathrm{loc}}(\mathbb{R}_+, X)$.
* `expShift_arendt_resolvent_bound`, `expShift_ergodicSubspace_eq`,
  `semigroup_expShift_cesaro_resolvent_asymptotics`: Arendt condition (4.5) and general Banach-space
  Cesàro/Abel asymptotics for exponentially rescaled $C_0$-semigroups.
* `l1CellGrowthRescaledSemigroup`, `l1CellGrowthShiftedGenerator`,
  `l1CellGrowthShiftedGenerator_arendt_bound`, `l1_cellGrowth_cesaro_resolvent_asymptotics`,
  `l1_originalCellGrowth_cesaro_asymptotics`: Section 3 main theorems on $L^1(\mathbb{R})$.
* `integral_l1CellGrowthShiftedGenerator_eq_zero`,
  `integral_eq_zero_of_mem_closure_range_l1ShiftedGenerator`,
  `l1_cellGrowth_asymptotic_integral_eq`: mass conservation $\int y = \int u_0$ on
  $L^1(\mathbb{R})$.
* `lp_cellGrowth_cesaro_resolvent_asymptotics`, `buc_cellGrowth_cesaro_resolvent_asymptotics`:
  `mutatis mutandis` specializations to $L^p(\mathbb{R})$ and $C_{\mathrm{ub}}(\mathbb{R})$.
* `hallWakeEigenfunction`, `hallWakeEigenfunction_mem_ker`, `integral_hallWakeEigenfunction_pos`,
  `exists_l1_intended_domain_asymptotics_witness`: explicit non-zero Hall–Wake steady-state
  eigenfunction in $\mathrm{Ker}(G - b \alpha I)$ and non-vacuity witness on $L^1(\mathbb{R})$.

## Source correspondence

* Cesàro convergence definition (Section 3, first display): `cesaroMean`, `HasCesaroLimit`,
  `cesaroMean_eq_intervalIntegral`, `hasCesaroLimit_realOperator_iff`.
* Rescaled semigroup $T(t) = e^{-b\alpha t} S(t)$, generator $B = G - b\alpha I$, and Arendt et al.
  condition (4.5) (Section 3, citing Arendt et al., p. 261): `expShift_arendt_resolvent_bound`,
  `l1CellGrowthRescaledSemigroup`, `l1CellGrowthShiftedGenerator`,
  `norm_l1CellGrowthRescaledSemigroup_le_one`, `l1CellGrowthShiftedGenerator_arendt_bound`.
* Cesàro asymptotics $C\text{-}\lim_{t\to\infty} e^{-b\alpha t} u(\cdot, t) = y$ and resolvent
  limits $y = \lim_{\lambda \downarrow 0} \lambda R(\lambda, G - b\alpha I) u_0 =
  \lim_{\lambda \downarrow 0} \lambda R(\lambda + b\alpha, G) u_0$ on
  $\mathrm{Ker}\, B + \overline{\mathrm{Ran}\, B}$ (Section 3, second and third displays, citing
  Arendt et al., Proposition 4.3.1): `expShift_ergodicSubspace_eq`,
  `l1_cellGrowth_cesaro_resolvent_asymptotics`, `l1_originalCellGrowth_cesaro_asymptotics`,
  `l1_cellGrowth_asymptotic_integral_eq`.
* Concluding `mutatis mutandis` generalization across spaces, generators, and constants (Section 3,
  final paragraph): `semigroup_expShift_cesaro_resolvent_asymptotics`,
  `lp_cellGrowth_cesaro_resolvent_asymptotics`, `buc_cellGrowth_cesaro_resolvent_asymptotics`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter MeasureTheory TauCeti.Semigroups OperatorSemigroup PaperLib
open scoped ENNReal NNReal Topology BoundedContinuousFunction OperatorSemigroup

namespace Papers.arxiv_2307_03255

/-! ### 1. Vector-valued Cesàro means and $C\text{-}\lim_{t \to \infty}$ on Banach spaces -/

section CesaroConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Vector-valued Cesàro mean `(1 / t) • ∫ s in (0, t], f s` of `f : ℝ → X` at horizon `t : ℝ`. -/
def cesaroMean (f : ℝ → X) (t : ℝ) : X :=
  t⁻¹ • ∫ s in Ioc 0 t, f s

/-- Definitional unfolding of `cesaroMean`. -/
theorem cesaroMean_def (f : ℝ → X) (t : ℝ) :
    cesaroMean f t = t⁻¹ • ∫ s in Ioc 0 t, f s := by
  rw [cesaroMean]

@[simp, grind =]
theorem cesaroMean_zero (f : ℝ → X) : cesaroMean f 0 = 0 := by
  simp [cesaroMean]

/-- Interval-integral form `t⁻¹ • ∫ s in 0..t, f s` of `cesaroMean f t` for `0 ≤ t`. -/
theorem cesaroMean_eq_intervalIntegral (f : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    cesaroMean f t = t⁻¹ • ∫ s in (0 : ℝ)..t, f s := by
  rw [cesaroMean, intervalIntegral.integral_of_le ht]

/-- Cesàro convergence `C-lim_{t → ∞} f(t) = y` for a locally Bochner-integrable trajectory
`f ∈ L¹_loc([0, ∞), X)` in the norm topology of `X`. -/
def HasCesaroLimit (f : ℝ → X) (y : X) : Prop :=
  LocallyIntegrableOn f (Ici 0) volume ∧ Tendsto (cesaroMean f) atTop (𝓝 y)

/-- Definitional unfolding of `HasCesaroLimit`. -/
theorem hasCesaroLimit_def (f : ℝ → X) (y : X) :
    HasCesaroLimit f y =
      (LocallyIntegrableOn f (Ici 0) volume ∧ Tendsto (cesaroMean f) atTop (𝓝 y)) := by
  rw [HasCesaroLimit]

@[simp, grind =]
theorem hasCesaroLimit_iff {f : ℝ → X} {y : X} :
    HasCesaroLimit f y ↔
      LocallyIntegrableOn f (Ici 0) volume ∧ Tendsto (cesaroMean f) atTop (𝓝 y) := by
  rw [HasCesaroLimit]

theorem HasCesaroLimit.locallyIntegrableOn {f : ℝ → X} {y : X} (hf : HasCesaroLimit f y) :
    LocallyIntegrableOn f (Ici 0) volume := hf.1

theorem HasCesaroLimit.tendsto {f : ℝ → X} {y : X} (hf : HasCesaroLimit f y) :
    Tendsto (cesaroMean f) atTop (𝓝 y) := hf.2

/-- Every `f` satisfying `HasCesaroLimit f y` is Bochner integrable on `(0, t]` for all `t : ℝ`,
ensuring `cesaroMean f t` never evaluates a totalized non-integrable default. -/
theorem HasCesaroLimit.integrableOn_Ioc {f : ℝ → X} {y : X} (hf : HasCesaroLimit f y)
    (t : ℝ) : IntegrableOn f (Ioc 0 t) volume :=
  (hf.1.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Uniqueness of the Cesàro limit in `X`. -/
theorem HasCesaroLimit.unique {f : ℝ → X} {y₁ y₂ : X}
    (h₁ : HasCesaroLimit f y₁) (h₂ : HasCesaroLimit f y₂) : y₁ = y₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- A constant function `t ↦ y` converges in the Cesàro sense to `y`. -/
theorem hasCesaroLimit_const [CompleteSpace X] (y : X) : HasCesaroLimit (fun _ ↦ y) y := by
  refine ⟨continuousOn_const.locallyIntegrableOn measurableSet_Ici, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [cesaroMean_def, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Scalar multiplication of Cesàro limits. -/
theorem HasCesaroLimit.smul {f : ℝ → X} {y : X} (hf : HasCesaroLimit f y) (c : ℝ) :
    HasCesaroLimit (fun t ↦ c • f t) (c • y) := by
  refine ⟨hf.1.smul c, ?_⟩
  have hmean : cesaroMean (fun t ↦ c • f t) = fun t ↦ c • cesaroMean f t := by
    ext t; rw [cesaroMean_def, cesaroMean_def, integral_smul, smul_comm]
  rw [hmean]
  exact hf.2.const_smul c

/-- Addition of Cesàro limits. -/
theorem HasCesaroLimit.add {f g : ℝ → X} {y z : X}
    (hf : HasCesaroLimit f y) (hg : HasCesaroLimit g z) :
    HasCesaroLimit (fun t ↦ f t + g t) (y + z) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr fun t ↦ ?_⟩
  rw [cesaroMean_def, cesaroMean_def, cesaroMean_def,
    ← smul_add, ← integral_add (hf.integrableOn_Ioc t) (hg.integrableOn_Ioc t)]

/-- Congruence of `HasCesaroLimit` for functions agreeing on `[0, ∞)`. -/
theorem HasCesaroLimit.congr_Ici {f g : ℝ → X} {y : X}
    (hf : HasCesaroLimit f y) (heq : EqOn f g (Ici 0)) : HasCesaroLimit g y := by
  refine ⟨hf.1.congr (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ heq ht), ?_⟩
  refine hf.2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  rw [cesaroMean_def, cesaroMean_def,
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ heq hs.1.le]

/-- Closed convex cone invariance under Cesàro limits on `[0, ∞)`. -/
theorem HasCesaroLimit.mem_closed_convexCone [CompleteSpace X] {f : ℝ → X} {y : X}
    (hf : HasCesaroLimit f y) {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hK0 : (0 : X) ∈ K) (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K)
    (hmem : ∀ t : ℝ, 0 ≤ t → f t ∈ K) : y ∈ K := by
  refine hKc.mem_of_tendsto hf.2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [cesaroMean_def]
  refine hKsmul t⁻¹ (inv_pos.mpr ht) _ ?_
  exact MeasureTheory.mem_closed_convexCone_of_integrable hKc hKconv hK0 hKsmul
    (hf.integrableOn_Ioc t).integrable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hmem s hs.1.le)

/-- Closed submodule invariance under Cesàro limits on `[0, ∞)`. -/
theorem HasCesaroLimit.mem_closed_submodule [CompleteSpace X] {f : ℝ → X} {y : X}
    (hf : HasCesaroLimit f y) {W : Submodule ℝ X} (hWc : IsClosed (W : Set X))
    (hmem : ∀ t : ℝ, 0 ≤ t → f t ∈ W) : y ∈ W :=
  hf.mem_closed_convexCone hWc W.convex W.zero_mem (fun r _ _ hw ↦ W.smul_mem r hw) hmem

/-- For a strongly continuous semigroup `T`, `cesaroMean (fun s ↦ T.realOperator s x) t` agrees
with `T.cesaroAverage t x` at every positive time `0 < t`. -/
theorem cesaroMean_realOperator_eq_cesaroAverage
    (T : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) (x : X) :
    cesaroMean (fun s ↦ T.realOperator s x) t = T.cesaroAverage t x := by
  rw [cesaroMean_def, T.cesaroAverage_of_pos ht x]

/-- Equivalence between `HasCesaroLimit` of a semigroup orbit `t ↦ T.realOperator t x` and norm
convergence of `T.cesaroAverage t x` as `t → ∞`. -/
theorem hasCesaroLimit_realOperator_iff [CompleteSpace X]
    (T : StronglyContinuousSemigroup X) (x y : X) :
    HasCesaroLimit (fun t ↦ T.realOperator t x) y ↔
      Tendsto (fun t : ℝ ↦ T.cesaroAverage t x) atTop (𝓝 y) := by
  refine ⟨fun h ↦ h.2.congr' ?_, fun h ↦ ⟨(T.realOperator_continuousOn_Ici x).locallyIntegrableOn
    measurableSet_Ici, h.congr' ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact cesaroMean_realOperator_eq_cesaroAverage T ht x
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (cesaroMean_realOperator_eq_cesaroAverage T ht x).symm

end CesaroConvergence

/-! ### 2. Abstract Banach-space exponential-shift Cesàro and resolvent asymptotics -/

section AbstractExpShiftAsymptotics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Uniform positive-ray resolvent bound for the shifted generator `B = G - ω I` of a
`C₀`-semigroup `S` with growth bound `(ω, M)`: `(0, ∞) ⊆ ρ(B)` and `‖λ R(λ, B)‖ ≤ M` for all
`λ > 0`. -/
theorem expShift_arendt_resolvent_bound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) :
    let B := LinearPMap.subScalar S.generator ω
    Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet B ∧
      ∀ lam : ℝ, 0 < lam → ‖lam • LinearPMap.resolvent B lam‖ ≤ M := by
  intro B
  have hb0 : (S.expShift ω).HasGrowthBound 0 M := by simpa using hb.expShift (lambda := ω)
  have hgen : (S.expShift ω).generator = B := S.generator_expShift ω
  refine ⟨hgen ▸ (S.expShift ω).Ioi_subset_resolventSet_generator hb0, fun lam hlam ↦ ?_⟩
  have hres : ‖LinearPMap.resolvent B lam‖ ≤ M / lam := by
    simpa [hgen, sub_zero] using (S.expShift ω).norm_generator_resolvent_le hb0 hlam
  rw [norm_smul, Real.norm_of_nonneg hlam.le]
  calc lam * ‖LinearPMap.resolvent B lam‖
      ≤ lam * (M / lam) := mul_le_mul_of_nonneg_left hres hlam.le
    _ = M := mul_div_cancel₀ M hlam.ne'

/-- The mean-ergodic subspace of `S.expShift ω` under `S.HasGrowthBound ω M` equals
`Ker(G - ω I) + closure(Ran(G - ω I))`. -/
theorem expShift_ergodicSubspace_eq {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) :
    let B := LinearPMap.subScalar S.generator ω
    (S.expShift ω).ergodicSubspace =
      LinearPMap.ker B + (LinearPMap.range B).topologicalClosure := by
  intro B
  have hb0 : (S.expShift ω).HasGrowthBound 0 M := by simpa using hb.expShift (lambda := ω)
  rw [(S.expShift ω).ergodicSubspace_eq_sup hb0, (S.expShift ω).fixedSubmodule_eq_ker_generator,
    S.generator_expShift ω, Submodule.add_eq_sup]

/-- **General Banach-space exponential-shift Cesàro and Abel resolvent asymptotics**: if `S` has
growth bound `(ω, M)` and `B := S.generator - ω I`, then for every
`u₀ ∈ Ker B + closure(Ran B)` there exists a unique `y ∈ X` such that
`C-lim_{t → ∞} e^{-ω t} S(t) u₀ = y`, and this `y` belongs to `Ker B`, satisfies
`S(t) y = e^{ω t} y` for all `t ≥ 0`, `u₀ - y ∈ closure(Ran B)`, and equals both resolvent limits
`lim_{λ ↓ 0} λ R(λ, G - ω I) u₀` and `lim_{λ ↓ 0} λ R(λ + ω, G) u₀`. -/
theorem semigroup_expShift_cesaro_resolvent_asymptotics {S : StronglyContinuousSemigroup X}
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {u₀ : X}
    (hu₀ : u₀ ∈ LinearPMap.ker (LinearPMap.subScalar S.generator ω) +
      (LinearPMap.range (LinearPMap.subScalar S.generator ω)).topologicalClosure) :
    let B := LinearPMap.subScalar S.generator ω
    ∃ y : X,
      HasCesaroLimit (fun t ↦ Real.exp (-(ω * t)) • S.realOperator t u₀) y ∧
      (∀ z : X, HasCesaroLimit (fun t ↦ Real.exp (-(ω * t)) • S.realOperator t u₀) z → z = y) ∧
      y ∈ LinearPMap.ker B ∧
      (∀ t : ℝ, 0 ≤ t → S.realOperator t y = Real.exp (ω * t) • y) ∧
      u₀ - y ∈ (LinearPMap.range B).topologicalClosure ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent B lam u₀) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent S.generator (lam + ω) u₀)
        (𝓝[>] 0) (𝓝 y) := by
  intro B
  let T := S.expShift ω
  have hb0 : T.HasGrowthBound 0 M := by simpa [T] using hb.expShift (lambda := ω)
  have hgen : T.generator = B := S.generator_expShift ω
  have herg : u₀ ∈ T.ergodicSubspace := by rwa [expShift_ergodicSubspace_eq hb]
  obtain ⟨y, hy_ces⟩ := T.mem_ergodicSubspace_iff.mp herg
  have hces_orb : HasCesaroLimit (fun t ↦ T.realOperator t u₀) y :=
    (hasCesaroLimit_realOperator_iff T u₀ y).mpr hy_ces
  have hces : HasCesaroLimit (fun t ↦ Real.exp (-(ω * t)) • S.realOperator t u₀) y :=
    hces_orb.congr_Ici fun t ht ↦ S.expShift_realOperator_apply_of_nonneg ω t ht u₀
  have hdecomp := (T.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem hb0).mp hy_ces
  have hy_ker : y ∈ LinearPMap.ker B := hgen ▸ T.fixedSubmodule_eq_ker_generator ▸ hdecomp.1
  have hy_eig : ∀ t : ℝ, 0 ≤ t → S.realOperator t y = Real.exp (ω * t) • y := fun t ht ↦ by
    have hfix : T.realOperator t y = y :=
      T.realOperator_apply_of_mem_fixedSubmodule hdecomp.1 t
    rw [S.expShift_realOperator_apply_of_nonneg ω t ht y] at hfix
    calc S.realOperator t y
        = Real.exp (ω * t) • (Real.exp (-(ω * t)) • S.realOperator t y) := by
          rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      _ = Real.exp (ω * t) • y := by rw [hfix]
  have hy_sub : u₀ - y ∈ (LinearPMap.range B).topologicalClosure := hgen ▸ hdecomp.2
  have hres_fun : Tendsto (fun lam : ℝ ↦ lam • T.resolventFun hb0 lam u₀) (𝓝[>] 0) (𝓝 y) :=
    (T.tendsto_cesaroAverage_iff_tendsto_smul_resolventFun hb0).mp hy_ces
  have hres_B : Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent B lam u₀) (𝓝[>] 0) (𝓝 y) := by
    refine hres_fun.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [← hgen, T.generator_resolvent_eq hb0 hlam, T.resolventFun_of_lt hb0 hlam]
  have hres_G : Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent S.generator (lam + ω) u₀)
      (𝓝[>] 0) (𝓝 y) := by
    refine hres_B.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hlt : ω < lam + ω := by linarith
    rw [show LinearPMap.resolvent B lam = LinearPMap.resolvent S.generator (lam + ω) from
      TauCeti.LinearPMap.resolvent_subScalar (S.mem_resolventSet_generator hb hlt)]
  exact ⟨y, hces, fun z hz ↦ hz.unique hces, hy_ker, hy_eig, hy_sub, hres_B, hres_G⟩

end AbstractExpShiftAsymptotics

/-! ### 3. Section 3 asymptotics on $L^1(\mathbb{R})$, $L^p(\mathbb{R})$, and $C_{\mathrm{ub}}$ -/

private abbrev L1R := Lp ℝ 1 (volume : Measure ℝ)

private lemma l1IntegralCLM_apply (f : L1R) :
    L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ)) f = ∫ x, (f : ℝ → ℝ) x := by
  rw [← L1.integral_eq, L1.integral_eq_integral]

/-- Exponentially rescaled cell growth semigroup `T(t) := e^{-b α t} S(t)` on `L¹(ℝ)` (`0 < α`). -/
def l1CellGrowthRescaledSemigroup (g b α : ℝ) (hα : 0 < α) :
    StronglyContinuousSemigroup (Lp ℝ 1 (volume : Measure ℝ)) :=
  (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.expShift (b * α)

theorem l1CellGrowthRescaledSemigroup_def (g b α : ℝ) (hα : 0 < α) :
    l1CellGrowthRescaledSemigroup g b α hα =
      (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.expShift (b * α) := by
  rw [l1CellGrowthRescaledSemigroup]

/-- Evaluation `T(t) u₀ = e^{-b α t} u(·, t)` for `0 ≤ t` on `L¹(ℝ)`. -/
theorem l1CellGrowthRescaledSemigroup_realOperator_apply (g b α : ℝ) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    (l1CellGrowthRescaledSemigroup g b α hα).realOperator t u₀ =
      Real.exp (-(b * α * t)) • lpSolution 1 ENNReal.one_ne_top g b α hα u₀ t := by
  rw [l1CellGrowthRescaledSemigroup_def,
    StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ ht,
    (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup_realOperator_of_nonneg ht,
    lpSolution_def]

/-- Shifted generator `B := G - b α I` on `L¹(ℝ)` (`0 < α`). -/
def l1CellGrowthShiftedGenerator (g b α : ℝ) (hα : 0 < α) :
    Lp ℝ 1 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  LinearPMap.subScalar (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator (b * α)

theorem l1CellGrowthShiftedGenerator_def (g b α : ℝ) (hα : 0 < α) :
    l1CellGrowthShiftedGenerator g b α hα =
      LinearPMap.subScalar (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator (b * α) := by
  rw [l1CellGrowthShiftedGenerator]

@[simp]
theorem l1CellGrowthRescaledSemigroup_generator (g b α : ℝ) (hα : 0 < α) :
    (l1CellGrowthRescaledSemigroup g b α hα).generator =
      l1CellGrowthShiftedGenerator g b α hα := by
  rw [l1CellGrowthRescaledSemigroup_def, StronglyContinuousSemigroup.generator_expShift,
    ← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator_def,
    l1CellGrowthShiftedGenerator_def]

@[simp]
theorem l1CellGrowthShiftedGenerator_domain (g b α : ℝ) (hα : 0 < α) :
    (l1CellGrowthShiftedGenerator g b α hα).domain =
      (lpShiftGroup 1 ENNReal.one_ne_top g).domain := by
  rw [l1CellGrowthShiftedGenerator_def, LinearPMap.subScalar_domain,
    StronglyContinuousGroup.generator_domain, lpCellGrowthGroup_domain]

private lemma l1CellGrowthSemigroup_hasGrowthBound (g : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) :
    (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.HasGrowthBound (b * α) 1 := by
  rw [lpCellGrowthGroup_def]
  have h1 := ((lpShiftGroup 1 ENNReal.one_ne_top g).perturb_hasGrowthBound_of_norm_le_one
    (lpPantographOp 1 ENNReal.one_ne_top b α hα)
    fun s ↦ (norm_lpShiftGroup 1 ENNReal.one_ne_top g s).le).toSemigroup
  rwa [norm_l1PantographOp hb α hα] at h1

/-- For `0 ≤ b` and `0 < α`, `T(t) = e^{-b α t} S(t)` is a bounded (contraction) `C₀`-semigroup on
`L¹(ℝ)` with growth bound `(0, 1)`. -/
theorem l1CellGrowthRescaledSemigroup_hasGrowthBound (g : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) :
    (l1CellGrowthRescaledSemigroup g b α hα).HasGrowthBound 0 1 := by
  simpa [l1CellGrowthRescaledSemigroup_def] using
    (l1CellGrowthSemigroup_hasGrowthBound g hb hα).expShift (lambda := b * α)

/-- Contraction operator-norm bound `‖T(t)‖_{L¹ → L¹} ≤ 1` for all `t ≥ 0` (`0 ≤ b`, `0 < α`). -/
theorem norm_l1CellGrowthRescaledSemigroup_le_one (g : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α)
    (t : ℝ≥0) : ‖l1CellGrowthRescaledSemigroup g b α hα t‖ ≤ 1 := by
  simpa using (l1CellGrowthRescaledSemigroup_hasGrowthBound g hb hα).bound t t.2

/-- Uniform positive-ray resolvent bound for `B = G - b α I` on `L¹(ℝ)`: `(0, ∞) ⊆ ρ(B)` and
`‖λ R(λ, B)‖ ≤ 1` for every `λ > 0`. -/
theorem l1CellGrowthShiftedGenerator_arendt_bound (g : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) :
    Ioi (0 : ℝ) ⊆ LinearPMap.resolventSet (l1CellGrowthShiftedGenerator g b α hα) ∧
      ∀ lam : ℝ, 0 < lam →
        ‖lam • LinearPMap.resolvent (l1CellGrowthShiftedGenerator g b α hα) lam‖ ≤ 1 := by
  rw [l1CellGrowthShiftedGenerator_def]
  have h := expShift_arendt_resolvent_bound (l1CellGrowthSemigroup_hasGrowthBound g hb hα)
  rwa [← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator_def] at h

/-- **Cesàro and Abel resolvent asymptotics for the cell growth equation on $L^1(\mathbb{R})$**:
for `0 ≤ b`, `0 < α`, and any initial state `u₀ ∈ Ker(G - b α I) + closure(Ran(G - b α I))` in
`L¹(ℝ)`, the solution `u(·, t) = S(t) u₀` satisfies `C-lim_{t → ∞} e^{-b α t} u(·, t) = y` in
`L¹(ℝ)` for a unique `y ∈ L¹(ℝ)`, with `y ∈ Ker(G - b α I)`, `u₀ - y ∈ closure(Ran(G - b α I))`,
and `y = lim_{λ ↓ 0} λ R(λ, G - b α I) u₀ = lim_{λ ↓ 0} λ R(λ + b α, G) u₀` (preserving
nonnegativity and `[0, ∞)`-support). -/
theorem l1_cellGrowth_cesaro_resolvent_asymptotics (g : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α)
    {u₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hu₀ : u₀ ∈ LinearPMap.ker (l1CellGrowthShiftedGenerator g b α hα) +
      (LinearPMap.range (l1CellGrowthShiftedGenerator g b α hα)).topologicalClosure) :
    let G := (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator
    let B := l1CellGrowthShiftedGenerator g b α hα
    let u := lpSolution 1 ENNReal.one_ne_top g b α hα u₀
    ∃ y : Lp ℝ 1 (volume : Measure ℝ),
      HasCesaroLimit (fun t ↦ Real.exp (-(b * α * t)) • u t) y ∧
      (∀ z : Lp ℝ 1 (volume : Measure ℝ),
        HasCesaroLimit (fun t ↦ Real.exp (-(b * α * t)) • u t) z → z = y) ∧
      y ∈ LinearPMap.ker B ∧
      (∀ t : ℝ, 0 ≤ t → lpSolution 1 ENNReal.one_ne_top g b α hα y t = Real.exp (b * α * t) • y) ∧
      u₀ - y ∈ (LinearPMap.range B).topologicalClosure ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent B lam u₀) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent G (lam + b * α) u₀) (𝓝[>] 0) (𝓝 y) ∧
      (u₀ ∈ lpNonnegCone 1 → y ∈ lpNonnegCone 1) ∧
      (0 ≤ g → u₀ ∈ lpSupportIciZeroSubmodule 1 → y ∈ lpSupportIciZeroSubmodule 1) := by
  intro G B u
  have hu₀' : u₀ ∈ LinearPMap.ker (LinearPMap.subScalar
      (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.generator (b * α)) +
      (LinearPMap.range (LinearPMap.subScalar
        (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.generator
        (b * α))).topologicalClosure := by
    rwa [← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator_def,
      ← l1CellGrowthShiftedGenerator_def]
  obtain ⟨y, hces0, _, hy_ker0, hy_eig0, hy_sub0, hresB0, hresG0⟩ :=
    semigroup_expShift_cesaro_resolvent_asymptotics
      (l1CellGrowthSemigroup_hasGrowthBound g hb hα) hu₀'
  rw [← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator_def,
      ← l1CellGrowthShiftedGenerator_def] at hy_ker0 hy_sub0 hresB0
  rw [← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator_def] at hresG0
  have heq_orb : EqOn (fun t ↦ Real.exp (-(b * α * t)) •
      (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup.realOperator t u₀)
      (fun t ↦ Real.exp (-(b * α * t)) • u t) (Ici 0) := fun t ht ↦ by
    dsimp only [u]
    rw [(lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup_realOperator_of_nonneg ht,
      lpSolution_def]
  have hces : HasCesaroLimit (fun t ↦ Real.exp (-(b * α * t)) • u t) y :=
    hces0.congr_Ici heq_orb
  refine ⟨y, hces, fun z hz ↦ hz.unique hces, hy_ker0, fun t ht ↦ ?_, hy_sub0, hresB0, hresG0,
    fun hu₀_nn ↦ ?_, fun hg hu₀_supp ↦ ?_⟩
  · rw [lpSolution_def,
      ← (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).toSemigroup_realOperator_of_nonneg ht]
    exact hy_eig0 t ht
  · exact hces.mem_closed_convexCone (isClosed_lpNonnegCone 1) (convex_lpNonnegCone 1)
      (zero_mem_lpNonnegCone 1) (fun _ hr _ hw ↦ smul_mem_lpNonnegCone hr.le hw) fun t ht ↦
        smul_mem_lpNonnegCone (Real.exp_nonneg _)
          (lpSolution_mem_lpNonnegCone ENNReal.one_ne_top g hb hα ht hu₀_nn)
  · exact hces.mem_closed_submodule (isClosed_lpSupportIciZeroSubmodule 1) fun t ht ↦
      Submodule.smul_mem _ _
        (lpSolution_mem_lpSupportIciZeroSubmodule ENNReal.one_ne_top hg b hα ht hu₀_supp)

/-- Original cell growth density asymptotics on `L¹(ℝ)`: for
`n(·, t) := e^{-(b + μ) t} u(·, t)`, rescaling by `e^{(b(1 - α) + μ) t}` converges in the Cesàro
sense to the same resolvent-limit profile `y`. -/
theorem l1_originalCellGrowth_cesaro_asymptotics (g μ : ℝ) {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α)
    {u₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hu₀ : u₀ ∈ LinearPMap.ker (l1CellGrowthShiftedGenerator g b α hα) +
      (LinearPMap.range (l1CellGrowthShiftedGenerator g b α hα)).topologicalClosure) :
    let nSol : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t ↦
      Real.exp (-(b + μ) * t) • lpSolution 1 ENNReal.one_ne_top g b α hα u₀ t
    ∃ y : Lp ℝ 1 (volume : Measure ℝ),
      HasCesaroLimit (fun t ↦ Real.exp ((b * (1 - α) + μ) * t) • nSol t) y ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent
        (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α hα).generator (lam + b * α) u₀)
        (𝓝[>] 0) (𝓝 y) := by
  intro nSol
  obtain ⟨y, hces, -, -, -, -, -, hresG, -, -⟩ :=
    l1_cellGrowth_cesaro_resolvent_asymptotics g hb hα hu₀
  refine ⟨y, hces.congr_Ici fun t _ ↦ ?_, hresG⟩
  dsimp only [nSol]
  rw [smul_smul, ← Real.exp_add]
  congr 2; ring

/-- Every element in the range of `B = G - b α I` on `L¹(ℝ)` (`g ≠ 0`, `0 < α`) has zero integral
over `ℝ`, because `∫ (-g f') = 0` and `∫ b α² f(α x) dx = b α ∫ f(x) dx`. -/
theorem integral_l1CellGrowthShiftedGenerator_eq_zero {g : ℝ} (hg : g ≠ 0) (b : ℝ) {α : ℝ}
    (hα : 0 < α) (f : (l1CellGrowthShiftedGenerator g b α hα).domain) :
    ∫ x, (l1CellGrowthShiftedGenerator g b α hα f : ℝ → ℝ) x = 0 := by
  have hf_dom : (f : L1R) ∈ (lpShiftGroup 1 ENNReal.one_ne_top g).domain := by
    simpa [l1CellGrowthShiftedGenerator_domain g b α hα] using f.2
  obtain ⟨f', hf'⟩ := (mem_lpShiftGroup_domain_iff 1 ENNReal.one_ne_top hg (f : L1R)).mp hf_dom
  have hB_eq : l1CellGrowthShiftedGenerator g b α hα f =
      (-g • f' + lpPantographOp 1 ENNReal.one_ne_top b α hα (f : L1R)) -
        (b * α) • (f : L1R) := by
    have hsub := LinearPMap.congr_fun (l1CellGrowthShiftedGenerator_def g b α hα) f.2
      ((l1CellGrowthShiftedGenerator_def g b α hα) ▸ f.2)
    rw [hsub, LinearPMap.subScalar_apply]
    congr 1
    exact lpCellGrowthGroup_generator_apply 1 ENNReal.one_ne_top g b α hα hf'
  have hmap := congrArg (L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ))) hB_eq
  simp only [map_sub, map_add, map_smul, l1IntegralCLM_apply, smul_eq_mul] at hmap
  rw [hmap, hf'.integral_deriv_eq_zero, lpPantographOp_def, integral_l1ScaleCLM]
  field_simp [hα.ne']; ring

/-- Every `w ∈ closure(Ran(G - b α I))` in `L¹(ℝ)` (`g ≠ 0`, `0 < α`) has zero integral. -/
theorem integral_eq_zero_of_mem_closure_range_l1ShiftedGenerator {g : ℝ} (hg : g ≠ 0) (b : ℝ)
    {α : ℝ} (hα : 0 < α) {w : Lp ℝ 1 (volume : Measure ℝ)}
    (hw : w ∈ (LinearPMap.range (l1CellGrowthShiftedGenerator g b α hα)).topologicalClosure) :
    ∫ x, (w : ℝ → ℝ) x = 0 := by
  let I : L1R →L[ℝ] ℝ := L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ))
  rw [← l1IntegralCLM_apply]
  change I w = 0
  have hker_closed : IsClosed (I ⁻¹' {0}) := isClosed_singleton.preimage I.continuous
  refine hker_closed.closure_subset_iff.mpr ?_ hw
  intro z hz
  rcases LinearPMap.mem_range.mp hz with ⟨f, rfl⟩
  change L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ)) _ = 0
  rw [l1IntegralCLM_apply]
  exact integral_l1CellGrowthShiftedGenerator_eq_zero hg b hα f

/-- **Conservation of asymptotic mass on $L^1(\mathbb{R})$**: for `g ≠ 0`, `0 ≤ b`, `0 < α`, and
`u₀ ∈ Ker B + closure(Ran B)`, the Cesàro limit `y` satisfies `∫ x, y(x) dx = ∫ x, u₀(x) dx`. -/
theorem l1_cellGrowth_asymptotic_integral_eq {g : ℝ} (hg : g ≠ 0) {b α : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) {u₀ y : Lp ℝ 1 (volume : Measure ℝ)}
    (hu₀ : u₀ ∈ LinearPMap.ker (l1CellGrowthShiftedGenerator g b α hα) +
      (LinearPMap.range (l1CellGrowthShiftedGenerator g b α hα)).topologicalClosure)
    (hy : HasCesaroLimit (fun t ↦ Real.exp (-(b * α * t)) •
      lpSolution 1 ENNReal.one_ne_top g b α hα u₀ t) y) :
    ∫ x, (y : ℝ → ℝ) x = ∫ x, (u₀ : ℝ → ℝ) x := by
  obtain ⟨y', _, huniq, -, -, hsub, -, -, -, -⟩ :=
    l1_cellGrowth_cesaro_resolvent_asymptotics g hb hα hu₀
  obtain rfl : y = y' := huniq y hy
  have hzero := integral_eq_zero_of_mem_closure_range_l1ShiftedGenerator hg b hα hsub
  have hdiff : ∫ x, ((u₀ - y : L1R) : ℝ → ℝ) x =
      (∫ x, (u₀ : ℝ → ℝ) x) - ∫ x, (y : ℝ → ℝ) x := by
    simpa only [l1IntegralCLM_apply] using
      map_sub (L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ))) u₀ y
  linarith

/-- **`Mutatis mutandis` asymptotics on $L^p(\mathbb{R})$** (`1 ≤ p < ∞`, growth rate
`ω_p = |b| α^{2 - 1/p}`): for every `u₀ ∈ Ker(G - ω_p I) + closure(Ran(G - ω_p I))`,
`C-lim_{t → ∞} e^{-ω_p t} u(·, t) = y = lim_{λ ↓ 0} λ R(λ + ω_p, G) u₀` in `L^p(ℝ)`. -/
theorem lp_cellGrowth_cesaro_resolvent_asymptotics (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g b : ℝ) {α : ℝ} (hα : 0 < α)
    {u₀ : Lp ℝ p (volume : Measure ℝ)}
    (hu₀ : u₀ ∈ LinearPMap.ker
      (LinearPMap.subScalar (lpCellGrowthGroup p hp g b α hα).generator
        (|b| * α ^ (2 - 1 / p.toReal))) +
      (LinearPMap.range (LinearPMap.subScalar (lpCellGrowthGroup p hp g b α hα).generator
        (|b| * α ^ (2 - 1 / p.toReal)))).topologicalClosure) :
    let ω := |b| * α ^ (2 - 1 / p.toReal)
    let G := (lpCellGrowthGroup p hp g b α hα).generator
    let B := LinearPMap.subScalar G ω
    ∃ y : Lp ℝ p (volume : Measure ℝ),
      HasCesaroLimit (fun t ↦ Real.exp (-(ω * t)) • lpSolution p hp g b α hα u₀ t) y ∧
      y ∈ LinearPMap.ker B ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent B lam u₀) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent G (lam + ω) u₀) (𝓝[>] 0) (𝓝 y) := by
  intro ω G B
  have hbS : (lpCellGrowthGroup p hp g b α hα).toSemigroup.HasGrowthBound ω 1 := by
    rw [lpCellGrowthGroup_def]
    have h1 := ((lpShiftGroup p hp g).perturb_hasGrowthBound_of_norm_le_one
      (lpPantographOp p hp b α hα) fun s ↦ (norm_lpShiftGroup p hp g s).le).toSemigroup
    rwa [norm_lpPantographOp p hp b α hα] at h1
  have hu₀' : u₀ ∈ LinearPMap.ker (LinearPMap.subScalar
      (lpCellGrowthGroup p hp g b α hα).toSemigroup.generator ω) +
      (LinearPMap.range (LinearPMap.subScalar
        (lpCellGrowthGroup p hp g b α hα).toSemigroup.generator ω)).topologicalClosure := by
    rwa [← (lpCellGrowthGroup p hp g b α hα).generator_def]
  obtain ⟨y, hces0, -, hy_ker, -, -, hresB, hresG⟩ :=
    semigroup_expShift_cesaro_resolvent_asymptotics hbS hu₀'
  rw [← (lpCellGrowthGroup p hp g b α hα).generator_def] at hy_ker hresB hresG
  refine ⟨y, hces0.congr_Ici fun t ht ↦ ?_, hy_ker, hresB, hresG⟩
  dsimp only
  rw [(lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht, lpSolution_def]

/-- **`Mutatis mutandis` asymptotics on $C_{\mathrm{ub}}(\mathbb{R})$** (growth rate
`ω_∞ = |b| α²`): for every `u₀ ∈ Ker(G - ω_∞ I) + closure(Ran(G - ω_∞ I))`,
`C-lim_{t → ∞} e^{-ω_∞ t} u(·, t) = y = lim_{λ ↓ 0} λ R(λ + ω_∞, G) u₀` in
`BoundedUniformContinuousFun`. -/
theorem buc_cellGrowth_cesaro_resolvent_asymptotics (g b α : ℝ)
    {u₀ : BoundedUniformContinuousFun}
    (hu₀ : u₀ ∈ LinearPMap.ker
      (LinearPMap.subScalar (bucCellGrowthGroup g b α).generator (|b| * α ^ 2)) +
      (LinearPMap.range (LinearPMap.subScalar (bucCellGrowthGroup g b α).generator
        (|b| * α ^ 2))).topologicalClosure) :
    let ω := |b| * α ^ 2
    let G := (bucCellGrowthGroup g b α).generator
    let B := LinearPMap.subScalar G ω
    ∃ y : BoundedUniformContinuousFun,
      HasCesaroLimit (fun t ↦ Real.exp (-(ω * t)) • bucSolution g b α u₀ t) y ∧
      y ∈ LinearPMap.ker B ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent B lam u₀) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent G (lam + ω) u₀) (𝓝[>] 0) (𝓝 y) := by
  intro ω G B
  have hbS : (bucCellGrowthGroup g b α).toSemigroup.HasGrowthBound ω 1 := by
    rw [bucCellGrowthGroup_def]
    have h1 := ((bucShiftGroup g).perturb_hasGrowthBound_of_norm_le_one
      (bucPantographOp b α) fun s ↦ (norm_bucShiftGroup g s).le).toSemigroup
    rwa [norm_bucPantographOp b α] at h1
  have hu₀' : u₀ ∈ LinearPMap.ker (LinearPMap.subScalar
      (bucCellGrowthGroup g b α).toSemigroup.generator ω) +
      (LinearPMap.range (LinearPMap.subScalar
        (bucCellGrowthGroup g b α).toSemigroup.generator ω)).topologicalClosure := by
    rwa [← (bucCellGrowthGroup g b α).generator_def]
  obtain ⟨y, hces0, -, hy_ker, -, -, hresB, hresG⟩ :=
    semigroup_expShift_cesaro_resolvent_asymptotics hbS hu₀'
  rw [← (bucCellGrowthGroup g b α).generator_def] at hy_ker hresB hresG
  refine ⟨y, hces0.congr_Ici fun t ht ↦ ?_, hy_ker, hresB, hresG⟩
  dsimp only
  rw [(bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht, bucSolution_def]

/-! ### 4. Hall–Wake eigenfunction and intended-domain non-vacuity on $L^1(\mathbb{R})$ -/

section HallWakeWitness

/-- Dirichlet-series recurrence coefficients `c₀ = 1`, `c_{k+1} = -(2 / (2^{k+1} - 1)) c_k` for
the Hall–Wake steady-state eigenfunction at `g = 1, b = 1, α = 2`. -/
private def hwCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(2 / ((2 : ℝ) ^ (k + 1) - 1)) * hwCoeff k

private lemma hwCoeff_rec (k : ℕ) :
    ((2 : ℝ) ^ (k + 1) - 1) * hwCoeff (k + 1) = -2 * hwCoeff k := by
  have hne : (2 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    linarith
  dsimp only [hwCoeff]; field_simp [hne]

private lemma sum_hwCoeff_range_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), hwCoeff k) = (2 : ℝ) ^ (-(n : ℤ)) * hwCoeff n := by
  induction n with
  | zero => simp [hwCoeff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := hwCoeff_rec n
    have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) * (1 / 2) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, one_div]
    have hpow_pos : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n + 1) = 2 := by
      rw [← zpow_natCast (2 : ℝ) (n + 1), ← zpow_add₀ two_ne_zero]
      norm_num
    calc (2 : ℝ) ^ (-(n : ℤ)) * hwCoeff n + hwCoeff (n + 1)
        = (2 : ℝ) ^ (-(n : ℤ)) * (-(((2 : ℝ) ^ (n + 1) - 1) * hwCoeff (n + 1)) / 2) +
            hwCoeff (n + 1) := by rw [hrec]; ring
      _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * hwCoeff (n + 1) := by
          rw [hpow]
          linear_combination -((1 / 2 : ℝ) * hwCoeff (n + 1)) * hpow_pos

private lemma abs_hwCoeff_succ_le (k : ℕ) :
    |hwCoeff (k + 1)| ≤ (2 / ((2 : ℝ) ^ (k + 1) - 1)) * |hwCoeff k| := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    linarith
  dsimp only [hwCoeff]
  rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two hden)]

private lemma pow_two_mul_abs_hwCoeff_le :
    ∀ k : ℕ, (2 : ℝ) ^ (k + 1) * |hwCoeff k| ≤ 64 * (4 / 7 : ℝ) ^ k
  | 0 => by norm_num [hwCoeff]
  | 1 => by norm_num [hwCoeff]
  | 2 => by norm_num [hwCoeff]
  | k + 3 => by
    have ih := pow_two_mul_abs_hwCoeff_le (k + 2)
    have hstep := abs_hwCoeff_succ_le (k + 2)
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 3 ≤ k + 3 by omega)
      norm_num at this; exact this
    have hdiv : 2 / ((2 : ℝ) ^ (k + 3) - 1) ≤ 2 / 7 :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (k + 3 + 1) * |hwCoeff (k + 3)|
        = 2 * (2 : ℝ) ^ (k + 2 + 1) * |hwCoeff (k + 2 + 1)| := by ring
      _ ≤ 2 * (2 : ℝ) ^ (k + 2 + 1) * ((2 / ((2 : ℝ) ^ (k + 3) - 1)) * |hwCoeff (k + 2)|) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ (k + 2 + 1) * ((2 / 7) * |hwCoeff (k + 2)|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)) (by positivity)
      _ = (4 / 7 : ℝ) * ((2 : ℝ) ^ (k + 2 + 1) * |hwCoeff (k + 2)|) := by ring
      _ ≤ (4 / 7 : ℝ) * (64 * (4 / 7 : ℝ) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 64 * (4 / 7 : ℝ) ^ (k + 3) := by ring

private lemma abs_hwCoeff_le (k : ℕ) : |hwCoeff k| ≤ 32 * (4 / 7 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
  have hmul : 2 * |hwCoeff k| ≤ (2 : ℝ) ^ (k + 1) * |hwCoeff k| :=
    mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  linarith [pow_two_mul_abs_hwCoeff_le k]

private lemma summable_abs_hwCoeff : Summable (fun k : ℕ ↦ |hwCoeff k|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) abs_hwCoeff_le
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 32)

private lemma summable_hwCoeff : Summable hwCoeff := summable_abs_hwCoeff.of_abs

private lemma hasSum_hwCoeff_zero : HasSum hwCoeff 0 := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm summable_abs_hwCoeff]
  have hbound : ∀ n : ℕ, ‖∑ k ∈ Finset.range (n + 1), hwCoeff k‖ ≤ 32 * (4 / 7 : ℝ) ^ n := by
    intro n
    rw [sum_hwCoeff_range_succ n, Real.norm_eq_abs, abs_mul]
    have hz : |(2 : ℝ) ^ (-(n : ℤ))| ≤ 1 := by
      rw [abs_of_pos (zpow_pos two_pos _)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc |(2 : ℝ) ^ (-(n : ℤ))| * |hwCoeff n|
        ≤ 1 * (32 * (4 / 7 : ℝ) ^ n) :=
          mul_le_mul hz (abs_hwCoeff_le n) (abs_nonneg _) zero_le_one
      _ = 32 * (4 / 7 : ℝ) ^ n := one_mul _
  have htend_succ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), hwCoeff k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (4 / 7 : ℝ) < 1)).const_mul 32
  exact (tendsto_add_atTop_iff_nat 1).mp htend_succ

private def expModeRaw (r x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-r * x)

private lemma expModeRaw_eq_indicator (r : ℝ) :
    expModeRaw r = (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-r * x)) := by
  ext x
  by_cases hx : x ≤ 0
  · simp [expModeRaw, hx, not_lt.mpr hx]
  · simp [expModeRaw, hx, not_le.mp hx]

private lemma integrable_expModeRaw {r : ℝ} (hr : 0 < r) : Integrable (expModeRaw r) volume := by
  rw [expModeRaw_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0

private lemma integral_expModeRaw {r : ℝ} (hr : 0 < r) : ∫ x, expModeRaw r x = 1 / r := by
  rw [expModeRaw_eq_indicator, integral_indicator measurableSet_Ioi]
  have hi := integral_exp_mul_Ioi (neg_neg_of_pos hr) 0
  simpa only [neg_mul, mul_zero, neg_zero, Real.exp_zero, neg_div_neg_eq] using hi

private lemma memLp_expModeRaw {r : ℝ} (hr : 0 < r) : MemLp (expModeRaw r) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_expModeRaw hr)

private def expModeLp (r : ℝ) (hr : 0 < r) : L1R :=
  (memLp_expModeRaw hr).toLp (expModeRaw r)

private lemma coeFn_expModeLp {r : ℝ} (hr : 0 < r) :
    (expModeLp r hr : ℝ → ℝ) =ᵐ[volume] expModeRaw r :=
  (memLp_expModeRaw hr).coeFn_toLp

private lemma norm_expModeLp {r : ℝ} (hr : 0 < r) : ‖expModeLp r hr‖ = 1 / r := by
  rw [L1.norm_eq_integral_norm, ← integral_expModeRaw hr]
  refine integral_congr_ae ((coeFn_expModeLp hr).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_of_nonneg]
  unfold expModeRaw; split_ifs <;> positivity

private lemma integral_expModeLp {r : ℝ} (hr : 0 < r) :
    ∫ x, (expModeLp r hr : ℝ → ℝ) x = 1 / r := by
  rw [← integral_expModeRaw hr]
  exact integral_congr_ae (coeFn_expModeLp hr)

private lemma expModeLp_mem_lpSupportIciZero {r : ℝ} (hr : 0 < r) :
    expModeLp r hr ∈ lpSupportIciZeroSubmodule 1 := by
  rw [mem_lpSupportIciZeroSubmodule_iff]
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae (coeFn_expModeLp hr)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx0 : x ≤ 0 := mem_Iic.mp hx
  simp only [Pi.zero_apply, expModeRaw, hx0, ↓reduceIte]

private lemma lpPantographOp_expModeLp {r : ℝ} (hr : 0 < r) :
    lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two (expModeLp r hr) =
      (4 : ℝ) • expModeLp (2 * r) (by positivity) := by
  rw [Lp.ext_iff]
  have h1 := coeFn_lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two (expModeLp r hr)
  have h2 : (fun x : ℝ ↦ (1 : ℝ) * 2 ^ 2 * (expModeLp r hr : ℝ → ℝ) (2 * x)) =ᵐ[volume]
      fun x : ℝ ↦ (4 : ℝ) * expModeRaw r (2 * x) := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ (2 : ℝ) * x) volume volume := ⟨by fun_prop, by
      rw [show (fun x : ℝ ↦ (2 : ℝ) * x) = fun x : ℝ ↦ (2 : ℝ) • x from rfl,
        Measure.map_addHaar_smul volume two_ne_zero]
      exact Measure.smul_absolutelyContinuous⟩
    filter_upwards [hqmp.ae_eq_comp (coeFn_expModeLp hr)] with x hx
    dsimp only [Function.comp_apply] at hx
    rw [hx]; ring
  have h3 : (((4 : ℝ) • expModeLp (2 * r) (by positivity) : L1R) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (4 : ℝ) * expModeRaw (2 * r) x := by
    filter_upwards [Lp.coeFn_smul (4 : ℝ) (expModeLp (2 * r) (by positivity)),
      coeFn_expModeLp (r := 2 * r) (by positivity)] with x hs hx
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs, hx]
  have h23 : (fun x : ℝ ↦ (4 : ℝ) * expModeRaw r (2 * x)) =ᵐ[volume]
      fun x ↦ (4 : ℝ) * expModeRaw (2 * r) x := Eventually.of_forall fun x ↦ by
    simp only [expModeRaw]
    by_cases hx : x ≤ 0
    · have h2x : 2 * x ≤ 0 := by linarith
      simp only [hx, h2x, ↓reduceIte, mul_zero]
    · have h2x : ¬ 2 * x ≤ 0 := by linarith
      simp only [hx, h2x, ↓reduceIte]; congr 2; ring
  exact (h1.trans h2).trans (h23.trans h3.symm)

private lemma hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y)) (-c * Real.exp (-c * x)) x :=
  (((hasDerivAt_id' x).const_mul (-c)).exp).congr_deriv (by ring)

private lemma hasLocallyACDerivLp_sub_expModeLp {r : ℝ} (hr : 0 < r) :
    HasLocallyACDerivLp 1 (expModeLp r hr - expModeLp 2 zero_lt_two)
      ((-r) • expModeLp r hr + (2 : ℝ) • expModeLp 2 zero_lt_two) := by
  let F : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else Real.exp (-r * x) - Real.exp (-2 * x)
  let dRaw : ℝ → ℝ := fun x ↦ -r * expModeRaw r x + 2 * expModeRaw 2 x
  let f' : L1R := (-r) • expModeLp r hr + (2 : ℝ) • expModeLp 2 zero_lt_two
  have hf'_ae : (f' : ℝ → ℝ) =ᵐ[volume] dRaw := by
    filter_upwards [Lp.coeFn_add ((-r) • expModeLp r hr) ((2 : ℝ) • expModeLp 2 zero_lt_two),
      Lp.coeFn_smul (-r) (expModeLp r hr), Lp.coeFn_smul (2 : ℝ) (expModeLp 2 zero_lt_two),
      coeFn_expModeLp hr, coeFn_expModeLp zero_lt_two] with x hadd hs1 hs2 he1 he2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
    rw [hadd, hs1, hs2, he1, he2]
  have hf_ae : ((expModeLp r hr - expModeLp 2 zero_lt_two : L1R) : ℝ → ℝ) =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_sub (expModeLp r hr) (expModeLp 2 zero_lt_two),
      coeFn_expModeLp hr, coeFn_expModeLp zero_lt_two] with x hsub he1 he2
    simp only [Pi.sub_apply] at hsub
    rw [hsub, he1, he2]
    dsimp only [F, expModeRaw]; split_ifs <;> ring
  have hF_pos : ∀ {x : ℝ}, 0 ≤ x → F x = Real.exp (-r * x) - Real.exp (-2 * x) := fun {x} hx ↦ by
    dsimp only [F]; split_ifs with hle
    · obtain rfl : x = 0 := le_antisymm hle hx; simp
    · rfl
  have hd_int : Integrable dRaw volume :=
    ((integrable_expModeRaw hr).const_mul (-r)).add
      ((integrable_expModeRaw zero_lt_two).const_mul 2)
  have hsub_le : ∀ {a b : ℝ}, a ≤ b → F b - F a = ∫ y in a..b, dRaw y := by
    intro a b hab
    let G : ℝ → ℝ := fun x ↦ Real.exp (-r * x) - Real.exp (-2 * x)
    let G' : ℝ → ℝ := fun x ↦ -r * Real.exp (-r * x) + 2 * Real.exp (-2 * x)
    have hGd : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦
      ((hasDerivAt_exp_neg_mul r x).sub (hasDerivAt_exp_neg_mul 2 x)).congr_deriv
        (by dsimp only [G']; ring)
    have hG'_cont : Continuous G' :=
      (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).add
        (continuous_const.mul (Real.continuous_exp.comp (by fun_prop)))
    rcases le_or_gt b 0 with hb0 | hb_pos
    · have ha0 : a ≤ 0 := hab.trans hb0
      have hF0 : F b - F a = 0 := by simp [F, ha0, hb0]
      rw [hF0, intervalIntegral.integral_of_le hab]
      symm; refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hy0 : y ≤ 0 := hy.2.trans hb0
      simp [dRaw, expModeRaw, hy0]
    · rcases le_or_gt 0 a with ha0 | ha_neg
      · rw [hF_pos hb_pos.le, hF_pos ha0]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x)
          (hG'_cont.intervalIntegrable a b)
        rw [← hftc, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        have hy_pos : ¬ y ≤ 0 := not_le.mpr (lt_of_le_of_lt ha0 hy.1)
        simp [G', dRaw, expModeRaw, hy_pos]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (a := a) (b := 0) (c := b) hd_int.intervalIntegrable hd_int.intervalIntegrable
        have hleft : ∫ y in a..(0 : ℝ), dRaw y = 0 := by
          rw [intervalIntegral.integral_of_le ha_neg.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
            simp [dRaw, expModeRaw, hy.2]
        have hright : ∫ y in (0 : ℝ)..b, dRaw y = F b - F 0 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x)
            (hG'_cont.intervalIntegrable 0 b)
          rw [hF_pos hb_pos.le, hF_pos le_rfl, ← hftc,
            intervalIntegral.integral_of_le hb_pos.le, intervalIntegral.integral_of_le hb_pos.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          simp [dRaw, G', expModeRaw, not_le.mpr hy.1]
        have hFa : F a = 0 := by simp [F, ha_neg.le]
        have hF0 : F 0 = 0 := by simp [F]
        linarith
  have hFTC : ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y := fun a b ↦ by
    rw [intervalIntegral.integral_congr_ae (hf'_ae.mono fun _ hx _ ↦ hx)]
    rcases le_total a b with hab | hba
    · exact hsub_le hab
    · rw [intervalIntegral.integral_symm b a, ← hsub_le hba]; ring
  have hAC : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b := fun a b _ ↦ by
    rw [show F = fun x ↦ F a + ∫ y in a..x, (f' : ℝ → ℝ) y by funext x; linarith [hFTC a x]]
    exact (LipschitzWith.const (F a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (((L1.integrable_coeFn f').intervalIntegrable).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)
  exact hasLocallyACDerivLp_iff 1 _ _ |>.mpr ⟨F, hAC, hf_ae, hFTC⟩

private def hwModeLp (k : ℕ) : L1R :=
  expModeLp ((2 : ℝ) ^ (k + 1)) (by positivity)

private lemma hwModeLp_zero : hwModeLp 0 = expModeLp 2 zero_lt_two := by
  apply Lp.ext
  filter_upwards [coeFn_expModeLp (r := (2 : ℝ) ^ (0 + 1)) (by positivity),
    coeFn_expModeLp zero_lt_two] with x h1 h2
  change (hwModeLp 0 : ℝ → ℝ) x = _ at h1
  rw [h1, h2]; norm_num

private lemma summable_hwSeries : Summable (fun k : ℕ ↦ hwCoeff k • hwModeLp k) := by
  refine Summable.of_norm_bounded summable_abs_hwCoeff fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hwModeLp, norm_expModeLp (by positivity)]
  have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hge (by positivity))

private lemma summable_hwDerivSeries :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 1) * hwCoeff k) • hwModeLp k) := by
  refine Summable.of_norm_bounded summable_abs_hwCoeff fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)),
    hwModeLp, norm_expModeLp (by positivity)]
  have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  exact le_of_eq (by field_simp [hne])

/-- The Hall–Wake steady-state Dirichlet-series eigenfunction
`y_{HW}(x) = ∑_{k=0}^∞ c_k e^{-2^{k+1} x} 1_{(0, ∞)}(x)` in `L¹(ℝ)` for `g = 1, b = 1, α = 2`. -/
def hallWakeEigenfunction : Lp ℝ 1 (volume : Measure ℝ) :=
  ∑' k : ℕ, hwCoeff k • hwModeLp k

/-- `hallWakeEigenfunction` vanishes almost everywhere on `(-∞, 0]`. -/
theorem hallWakeEigenfunction_mem_lpSupportIciZero :
    hallWakeEigenfunction ∈ lpSupportIciZeroSubmodule 1 := by
  refine (isClosed_lpSupportIciZeroSubmodule 1).mem_of_tendsto
    summable_hwSeries.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (expModeLp_mem_lpSupportIciZero (by positivity))

/-- Strict positivity of the total integral `∫ x, y_{HW}(x) dx > 0` (hence `y_{HW} ≠ 0`). -/
theorem integral_hallWakeEigenfunction_pos :
    0 < ∫ x, (hallWakeEigenfunction : ℝ → ℝ) x := by
  have hsum := summable_hwSeries.hasSum.mapL (L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ)))
  have hterm : ∀ k : ℕ, L1.integralCLM (hwCoeff k • hwModeLp k) =
      hwCoeff k / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [map_smul, l1IntegralCLM_apply, smul_eq_mul, hwModeLp, integral_expModeLp (by positivity)]
    ring
  have hsum' : HasSum (fun k : ℕ ↦ hwCoeff k / (2 : ℝ) ^ (k + 1))
      (∫ x, (hallWakeEigenfunction : ℝ → ℝ) x) := by
    rw [← l1IntegralCLM_apply]
    exact hsum.congr_fun fun k ↦ (hterm k).symm
  have hshift := (hasSum_nat_add_iff' 4).mpr hsum'
  have h4 : (∑ k ∈ Finset.range 4, hwCoeff k / (2 : ℝ) ^ (k + 1)) = 1 / 7 := by
    simp [Finset.sum_range_succ, hwCoeff]; norm_num
  have htail_bound : ∀ j : ℕ, |hwCoeff (j + 4) / (2 : ℝ) ^ (j + 4 + 1)| ≤
      (1 / 100 : ℝ) * (4 / 7 : ℝ) ^ j := fun j ↦ by
    have hcoeff := pow_two_mul_abs_hwCoeff_le (j + 4)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 4 + 1))]
    have hpow_ge : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ (2 * (j + 4 + 1)) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : |hwCoeff (j + 4)| / (2 : ℝ) ^ (j + 4 + 1) =
        ((2 : ℝ) ^ (j + 4 + 1) * |hwCoeff (j + 4)|) / (2 : ℝ) ^ (2 * (j + 4 + 1)) := by
      have hp : (2 : ℝ) ^ (2 * (j + 4 + 1)) =
          (2 : ℝ) ^ (j + 4 + 1) * (2 : ℝ) ^ (j + 4 + 1) := by ring
      rw [hp]; field_simp
    rw [hmul]
    calc ((2 : ℝ) ^ (j + 4 + 1) * |hwCoeff (j + 4)|) / (2 : ℝ) ^ (2 * (j + 4 + 1))
        ≤ (64 * (4 / 7 : ℝ) ^ (j + 4)) / (2 : ℝ) ^ 10 :=
          div_le_div₀ (by positivity) hcoeff (by positivity) hpow_ge
      _ = (64 * (4 / 7 : ℝ) ^ 4 / 1024) * (4 / 7 : ℝ) ^ j := by ring
      _ ≤ (1 / 100 : ℝ) * (4 / 7 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hmaj : HasSum (fun j : ℕ ↦ (1 / 100 : ℝ) * (4 / 7 : ℝ) ^ j)
      ((1 / 100 : ℝ) * (1 - 4 / 7)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (1 / 100 : ℝ)
  have htail_le : |(∫ x, (hallWakeEigenfunction : ℝ → ℝ) x) -
      ∑ k ∈ Finset.range 4, hwCoeff k / (2 : ℝ) ^ (k + 1)| ≤
      (1 / 100 : ℝ) * (1 - 4 / 7)⁻¹ := by
    simpa only [Real.norm_eq_abs] using
      le_of_tendsto_of_tendsto hshift.tendsto_sum_nat.norm hmaj.tendsto_sum_nat <|
        Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by simpa only [Real.norm_eq_abs] using htail_bound j)
  rw [h4] at htail_le
  have habs := (abs_le.mp htail_le).1
  linarith

/-- `hallWakeEigenfunction` belongs to `Ker(G - 2 I)` on `L¹(ℝ)` at `g = 1, b = 1, α = 2`. -/
theorem hallWakeEigenfunction_mem_ker :
    hallWakeEigenfunction ∈
      LinearPMap.ker (l1CellGrowthShiftedGenerator 1 1 2 zero_lt_two) := by
  let S₀ := (lpShiftGroup 1 ENNReal.one_ne_top 1).toSemigroup
  let negDeriv : L1R := ∑' k : ℕ, ((2 : ℝ) ^ (k + 1) * hwCoeff k) • hwModeLp k
  -- Decompose `hallWakeEigenfunction = ∑_{j=0}^∞ c_{j+1} • (e_{j+1} - e_0)` using `∑ c_k = 0`
  have hshift_c : HasSum (fun j : ℕ ↦ hwCoeff (j + 1)) (-hwCoeff 0) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hasSum_hwCoeff_zero
  have hshift_y : HasSum (fun j : ℕ ↦ hwCoeff (j + 1) • hwModeLp (j + 1))
      (hallWakeEigenfunction - hwCoeff 0 • hwModeLp 0) := by
    simpa [Finset.sum_range_one, hallWakeEigenfunction] using
      (hasSum_nat_add_iff' 1).mpr summable_hwSeries.hasSum
  have hdiff_sum : HasSum (fun j : ℕ ↦ hwCoeff (j + 1) • (hwModeLp (j + 1) - hwModeLp 0))
      hallWakeEigenfunction := by
    have hc0 : HasSum (fun j : ℕ ↦ hwCoeff (j + 1) • hwModeLp 0) (-hwCoeff 0 • hwModeLp 0) := by
      simpa using hshift_c.smul_const (hwModeLp 0)
    simpa [smul_sub, sub_sub_cancel] using hshift_y.sub hc0
  have hshift_d : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 2) * hwCoeff (j + 1)) • hwModeLp (j + 1))
      (negDeriv - (2 * hwCoeff 0) • hwModeLp 0) := by
    simpa [Finset.sum_range_one, negDeriv] using
      (hasSum_nat_add_iff' 1).mpr summable_hwDerivSeries.hasSum
  have hdiff_dsum : HasSum (fun j : ℕ ↦ hwCoeff (j + 1) •
      ((2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0)) negDeriv := by
    have hc0 : HasSum (fun j : ℕ ↦ (2 * hwCoeff (j + 1)) • hwModeLp 0)
        (-(2 * hwCoeff 0) • hwModeLp 0) := by
      simpa [mul_assoc, neg_mul] using (hshift_c.mul_left 2).smul_const (hwModeLp 0)
    refine (hshift_d.sub hc0).congr_fun ?_ |> fun h ↦ by
      simpa [sub_neg_eq_add, sub_add_cancel] using h
    intro j; rw [smul_sub, smul_smul, smul_smul]; ring_nf
  -- Each partial sum belongs to `S₀.generator.graph`, which is closed in `L1R × L1R`
  have hterm_graph : ∀ j : ℕ, (hwCoeff (j + 1) • (hwModeLp (j + 1) - hwModeLp 0),
      hwCoeff (j + 1) • ((2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0)) ∈
        S₀.generator.graph := fun j ↦ by
    have hac := hasLocallyACDerivLp_sub_expModeLp (r := (2 : ℝ) ^ (j + 2)) (by positivity)
    have hdom0 : hwModeLp (j + 1) - hwModeLp 0 ∈ S₀.generator.domain := by
      rw [← (lpShiftGroup 1 ENNReal.one_ne_top 1).generator_def,
        StronglyContinuousGroup.generator_domain, hwModeLp_zero, hwModeLp]
      exact hac.mem_lpShiftGroup_domain ENNReal.one_ne_top 1
    have happ0 : S₀.generator ⟨hwModeLp (j + 1) - hwModeLp 0, hdom0⟩ =
        (2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0 := by
      have h1 := lpShiftGroup_generator_apply 1 ENNReal.one_ne_top 1 hac
      have hdom_exp : expModeLp ((2 : ℝ) ^ (j + 2)) (by positivity) - expModeLp 2 zero_lt_two ∈
          (lpShiftGroup 1 ENNReal.one_ne_top 1).generator.domain := by
        rw [StronglyContinuousGroup.generator_domain]
        exact hac.mem_lpShiftGroup_domain ENNReal.one_ne_top 1
      have hdom_U : hwModeLp (j + 1) - hwModeLp 0 ∈
          (lpShiftGroup 1 ENNReal.one_ne_top 1).generator.domain := by
        rwa [hwModeLp_zero, hwModeLp]
      have hc := LinearPMap.congr_fun
        (lpShiftGroup 1 ENNReal.one_ne_top 1).generator_def.symm hdom0 hdom_U
      have heq_sub : (⟨hwModeLp (j + 1) - hwModeLp 0, hdom_U⟩ :
          (lpShiftGroup 1 ENNReal.one_ne_top 1).generator.domain) =
          ⟨expModeLp ((2 : ℝ) ^ (j + 2)) (by positivity) - expModeLp 2 zero_lt_two, hdom_exp⟩ :=
        Subtype.ext (by dsimp only; rw [hwModeLp_zero, hwModeLp])
      rw [hc, heq_sub, h1, hwModeLp_zero, hwModeLp]
      module
    have hmem_base : (hwModeLp (j + 1) - hwModeLp 0,
        (2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0) ∈ S₀.generator.graph :=
      happ0 ▸ S₀.generator.mem_graph ⟨hwModeLp (j + 1) - hwModeLp 0, hdom0⟩
    exact S₀.generator.graph.smul_mem (hwCoeff (j + 1)) hmem_base
  have hmem_graph : (hallWakeEigenfunction, negDeriv) ∈ S₀.generator.graph := by
    have hclosed : IsClosed (S₀.generator.graph : Set (L1R × L1R)) := S₀.isClosed_generator
    refine hclosed.mem_of_tendsto (hdiff_sum.tendsto_sum_nat.prodMk_nhds
      hdiff_dsum.tendsto_sum_nat) (Eventually.of_forall fun N ↦ ?_)
    have hsum_pair : (∑ j ∈ Finset.range N, hwCoeff (j + 1) • (hwModeLp (j + 1) - hwModeLp 0),
        ∑ j ∈ Finset.range N, hwCoeff (j + 1) •
          ((2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0)) =
        ∑ j ∈ Finset.range N, (hwCoeff (j + 1) • (hwModeLp (j + 1) - hwModeLp 0),
          hwCoeff (j + 1) • ((2 : ℝ) ^ (j + 2) • hwModeLp (j + 1) - (2 : ℝ) • hwModeLp 0)) := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
    rw [hsum_pair]
    exact S₀.generator.graph.sum_mem fun j _ ↦ hterm_graph j
  rcases (S₀.generator.mem_graph_iff).mp hmem_graph with ⟨⟨y0, hydom_S₀⟩, hy0_eq, hygen_S₀⟩
  dsimp only at hy0_eq hygen_S₀
  subst hy0_eq
  -- Compute `H(y_HW) = ∑_k (4 * c_k) • e_{k+1}` via continuity of `lpPantographOp`
  have hH_sum : HasSum (fun k : ℕ ↦ (4 * hwCoeff k) • hwModeLp (k + 1))
      (lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two hallWakeEigenfunction) := by
    refine (summable_hwSeries.hasSum.mapL
      (lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two)).congr_fun fun k ↦ ?_
    have hexp : expModeLp (2 * (2 : ℝ) ^ (k + 1)) (by positivity) = hwModeLp (k + 1) := by
      rw [hwModeLp]
      apply Lp.ext
      filter_upwards [coeFn_expModeLp (r := 2 * (2 : ℝ) ^ (k + 1)) (by positivity),
        coeFn_expModeLp (r := (2 : ℝ) ^ (k + 2)) (by positivity)] with x h1 h2
      rw [h1, h2]; congr 1; ring
    symm
    rw [map_smul, hwModeLp, lpPantographOp_expModeLp (by positivity), hexp, smul_smul, mul_comm]
  -- Verify `negDeriv + H(y_HW) = 2 • y_HW` from the recurrence `(2^{k+1} - 1) c_{k+1} = -2 c_k`
  have h2y_shift : HasSum (fun k : ℕ ↦ (2 * hwCoeff (k + 1)) • hwModeLp (k + 1))
      ((2 : ℝ) • hallWakeEigenfunction - (2 * hwCoeff 0) • hwModeLp 0) := by
    have hs' : HasSum (fun k : ℕ ↦ (2 * hwCoeff k) • hwModeLp k)
        ((2 : ℝ) • hallWakeEigenfunction) :=
      (summable_hwSeries.hasSum.const_smul (2 : ℝ)).congr_fun fun k ↦ by rw [smul_smul]
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hs'
  have heigen_eq : negDeriv +
      lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two hallWakeEigenfunction =
      (2 : ℝ) • hallWakeEigenfunction := by
    have hsum_lhs := hshift_d.add hH_sum
    have hcongr : (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 2) * hwCoeff (k + 1)) • hwModeLp (k + 1) +
        (4 * hwCoeff k) • hwModeLp (k + 1)) =
        fun k : ℕ ↦ (2 * hwCoeff (k + 1)) • hwModeLp (k + 1) := by
      ext k : 1
      rw [← add_smul]
      congr 1
      have hrec := hwCoeff_rec k
      linear_combination 2 * hrec
    rw [hcongr] at hsum_lhs
    have heq := hsum_lhs.unique h2y_shift
    calc negDeriv + lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two hallWakeEigenfunction
        = ((negDeriv - (2 * hwCoeff 0) • hwModeLp 0) +
            lpPantographOp 1 ENNReal.one_ne_top 1 2 zero_lt_two hallWakeEigenfunction) +
            (2 * hwCoeff 0) • hwModeLp 0 := by abel
      _ = ((2 : ℝ) • hallWakeEigenfunction - (2 * hwCoeff 0) • hwModeLp 0) +
            (2 * hwCoeff 0) • hwModeLp 0 := by rw [heq]
      _ = (2 : ℝ) • hallWakeEigenfunction := by abel
  let G := (lpCellGrowthGroup 1 ENNReal.one_ne_top 1 1 2 zero_lt_two).generator
  let B := l1CellGrowthShiftedGenerator 1 1 2 zero_lt_two
  have hydom_U : hallWakeEigenfunction ∈ (lpShiftGroup 1 ENNReal.one_ne_top 1).domain := by
    rw [← StronglyContinuousGroup.generator_domain,
      (lpShiftGroup 1 ENNReal.one_ne_top 1).generator_def]
    exact hydom_S₀
  have hydom_B : hallWakeEigenfunction ∈ B.domain := by
    rwa [l1CellGrowthShiftedGenerator_domain]
  have hydom_U_gen : hallWakeEigenfunction ∈
      (lpShiftGroup 1 ENNReal.one_ne_top 1).generator.domain :=
    (lpShiftGroup 1 ENNReal.one_ne_top 1).generator_domain.symm ▸ hydom_U
  have hygen_U : (lpShiftGroup 1 ENNReal.one_ne_top 1).generator
      ⟨hallWakeEigenfunction, hydom_U_gen⟩ = negDeriv :=
    (LinearPMap.congr_fun (lpShiftGroup 1 ENNReal.one_ne_top 1).generator_def
      hydom_U_gen hydom_S₀).trans hygen_S₀
  have hydom_G : hallWakeEigenfunction ∈ G.domain := by
    rw [StronglyContinuousGroup.generator_domain, lpCellGrowthGroup_domain]
    exact hydom_U
  have hygen_G : G ⟨hallWakeEigenfunction, hydom_G⟩ = (2 : ℝ) • hallWakeEigenfunction := by
    have hcongr := LinearPMap.congr_fun
      (lpCellGrowthGroup_generator 1 ENNReal.one_ne_top 1 1 2 zero_lt_two) hydom_G
      (by rw [LinearPMap.vadd_domain, StronglyContinuousGroup.generator_domain]; exact hydom_U)
    rw [hcongr, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, hygen_U, add_comm, heigen_eq]
  have hygen_B : B ⟨hallWakeEigenfunction, hydom_B⟩ = 0 := by
    rw [LinearPMap.congr_fun (l1CellGrowthShiftedGenerator_def 1 1 2 zero_lt_two) hydom_B
        ((l1CellGrowthShiftedGenerator_def 1 1 2 zero_lt_two) ▸ hydom_B),
      LinearPMap.subScalar_apply, hygen_G]
    dsimp only
    rw [one_mul, sub_self]
  exact LinearPMap.mem_ker_iff.mpr ⟨⟨hallWakeEigenfunction, hydom_B⟩, rfl, hygen_B⟩

private lemma range_witness_ne_zero :
    (4 : ℝ) • expModeLp (2 * (2 * 2)) (by positivity) -
      (2 : ℝ) • expModeLp (2 * 2) (by positivity) ≠ 0 := by
  intro hzero
  have heq : (4 : ℝ) • expModeLp (2 * (2 * 2)) (by positivity) =
      (2 : ℝ) • expModeLp (2 * 2) (by positivity) := sub_eq_zero.mp hzero
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      4 * expModeRaw (2 * (2 * 2)) x = 2 * expModeRaw (2 * 2) x := by
    filter_upwards [Lp.ext_iff.mp heq,
      Lp.coeFn_smul (4 : ℝ) (expModeLp (2 * (2 * 2)) (by positivity)),
      Lp.coeFn_smul (2 : ℝ) (expModeLp (2 * 2) (by positivity)),
      coeFn_expModeLp (r := 2 * (2 * 2)) (by positivity),
      coeFn_expModeLp (r := 2 * 2) (by positivity)] with x hx hs1 hs2 he1 he2
    simp only [Pi.smul_apply, smul_eq_mul] at hs1 hs2
    rw [← he1, ← he2, ← hs1, ← hs2, hx]
  have hne : (ae (volume.restrict (Ioo (1 : ℝ) 2))).NeBot :=
    ae_neBot.mpr (by simp [Real.volume_Ioo])
  have hmem_Ioo : ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2),
      x ∈ Ioo (1 : ℝ) 2 ∧ 4 * expModeRaw (2 * (2 * 2)) x = 2 * expModeRaw (2 * 2) x :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae)
  obtain ⟨x, ⟨hx1, _⟩, hxeq⟩ := hmem_Ioo.exists
  have hx_nle : ¬ x ≤ 0 := not_le.mpr (zero_lt_one.trans hx1)
  simp only [expModeRaw, hx_nle, ↓reduceIte] at hxeq
  have hmul := congrArg (· * Real.exp (8 * x)) hxeq
  have hexp8 : Real.exp (-(2 * (2 * 2)) * x) * Real.exp (8 * x) = 1 := by
    rw [← Real.exp_add, show -(2 * (2 * 2)) * x + 8 * x = 0 by ring, Real.exp_zero]
  have hexp4 : Real.exp (-(2 * 2) * x) * Real.exp (8 * x) = Real.exp (4 * x) := by
    rw [← Real.exp_add, show -(2 * 2) * x + 8 * x = 4 * x by ring]
  have h2 : Real.exp (4 * x) = 2 := by
    rw [mul_assoc, hexp8, mul_one, mul_assoc, hexp4] at hmul
    linarith
  linarith [Real.add_one_le_exp (4 * x)]

/-- **Non-degenerate intended-domain witness on $L^1(\mathbb{R})$** (`g = 1 > 0`, `b = 1 > 0`,
`α = 2 > 1`): there exists `u₀ ∈ lpSupportIciZeroSubmodule 1` decomposing as `u₀ = y + w` with
non-zero steady-state profile `y = hallWakeEigenfunction ∈ Ker(G - b α I)` (`∫ y > 0`) and non-zero
transient component `w ∈ Ran(G - b α I)` (`u₀ ∉ Ker(G - b α I)`), such that both the rescaled
Cesàro mean and the rescaled resolvent converge in `L¹(ℝ)` to `hallWakeEigenfunction`. -/
theorem exists_l1_intended_domain_asymptotics_witness :
    let g : ℝ := 1; let b : ℝ := 1; let α : ℝ := 2
    let G := (lpCellGrowthGroup 1 ENNReal.one_ne_top g b α zero_lt_two).generator
    let B := l1CellGrowthShiftedGenerator g b α zero_lt_two
    0 < g ∧ 0 < b ∧ 1 < α ∧
    ∃ u₀ : Lp ℝ 1 (volume : Measure ℝ),
      u₀ ∈ lpSupportIciZeroSubmodule 1 ∧
      u₀ ∈ LinearPMap.ker B + (LinearPMap.range B).topologicalClosure ∧
      u₀ ∉ LinearPMap.ker B ∧
      hallWakeEigenfunction ≠ 0 ∧
      0 < ∫ x, (u₀ : ℝ → ℝ) x ∧
      HasCesaroLimit (fun t ↦ Real.exp (-(b * α * t)) •
        lpSolution 1 ENNReal.one_ne_top g b α zero_lt_two u₀ t) hallWakeEigenfunction ∧
      Tendsto (fun lam : ℝ ↦ lam • LinearPMap.resolvent G (lam + b * α) u₀)
        (𝓝[>] 0) (𝓝 hallWakeEigenfunction) := by
  dsimp only
  let G := (lpCellGrowthGroup 1 ENNReal.one_ne_top 1 1 2 zero_lt_two).generator
  let B := l1CellGrowthShiftedGenerator 1 1 2 zero_lt_two
  let v : L1R := expModeLp (2 * 2) (by positivity) - expModeLp 2 zero_lt_two
  have hac := hasLocallyACDerivLp_sub_expModeLp (r := 2 * 2) (by positivity)
  have hv_dom : v ∈ B.domain := by
    rw [l1CellGrowthShiftedGenerator_domain]
    exact hac.mem_lpShiftGroup_domain ENNReal.one_ne_top 1
  let w : L1R := B ⟨v, hv_dom⟩
  have hw_eq : w = (4 : ℝ) • expModeLp (2 * (2 * 2)) (by positivity) -
      (2 : ℝ) • expModeLp (2 * 2) (by positivity) := by
    dsimp only [w, B]
    rw [LinearPMap.congr_fun (l1CellGrowthShiftedGenerator_def 1 1 2 zero_lt_two) hv_dom
        ((l1CellGrowthShiftedGenerator_def 1 1 2 zero_lt_two) ▸ hv_dom),
      LinearPMap.subScalar_apply]
    have hG := lpCellGrowthGroup_generator_apply 1 ENNReal.one_ne_top 1 1 2 zero_lt_two hac
    rw [hG]; dsimp only [v]
    rw [map_sub, lpPantographOp_expModeLp (by positivity),
      lpPantographOp_expModeLp zero_lt_two]
    module
  have hw_ne : w ≠ 0 := hw_eq ▸ range_witness_ne_zero
  have hw_ran : w ∈ (LinearPMap.range B).topologicalClosure :=
    subset_closure (LinearPMap.mem_range.mpr ⟨⟨v, hv_dom⟩, rfl⟩)
  have hw_supp : w ∈ lpSupportIciZeroSubmodule 1 := by
    rw [hw_eq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (expModeLp_mem_lpSupportIciZero (by positivity)))
      (Submodule.smul_mem _ _ (expModeLp_mem_lpSupportIciZero (by positivity)))
  let u₀ : L1R := hallWakeEigenfunction + w
  have hu₀_mem : u₀ ∈ LinearPMap.ker B + (LinearPMap.range B).topologicalClosure :=
    Submodule.add_mem_sup hallWakeEigenfunction_mem_ker hw_ran
  have hdisj : Disjoint (LinearPMap.ker B) (LinearPMap.range B).topologicalClosure := by
    have hd := (l1CellGrowthRescaledSemigroup 1 1 2 zero_lt_two
      |>.disjoint_fixedSubmodule_closure_range_generator
        (l1CellGrowthRescaledSemigroup_hasGrowthBound 1 zero_le_one zero_lt_two))
    rwa [StronglyContinuousSemigroup.fixedSubmodule_eq_ker_generator,
      l1CellGrowthRescaledSemigroup_generator] at hd
  have hu₀_not_ker : u₀ ∉ LinearPMap.ker B := fun hker ↦ hw_ne <| by
    have hmem : w ∈ LinearPMap.ker B ⊓ (LinearPMap.range B).topologicalClosure :=
      Submodule.mem_inf.mpr
        ⟨by simpa [u₀] using Submodule.sub_mem _ hker hallWakeEigenfunction_mem_ker, hw_ran⟩
    rwa [Disjoint.eq_bot hdisj, Submodule.mem_bot] at hmem
  have hy_ne : hallWakeEigenfunction ≠ 0 := fun h0 ↦ by
    have hi := integral_hallWakeEigenfunction_pos
    rw [h0] at hi; simp at hi
  obtain ⟨y, hces, _, hy_ker, _, hy_sub, _, hresG, _, _⟩ :=
    l1_cellGrowth_cesaro_resolvent_asymptotics 1 zero_le_one zero_lt_two hu₀_mem
  have hy_eq : y = hallWakeEigenfunction := by
    have hdiff_ker : y - hallWakeEigenfunction ∈ LinearPMap.ker B :=
      Submodule.sub_mem _ hy_ker hallWakeEigenfunction_mem_ker
    have hdiff_ran : y - hallWakeEigenfunction ∈ (LinearPMap.range B).topologicalClosure := by
      have h1 : u₀ - hallWakeEigenfunction ∈ (LinearPMap.range B).topologicalClosure := by
        simpa [u₀] using hw_ran
      simpa [sub_sub_sub_cancel_left] using Submodule.sub_mem _ h1 hy_sub
    have hmem : y - hallWakeEigenfunction ∈
        LinearPMap.ker B ⊓ (LinearPMap.range B).topologicalClosure :=
      Submodule.mem_inf.mpr ⟨hdiff_ker, hdiff_ran⟩
    rw [Disjoint.eq_bot hdisj, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  subst hy_eq
  have hint_pos : 0 < ∫ x, (u₀ : ℝ → ℝ) x := by
    rw [← l1_cellGrowth_asymptotic_integral_eq one_ne_zero zero_le_one zero_lt_two hu₀_mem hces]
    exact integral_hallWakeEigenfunction_pos
  exact ⟨zero_lt_one, zero_lt_one, one_lt_two, u₀,
    Submodule.add_mem _ hallWakeEigenfunction_mem_lpSupportIciZero hw_supp,
    hu₀_mem, hu₀_not_ker, hy_ne, hint_pos, hces, hresG⟩

end HallWakeWitness

end Papers.arxiv_2307_03255

end
