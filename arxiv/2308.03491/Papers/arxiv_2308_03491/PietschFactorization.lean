module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.PietschDomination

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Canonical $L_\infty(\mu)$ Primitive and Pietsch Factorization

Formalizes Section 1.5 of `arXiv:2308.03491v2` under standard Lean axioms, together with
counterexamples refuting the literal equality assertions of Lemma 1.5 and both the converse and
infimum-equality clauses of Theorem 1.6:

1. **Canonical $L_\infty(\mu)$ primitive (`Lemma 1.5`)**: existence of
   $h \in \widehat{\mathcal{B}}(\mathbb{D}, L_\infty(\mu))$ with
   $h' = j_\infty \circ \iota_{\mathbb{D}}$, $p_{\mathcal{B}}(h) \le 1$ (and $= 1$ when
   `[μ.IsOpenPosMeasure]`), $h \in \Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, L_\infty(\mu))$
   with $\pi_p^{\mathcal{B}}(h) \le 16 \sqrt{3}$ for every $1 \le p \le \infty$ (proved via the
   general bound `isPSummingBloch_of_normBlochSpace`), and
   $\pi_p^{\mathcal{B}}(I_{\infty, p} \circ h) \le 1$ for all $1 \le p < \infty$, together with
   `not_forall_pSummingBlochConst_bloch_primitive_Lp_top` showing that $p_{\mathcal{B}}(h) = 1$
   and $\pi_p^{\mathcal{B}}(h) = 1$ fail for general
   $\mu \in \mathcal{P}(B_{\widehat{\mathcal{B}}(\mathbb{D})})$.
2. **Pietsch factorization (`Theorem 1.6`)**: proof of `(ii) => (i)`
   ($\pi_p^{\mathcal{B}}(f) \le \|T\|\,p_{\mathcal{B}}(h)$) and refutation of `(i) => (ii)`
   (`not_pietschFactorization_of_pSumming`) for $p = 2, X = \ell_1(\mathbb{N})$; the infimum
   equality clause ($\pi_2^{\mathcal{B}}(f) = \inf \{\|T\|\,p_{\mathcal{B}}(h)\}$) is refuted
   in `Papers.arxiv_2308_03491.PietschCounterexample`.

## Main declarations

* `evalContinuousMap`, `lpTopToLpCLM`, `lpTopToLpCLM_coeFn_ae`,
  `isPSummingBloch_one_of_vectorBlochSpace`, `isPSummingBloch_of_normBlochSpace`,
  `exists_bloch_primitive_Lp_top`, `not_forall_pSummingBlochConst_bloch_primitive_Lp_top`
  (`Lemma 1.5`).
* `IsPietschBlochFactorizable`, `isPSummingBloch_of_pietschFactorization`,
  `isPSummingBloch_of_isPietschBlochFactorizable`, `not_pietschFactorization_of_pSumming`
  (`Theorem 1.6`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 1.5
(lines 410–499).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 1.5, Lemma 1.5 (`\label{main lemma}`, lines 425–446) claims
  that for every $\mu \in \mathcal{P}(B_{\widehat{\mathcal{B}}(\mathbb{D})})$ the primitive $h$
  with $h' = j_\infty \circ \iota_{\mathbb{D}}$ satisfies $p_{\mathcal{B}}(h) = 1$ and
  $\pi_p^{\mathcal{B}}(h) = 1$; for $\mu = \delta_0$, $h = 0$ so $p_{\mathcal{B}}(h) = 0$ and
  $\pi_p^{\mathcal{B}}(h) = 0$ (`not_forall_pSummingBlochConst_bloch_primitive_Lp_top`).
* In `arXiv:2308.03491v2`, Section 1.5, Theorem 1.6 (`\label{Pietsch2}`, lines 448–499) claims
  `(i) => (ii)` and $\pi_p^{\mathcal{B}}(f) = \inf \{\|T\|\,p_{\mathcal{B}}(h)\}$ attained
  (line 461) by equating the $L_\infty(\mu)$ and $L_p(\mu)$ norms on
  $\mathrm{lin}(h'(\mathbb{D}))$ (lines 483–484). Theorem
  `not_pietschFactorization_of_pSumming` refutes `(i) => (ii)` for $p = 2$ and
  $X = \ell_1(\mathbb{N})$, while `PietschCounterexample` refutes
  $\pi_2^{\mathcal{B}}(f) = \inf \{\|T\|\,p_{\mathcal{B}}(h)\}$ even among factorizable mappings
  into $\ell_1(\mathbb{N})$.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Real

private lemma one_sub_sq_pos_pm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma toReal_pos_pm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))

private lemma integrable_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_pm s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_norm_deriv_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure WeakStarBlochUnitBall) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) μ := by
  have hr := toReal_pos_pm hp
  have hcont : Continuous (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) :=
    (WeakStarBlochUnitBall.continuous_norm_deriv hz).rpow_const (fun _ ↦ Or.inr hr.le)
  have hpos := one_sub_sq_pos_pm hz
  refine Integrable.mono' (integrable_const (((1 - ‖z‖ ^ 2)⁻¹) ^ p.toReal))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le
  rw [← one_div, le_div_iff₀' hpos]
  simpa using (g.val.one_sub_sq_mul_norm_deriv_le_norm hz).trans g.norm_le_one

/-! ### 1. Canonical $L_\infty(\mu)$ Primitive (`Lemma 1.5`) -/

section CanonicalPrimitive

/-- The canonical evaluation map `ι_𝔻 : 𝔻 → C(WeakStarBlochUnitBall, ℂ)` sending
`z ↦ (g ↦ g'(z))`. -/
noncomputable def evalContinuousMap {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    C(WeakStarBlochUnitBall, ℂ) where
  toFun g := deriv g.val z
  continuous_toFun := WeakStarBlochUnitBall.continuous_deriv_eval hz

@[simp] lemma evalContinuousMap_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (g : WeakStarBlochUnitBall) : evalContinuousMap hz g = deriv g.val z := by rfl

lemma norm_evalContinuousMap_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalContinuousMap hz‖ ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
  rw [ContinuousMap.norm_le _ (inv_nonneg.mpr (one_sub_sq_pos_pm hz).le)]
  intro g
  rw [evalContinuousMap_apply, ← one_div, le_div_iff₀' (one_sub_sq_pos_pm hz)]
  simpa using (g.val.one_sub_sq_mul_norm_deriv_le_norm hz).trans g.norm_le_one

/-- Any continuous complex-valued function on `WeakStarBlochUnitBall` belongs to `L_∞(μ)` for
any Borel measure `μ`. -/
lemma continuous_memLp_top_pm (μ : Measure WeakStarBlochUnitBall)
    (φ : C(WeakStarBlochUnitBall, ℂ)) : MemLp (⇑φ) ∞ μ :=
  memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (Filter.Eventually.of_forall fun g ↦ φ.norm_coe_le_norm g)

private noncomputable def evalCurve (z : ℂ) : C(WeakStarBlochUnitBall, ℂ) := by
  classical exact if hz : z ∈ ball (0 : ℂ) 1 then evalContinuousMap hz else 0

private lemma evalCurve_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    evalCurve z = evalContinuousMap hz := by
  classical simp [evalCurve, hz]

private lemma differentiableOn_evalCurve :
    DifferentiableOn ℂ evalCurve (ball (0 : ℂ) 1) := by
  intro a ha
  let Φ (z : ℂ) : C(WeakStarBlochUnitBall, ℂ) :=
    { toFun := fun g : WeakStarBlochUnitBall ↦ normBlochDualFreeEquiv g.val (blochAtomCurve z)
      continuous_toFun := by
        have heq :
            (fun g : WeakStarBlochUnitBall ↦ normBlochDualFreeEquiv g.val (blochAtomCurve z)) =
            fun g ↦ (WeakStarBlochUnitBall.toWeakDualBall g).1 (blochAtomCurve z) := rfl
        rw [heq]
        exact (WeakDual.eval_continuous (blochAtomCurve z)).comp
          (continuous_subtype_val.comp (continuous_induced_dom :
            Continuous WeakStarBlochUnitBall.toWeakDualBall)) }
  have hΦ_eq : EqOn Φ evalCurve (ball (0 : ℂ) 1) := fun z hz ↦ ContinuousMap.ext fun g ↦ by
    change normBlochDualFreeEquiv g.val (blochAtomCurve z) = evalCurve z g
    rw [evalCurve_of_mem hz, blochAtomCurve_of_mem hz, evalContinuousMap_apply,
      normBlochDualFreeEquiv_apply_blochAtom]
  suffices DifferentiableAt ℂ Φ a from
    this.differentiableWithinAt.congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds ha, fun _ hz ↦ hΦ_eq.symm hz⟩))
      (hΦ_eq ha).symm
  have hγ'_diff : DifferentiableAt ℂ blochAtomCurve a :=
    (differentiableOn_blochAtomCurve a ha).differentiableAt (isOpen_ball.mem_nhds ha)
  let γ' : BlochFreeSpace := deriv blochAtomCurve a
  have hγ' : HasDerivAt blochAtomCurve γ' a := hγ'_diff.hasDerivAt
  let DΦ_lm : ℂ →ₗ[ℂ] C(WeakStarBlochUnitBall, ℂ) :=
    { toFun := fun w : ℂ ↦
        { toFun := fun g : WeakStarBlochUnitBall ↦ normBlochDualFreeEquiv g.val (w • γ')
          continuous_toFun := by
            have heq : (fun g : WeakStarBlochUnitBall ↦
                normBlochDualFreeEquiv g.val (w • γ')) =
                fun g ↦ (WeakStarBlochUnitBall.toWeakDualBall g).1 (w • γ') := rfl
            rw [heq]
            exact (WeakDual.eval_continuous (w • γ')).comp
              (continuous_subtype_val.comp (continuous_induced_dom :
                Continuous WeakStarBlochUnitBall.toWeakDualBall)) }
      map_add' := fun w₁ w₂ ↦ ContinuousMap.ext fun g ↦ by
        change normBlochDualFreeEquiv g.val ((w₁ + w₂) • γ') =
          normBlochDualFreeEquiv g.val (w₁ • γ') + normBlochDualFreeEquiv g.val (w₂ • γ')
        rw [add_smul, map_add]
      map_smul' := fun c w ↦ ContinuousMap.ext fun g ↦ by
        change normBlochDualFreeEquiv g.val ((c • w) • γ') =
          c * normBlochDualFreeEquiv g.val (w • γ')
        rw [smul_eq_mul, mul_smul, map_smul, smul_eq_mul] }
  let DΦ : ℂ →L[ℂ] C(WeakStarBlochUnitBall, ℂ) :=
    DΦ_lm.mkContinuous ‖γ'‖ fun w ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg γ') (norm_nonneg w))]
      intro g
      change ‖normBlochDualFreeEquiv g.val (w • γ')‖ ≤ ‖γ'‖ * ‖w‖
      calc
        ‖normBlochDualFreeEquiv g.val (w • γ')‖
            ≤ ‖normBlochDualFreeEquiv g.val‖ * ‖w • γ'‖ :=
              (normBlochDualFreeEquiv g.val).le_opNorm _
        _ ≤ 1 * (‖w‖ * ‖γ'‖) := by
              rw [LinearIsometryEquiv.norm_map, norm_smul]
              exact mul_le_mul g.norm_le_one le_rfl (by positivity) zero_le_one
        _ = ‖γ'‖ * ‖w‖ := by ring
  suffices HasFDerivAt Φ DΦ a from this.differentiableAt
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO]
  have hγ'_o := hasDerivAtFilter_iff_isLittleO.mp hγ'
  rw [Asymptotics.isLittleO_iff] at hγ'_o ⊢
  intro c hc
  filter_upwards [hγ'_o hc] with w hw
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))]
  intro g
  have hdiff_g : (Φ w.1 - Φ w.2 - DΦ (w.1 - w.2)) g =
      normBlochDualFreeEquiv g.val
        (blochAtomCurve w.1 - blochAtomCurve w.2 - (w.1 - w.2) • γ') := by
    change normBlochDualFreeEquiv g.val (blochAtomCurve w.1) -
        normBlochDualFreeEquiv g.val (blochAtomCurve w.2) -
        normBlochDualFreeEquiv g.val ((w.1 - w.2) • γ') = _
    rw [← map_sub, ← map_sub]
  rw [hdiff_g]
  calc
    ‖normBlochDualFreeEquiv g.val
        (blochAtomCurve w.1 - blochAtomCurve w.2 - (w.1 - w.2) • γ')‖
        ≤ ‖normBlochDualFreeEquiv g.val‖ *
            ‖blochAtomCurve w.1 - blochAtomCurve w.2 - (w.1 - w.2) • γ'‖ :=
          (normBlochDualFreeEquiv g.val).le_opNorm _
    _ ≤ 1 * (c * ‖w.1 - w.2‖) := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul g.norm_le_one hw (norm_nonneg _) zero_le_one
    _ = c * ‖w.1 - w.2‖ := one_mul _

/-- Canonical formal inclusion `I_{∞, p} : L_∞(μ) →L[ℂ] L_p(μ)` on a probability space. -/
noncomputable def lpTopToLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ ∞ μ →L[ℂ] Lp ℂ p μ :=
  let hφ_mem (φ : Lp ℂ ∞ μ) : MemLp (⇑φ) p μ := (Lp.memLp φ).mono_exponent le_top
  let toLM : Lp ℂ ∞ μ →ₗ[ℂ] Lp ℂ p μ :=
    { toFun := fun φ ↦ (hφ_mem φ).toLp φ
      map_add' := fun φ ψ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (hφ_mem (φ + ψ))).trans (Lp.coeFn_add φ ψ)).trans ?_
        filter_upwards [MemLp.coeFn_toLp (hφ_mem φ), MemLp.coeFn_toLp (hφ_mem ψ),
          Lp.coeFn_add ((hφ_mem φ).toLp φ) ((hφ_mem ψ).toLp ψ)] with ω h1 h2 h3
        rw [h3, Pi.add_apply, Pi.add_apply, h1, h2]
      map_smul' := fun c φ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (hφ_mem (c • φ))).trans (Lp.coeFn_smul c φ)).trans ?_
        filter_upwards [MemLp.coeFn_toLp (hφ_mem φ),
          Lp.coeFn_smul c ((hφ_mem φ).toLp φ)] with ω h1 h2
        rw [RingHom.id_apply, h2, Pi.smul_apply, Pi.smul_apply, h1] }
  toLM.mkContinuous 1 fun φ ↦ by
    change ‖(hφ_mem φ).toLp φ‖ ≤ 1 * ‖φ‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hφ_mem φ))]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := (φ : Ω → ℂ)) (p := p) (q := ∞) le_top (Lp.memLp φ).aestronglyMeasurable
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top φ).ne hle

lemma norm_lpTopToLpCLM_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpTopToLpCLM μ p‖ ≤ 1 := by
  dsimp only [lpTopToLpCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma lpTopToLpCLM_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : Lp ℂ ∞ μ) :
    (⇑(lpTopToLpCLM μ p φ) : Ω → ℂ) =ᵐ[μ] ⇑φ :=
  MemLp.coeFn_toLp ((Lp.memLp φ).mono_exponent le_top)

private noncomputable def evalContinuousToLpTopCLM
    (μ : Measure WeakStarBlochUnitBall) :
    C(WeakStarBlochUnitBall, ℂ) →L[ℂ] Lp ℂ ∞ μ :=
  let toLM : C(WeakStarBlochUnitBall, ℂ) →ₗ[ℂ] Lp ℂ ∞ μ :=
    { toFun := fun φ ↦ (continuous_memLp_top_pm μ φ).toLp φ
      map_add' := fun φ ψ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (continuous_memLp_top_pm μ (φ + ψ))).trans ?_).trans
          (Lp.coeFn_add ((continuous_memLp_top_pm μ φ).toLp φ)
            ((continuous_memLp_top_pm μ ψ).toLp ψ)).symm
        filter_upwards [MemLp.coeFn_toLp (continuous_memLp_top_pm μ φ),
          MemLp.coeFn_toLp (continuous_memLp_top_pm μ ψ)] with g h1 h2
        simp [h1, h2]
      map_smul' := fun c φ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (continuous_memLp_top_pm μ (c • φ))).trans ?_).trans
          (Lp.coeFn_smul c ((continuous_memLp_top_pm μ φ).toLp φ)).symm
        filter_upwards [MemLp.coeFn_toLp (continuous_memLp_top_pm μ φ)] with g h1
        simp [h1] }
  toLM.mkContinuous 1 fun φ ↦ by
    change ‖(continuous_memLp_top_pm μ φ).toLp φ‖ ≤ 1 * ‖φ‖
    rw [one_mul, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (continuous_memLp_top_pm μ φ)),
      eLpNorm_exponent_top φ.continuous.aestronglyMeasurable]
    have hbd : eLpNormEssSup (⇑φ) μ ≤ ENNReal.ofReal ‖φ‖ :=
      eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun g ↦ φ.norm_coe_le_norm g)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg φ))

private lemma norm_lp_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (φ : Lp ℂ p μ) :
    ‖φ‖ ^ p.toReal = ∫ ω, ‖φ ω‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr : 0 < p.toReal := toReal_pos_pm hp
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.memLp φ).aestronglyMeasurable,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable
        (Lp.memLp φ).aestronglyMeasurable.norm)]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]

private lemma sum_norm_lpTopToLpCLM_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {n : ℕ} (φ : Fin n → Lp ℂ ∞ μ) :
    (∑ i : Fin n, ‖lpTopToLpCLM μ p (φ i)‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      ⨆ ψ : closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1,
        (∑ i : Fin n, ‖ψ.1 (φ i)‖ ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  have hr : 0 < p.toReal := toReal_pos_pm hp
  have hr1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hne_ball : Nonempty (closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hbdd : BddAbove (Set.range fun ψ : closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1 ↦
      (∑ i : Fin n, ‖ψ.1 (φ i)‖ ^ p.toReal) ^ (1 / p.toReal)) := by
    refine ⟨(∑ i : Fin n, ‖φ i‖ ^ p.toReal) ^ (1 / p.toReal), ?_⟩
    rintro _ ⟨ψ, rfl⟩
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le)
      (div_nonneg zero_le_one hr.le)
    exact (ψ.1.le_opNorm (φ i)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp ψ.2))
  cases isEmpty_or_nonempty (Fin n)
  · have hzero : (∑ i : Fin n, ‖lpTopToLpCLM μ p (φ i)‖ ^ p.toReal) ^ (1 / p.toReal) = 0 := by
      simp [one_div, Real.zero_rpow (inv_ne_zero hr.ne')]
    rw [hzero]
    exact le_ciSup_of_le hbdd ⟨0, mem_closedBall_self zero_le_one⟩
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
  set S : ℝ := ⨆ ψ : closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1,
    (∑ i : Fin n, ‖ψ.1 (φ i)‖ ^ p.toReal) ^ (1 / p.toReal)
  have hS_nn : 0 ≤ S :=
    le_ciSup_of_le hbdd ⟨0, mem_closedBall_self zero_le_one⟩
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * ((n : ℝ) ^ (1 / p.toReal) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let g_i (i : Fin n) : Ω → ℂ := (Lp.memLp (φ i)).aestronglyMeasurable.mk (φ i)
  have hg_meas (i : Fin n) : StronglyMeasurable (g_i i) :=
    (Lp.memLp (φ i)).aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae (i : Fin n) : ⇑(φ i) =ᵐ[μ] g_i i :=
    (Lp.memLp (φ i)).aestronglyMeasurable.ae_eq_mk
  let M : ℝ := 1 + ∑ i : Fin n, ‖φ i‖
  have hM : 0 < M := by positivity
  have hae_bd_i (i : Fin n) : ∀ᵐ ω ∂μ, ‖g_i i ω‖ ≤ M := by
    have htop : eLpNormEssSup (⇑(φ i)) μ = eLpNorm (⇑(φ i)) ∞ μ :=
      (eLpNorm_exponent_top (Lp.memLp (φ i)).aestronglyMeasurable).symm
    have hne : eLpNorm (⇑(φ i)) ∞ μ ≠ ∞ := (Lp.eLpNorm_lt_top (φ i)).ne
    have hle_norm : ∀ᵐ ω ∂μ, ‖φ i ω‖ ≤ ‖φ i‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := ⇑(φ i)) (μ := μ)] with ω hω
      rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm, ← htop]
      exact hω
    filter_upwards [hg_ae i, hle_norm] with ω h1 h2
    rw [← h1]
    exact h2.trans (by
      calc
        ‖φ i‖ ≤ ∑ j : Fin n, ‖φ j‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        _ ≤ M := by dsimp [M]; linarith)
  have hae_bd : ∀ᵐ ω ∂μ, ∀ i : Fin n, ‖g_i i ω‖ ≤ M := ae_all_iff.mpr hae_bd_i
  let g : Ω → (Fin n → ℂ) := fun ω i ↦ g_i i ω
  have hg_meas_pi : Measurable g :=
    measurable_pi_iff.mpr fun i ↦ (hg_meas i).measurable
  let K : Set (Fin n → ℂ) := Set.pi Set.univ fun _ : Fin n ↦ closedBall (0 : ℂ) M
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 M
  obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover (fun c : K ↦ ball (c : Fin n → ℂ) δ)
    (fun _ ↦ isOpen_ball) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hδ⟩
  let m : ℕ := t.card
  let e : Fin m ≃ t := t.equivFin.symm
  let c (k : Fin m) : Fin n → ℂ := (e k).1.1
  have hcov : K ⊆ ⋃ k : Fin m, ball (c k) δ := by
    intro x hx
    obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy_mem⟩, ?_⟩
    simpa [c] using hy_ball
  let B' (k : ℕ) : Set Ω := if hk : k < m then g ⁻¹' ball (c ⟨k, hk⟩) δ else ∅
  have hB'_meas (k : ℕ) : MeasurableSet (B' k) := by
    by_cases hk : k < m
    · simp only [B', hk, ↓reduceDIte]
      exact measurableSet_ball.preimage hg_meas_pi
    · simp only [B', hk, ↓reduceDIte, MeasurableSet.empty]
  let A' : ℕ → Set Ω := disjointed B'
  have hA'_meas (k : ℕ) : MeasurableSet (A' k) := MeasurableSet.disjointed hB'_meas k
  let A (k : Fin m) : Set Ω := A' k.1
  have hA_meas (k : Fin m) : MeasurableSet (A k) := hA'_meas k.1
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun k₁ k₂ hne ↦
    disjoint_disjointed B' (Fin.val_ne_of_ne hne)
  have hA_sub (k : Fin m) : A k ⊆ g ⁻¹' ball (c k) δ := by
    have h1 : A k ⊆ B' k.1 := disjointed_subset B' k.1
    simpa [B', k.isLt] using h1
  have hA_union : (⋃ k : Fin m, A k) = ⋃ k : ℕ, A' k := by
    ext ω; constructor
    · rintro ⟨_, ⟨k, rfl⟩, hω⟩; exact Set.mem_iUnion.mpr ⟨k.1, hω⟩
    · rintro ⟨_, ⟨k, rfl⟩, hω⟩
      by_cases hk : k < m
      · exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hω⟩
      · have hsub : A' k ⊆ B' k := disjointed_subset B' k
        have hmem := hsub hω
        simp [B', hk] at hmem
  have hB'_union : (⋃ k : ℕ, B' k) = ⋃ k : Fin m, g ⁻¹' ball (c k) δ := by
    ext ω; constructor
    · rintro ⟨_, ⟨k, rfl⟩, hω⟩
      by_cases hk : k < m
      · refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩; simpa [B', hk] using hω
      · simp [B', hk] at hω
    · rintro ⟨_, ⟨k, rfl⟩, hω⟩
      refine Set.mem_iUnion.mpr ⟨k.1, ?_⟩; simpa [B', k.isLt] using hω
  have hae_mem_union : ∀ᵐ ω ∂μ, ω ∈ ⋃ k : Fin m, A k := by
    filter_upwards [hae_bd] with ω hω
    have hgK : g ω ∈ K := fun i _ ↦ mem_closedBall_zero_iff.mpr (hω i)
    rw [hA_union, iUnion_disjointed, hB'_union]
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcov hgK
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hcompl_zero : μ (⋃ k : Fin m, A k)ᶜ = 0 := ae_iff.mp hae_mem_union
  let P : Finset (Fin m) := Finset.univ.filter (fun k ↦ 0 < μ.real (A k))
  let mkPsi (k : Fin m) : StrongDual ℂ (Lp ℂ ∞ μ) :=
    let ψₗ : Lp ℂ ∞ μ →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ ((μ.real (A k))⁻¹ : ℂ) * ∫ ω in A k, f ω ∂μ
        map_add' := fun f₁ f₂ ↦ by
          have hae : ∀ᵐ ω ∂(μ.restrict (A k)), (f₁ + f₂ : Lp ℂ ∞ μ) ω = f₁ ω + f₂ ω :=
            ae_restrict_of_ae (Lp.coeFn_add f₁ f₂)
          rw [integral_congr_ae hae,
            integral_add ((Lp.memLp f₁).integrable le_top).integrableOn
              ((Lp.memLp f₂).integrable le_top).integrableOn, mul_add]
        map_smul' := fun α f ↦ by
          have hae : ∀ᵐ ω ∂(μ.restrict (A k)), (α • f : Lp ℂ ∞ μ) ω = α • f ω :=
            ae_restrict_of_ae (Lp.coeFn_smul α f)
          rw [integral_congr_ae hae, integral_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
          ring }
    ψₗ.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      change ‖((μ.real (A k))⁻¹ : ℂ) * ∫ ω in A k, f ω ∂μ‖ ≤ ‖f‖
      by_cases hAk : μ.real (A k) = 0
      · simp [hAk]
      have hAk_pos : 0 < μ.real (A k) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hAk)
      have htop : eLpNormEssSup (⇑f) μ = eLpNorm (⇑f) ∞ μ :=
        (eLpNorm_exponent_top (Lp.memLp f).aestronglyMeasurable).symm
      have hne : eLpNorm (⇑f) ∞ μ ≠ ∞ := (Lp.eLpNorm_lt_top f).ne
      have hle_norm : ∀ᵐ ω ∂(μ.restrict (A k)), ‖f ω‖ ≤ ‖f‖ := ae_restrict_of_ae <| by
        filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := μ)] with ω hω
        rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm, ← htop]
        exact hω
      have hint_le : ‖∫ ω in A k, f ω ∂μ‖ ≤ μ.real (A k) * ‖f‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae ((Lp.memLp f).integrable le_top).integrableOn.norm
          (integrable_const _) hle_norm).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hAk_pos.le]
      calc
        (μ.real (A k))⁻¹ * ‖∫ ω in A k, f ω ∂μ‖
            ≤ (μ.real (A k))⁻¹ * (μ.real (A k) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hAk_pos.le)
        _ = ‖f‖ := inv_mul_cancel_left₀ hAk_pos.ne' _
  have hmkPsi_mem (k : Fin m) : mkPsi k ∈ closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1 := by
    rw [mem_closedBall_zero_iff]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hg_int (i : Fin n) : Integrable (g_i i) μ :=
    ((Lp.memLp (φ i)).integrable le_top).congr (hg_ae i)
  have hpt_bd (k : Fin m) (hk : k ∈ P) (i : Fin n) {ω : Ω} (hω : ω ∈ A k) :
      ‖g_i i ω‖ ≤ ‖mkPsi k (φ i)‖ + 2 * δ := by
    have hAk_pos : 0 < μ.real (A k) := (Finset.mem_filter.mp hk).2
    have hdist_g : ‖g_i i ω - c k i‖ < δ :=
      (norm_le_pi_norm (g ω - c k) i).trans_lt (mem_ball_iff_norm.mp (hA_sub k hω))
    have hpsi_eq : mkPsi k (φ i) = ((μ.real (A k))⁻¹ : ℂ) * ∫ ω' in A k, g_i i ω' ∂μ := by
      change ((μ.real (A k))⁻¹ : ℂ) * ∫ ω' in A k, φ i ω' ∂μ = _
      rw [integral_congr_ae (ae_restrict_of_ae (hg_ae i))]
    have hc_eq : ((μ.real (A k))⁻¹ : ℂ) * ∫ _ in A k, c k i ∂μ = c k i := by
      rw [setIntegral_const, real_smul, ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hAk_pos.ne', Complex.ofReal_one, one_mul]
    have hint_diff :
        mkPsi k (φ i) - c k i =
          ((μ.real (A k))⁻¹ : ℂ) * ∫ ω' in A k, (g_i i ω' - c k i) ∂μ := by
      conv_lhs => rw [hpsi_eq]; rhs; rw [← hc_eq]
      rw [← mul_sub, ← integral_sub (hg_int i).integrableOn (integrable_const (c k i))]
    have hdiff_ae : ∀ᵐ ω' ∂(μ.restrict (A k)), ‖g_i i ω' - c k i‖ ≤ δ := by
      filter_upwards [ae_restrict_mem (hA_meas k)] with ω' hω'
      exact ((norm_le_pi_norm (g ω' - c k) i).trans_lt (mem_ball_iff_norm.mp (hA_sub k hω'))).le
    have hint_bd : ‖∫ ω' in A k, (g_i i ω' - c k i) ∂μ‖ ≤ μ.real (A k) * δ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae ((hg_int i).integrableOn.sub (integrable_const _)).norm
        (integrable_const _) hdiff_ae).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
    have hdist_psi : ‖mkPsi k (φ i) - c k i‖ ≤ δ := by
      rw [hint_diff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hAk_pos.le]
      calc
        (μ.real (A k))⁻¹ * ‖∫ ω' in A k, (g_i i ω' - c k i) ∂μ‖
            ≤ (μ.real (A k))⁻¹ * (μ.real (A k) * δ) :=
              mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hAk_pos.le)
        _ = δ := inv_mul_cancel_left₀ hAk_pos.ne' _
    calc
      ‖g_i i ω‖
          = ‖(g_i i ω - c k i) + (c k i - mkPsi k (φ i)) + mkPsi k (φ i)‖ := by ring_nf
      _ ≤ ‖g_i i ω - c k i‖ + ‖c k i - mkPsi k (φ i)‖ + ‖mkPsi k (φ i)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ δ + δ + ‖mkPsi k (φ i)‖ := by
            rw [norm_sub_rev (c k i)]
            exact add_le_add (add_le_add hdist_g.le hdist_psi) le_rfl
      _ = ‖mkPsi k (φ i)‖ + 2 * δ := by ring
  have hnorm_split (i : Fin n) :
      ‖lpTopToLpCLM μ p (φ i)‖ ^ p.toReal =
        ∑ k ∈ P, ∫ ω in A k, ‖g_i i ω‖ ^ p.toReal ∂μ := by
    have hae_lp : ⇑(lpTopToLpCLM μ p (φ i)) =ᵐ[μ] g_i i :=
      (MemLp.coeFn_toLp ((Lp.memLp (φ i)).mono_exponent le_top)).trans (hg_ae i)
    rw [norm_lp_rpow_eq_integral μ hp (lpTopToLpCLM μ p (φ i))]
    have hint_f : Integrable (fun ω ↦ ‖g_i i ω‖ ^ p.toReal) μ := by
      refine Integrable.mono' (integrable_const (M ^ p.toReal))
        ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable
          (hg_meas i).norm.aestronglyMeasurable) ?_
      filter_upwards [hae_bd_i i] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hω hr.le
    have hae_rpow : (fun ω ↦ ‖lpTopToLpCLM μ p (φ i) ω‖ ^ p.toReal) =ᵐ[μ]
        (fun ω ↦ ‖g_i i ω‖ ^ p.toReal) := hae_lp.mono fun ω hω ↦ by dsimp; rw [hω]
    rw [integral_congr_ae hae_rpow]
    have hU_eq : (⋃ k : Fin m, A k) = ⋃ k ∈ (Finset.univ : Finset (Fin m)), A k := by simp
    have hU_meas : MeasurableSet (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) :=
      Finset.measurableSet_biUnion _ fun k _ ↦ hA_meas k
    have hcompl : ∫ ω in (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k)ᶜ,
        ‖g_i i ω‖ ^ p.toReal ∂μ = 0 := by
      rw [← hU_eq, Measure.restrict_eq_zero.mpr hcompl_zero, integral_zero_measure]
    rw [← MeasureTheory.integral_add_compl hU_meas hint_f, hcompl, add_zero,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ ↦ hA_meas k)
        (hA_disj.set_pairwise _) (fun k _ ↦ hint_f.integrableOn)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkP ↦ ?_).symm
    have hAk0 : μ.real (A k) = 0 :=
      le_antisymm (le_of_not_gt (by simpa [P] using hkP)) measureReal_nonneg
    have hAk_meas0 : μ (A k) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hAk0
      exact hAk0.resolve_right (measure_ne_top μ _)
    rw [Measure.restrict_eq_zero.mpr hAk_meas0, integral_zero_measure]
  have hk_bd (k : Fin m) (hk : k ∈ P) :
      ∑ i : Fin n, ∫ ω in A k, ‖g_i i ω‖ ^ p.toReal ∂μ ≤
        μ.real (A k) * (S + ε) ^ p.toReal := by
    have hint_i (i : Fin n) :
        ∫ ω in A k, ‖g_i i ω‖ ^ p.toReal ∂μ ≤
          μ.real (A k) * (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal := by
      have hf_on : IntegrableOn (fun ω ↦ ‖g_i i ω‖ ^ p.toReal) (A k) μ := by
        refine Integrable.mono' (integrable_const (M ^ p.toReal))
          ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable
            (hg_meas i).norm.aestronglyMeasurable).restrict ?_
        filter_upwards [ae_restrict_of_ae (hae_bd_i i)] with ω hω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hω hr.le
      have hae_le : ∀ᵐ ω ∂(μ.restrict (A k)),
          ‖g_i i ω‖ ^ p.toReal ≤ (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal := by
        filter_upwards [ae_restrict_mem (hA_meas k)] with ω hω
        exact Real.rpow_le_rpow (norm_nonneg _) (hpt_bd k hk i hω) hr.le
      refine (integral_mono_ae hf_on (integrable_const _) hae_le).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
    have hsum_k :
        (∑ i : Fin n, (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal) ^ (1 / p.toReal) ≤ S + ε := by
      have hmink := Real.Lp_add_le (Finset.univ : Finset (Fin n))
        (fun i ↦ ‖mkPsi k (φ i)‖) (fun _ ↦ 2 * δ) hr1
      have hL : (∑ i : Fin n, |‖mkPsi k (φ i)‖ + 2 * δ| ^ p.toReal) ^ (1 / p.toReal) =
          (∑ i : Fin n, (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal) ^ (1 / p.toReal) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_of_nonneg (by positivity)]
      have hR1 : (∑ i : Fin n, |‖mkPsi k (φ i)‖| ^ p.toReal) ^ (1 / p.toReal) ≤ S := by
        have h1 : ∀ i : Fin n, |‖mkPsi k (φ i)‖| = ‖mkPsi k (φ i)‖ :=
          fun _ ↦ abs_of_nonneg (norm_nonneg _)
        simp_rw [h1]
        exact le_ciSup hbdd ⟨mkPsi k, hmkPsi_mem k⟩
      have hR2 : (∑ _i : Fin n, |2 * δ| ^ p.toReal) ^ (1 / p.toReal) ≤ ε := by
        have h1 : (∑ _i : Fin n, |2 * δ| ^ p.toReal) ^ (1 / p.toReal) =
            (n : ℝ) ^ (1 / p.toReal) * (2 * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            abs_of_nonneg (by positivity),
            Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]
        rw [h1]
        have hdiv : (n : ℝ) ^ (1 / p.toReal) / ((n : ℝ) ^ (1 / p.toReal) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc
          (n : ℝ) ^ (1 / p.toReal) * (2 * δ)
              = ε * ((n : ℝ) ^ (1 / p.toReal) / ((n : ℝ) ^ (1 / p.toReal) + 1)) := by
                dsimp [δ]; field_simp [(by positivity : ((n : ℝ) ^ (1 / p.toReal) + 1) ≠ 0)]
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hdiv hε.le
          _ = ε := mul_one _
      linarith [hL ▸ hmink]
    have hsum_k_rpow : ∑ i : Fin n, (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal ≤ (S + ε) ^ p.toReal := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
        hsum_k hr.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr.ne', Real.rpow_one] at h2
    calc
      ∑ i : Fin n, ∫ ω in A k, ‖g_i i ω‖ ^ p.toReal ∂μ
          ≤ ∑ i : Fin n, μ.real (A k) * (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal :=
            Finset.sum_le_sum fun i _ ↦ hint_i i
      _ = μ.real (A k) * ∑ i : Fin n, (‖mkPsi k (φ i)‖ + 2 * δ) ^ p.toReal :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ μ.real (A k) * (S + ε) ^ p.toReal :=
            mul_le_mul_of_nonneg_left hsum_k_rpow measureReal_nonneg
  have hsum_meas : ∑ k ∈ P, μ.real (A k) ≤ 1 := by
    have hsub : ∑ k ∈ P, μ.real (A k) ≤ ∑ k : Fin m, μ.real (A k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ measureReal_nonneg
    have htot : ∑ k : Fin m, μ (A k) = μ (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) :=
      (MeasureTheory.measure_biUnion_finset (hA_disj.set_pairwise _)
        (fun k _ ↦ hA_meas k)).symm
    have hreal_tot : ∑ k : Fin m, μ.real (A k) =
        μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (A k)), htot]
    have hle1 : μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) ≤ 1 := by simp
    linarith
  have hsum_final : ∑ i : Fin n, ‖lpTopToLpCLM μ p (φ i)‖ ^ p.toReal ≤ (S + ε) ^ p.toReal := by
    simp_rw [hnorm_split]
    rw [Finset.sum_comm]
    calc
      ∑ k ∈ P, ∑ i : Fin n, ∫ ω in A k, ‖g_i i ω‖ ^ p.toReal ∂μ
          ≤ ∑ k ∈ P, μ.real (A k) * (S + ε) ^ p.toReal :=
            Finset.sum_le_sum fun k hk ↦ hk_bd k hk
      _ = (∑ k ∈ P, μ.real (A k)) * (S + ε) ^ p.toReal := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (S + ε) ^ p.toReal :=
            mul_le_mul_of_nonneg_right hsum_meas (Real.rpow_nonneg (by positivity) _)
      _ = (S + ε) ^ p.toReal := one_mul _
  calc
    (∑ i : Fin n, ‖lpTopToLpCLM μ p (φ i)‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((S + ε) ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            hsum_final (div_nonneg zero_le_one hr.le)
    _ = S + ε := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- On any probability space `(Ω, μ)`, postcomposition of any `h : NormBlochSpace (Lp ℂ ∞ μ)`
with `lpTopToLpCLM μ p` is unconditionally $p$-summing Bloch with
`pSummingBlochConst p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ≤ ‖h‖`. -/
theorem isPSummingBloch_postcomp_lpTopToLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : NormBlochSpace (Lp ℂ ∞ μ)) :
    IsPSummingBloch p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ∧
      pSummingBlochConst p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ≤ ‖h‖ := by
  let hp_map : NormBlochSpace (Lp ℂ p μ) := NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h
  by_cases hp : p = ∞
  · subst hp
    refine ⟨isPSummingBloch_top_iff.mpr ⟨hp_map.differentiableOn, hp_map.satisfiesVectorBlochBound⟩,
      ?_⟩
    rw [show (hp_map : ℂ → Lp ℂ ∞ μ) = hp_map.toVectorBlochSpace from rfl,
      pSummingBlochConst_top_eq_blochSeminorm]
    change ‖hp_map‖ ≤ ‖h‖
    exact (NormBlochSpace.norm_postcompCLM_apply_le (lpTopToLpCLM μ ∞) h).trans
      ((mul_le_mul_of_nonneg_right (norm_lpTopToLpCLM_le μ ∞) (norm_nonneg h)).trans_eq
        (one_mul _))
  have hb : IsPSummingBlochBound p hp_map ‖h‖ := by
    refine isPSummingBlochBound_iff.mpr ⟨norm_nonneg h, fun n lam z ↦ ?_⟩
    by_cases hh0 : ‖h‖ = 0
    · have hh_eq : h = 0 := norm_eq_zero.mp hh0
      subst hh_eq
      have hmap0 : (hp_map : ℂ → Lp ℂ p μ) = 0 := by ext w; simp [hp_map]
      rw [hmap0, pSummingLHS_zero_map, hh0, zero_mul]
    have hh_pos : 0 < ‖h‖ := (norm_nonneg h).lt_of_ne' hh0
    rw [pSummingLHS_of_ne_top hp]
    let φ (i : Fin n) : Lp ℂ ∞ μ := lam i • deriv h (z i)
    have hderiv_eq (i : Fin n) :
        ‖lam i‖ * ‖deriv hp_map (z i)‖ = ‖lpTopToLpCLM μ p (φ i)‖ := by
      dsimp only [hp_map, φ]
      rw [NormBlochSpace.deriv_postcompCLM_of_mem (lpTopToLpCLM μ p) h (z i).2,
        map_smul, norm_smul]
    simp_rw [hderiv_eq]
    refine (sum_norm_lpTopToLpCLM_le μ hp φ).trans ?_
    have hne_ball : Nonempty (closedBall (0 : StrongDual ℂ (Lp ℂ ∞ μ)) 1) :=
      ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
    refine ciSup_le fun ψ ↦ ?_
    let gψ : NormBlochSpace ℂ :=
      ((‖h‖⁻¹ : ℝ) : ℂ) • NormBlochSpace.postcompCLM ψ.1 h
    have hgψ_norm : ‖gψ‖ ≤ 1 := by
      dsimp only [gψ]
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      have h1 : ‖NormBlochSpace.postcompCLM ψ.1 h‖ ≤ ‖ψ.1‖ * ‖h‖ :=
        NormBlochSpace.norm_postcompCLM_apply_le ψ.1 h
      have h2 : ‖ψ.1‖ ≤ 1 := mem_closedBall_zero_iff.mp ψ.2
      calc
        ‖h‖⁻¹ * ‖NormBlochSpace.postcompCLM ψ.1 h‖
            ≤ ‖h‖⁻¹ * (1 * ‖h‖) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hh_pos.le))
                (inv_nonneg.mpr hh_pos.le)
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ hh_pos.ne']
    have hterm_eq (i : Fin n) :
        ‖ψ.1 (φ i)‖ = ‖h‖ * (‖lam i‖ * ‖deriv gψ (z i)‖) := by
      dsimp only [φ, gψ]
      rw [NormBlochSpace.deriv_smul_of_mem _ _ (z i).2,
        NormBlochSpace.deriv_postcompCLM_of_mem ψ.1 h (z i).2,
        map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      field_simp [hh_pos.ne']
    have hr_pos : 0 < p.toReal := toReal_pos_pm hp
    have hpsi_eq :
        (∑ i : Fin n, ‖ψ.1 (φ i)‖ ^ p.toReal) ^ (1 / p.toReal) =
          ‖h‖ * pSummingLHS p lam z gψ := by
      rw [pSummingLHS_of_ne_top hp]
      have ht (i : Fin n) :
          ‖ψ.1 (φ i)‖ ^ p.toReal = ‖h‖ ^ p.toReal * (‖lam i‖ * ‖deriv gψ (z i)‖) ^ p.toReal := by
        rw [hterm_eq i, Real.mul_rpow hh_pos.le (by positivity)]
      simp_rw [ht, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg hh_pos.le _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul hh_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    rw [hpsi_eq]
    exact mul_le_mul_of_nonneg_left (pSummingLHS_le_pSummingRHS p lam z hgψ_norm) hh_pos.le
  exact ⟨isPSummingBloch_iff.mpr ⟨hp_map.differentiableOn, ‖h‖, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

/-- Every Bloch mapping on the complex open unit disc into a complex normed space is
`1`-summing Bloch with `pSummingBlochConst 1 f ≤ 16 * Real.sqrt 3 * f.blochSeminorm`. -/
theorem isPSummingBloch_one_of_vectorBlochSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : VectorBlochSpace X) :
    IsPSummingBloch 1 f ∧ pSummingBlochConst 1 f ≤ 16 * Real.sqrt 3 * f.blochSeminorm := by
  have hb : IsPSummingBlochBound 1 f (16 * Real.sqrt 3 * f.blochSeminorm) := by
    refine isPSummingBlochBound_iff.mpr ⟨by have := f.blochSeminorm_nonneg; positivity,
      fun n lam z ↦ ?_⟩
    rw [pSummingLHS_of_ne_top ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hstep1 : ∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖ ≤
        f.blochSeminorm * ∑ i : Fin n, ‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos := one_sub_sq_pos_pm (z i).2
      have hd : ‖deriv f (z i)‖ ≤ f.blochSeminorm / (1 - ‖(z i : ℂ)‖ ^ 2) := by
        rw [le_div_iff₀' hpos]
        exact f.one_sub_sq_mul_norm_deriv_le (z i).2
      calc
        ‖lam i‖ * ‖deriv f (z i)‖
            ≤ ‖lam i‖ * (f.blochSeminorm / (1 - ‖(z i : ℂ)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = f.blochSeminorm * (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) := by ring
    obtain ⟨N, ε, hkhin⟩ :=
      exists_lacunaryRademacherPoly_sum_ge (fun i : Fin n ↦ ‖lam i‖) (fun _ ↦ norm_nonneg _) z
    let gε : NormBlochSpace ℂ :=
      NormBlochSpace.mkOfDifferentiableOn (lacunaryRademacherPoly ε)
        (differentiable_lacunaryRademacherPoly ε).differentiableOn
        (lacunaryRademacherPoly_zero ε)
        (satisfiesVectorBlochBound_iff.mpr
          ⟨1, fun w hw ↦ one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le ε hw⟩)
    have hgε_norm : ‖gε‖ ≤ 1 := (gε.norm_le_iff).mpr fun w hw ↦ by
      dsimp only [gε]
      rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hw]
      exact one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le ε hw
    have hrhs_ge :
        ∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryRademacherPoly ε) (z i)‖ ≤ pSummingRHS 1 lam z := by
      have hle := pSummingLHS_le_pSummingRHS 1 lam z hgε_norm
      rw [pSummingLHS_of_ne_top ENNReal.one_ne_top] at hle
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hle
      have hcongr : (∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryRademacherPoly ε) (z i)‖) =
          ∑ i : Fin n, ‖lam i‖ * ‖deriv gε (z i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [gε]
          rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ (z i).2]
      rwa [hcongr]
    calc
      ∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖
          ≤ f.blochSeminorm * ∑ i : Fin n, ‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2) := hstep1
      _ ≤ f.blochSeminorm * (16 * Real.sqrt 3 *
            ∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryRademacherPoly ε) (z i)‖) :=
          mul_le_mul_of_nonneg_left hkhin f.blochSeminorm_nonneg
      _ ≤ f.blochSeminorm * (16 * Real.sqrt 3 * pSummingRHS 1 lam z) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrhs_ge (by positivity)) f.blochSeminorm_nonneg
      _ = 16 * Real.sqrt 3 * f.blochSeminorm * pSummingRHS 1 lam z := by ring
  exact ⟨isPSummingBloch_iff.mpr ⟨f.differentiableOn, _, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

/-- Every normalized Bloch mapping on the complex open unit disc into a complex normed space is
$p$-summing Bloch for every `1 ≤ p ≤ ∞` with `pSummingBlochConst p f ≤ 16 * Real.sqrt 3 * ‖f‖`.
-/
theorem isPSummingBloch_of_normBlochSpace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : NormBlochSpace X) :
    IsPSummingBloch p f ∧ pSummingBlochConst p f ≤ 16 * Real.sqrt 3 * ‖f‖ := by
  obtain ⟨h1, hc1⟩ := isPSummingBloch_one_of_vectorBlochSpace f.toVectorBlochSpace
  obtain ⟨hp, hcp⟩ := isPSummingBloch_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) h1
  rw [NormBlochSpace.norm_eq_blochSeminorm]
  exact ⟨hp, hcp.trans hc1⟩

/-- **Lemma 1.5 (`\label{main lemma}`, corrected)**: For any probability measure `μ` on
`WeakStarBlochUnitBall`, there exists `h : NormBlochSpace (Lp ℂ ∞ μ)` such that:
1. `deriv h z = (continuous_memLp_top_pm μ (evalContinuousMap hz)).toLp (evalContinuousMap hz)`
   for all `z ∈ ball (0 : ℂ) 1`;
2. `‖h‖ ≤ 1`, and `‖h‖ = 1` whenever `[μ.IsOpenPosMeasure]`;
3. `h` is $p$-summing Bloch with `pSummingBlochConst p h ≤ 16 * Real.sqrt 3` for every
   `1 ≤ p ≤ ∞`;
4. for every `1 ≤ p < ∞`, `NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h` is $p$-summing Bloch
   with `pSummingBlochConst p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ≤ 1`. -/
theorem exists_bloch_primitive_Lp_top (μ : Measure WeakStarBlochUnitBall)
    [IsProbabilityMeasure μ] :
    ∃ h : NormBlochSpace (Lp ℂ ∞ μ),
      (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
        deriv h z =
          (continuous_memLp_top_pm μ (evalContinuousMap hz)).toLp (evalContinuousMap hz)) ∧
      ‖h‖ ≤ 1 ∧
      ([μ.IsOpenPosMeasure] → ‖h‖ = 1) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsPSummingBloch p h ∧ pSummingBlochConst p h ≤ 16 * Real.sqrt 3) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
        IsPSummingBloch p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ∧
          pSummingBlochConst p (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) ≤ 1) := by
  let J := evalContinuousToLpTopCLM μ
  have hJ_norm : ‖J‖ ≤ 1 := by
    dsimp only [J, evalContinuousToLpTopCLM]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  let h : NormBlochSpace (Lp ℂ ∞ μ) :=
    NormBlochSpace.ofBoundedDeriv (J ∘ evalCurve)
      (J.differentiable.comp_differentiableOn differentiableOn_evalCurve) zero_le_one
      fun z hz ↦ by
        have hpos := one_sub_sq_pos_pm hz
        change (1 - ‖z‖ ^ 2) * ‖J (evalCurve z)‖ ≤ 1
        rw [evalCurve_of_mem hz]
        have hJ : ‖J (evalContinuousMap hz)‖ ≤ (1 - ‖z‖ ^ 2)⁻¹ :=
          (J.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left (norm_evalContinuousMap_le hz) (norm_nonneg J)).trans
              (mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hJ_norm))
        exact (mul_le_mul_of_nonneg_left hJ hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')
  have hderiv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      deriv h z =
        (continuous_memLp_top_pm μ (evalContinuousMap hz)).toLp (evalContinuousMap hz) := by
    rw [NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ hz]
    change J (evalCurve z) = _
    rw [evalCurve_of_mem hz]; rfl
  have hh_le_one : ‖h‖ ≤ 1 := NormBlochSpace.norm_ofBoundedDeriv_le _ _ zero_le_one _
  refine ⟨h, hderiv, hh_le_one, @fun _ ↦ le_antisymm hh_le_one ?_,
    fun p _ ↦ ⟨(isPSummingBloch_of_normBlochSpace p h).1,
      (isPSummingBloch_of_normBlochSpace p h).2.trans
        (mul_le_of_le_one_right (by positivity) hh_le_one)⟩,
    fun p _ _ ↦ ⟨(isPSummingBloch_postcomp_lpTopToLpCLM μ p h).1,
      (isPSummingBloch_postcomp_lpTopToLpCLM μ p h).2.trans hh_le_one⟩⟩
  by_contra! hlt
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let g0 : WeakStarBlochUnitBall := ⟨blochTestFun hz0, (norm_blochTestFun hz0).le⟩
  have hg0_val : ‖evalContinuousMap hz0 g0‖ = 1 := by
    rw [evalContinuousMap_apply]
    change ‖deriv (blochTestFun hz0) 0‖ = 1
    rw [deriv_blochTestFun_self hz0]; simp
  let U : Set WeakStarBlochUnitBall := {g | ‖h‖ < ‖evalContinuousMap hz0 g‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (evalContinuousMap hz0).continuous.norm
  have hU_ne : U.Nonempty := ⟨g0, by change ‖h‖ < ‖evalContinuousMap hz0 g0‖; linarith⟩
  have hμU_ne : μ U ≠ 0 := hU_open.measure_ne_zero μ hU_ne
  have hd0_le : ‖deriv h 0‖ ≤ ‖h‖ := by
    simpa using h.one_sub_sq_mul_norm_deriv_le_norm hz0
  have hae_le : ∀ᵐ g ∂μ, ‖evalContinuousMap hz0 g‖ ≤ ‖h‖ := by
    have hae1 : ⇑(deriv h 0) =ᵐ[μ] ⇑(evalContinuousMap hz0) := by
      rw [hderiv hz0]; exact MemLp.coeFn_toLp _
    have hae2 : ∀ᵐ g ∂μ, ‖deriv h 0 g‖ ≤ ‖deriv h 0‖ := by
      have htop : eLpNormEssSup (⇑(deriv h 0)) μ = eLpNorm (⇑(deriv h 0)) ∞ μ :=
        (eLpNorm_exponent_top (Lp.memLp (deriv h 0)).aestronglyMeasurable).symm
      have hne : eLpNorm (⇑(deriv h 0)) ∞ μ ≠ ∞ := (Lp.eLpNorm_lt_top (deriv h 0)).ne
      filter_upwards [ae_le_eLpNormEssSup (f := ⇑(deriv h 0)) (μ := μ)] with g hg
      rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm, ← htop]
      exact hg
    filter_upwards [hae1, hae2] with g h1 h2
    rw [← h1]
    exact h2.trans hd0_le
  have hμU_zero : μ U = 0 := by
    rw [ae_iff] at hae_le
    exact measure_mono_null (fun g hg ↦ not_le.mpr hg) hae_le
  exact hμU_ne hμU_zero

/-- **Counterexample to Lemma 1.5**: For the point-mass regular Borel
probability measure `μ` supported at `WeakStarBlochUnitBall.zero`, any
`h : NormBlochSpace (Lp ℂ ∞ μ)` with `h' = j_∞ ∘ ι_𝔻` satisfies `h = 0`, hence both
`‖h‖ = 0 ≠ 1` and `pSummingBlochConst p h = 0 ≠ 1` for every `1 ≤ p ≤ ∞`. -/
theorem not_forall_pSummingBlochConst_bloch_primitive_Lp_top :
    ¬ ∀ (μ : Measure WeakStarBlochUnitBall) [IsProbabilityMeasure μ], μ.Regular →
      ∃ h : NormBlochSpace (Lp ℂ ∞ μ),
        (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
          deriv h z =
            (continuous_memLp_top_pm μ (evalContinuousMap hz)).toLp (evalContinuousMap hz)) ∧
        (‖h‖ = 1 ∨ ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), pSummingBlochConst p h = 1) := by
  intro hall
  let Λ₀ : (WeakStarBlochUnitBall →C_c ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ WeakStarBlochUnitBall.zero
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      monotone' := fun _ _ h ↦ h WeakStarBlochUnitBall.zero }
  let μ : Measure WeakStarBlochUnitBall := RealRMK.rieszMeasure Λ₀
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    let oneC : WeakStarBlochUnitBall →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
    have hint1 : ∫ g : WeakStarBlochUnitBall, oneC g ∂μ = 1 :=
      RealRMK.integral_rieszMeasure Λ₀ oneC
    have hmeas_one : ∫ g : WeakStarBlochUnitBall, oneC g ∂μ = μ.real Set.univ := by simp [oneC]
    rw [hmeas_one, measureReal_def] at hint1
    exact (ENNReal.toReal_eq_one_iff _).mp hint1
  obtain ⟨h, hderiv, hh_disj⟩ := hall μ inferInstance
  have hderiv_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv h z = 0 := by
    let φz : WeakStarBlochUnitBall →C_c ℝ :=
      ⟨⟨fun g ↦ ‖evalContinuousMap hz g‖, (evalContinuousMap hz).continuous.norm⟩,
        HasCompactSupport.of_compactSpace _⟩
    have hint0 : ∫ g : WeakStarBlochUnitBall, φz g ∂μ = 0 := by
      rw [RealRMK.integral_rieszMeasure Λ₀ φz]
      change ‖evalContinuousMap hz WeakStarBlochUnitBall.zero‖ = 0
      simp [evalContinuousMap_apply, WeakStarBlochUnitBall.zero_val]
    have hae0 : ∀ᵐ g ∂μ, ‖evalContinuousMap hz g‖ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (f := fun g : WeakStarBlochUnitBall ↦ ‖evalContinuousMap hz g‖)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((continuous_memLp_top_pm μ (evalContinuousMap hz)).norm.integrable le_top)).mp hint0
    rw [hderiv hz]
    ext1
    refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [hae0, Lp.coeFn_zero ℂ ∞ μ] with g hg0 h0
    rw [h0, Pi.zero_apply]
    exact norm_eq_zero.mp hg0
  have hh_zero : h = 0 :=
    NormBlochSpace.ext_of_deriv_eq fun z hz ↦ by simp [hderiv_zero hz]
  rcases hh_disj with hh_norm | ⟨p, _, hh_ps⟩
  · rw [hh_zero, norm_zero] at hh_norm
    exact zero_ne_one hh_norm
  · have hps0 : pSummingBlochConst p (h : ℂ → Lp ℂ ∞ μ) = 0 := by
      have heq : EqOn (h : ℂ → Lp ℂ ∞ μ) (0 : ℂ → Lp ℂ ∞ μ) (ball (0 : ℂ) 1) :=
        fun w _ ↦ by simp [hh_zero]
      rw [pSummingBlochConst_congr heq]
      exact le_antisymm
        (pSummingBlochConst_le_of_bound
          (isPSummingBlochBound_iff.mpr ⟨le_rfl, fun _ _ _ ↦ by simp⟩))
        (pSummingBlochConst_nonneg _ _)
    exact zero_ne_one (hps0 ▸ hh_ps)

end CanonicalPrimitive

/-! ### 2. Pietsch Factorization (`Theorem 1.6`) -/

section PietschFactorization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A mapping `f : NormBlochSpace X` admits a **Pietsch factorization** at exponent `p` if there
exist a regular Borel probability measure `μ` on `WeakStarBlochUnitBall`, a continuous linear
operator `T : Lp ℂ p μ →L[ℂ] lp (fun _ : closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞`, and a
normalized Bloch map `h : NormBlochSpace (Lp ℂ ∞ μ)` such that
`iotaDualBall X (deriv f z) = T (lpTopToLpCLM μ p (deriv h z))` for all `z ∈ ball (0 : ℂ) 1`. -/
def IsPietschBlochFactorizable (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : NormBlochSpace X) : Prop :=
  ∃ (μ : Measure WeakStarBlochUnitBall) (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
    (T : Lp ℂ p μ →L[ℂ] lp (fun _ : closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞)
    (h : NormBlochSpace (Lp ℂ ∞ μ)),
    ∀ z ∈ ball (0 : ℂ) 1,
      iotaDualBall X (deriv f z) = T (lpTopToLpCLM μ p (deriv h z))

@[simp, grind =]
lemma isPietschBlochFactorizable_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : NormBlochSpace X) :
    IsPietschBlochFactorizable p f ↔
      ∃ (μ : Measure WeakStarBlochUnitBall) (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
        (T : Lp ℂ p μ →L[ℂ] lp (fun _ : closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞)
        (h : NormBlochSpace (Lp ℂ ∞ μ)),
        ∀ z ∈ ball (0 : ℂ) 1,
          iotaDualBall X (deriv f z) = T (lpTopToLpCLM μ p (deriv h z)) := by
  unfold IsPietschBlochFactorizable
  rfl

/-- **Theorem 1.6 (`\label{Pietsch2}`, `(ii) => (i)`)**: Every `f : NormBlochSpace X` admitting a
Pietsch factorization through `(μ, T, h)` at `1 ≤ p ≤ ∞` is $p$-summing Bloch with
`pSummingBlochConst p f ≤ ‖T‖ * ‖h‖`. -/
theorem isPSummingBloch_of_pietschFactorization {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : NormBlochSpace X} {μ : Measure WeakStarBlochUnitBall} [IsProbabilityMeasure μ]
    (T : Lp ℂ p μ →L[ℂ] lp (fun _ : closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞)
    (h : NormBlochSpace (Lp ℂ ∞ μ))
    (hfac : ∀ z ∈ ball (0 : ℂ) 1,
      iotaDualBall X (deriv f z) = T (lpTopToLpCLM μ p (deriv h z))) :
    IsPSummingBloch p f ∧ pSummingBlochConst p f ≤ ‖T‖ * ‖h‖ := by
  obtain ⟨hprim, hprim_le⟩ := isPSummingBloch_postcomp_lpTopToLpCLM μ p h
  let g : VectorBlochSpace (lp (fun _ : closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞) :=
    VectorBlochSpace.postcompCLM T
      (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h).toVectorBlochSpace
  have hg := isPSummingBloch_postcompCLM T hprim
  have heq_on : EqOn (VectorBlochSpace.postcompCLM (iotaDualBall X).toContinuousLinearMap
      f.toVectorBlochSpace) g (ball (0 : ℂ) 1) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
      (VectorBlochSpace.postcompCLM (iotaDualBall X).toContinuousLinearMap
        f.toVectorBlochSpace).differentiableOn
      g.differentiableOn (fun z hz ↦ ?_) (mem_ball_self zero_lt_one) ?_
    · rw [VectorBlochSpace.deriv_postcompCLM_of_mem _ _ hz,
        VectorBlochSpace.deriv_postcompCLM_of_mem _ _ hz,
        LinearIsometry.coe_toContinuousLinearMap]
      change iotaDualBall X (deriv f z) =
        T (deriv (NormBlochSpace.postcompCLM (lpTopToLpCLM μ p) h) z)
      rw [NormBlochSpace.deriv_postcompCLM_of_mem _ _ hz]
      exact hfac z hz
    · change iotaDualBall X (f 0) = T (lpTopToLpCLM μ p (h 0))
      simp
  have hιf : IsPSummingBloch p
      (VectorBlochSpace.postcompCLM (iotaDualBall X).toContinuousLinearMap f.toVectorBlochSpace) :=
    hg.1.congr heq_on.symm
  obtain ⟨hfps, hconst⟩ := isPSummingBloch_of_linearIsometry_comp (iotaDualBall X) hιf
  refine ⟨hfps, ?_⟩
  change pSummingBlochConst p f.toVectorBlochSpace ≤ _
  rw [hconst, pSummingBlochConst_congr heq_on]
  exact hg.2.trans (mul_le_mul_of_nonneg_left hprim_le (norm_nonneg T))

/-- **Theorem 1.6 (`\label{Pietsch2}`, `(ii) => (i)`)**, bundled predicate form: every
Pietsch-factorizable normalized Bloch mapping is $p$-summing Bloch. -/
theorem isPSummingBloch_of_isPietschBlochFactorizable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : NormBlochSpace X} (hfac : IsPietschBlochFactorizable p f) :
    IsPSummingBloch p f := by
  obtain ⟨μ, hprob, _, T, h, hcomm⟩ := (isPietschBlochFactorizable_iff p f).mp hfac
  exact (isPSummingBloch_of_pietschFactorization T h hcomm).1

private lemma isCompact_closure_toWeakSpace_closedBall_lpTwo {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ℝ) :
    IsCompact (closure (toWeakSpace ℂ (Lp ℂ 2 μ) '' closedBall (0 : Lp ℂ 2 μ) R)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ)
      (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    isBounded_closedBall

private lemma isCompact_closure_weak_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {s : Set E} {t : Set F}
    (hs : IsCompact (closure (toWeakSpace ℂ E '' s))) (hst : t ⊆ T '' s) :
    IsCompact (closure (toWeakSpace ℂ F '' t)) := by
  have hcomp : IsCompact (WeakSpace.map T '' closure (toWeakSpace ℂ E '' s)) :=
    hs.image (WeakSpace.map T).continuous
  refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  rcases hst hx with ⟨v, hv, rfl⟩
  exact ⟨toWeakSpace ℂ E v, subset_closure ⟨v, hv, rfl⟩, WeakSpace.map_apply T v⟩

/-- **Counterexample to Theorem 1.6 `(i) => (ii)`**: For `p = 2` and `X = ℓ_1(ℕ)`, there exists
`f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1)` (namely `lacunaryLpMap 1`) that is `2`-summing Bloch
yet admits no Pietsch factorization through `L_2(μ)`. -/
theorem not_pietschFactorization_of_pSumming :
    ∃ f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1),
      IsPSummingBloch 2 f ∧ ¬ IsPietschBlochFactorizable 2 f := by
  have hps1 := (isPSummingBloch_one_lacunaryLpMap 1).1
  have hps2 : IsPSummingBloch 2 (lacunaryLpMap 1) :=
    (isPSummingBloch_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hps1).1
  let f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1) :=
    ⟨⟨lacunaryLpMap 1, differentiableOn_lacunaryLpMap 1,
      fun _ hz ↦ lacunaryLpMap_of_notMem 1 hz, hps2.satisfiesVectorBlochBound⟩,
      lacunaryLpMap_zero 1⟩
  refine ⟨f, hps2, fun hfac_ex ↦ ?_⟩
  obtain ⟨μ, hprob, _, T, h, hfac⟩ := (isPietschBlochFactorizable_iff 2 f).mp hfac_ex
  have hsub_range :
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) '' lacunaryBlochRange 1 ⊆
        T '' closedBall (0 : Lp ℂ 2 μ) ‖h‖ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_lacunaryBlochRange_iff 1).mp hy
    let c : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
    let v : Lp ℂ 2 μ := lpTopToLpCLM μ 2 (c • deriv h z)
    have hv_mem : v ∈ closedBall (0 : Lp ℂ 2 μ) ‖h‖ := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖v‖ ≤ ‖lpTopToLpCLM μ 2‖ * ‖c • deriv h z‖ := (lpTopToLpCLM μ 2).le_opNorm _
        _ ≤ 1 * ‖c • deriv h z‖ :=
            mul_le_mul_of_nonneg_right (norm_lpTopToLpCLM_le μ 2) (norm_nonneg _)
        _ = (1 - ‖z‖ ^ 2) * ‖deriv h z‖ := by
            rw [one_mul, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (one_sub_sq_pos_pm hz).le]
        _ ≤ ‖h‖ := h.one_sub_sq_mul_norm_deriv_le_norm hz
    refine ⟨v, hv_mem, ?_⟩
    change T (lpTopToLpCLM μ 2 (c • deriv h z)) =
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) (c • deriv f z)
    rw [map_smul, map_smul, map_smul, hfac z hz]
  have hcomp_Y :
      IsCompact (closure (toWeakSpace ℂ _ ''
        (iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) '' lacunaryBlochRange 1))) :=
    isCompact_closure_weak_image T
      (isCompact_closure_toWeakSpace_closedBall_lpTwo μ ‖h‖) hsub_range
  exact not_isCompact_closure_weak_lacunaryBlochRange_one
    (isCompact_closure_toWeakSpace_of_linearIsometry
      (iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)) hcomp_Y)

end PietschFactorization

end Papers.arxiv_2308_03491
