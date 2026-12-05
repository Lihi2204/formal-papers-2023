module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.WeightedKRR
public import Papers.arxiv_2306_11704.Embeddings
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# RKHS Sup-Norm Bounds, `L²` Factorizations, Empirical Baker Bound, and Approximation Rates

Formalization of Section 5.2 (`Chapter1.tex` L508--587), Corollary 1 (`L708--717`, `L969--976`),
and CFC rates for Corollary 2 (`L721--730`, `L979--982`) of `arXiv:2306.11704v1` under standard
Lean axioms (`integrable_kerFun_of_diag_le`, `rkhs_abs_apply_le_of_diag_le`, `rkhsToL2`,
`condExpToL2`, `stochasticError_decomposition_le`, `norm_empCovOpTX_comp_resolvent_le`,
`tendsto_covOp_resolvent_approxError_zero`, `norm_tikhonovOp_rpow_le`,
`norm_approxError_rpow_le`, and `corollary2_rate_balance`).
-/

namespace Papers.arxiv_2306_11704
public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators

/-! ### Section 5.2: RKHS Sup-Norm and Kernel Integrability Bounds -/

section RKHSSupNormBounds
variable {𝒳 : Type*} (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]

/-- Pointwise RKHS evaluation bound `|f x| ≤ √(k(x, x)) * ‖f‖` (`Chapter1.tex` L519). -/
theorem rkhs_norm_apply_le_sqrt_kernel (f : G) (x : 𝒳) :
    |f x| ≤ Real.sqrt (RKHS.kernel G x x 1) * ‖f‖ := by
  rw [show f x = ⟪RKHS.kerFun G x 1, f⟫_ℝ from by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one], ← norm_kerFun_one G x]
  exact abs_real_inner_le_norm (RKHS.kerFun G x 1) f

/-- Sharp repaired RKHS sup-norm bound (`Chapter1.tex` L523, Erratum 5): `|f x| ≤ √Ck * ‖f‖`. -/
theorem rkhs_abs_apply_le_of_diag_le {Ck : ℝ} (hCk : ∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck)
    (f : G) (x : 𝒳) : |f x| ≤ Real.sqrt Ck * ‖f‖ :=
  (rkhs_norm_apply_le_sqrt_kernel G f x).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hCk x)) (norm_nonneg f))

/-- Cross-kernel Cauchy--Schwarz bound `|k(x, x')| ≤ √(k(x, x)) * √(k(x', x'))` (`L527`). -/
theorem rkhs_abs_kernel_le (x x' : 𝒳) : |RKHS.kernel G x x' 1| ≤
    Real.sqrt (RKHS.kernel G x x 1) * Real.sqrt (RKHS.kernel G x' x' 1) := by
  rw [← inner_kerFun_one G x x', ← norm_kerFun_one G x, ← norm_kerFun_one G x']
  exact abs_real_inner_le_norm (RKHS.kerFun G x 1) (RKHS.kerFun G x' 1)

/-- Bochner integrability of `x ↦ k(·, x)` under `k(x, x) ≤ Ck` (`L529`). -/
theorem integrable_kerFun_of_diag_le [MeasurableSpace 𝒳] (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (hG : AEStronglyMeasurable (fun x ↦ RKHS.kerFun G x 1) μ) {Ck : ℝ}
    (hCk : ∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) : Integrable (fun x ↦ RKHS.kerFun G x 1) μ :=
  Integrable.of_bound hG (Real.sqrt Ck) (.of_forall fun x ↦ by
    rw [norm_kerFun_one G x]; exact Real.sqrt_le_sqrt (hCk x))

/-- Joint kernel integrability `(x, x') ↦ k(x, x')` under `k(x, x) ≤ Ck` (`L529`). -/
theorem rkhs_kernel_integrable_of_diag_le [MeasurableSpace 𝒳] (μ : Measure (𝒳 × 𝒳))
    [IsFiniteMeasure μ] (hG : AEStronglyMeasurable (fun p : 𝒳 × 𝒳 ↦ RKHS.kernel G p.1 p.2 1) μ)
    {Ck : ℝ} (hCk : ∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) :
    Integrable (fun p : 𝒳 × 𝒳 ↦ RKHS.kernel G p.1 p.2 1) μ :=
  Integrable.of_bound hG (max Ck 0) (.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]; refine (rkhs_abs_kernel_le G p.1 p.2).trans ((mul_le_mul
      (Real.sqrt_le_sqrt ((hCk p.1).trans (le_max_left _ 0)))
      (Real.sqrt_le_sqrt ((hCk p.2).trans (le_max_left _ 0)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (le_max_right _ 0))))
end RKHSSupNormBounds

/-! ### Canonical `L²` Embedding, Conditional Operator, and Factorizations -/

section L2Factorizations
section InnerL2Helper
variable {𝒳 E : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : 𝒳 → E)
  (hΦ : AEStronglyMeasurable Φ μ) {C : ℝ} (hC : (∀ x : 𝒳, ‖Φ x‖ ≤ Real.sqrt C) ∧ 0 ≤ C)
include hΦ C hC

private lemma memLp_inner_of_bound (v : E) : MemLp (fun x ↦ ⟪v, Φ x⟫_ℝ) 2 μ :=
  MemLp.of_bound ((innerSL ℝ v).continuous.comp_aestronglyMeasurable hΦ) (Real.sqrt C * ‖v‖)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm v (Φ x)).trans
        ((mul_le_mul_of_nonneg_left (hC.1 x) (norm_nonneg v)).trans_eq (mul_comm _ _)))

private lemma norm_toLp_inner_le (v : E) :
    ‖(memLp_inner_of_bound μ Φ hΦ hC v).toLp (fun x ↦ ⟪v, Φ x⟫_ℝ)‖ ≤
      Real.sqrt (μ.real Set.univ) * Real.sqrt C * ‖v‖ := by
  set U := (memLp_inner_of_bound μ Φ hΦ hC v).toLp (fun x ↦ ⟪v, Φ x⟫_ℝ)
  have hpt : (fun x ↦ ⟪U x, U x⟫_ℝ) =ᵐ[μ] fun x ↦ ⟪v, Φ x⟫_ℝ ^ 2 := by
    filter_upwards [(memLp_inner_of_bound μ Φ hΦ hC v).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hsq : ‖U‖ ^ 2 ≤ (Real.sqrt (μ.real Set.univ) * Real.sqrt C * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hpt]
    refine (integral_mono ((L2.integrable_inner U U).congr hpt)
      (integrable_const ((Real.sqrt C * ‖v‖) ^ 2)) fun x ↦ by
        rw [← sq_abs ⟪v, Φ x⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm v (Φ x)).trans
            ((mul_le_mul_of_nonneg_left (hC.1 x) (norm_nonneg v)).trans_eq (mul_comm _ _)))
          2).trans_eq ?_
    rw [integral_const, smul_eq_mul]; simp only [mul_pow,
      Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := Set.univ)), Real.sq_sqrt hC.2]; ring
  nlinarith [norm_nonneg U, show 0 ≤ Real.sqrt (μ.real Set.univ) * Real.sqrt C * ‖v‖ by positivity]

private noncomputable def innerL2CLM : E →L[ℝ] Lp ℝ 2 μ :=
  let L : ∀ v : E, Lp ℝ 2 μ := fun v ↦ (memLp_inner_of_bound μ Φ hΦ hC v).toLp (fun x ↦ ⟪v, Φ x⟫_ℝ)
  LinearMap.mkContinuous
    { toFun := L
      map_add' := fun v₁ v₂ ↦ Lp.ext (by
        filter_upwards [(memLp_inner_of_bound μ Φ hΦ hC (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add (L v₁) (L v₂), (memLp_inner_of_bound μ Φ hΦ hC v₁).coeFn_toLp,
          (memLp_inner_of_bound μ Φ hΦ hC v₂).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, inner_add_left])
      map_smul' := fun c v ↦ Lp.ext (by
        filter_upwards [(memLp_inner_of_bound μ Φ hΦ hC (c • v)).coeFn_toLp,
          Lp.coeFn_smul c (L v), (memLp_inner_of_bound μ Φ hΦ hC v).coeFn_toLp] with x h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, real_inner_smul_left, smul_eq_mul]) }
    (Real.sqrt (μ.real Set.univ) * Real.sqrt C) (norm_toLp_inner_le μ Φ hΦ hC)

private lemma innerL2CLM_adjoint_rnDeriv [CompleteSpace E] {μX1 : Measure 𝒳}
    [IsFiniteMeasure μX1] (hac : μX1 ≪ μ)
    (hg_mem : MemLp (fun x ↦ (μX1.rnDeriv μ x).toReal) 2 μ) :
    (innerL2CLM μ Φ hΦ hC).adjoint (hg_mem.toLp _) = ∫ x, Φ x ∂μX1 := by
  have hint : Integrable Φ μX1 :=
    Integrable.of_bound (hΦ.mono_ac hac) (Real.sqrt C) (.of_forall hC.1)
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← integral_inner hint v]
  have hL : ∀ w, (innerL2CLM μ Φ hΦ hC w : 𝒳 → ℝ) =ᵐ[μ] fun x ↦ ⟪w, Φ x⟫_ℝ := fun w ↦
    (memLp_inner_of_bound μ Φ hΦ hC w).coeFn_toLp
  have hpt : (fun x ↦ ⟪(innerL2CLM μ Φ hΦ hC v) x, (hg_mem.toLp _) x⟫_ℝ) =ᵐ[μ]
      fun x ↦ (μX1.rnDeriv μ x).toReal • ⟪v, Φ x⟫_ℝ := by
    filter_upwards [hL v, hg_mem.coeFn_toLp] with x hv hg
    rw [hv, hg, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [integral_congr_ae hpt, ← integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv μX1 μ) (Measure.rnDeriv_lt_top μX1 μ),
    Measure.withDensity_rnDeriv_eq μX1 μ hac]
end InnerL2Helper

section RKHSToL2
variable {𝒳 : Type*} (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]

private lemma rkhs_inner_kerFun_one (f : G) (x : 𝒳) : ⟪f, RKHS.kerFun G x 1⟫_ℝ = f x := by
  rw [real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

private lemma kerFun_norm_le_sqrt {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck) :
    (∀ x : 𝒳, ‖RKHS.kerFun G x 1‖ ≤ Real.sqrt Ck) ∧ 0 ≤ Ck :=
  ⟨fun x ↦ by rw [norm_kerFun_one G x]; exact Real.sqrt_le_sqrt (hCk.1 x), hCk.2⟩

section
variable [MeasurableSpace 𝒳] (μX0 : Measure 𝒳) [IsFiniteMeasure μX0]
  (hG : AEStronglyMeasurable (fun x ↦ RKHS.kerFun G x 1) μX0)
  {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
include hG Ck hCk

/-- Every `f : G` belongs to `L²(μX0)` under measurable feature map and `k(x, x) ≤ Ck`. -/
theorem memLp_rkhsFun (f : G) : MemLp (fun x ↦ f x) 2 μX0 := by
  rw [show (fun x ↦ f x) = fun x ↦ ⟪f, RKHS.kerFun G x 1⟫_ℝ from
    funext fun x ↦ (rkhs_inner_kerFun_one G f x).symm]
  exact memLp_inner_of_bound μX0 (fun x ↦ RKHS.kerFun G x 1) hG (kerFun_norm_le_sqrt G hCk) f

/-- Canonical bounded inclusion `S : G →L[ℝ] Lp ℝ 2 μX0` mapping `f ↦ (x ↦ f x)`. -/
noncomputable def rkhsToL2 : G →L[ℝ] Lp ℝ 2 μX0 :=
  innerL2CLM μX0 (fun x ↦ RKHS.kerFun G x 1) hG (kerFun_norm_le_sqrt G hCk)

/-- Definitional formula for `rkhsToL2`. -/
theorem rkhsToL2_def (f : G) :
    rkhsToL2 G μX0 hG hCk f = (memLp_rkhsFun G μX0 hG hCk f).toLp (fun x ↦ f x) := by
  have hL : (rkhsToL2 G μX0 hG hCk f : 𝒳 → ℝ) =ᵐ[μX0] fun x ↦ ⟪f, RKHS.kerFun G x 1⟫_ℝ :=
    MemLp.coeFn_toLp (memLp_inner_of_bound μX0 _ hG (kerFun_norm_le_sqrt G hCk) f)
  refine Lp.ext ?_; filter_upwards [hL, (memLp_rkhsFun G μX0 hG hCk f).coeFn_toLp] with x h1 h2
  rw [h1, h2, rkhs_inner_kerFun_one G f x]

/-- Pointwise evaluation simp lemma for `rkhsToL2`. -/
@[simp] theorem rkhsToL2_apply (f : G) :
    rkhsToL2 G μX0 hG hCk f = (memLp_rkhsFun G μX0 hG hCk f).toLp (fun x ↦ f x) :=
  rkhsToL2_def G μX0 hG hCk f

/-- Almost-everywhere evaluation of `rkhsToL2 G μX0 hG hCk f` agrees with `f`. -/
theorem rkhsToL2_ae_eq (f : G) : (rkhsToL2 G μX0 hG hCk f : 𝒳 → ℝ) =ᵐ[μX0] fun x ↦ f x := by
  rw [rkhsToL2_def]; exact MemLp.coeFn_toLp (memLp_rkhsFun G μX0 hG hCk f)

/-- Operator norm bound `‖rkhsToL2 ...‖ ≤ √(μX0.real univ) * √Ck`. -/
theorem norm_rkhsToL2_le :
    ‖rkhsToL2 G μX0 hG hCk‖ ≤ Real.sqrt (μX0.real Set.univ) * Real.sqrt Ck := by
  rw [rkhsToL2, innerL2CLM]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise `L²`-norm bound `‖rkhsToL2 ... f‖ ≤ √(μX0.real univ) * √Ck * ‖f‖`. -/
theorem norm_rkhsToL2_apply_le (f : G) :
    ‖rkhsToL2 G μX0 hG hCk f‖ ≤ Real.sqrt (μX0.real Set.univ) * Real.sqrt Ck * ‖f‖ :=
  ((rkhsToL2 G μX0 hG hCk).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_rkhsToL2_le G μX0 hG hCk) (norm_nonneg f))

/-- Inner-product identity `⟪g, covOpSelf G μX0 f⟫_ℝ = ∫ x, g x * f x ∂μX0`. -/
theorem inner_covOpSelf (g f : G) : ⟪g, covOpSelf G μX0 f⟫_ℝ = ∫ x, g x * f x ∂μX0 := by
  let μd := μX0.map fun x ↦ (x, x)
  have hd : Measurable (fun x : 𝒳 ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hm1 : μd.map Prod.fst = μX0 := by
    rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
  have hm2 : μd.map Prod.snd = μX0 := by
    rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  have hsq : Integrable (fun x ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX0 :=
    Integrable.of_bound (hG.norm.pow 2) (max Ck 0) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← real_inner_self_eq_norm_sq, inner_kerFun_one G x x]
      exact (hCk.1 x).trans (le_max_left Ck 0))
  have hdiag : Integrable (fun xx : 𝒳 × 𝒳 ↦ ‖RKHS.kerFun G xx.2 1‖ * ‖RKHS.kerFun G xx.1 1‖)
      μd := (integrable_map_measure (((hm2 ▸ hG).comp_measurable measurable_snd).norm.mul
      ((hm1 ▸ hG).comp_measurable measurable_fst).norm) hd.aemeasurable).mpr (by
        simpa only [Function.comp_def, Pi.mul_apply, ← sq] using hsq)
  rw [covOpSelf_eq_covOp_diag G hG, inner_covOp G G ((hm1 ▸ hG).comp_measurable measurable_fst)
    ((hm2 ▸ hG).comp_measurable measurable_snd) hdiag g f]
  exact integral_map hd.aemeasurable
    ((((innerSL ℝ g).continuous.comp_aestronglyMeasurable ((hm2 ▸ hG).comp_measurable
      measurable_snd)).congr (.of_forall fun xx ↦ by
        dsimp [Function.comp_def]; rw [rkhs_inner_kerFun_one])).mul
      (((innerSL ℝ f).continuous.comp_aestronglyMeasurable ((hm1 ▸ hG).comp_measurable
        measurable_fst)).congr (.of_forall fun xx ↦ by
          dsimp [Function.comp_def]; rw [rkhs_inner_kerFun_one])))

/-- Exact operator factorization `S^* ∘ S = covOpSelf G μX0` (`Chapter1.tex` L579). -/
theorem adjoint_comp_rkhsToL2_eq_covOpSelf :
    (rkhsToL2 G μX0 hG hCk).adjoint.comp (rkhsToL2 G μX0 hG hCk) = covOpSelf G μX0 := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hpt : (fun x ↦ ⟪rkhsToL2 G μX0 hG hCk g x, rkhsToL2 G μX0 hG hCk f x⟫_ℝ) =ᵐ[μX0]
      fun x ↦ g x * f x := by
    filter_upwards [rkhsToL2_ae_eq G μX0 hG hCk g, rkhsToL2_ae_eq G μX0 hG hCk f] with x hg hf
    rw [hg, hf, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hpt, inner_covOpSelf G μX0 hG hCk g f]

/-- Identification of `covOpResolventEquiv` with `S.tikhonovNormalEquiv hε`. -/
theorem covOpResolventEquiv_eq_tikhonovNormalEquiv
    (hint : Integrable (fun x ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX0) {ε : ℝ} (hε : 0 < ε) :
    covOpResolventEquiv G μX0 hG hint hε = (rkhsToL2 G μX0 hG hCk).tikhonovNormalEquiv hε := by
  ext f; rw [covOpResolventEquiv_apply, ContinuousLinearMap.tikhonovNormalEquiv_apply,
    ContinuousLinearMap.tikhonovNormalOp_apply, ← ContinuousLinearMap.comp_apply,
    adjoint_comp_rkhsToL2_eq_covOpSelf G μX0 hG hCk]; rfl

/-- Under `μX1 ≪ μX0` and `g := dμX1/dμX0 ∈ L²(μX0)`, `rkhsMeanEmbedding G μX1 = S^* gL2`. -/
theorem rkhsMeanEmbedding_eq_adjoint_rnDeriv {μX1 : Measure 𝒳} [IsFiniteMeasure μX1]
    (hac : μX1 ≪ μX0) (hg_mem : MemLp (fun x ↦ (μX1.rnDeriv μX0 x).toReal) 2 μX0) :
    rkhsMeanEmbedding G μX1 = (rkhsToL2 G μX0 hG hCk).adjoint (hg_mem.toLp _) := by
  rw [rkhsToL2, innerL2CLM_adjoint_rnDeriv μX0 _ hG (kerFun_norm_le_sqrt G hCk) hac hg_mem,
    rkhsMeanEmbedding_def]
end
end RKHSToL2

section CondExpToL2
variable {𝒳 𝒯 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (μX0 : Measure 𝒳) [IsFiniteMeasure μX0]

section
variable (mH : 𝒳 → H) (hmH : AEStronglyMeasurable mH μX0)
  {Cl : ℝ} (hmH_bd : (∀ x : 𝒳, ‖mH x‖ ≤ Real.sqrt Cl) ∧ 0 ≤ Cl)
include hmH Cl hmH_bd

/-- `x ↦ ⟪h, mH x⟫_ℝ` belongs to `L²(μX0)` when `mH` is measurable and bounded. -/
theorem memLp_condExpInner (h : H) : MemLp (fun x ↦ ⟪h, mH x⟫_ℝ) 2 μX0 :=
  memLp_inner_of_bound μX0 mH hmH hmH_bd h

/-- Canonical conditional expectation operator `R : H →L[ℝ] Lp ℝ 2 μX0`, `h ↦ ⟪h, mH ·⟫`. -/
noncomputable def condExpToL2 : H →L[ℝ] Lp ℝ 2 μX0 := innerL2CLM μX0 mH hmH hmH_bd

/-- Definitional formula for `condExpToL2`. -/
theorem condExpToL2_def (h : H) : condExpToL2 H μX0 mH hmH hmH_bd h =
    (memLp_condExpInner H μX0 mH hmH hmH_bd h).toLp (fun x ↦ ⟪h, mH x⟫_ℝ) := by rfl

/-- Pointwise evaluation simp lemma for `condExpToL2`. -/
@[simp] theorem condExpToL2_apply (h : H) : condExpToL2 H μX0 mH hmH hmH_bd h =
    (memLp_condExpInner H μX0 mH hmH hmH_bd h).toLp (fun x ↦ ⟪h, mH x⟫_ℝ) :=
  condExpToL2_def H μX0 mH hmH hmH_bd h

/-- Almost-everywhere evaluation of `condExpToL2 H μX0 mH hmH hmH_bd h`. -/
theorem condExpToL2_ae_eq (h : H) :
    (condExpToL2 H μX0 mH hmH hmH_bd h : 𝒳 → ℝ) =ᵐ[μX0] fun x ↦ ⟪h, mH x⟫_ℝ := by
  rw [condExpToL2_def]; exact MemLp.coeFn_toLp (memLp_condExpInner H μX0 mH hmH hmH_bd h)

/-- Operator norm bound `‖condExpToL2 ...‖ ≤ √(μX0.real univ) * √Cl`. -/
theorem norm_condExpToL2_le :
    ‖condExpToL2 H μX0 mH hmH hmH_bd‖ ≤ Real.sqrt (μX0.real Set.univ) * Real.sqrt Cl := by
  rw [condExpToL2, innerL2CLM]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `R^* gL2 = ∫ x, mH x ∂μX1` (`Chapter1.tex` L975). -/
theorem adjoint_condExpToL2_rnDeriv_eq [CompleteSpace H] {μX1 : Measure 𝒳} [IsFiniteMeasure μX1]
    (hac : μX1 ≪ μX0) (hg_mem : MemLp (fun x ↦ (μX1.rnDeriv μX0 x).toReal) 2 μX0) :
    (condExpToL2 H μX0 mH hmH hmH_bd).adjoint (hg_mem.toLp _) = ∫ x, mH x ∂μX1 := by
  rw [condExpToL2, innerL2CLM_adjoint_rnDeriv μX0 mH hmH hmH_bd hac hg_mem]
end

variable [CompleteSpace H]

/-- Exact Baker cross-covariance factorization `R^* ∘ S = covOp G H μTX0` (`L578--586`). -/
theorem adjoint_condExpToL2_comp_rkhsToL2_eq_covOp
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ] (hG : AEStronglyMeasurable (fun x ↦ RKHS.kerFun G x 1) μX0)
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck) (mH : 𝒳 → H)
    (hmH : AEStronglyMeasurable mH μX0)
    (hmH_bd : (∀ x : 𝒳, ‖mH x‖ ≤ Real.sqrt Cl) ∧ 0 ≤ Cl) (μTX0 : Measure (𝒳 × 𝒯))
    (hGj : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μTX0)
    (hHj : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μTX0)
    (hintj : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) μTX0)
    (hdis : ∀ (h : H) (f : G), ∫ x, ⟪h, mH x⟫_ℝ * f x ∂μX0 = ∫ xt, h xt.2 * f xt.1 ∂μTX0) :
    (condExpToL2 H μX0 mH hmH hmH_bd).adjoint.comp (rkhsToL2 G μX0 hG hCk) = covOp G H μTX0 := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℝ fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hpt : (fun x ↦ ⟪condExpToL2 H μX0 mH hmH hmH_bd h x, rkhsToL2 G μX0 hG hCk f x⟫_ℝ) =ᵐ[μX0]
      fun x ↦ ⟪h, mH x⟫_ℝ * f x := by
    filter_upwards [condExpToL2_ae_eq H μX0 mH hmH hmH_bd h, rkhsToL2_ae_eq G μX0 hG hCk f] with
      x hhx hfx; rw [hhx, hfx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hpt, hdis h f, inner_covOp G H hGj hHj hintj h f]

/-- Norm bound `‖condMeanEmbedding H P Z T X b x‖ ≤ √Cl` under `∀ t, k_H(t, t) ≤ Cl`. -/
theorem norm_condMeanEmbedding_le_of_diag_le [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [RKHS ℝ H 𝒯 ℝ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool)
    (T : Ω → 𝒯) (X : Ω → 𝒳) (b : Bool) (x : 𝒳)
    {Cl : ℝ} (hCl : (∀ t : 𝒯, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl) :
    ‖condMeanEmbedding H P Z T X b x‖ ≤ Real.sqrt Cl := by
  rw [condMeanEmbedding_def]; dsimp only; rw [rkhsMeanEmbedding_def]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (integrable_const (Real.sqrt Cl)) (.of_forall fun t ↦ by
      dsimp only; rw [norm_kerFun_one H t]; exact Real.sqrt_le_sqrt (hCl.1 t))).trans_eq ?_)
  rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
    ENNReal.toReal_one, one_mul]

/-- Connecting `condExpToL2` on `condMeanEmbedding` to `counterfactualMeanEmbedding`. -/
theorem adjoint_condExpToL2_condMeanEmbedding_eq [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [RKHS ℝ H 𝒯 ℝ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool)
    (T : Ω → 𝒯) (X : Ω → 𝒳)
    (hmH : AEStronglyMeasurable (condMeanEmbedding H P Z T X false) ((armMeasure P Z false).map X))
    {Cl : ℝ} (hCl : (∀ t : 𝒯, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    [IsFiniteMeasure ((armMeasure P Z false).map X)]
    [IsFiniteMeasure ((armMeasure P Z true).map X)]
    (hac : (armMeasure P Z true).map X ≪ (armMeasure P Z false).map X)
    (hg_mem : MemLp (fun x ↦ (((armMeasure P Z true).map X).rnDeriv
      ((armMeasure P Z false).map X) x).toReal) 2 ((armMeasure P Z false).map X)) :
    (condExpToL2 H ((armMeasure P Z false).map X) (condMeanEmbedding H P Z T X false) hmH
      ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P Z T X false x hCl, hCl.2⟩).adjoint
      (hg_mem.toLp _) = counterfactualMeanEmbedding H P Z T X false true := by
  rw [adjoint_condExpToL2_rnDeriv_eq H ((armMeasure P Z false).map X)
    (condMeanEmbedding H P Z T X false) hmH _ hac hg_mem, counterfactualMeanEmbedding_def]
end CondExpToL2
end L2Factorizations

/-! ### Three-Term Stochastic Error Decomposition `(A)+(B)+(C)` and Empirical Baker Bound -/

section StochasticErrorAndBaker

/-- Exact resolvent difference identity `R̂ - R = R̂ ∘ (C - Ĉ) ∘ R`. -/
theorem resolvent_sub_resolvent_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {C_hat C : G →L[ℝ] G} {ε : ℝ} (R_hat R : G ≃L[ℝ] G)
    (hR_hat : ∀ g : G, R_hat g = C_hat g + ε • g) (hR : ∀ g : G, R g = C g + ε • g) :
    R_hat.symm.toContinuousLinearMap - R.symm.toContinuousLinearMap =
      R_hat.symm.toContinuousLinearMap.comp ((C - C_hat).comp R.symm.toContinuousLinearMap) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hdiff : C (R.symm u) - C_hat (R.symm u) = R (R.symm u) - R_hat (R.symm u) := by
    rw [hR, hR_hat]; abel
  change R_hat.symm u - R.symm u = R_hat.symm ((C - C_hat) (R.symm u))
  rw [sub_apply, hdiff, map_sub, R.apply_symm_apply u, R_hat.symm_apply_apply]

variable {𝒳 𝒯 : Type*} (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ]

/-- Three-term stochastic error decomposition `(A)+(B)+(C)` (`Chapter1.tex` L558--564). -/
theorem stochasticError_decomposition_le [CompleteSpace G] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i)
    (μ : Measure (𝒳 × 𝒯)) (μX0 : Measure 𝒳)
    (hG : AEStronglyMeasurable (fun z : 𝒳 ↦ RKHS.kerFun G z 1) μX0)
    (hint : Integrable (fun z : 𝒳 ↦ ‖RKHS.kerFun G z 1‖ ^ 2) μX0)
    {ε : ℝ} (hε : 0 < ε) (μhat₁ μ₁ : G) :
    let R_hat := (empCovResolventEquiv G x W hW hε).symm.toContinuousLinearMap
    let R_pop := (covOpResolventEquiv G μX0 hG hint hε).symm.toContinuousLinearMap
    ‖empCovOpTX G H x tStar W (R_hat μhat₁) - covOp G H μ (R_pop μ₁)‖ ≤
      ‖(empCovOpTX G H x tStar W).comp R_hat‖ * ‖μhat₁ - μ₁‖ +
        ‖empCovOpTX G H x tStar W - covOp G H μ‖ * ‖R_pop μ₁‖ +
        ‖(empCovOpTX G H x tStar W).comp R_hat‖ *
          ‖covOpSelf G μX0 - empCovOpXX G x W‖ * ‖R_pop μ₁‖ := by
  intro R_hat R_pop
  have hu := congr_arg (fun T : G →L[ℝ] G ↦ T μ₁) (resolvent_sub_resolvent_eq
    (empCovResolventEquiv G x W hW hε) (covOpResolventEquiv G μX0 hG hint hε)
    (empCovResolventEquiv_apply G x W hW hε) (covOpResolventEquiv_apply G μX0 hG hint hε))
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hu
  have hCeq : empCovOpTX G H x tStar W
        (R_hat ((covOpSelf G μX0 - empCovOpXX G x W) (R_pop μ₁))) =
      empCovOpTX G H x tStar W (R_hat μ₁) - empCovOpTX G H x tStar W (R_pop μ₁) := by
    simp only [sub_apply]; rw [← hu, map_sub]
  rw [show empCovOpTX G H x tStar W (R_hat μhat₁) - covOp G H μ (R_pop μ₁) =
      ((empCovOpTX G H x tStar W).comp R_hat) (μhat₁ - μ₁) +
        (empCovOpTX G H x tStar W - covOp G H μ) (R_pop μ₁) +
        ((empCovOpTX G H x tStar W).comp R_hat) ((covOpSelf G μX0 - empCovOpXX G x W) (R_pop μ₁))
      from by simp only [ContinuousLinearMap.comp_apply]; rw [hCeq]; simp only [map_sub, sub_apply]
              abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (((empCovOpTX G H x tStar W).comp R_hat).le_opNorm _)
    ((empCovOpTX G H x tStar W - covOp G H μ).le_opNorm _))) ?_)
  exact (((empCovOpTX G H x tStar W).comp R_hat).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ((covOpSelf G μX0 - empCovOpXX G x W).le_opNorm _)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- Weighted empirical evaluation operator `(empEvalOpH E z W f)_i = √(n⁻¹ W_i) f(z_i)`. -/
noncomputable def empEvalOpH {𝒵 : Type*} (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [RKHS ℝ E 𝒵 ℝ] {n : ℕ} (z : Fin n → 𝒵) (W : Fin n → ℝ) :
    E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ Real.sqrt ((n : ℝ)⁻¹ * W i) • RKHS.eval E (z i))

/-- Definitional formula for `empEvalOpH`. -/
theorem empEvalOpH_def {𝒵 : Type*} (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [RKHS ℝ E 𝒵 ℝ] {n : ℕ} (z : Fin n → 𝒵) (W : Fin n → ℝ) :
    empEvalOpH E z W = (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n ↦
        Real.sqrt ((n : ℝ)⁻¹ * W i) • RKHS.eval E (z i)) := by rfl

/-- Coordinatewise evaluation simp lemma for `empEvalOpH`. -/
@[simp] theorem empEvalOpH_apply {𝒵 : Type*} (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [RKHS ℝ E 𝒵 ℝ] {n : ℕ} (z : Fin n → 𝒵) (W : Fin n → ℝ)
    (f : E) (i : Fin n) :
    (empEvalOpH E z W f).ofLp i = Real.sqrt ((n : ℝ)⁻¹ * W i) * f (z i) := by
  change ((ContinuousLinearMap.pi fun j : Fin n ↦
    Real.sqrt ((n : ℝ)⁻¹ * W j) • RKHS.eval E (z j)) f) i = _; simp [smul_eq_mul]

private lemma empEvalOpH_adjoint_comp_inner {𝒵₁ 𝒵₂ : Type*} (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [RKHS ℝ E₁ 𝒵₁ ℝ]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [RKHS ℝ E₂ 𝒵₂ ℝ]
    {n : ℕ} (z₁ : Fin n → 𝒵₁) (z₂ : Fin n → 𝒵₂) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i)
    (f : E₁) (h : E₂) :
    ⟪(empEvalOpH E₂ z₂ W).adjoint (empEvalOpH E₁ z₁ W f), h⟫_ℝ =
      ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, (W i * f (z₁ i)) • RKHS.kerFun E₂ (z₂ i) 1, h⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, real_inner_smul_left,
    sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empEvalOpH_apply, empEvalOpH_apply, real_inner_smul_left, RKHS.kerFun_inner,
    RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, mul_one,
    mul_mul_mul_comm, ← sq, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i))]
  ring

/-- Normal factorization `(empEvalOpH G x W)^* ∘ (empEvalOpH G x W) = empCovOpXX G x W`. -/
theorem adjoint_comp_empEvalOpH [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳) {W : Fin n → ℝ}
    (hW : ∀ i, 0 ≤ W i) : (empEvalOpH G x W).adjoint.comp (empEvalOpH G x W) = empCovOpXX G x W :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, empCovOpXX_apply]
    exact empEvalOpH_adjoint_comp_inner G G x x hW f g

/-- Exact empirical Baker factorization `empCovOpTX = (empEvalOpH H)^* ∘ (empEvalOpH G)` (`L571`).
-/
theorem empCovOpTX_eq_adjoint_empEvalOp {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯)
    {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) :
    empCovOpTX G H x tStar W = (empEvalOpH H tStar W).adjoint.comp (empEvalOpH G x W) :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun h ↦ by
    rw [ContinuousLinearMap.comp_apply, empCovOpTX_apply]
    exact (empEvalOpH_adjoint_comp_inner G H x tStar hW f h).symm

/-- Operator norm bound on `empEvalOpH H tStar W` under `∀ i, l(t_i, t_i) ≤ Cl`. -/
theorem norm_empEvalOpH_le {n : ℕ} (tStar : Fin n → 𝒯) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i)
    {Cl : ℝ} (hCl : (∀ i : Fin n, RKHS.kernel H (tStar i) (tStar i) 1 ≤ Cl) ∧ 0 ≤ Cl) :
    ‖empEvalOpH H tStar W‖ ≤ Real.sqrt Cl * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) := by
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hW i)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hsq : ‖empEvalOpH H tStar W h‖ ^ 2 ≤
      (Real.sqrt Cl * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) * ‖h‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ ↦ ?_ :
      ∑ i : Fin n, ‖(empEvalOpH H tStar W h).ofLp i‖ ^ 2 ≤
        ∑ i : Fin n, ((n : ℝ)⁻¹ * W i) * (Real.sqrt Cl * ‖h‖) ^ 2).trans_eq ?_
    · rw [empEvalOpH_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i)), ← sq_abs (h (tStar i))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        ((rkhs_norm_apply_le_sqrt_kernel H h (tStar i)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hCl.1 i)) (norm_nonneg h))) 2)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hW i))
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp only [mul_pow, Real.sq_sqrt hCl.2, Real.sq_sqrt hsum_nn]; ring
  nlinarith [norm_nonneg (empEvalOpH H tStar W h),
    show 0 ≤ Real.sqrt Cl * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) * ‖h‖ by positivity]

/-- Empirical Baker Norm Bound (`Chapter1.tex` L571):
`‖𝒞̂*_{TX} (𝒞̂*_{XX} + ε I)⁻¹‖ ≤ √Cl * √(n⁻¹ ∑ W_i) * (2 √ε)⁻¹`. -/
theorem norm_empCovOpTX_comp_resolvent_le [CompleteSpace G] {n : ℕ} (x : Fin n → 𝒳)
    (tStar : Fin n → 𝒯) {W : Fin n → ℝ} (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε)
    {Cl : ℝ} (hCl : (∀ i : Fin n, RKHS.kernel H (tStar i) (tStar i) 1 ≤ Cl) ∧ 0 ≤ Cl) :
    ‖(empCovOpTX G H x tStar W).comp
        (empCovResolventEquiv G x W hW hε).symm.toContinuousLinearMap‖ ≤
      Real.sqrt Cl * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) * (2 * Real.sqrt ε)⁻¹ := by
  let A := empEvalOpH G x W
  have heq : empCovResolventEquiv G x W hW hε = A.tikhonovNormalEquiv hε := by
    ext f; rw [empCovResolventEquiv_apply, ContinuousLinearMap.tikhonovNormalEquiv_apply,
      ContinuousLinearMap.tikhonovNormalOp_apply, ← ContinuousLinearMap.comp_apply,
      adjoint_comp_empEvalOpH G x hW]; rfl
  have hnorm_tikh : ‖A.comp (A.tikhonovNormalEquiv hε).symm.toContinuousLinearMap‖ ≤
      (2 * Real.sqrt ε)⁻¹ := by
    rw [← ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint_comp,
      (A.isSelfAdjoint_tikhonovNormalEquiv_symm hε).adjoint_eq,
      ← ContinuousLinearMap.tikhonovOp_def]
    exact A.norm_tikhonovOp_le hε
  rw [empCovOpTX_eq_adjoint_empEvalOp G H x tStar hW, heq, ContinuousLinearMap.comp_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (norm_empEvalOpH_le H tStar hW hCl) hnorm_tikh (norm_nonneg _) (by positivity)
end StochasticErrorAndBaker

/-! ### Corollary 1: Dense-RKHS Variational Approximation Limit -/

section Corollary1Approx

/-- Under `DenseRange S`, `‖S (S.tikhonovOp hε y) - y‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_apply_tikhonovOp_self_of_denseRange {G K : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {S : G →L[ℝ] K} (hS : DenseRange S) (y : K) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then ‖S (S.tikhonovOp hε y) - y‖ else 0)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨u, hu⟩ := hS.exists_dist_lt y (half_pos hδ)
  rw [dist_eq_norm, norm_sub_rev] at hu
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (δ / 2) ^ 2 / (‖u‖ ^ 2 + 1))] with ε hε_mem
  have hε : 0 < ε := hε_mem.1
  rw [dite_eq_left hε, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hopt := S.tikhonovQuadObjective_tikhonovOp_le hε y u
  rw [ContinuousLinearMap.tikhonovQuadObjective_def,
    ContinuousLinearMap.tikhonovQuadObjective_def] at hopt
  have h2 : ‖S u - y‖ ^ 2 < (δ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (S u - y), hδ]) hu
  have h3 : ε * ‖u‖ ^ 2 < (δ / 2) ^ 2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < ‖u‖ ^ 2 + 1)).mp hε_mem.2; nlinarith [hε.le]
  have hsq : ‖S (S.tikhonovOp hε y) - y‖ ^ 2 < δ ^ 2 := by
    linarith [mul_nonneg hε.le (sq_nonneg ‖S.tikhonovOp hε y‖),
      show (δ / 2) ^ 2 + (δ / 2) ^ 2 < δ ^ 2 by nlinarith]
  nlinarith [norm_nonneg (S (S.tikhonovOp hε y) - y)]

/-- Corollary 1 variational approximation limit (`Chapter1.tex` L708--717, L969--976). -/
theorem tendsto_approxError_zero_of_denseRange {G H K : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {S : G →L[ℝ] K} (hS : DenseRange S) (R : H →L[ℝ] K) (gL2 : K) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        ‖(R.adjoint.comp S) ((S.tikhonovNormalEquiv hε).symm (S.adjoint gL2)) - R.adjoint gL2‖
      else 0) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun ε ↦ by split_ifs <;> positivity) ?_ (by
    simpa using (tendsto_const_nhds (x := ‖R‖)).mul
      (tendsto_apply_tikhonovOp_self_of_denseRange hS gL2))
  filter_upwards [self_mem_nhdsWithin] with ε hε; change 0 < ε at hε
  rw [dite_eq_left hε, dite_eq_left hε, ← ContinuousLinearMap.tikhonovOp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  exact (R.adjoint.le_opNorm _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])

/-- Corollary 1 specialized to `covOp`, `covOpResolventEquiv`, and `rkhsMeanEmbedding`. -/
theorem tendsto_covOp_resolvent_approxError_zero {𝒳 𝒯 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒯] (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ] (μX0 : Measure 𝒳) [IsFiniteMeasure μX0]
    (hG : AEStronglyMeasurable (fun x ↦ RKHS.kerFun G x 1) μX0)
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hint : Integrable (fun x ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX0)
    (hS : DenseRange (rkhsToL2 G μX0 hG hCk)) (mH : 𝒳 → H) (hmH : AEStronglyMeasurable mH μX0)
    (hmH_bd : (∀ x : 𝒳, ‖mH x‖ ≤ Real.sqrt Cl) ∧ 0 ≤ Cl) (μTX0 : Measure (𝒳 × 𝒯))
    (hGj : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μTX0)
    (hHj : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μTX0)
    (hintj : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖) μTX0)
    (hdis : ∀ (h : H) (f : G), ∫ x, ⟪h, mH x⟫_ℝ * f x ∂μX0 = ∫ xt, h xt.2 * f xt.1 ∂μTX0)
    {μX1 : Measure 𝒳} [IsFiniteMeasure μX1] (hac : μX1 ≪ μX0)
    (hg_mem : MemLp (fun x ↦ (μX1.rnDeriv μX0 x).toReal) 2 μX0) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        ‖covOp G H μTX0 ((covOpResolventEquiv G μX0 hG hint hε).symm
          (rkhsMeanEmbedding G μX1)) - ∫ x, mH x ∂μX1‖
      else 0) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_approxError_zero_of_denseRange hS (condExpToL2 H μX0 mH hmH hmH_bd)
    (hg_mem.toLp _)).congr fun ε ↦ ?_
  by_cases hε : 0 < ε
  · simp only [dite_eq_left hε, covOpResolventEquiv_eq_tikhonovNormalEquiv G μX0 hG hCk hint hε,
      rkhsMeanEmbedding_eq_adjoint_rnDeriv G μX0 hG hCk hac hg_mem,
      ← adjoint_condExpToL2_comp_rkhsToL2_eq_covOp H μX0 G hG hCk mH hmH hmH_bd μTX0 hGj hHj
        hintj hdis, adjoint_condExpToL2_rnDeriv_eq H μX0 mH hmH hmH_bd hac hg_mem]
  · simp [hε]
end Corollary1Approx

/-! ### Lemma 24 `[cme]`, E.3 CFC Source-Condition Rates, and Corollary 2 Rate Balancing -/

section CFCRates
section SpectralSetup
variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Operator intertwining `(S^* S + ε I)⁻¹ ∘ S^* = S^* ∘ (S S^* + ε I)⁻¹` for `0 < ε`. -/
theorem resolvent_adjoint_eq_adjoint_resolvent (S : G →L[ℝ] K) {ε : ℝ} (hε : 0 < ε) :
    (S.tikhonovNormalEquiv hε).symm.toContinuousLinearMap.comp S.adjoint =
      S.adjoint.comp ((S.adjoint).tikhonovNormalEquiv hε).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change (S.tikhonovNormalEquiv hε).symm (S.adjoint u) =
    S.adjoint (((S.adjoint).tikhonovNormalEquiv hε).symm u)
  rw [← ContinuousLinearMap.tikhonovOp_apply]
  refine ((S.eq_tikhonovOp_iff_normal_eq hε u _).mpr ?_).symm
  have hnorm := (S.adjoint).tikhonovNormalOp_tikhonovNormalEquiv_symm hε u
  rw [ContinuousLinearMap.tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint] at hnorm
  rw [ContinuousLinearMap.tikhonovNormalOp_apply, ← map_smul, ← map_add, hnorm]

private lemma comp_adjoint_nonneg (S : G →L[ℝ] K) : (0 : K →L[ℝ] K) ≤ S.comp S.adjoint :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (by
    simpa [ContinuousLinearMap.tikhonovNormalOp_def, ContinuousLinearMap.adjoint_adjoint] using
      (S.adjoint).isPositive_tikhonovNormalOp le_rfl)

private lemma continuousOn_inv_add (B : K →L[ℝ] K) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ ↦ (x + ε)⁻¹) (spectrum ℝ B) :=
  (continuousOn_id.add continuousOn_const).inv₀ fun r hr ↦ by
    dsimp at *; linarith [spectrum_nonneg_of_nonneg hB hr]

omit [CompleteSpace K] in
private lemma continuousOn_rpow_const (B : K →L[ℝ] K) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (spectrum ℝ B) :=
  continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp

private lemma resolvent_comp_adjoint_eq_cfc (S : G →L[ℝ] K) {ε : ℝ} (hε : 0 < ε) :
    ((S.adjoint).tikhonovNormalEquiv hε).symm.toContinuousLinearMap =
      cfc (fun x : ℝ ↦ (x + ε)⁻¹) (S.comp S.adjoint) := by
  let B : K →L[ℝ] K := S.comp S.adjoint; have hB : 0 ≤ B := comp_adjoint_nonneg S
  have hadd : cfc (fun x : ℝ ↦ x + ε) B = B + ε • (1 : K →L[ℝ] K) := by
    rw [cfc_add B (fun x ↦ x) (fun _ ↦ ε), cfc_id' ℝ B, cfc_const ε B (.of_nonneg hB),
      Algebra.algebraMap_eq_smul_one]
  have hmul : cfc (fun x : ℝ ↦ (x + ε)⁻¹) B * (B + ε • (1 : K →L[ℝ] K)) = 1 := by
    rw [← hadd, ← cfc_mul (fun x ↦ (x + ε)⁻¹) (fun x ↦ x + ε) B (continuousOn_inv_add B hB hε)
      (continuousOn_id.add continuousOn_const)]
    exact (cfc_congr fun r hr ↦ inv_mul_cancel₀ (by
      linarith [spectrum_nonneg_of_nonneg hB hr])).trans (cfc_const_one ℝ B)
  have hright : (B + ε • (1 : K →L[ℝ] K)) *
      ((S.adjoint).tikhonovNormalEquiv hε).symm.toContinuousLinearMap = 1 := by
    ext u; have heq := (S.adjoint).tikhonovNormalOp_tikhonovNormalEquiv_symm hε u
    rwa [ContinuousLinearMap.tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint] at heq
  rw [← one_mul ((S.adjoint).tikhonovNormalEquiv hε).symm.toContinuousLinearMap, ← hmul,
    mul_assoc, hright, mul_one]

private lemma rpow_mul_inv_add_le {x ε p : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (x + ε)⁻¹ * x ^ p ≤ ε ^ (p - 1) := by
  have h : x ^ p * ε ^ (1 - p) ≤ x + ε := by
    calc x ^ p * ε ^ (1 - p) ≤ (x + ε) ^ p * (x + ε) ^ (1 - p) :=
          mul_le_mul (Real.rpow_le_rpow hx (by linarith) hp0)
            (Real.rpow_le_rpow hε.le (by linarith) (sub_nonneg.mpr hp1))
            (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (by linarith) _)
      _ = x + ε := by rw [← Real.rpow_add (by linarith)]; ring_nf; simp
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  calc x ^ p = (x ^ p * ε ^ (1 - p)) * ε ^ (p - 1) := by
        rw [mul_assoc, ← Real.rpow_add hε]; ring_nf; simp
    _ ≤ ε ^ (p - 1) * (x + ε) :=
        (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hε.le _)).trans_eq (mul_comm _ _)

private lemma norm_cfc_tikhonov_le (S : G →L[ℝ] K) {α ε C : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hC : 0 ≤ C)
    (hpt : ∀ x ∈ spectrum ℝ (S.comp S.adjoint), Real.sqrt x * (x + ε)⁻¹ * x ^ α ≤ C) (u : K) :
    ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ α) u))‖ ≤ C * ‖u‖ := by
  let B : K →L[ℝ] K := S.comp S.adjoint; have hB : 0 ≤ B := comp_adjoint_nonneg S
  let eK := (S.adjoint).tikhonovNormalEquiv hε
  have heq : (S.tikhonovNormalEquiv hε).symm (S.adjoint ((B ^ α) u)) =
      S.adjoint (eK.symm ((B ^ α) u)) :=
    congr_arg (fun T : K →L[ℝ] G ↦ T ((B ^ α) u)) (resolvent_adjoint_eq_adjoint_resolvent S hε)
  have hnorm_adj : ‖S.adjoint (eK.symm ((B ^ α) u))‖ = ‖CFC.sqrt B (eK.symm ((B ^ α) u))‖ := by
    have hsq : ‖S.adjoint (eK.symm ((B ^ α) u))‖ ^ 2 =
        ‖CFC.sqrt B (eK.symm ((B ^ α) u))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hB,
        ContinuousLinearMap.adjoint_inner_right]; rfl
    nlinarith [norm_nonneg (S.adjoint (eK.symm ((B ^ α) u))),
      norm_nonneg (CFC.sqrt B (eK.symm ((B ^ α) u)))]
  have hcfc : (CFC.sqrt B) * eK.symm.toContinuousLinearMap * (B ^ α) =
      cfc (fun x : ℝ ↦ Real.sqrt x * (x + ε)⁻¹ * x ^ α) B := by
    rw [CFC.sqrt_eq_real_sqrt B hB, cfcₙ_eq_cfc, resolvent_comp_adjoint_eq_cfc S hε,
      CFC.rpow_eq_cfc_real hB, ← cfc_mul Real.sqrt (fun x ↦ (x + ε)⁻¹) B
        Real.continuous_sqrt.continuousOn (continuousOn_inv_add B hB hε),
      ← cfc_mul (fun x ↦ Real.sqrt x * (x + ε)⁻¹) (fun x ↦ x ^ α) B
        (Real.continuous_sqrt.continuousOn.mul (continuousOn_inv_add B hB hε))
        (continuousOn_rpow_const B hα)]
  rw [heq, hnorm_adj]
  change ‖((CFC.sqrt B) * eK.symm.toContinuousLinearMap * (B ^ α)) u‖ ≤ _; rw [hcfc]
  refine ((cfc _ B).le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_cfc_le hC fun x hx ↦ ?_)
    (norm_nonneg u))
  have hx0 := spectrum_nonneg_of_nonneg hB hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x hx

/-- Generalized Lemma 24 `[cme]` at `α = 0`:
`‖(S^* S + ε I)⁻¹ S^* ((S S^*)^0 u)‖ ≤ (2 √ε)⁻¹ ‖u‖`. -/
theorem norm_tikhonovOp_rpow_zero_le (S : G →L[ℝ] K) {ε : ℝ} (hε : 0 < ε) (u : K) :
    ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ (0 : ℝ)) u))‖ ≤
      (2 * Real.sqrt ε)⁻¹ * ‖u‖ := by
  rw [CFC.rpow_zero _ (comp_adjoint_nonneg S), one_apply_eq_self,
    ← ContinuousLinearMap.tikhonovOp_apply]
  exact S.norm_tikhonovOp_apply_le hε u

/-- Generalized Lemma 24 `[cme]` for `0 ≤ α ≤ 1/2`:
`‖(S^* S + ε I)⁻¹ S^* ((S S^*)^α u)‖ ≤ ε^(α - 1/2) ‖u‖`. -/
theorem norm_tikhonovOp_rpow_le_of_le_half (S : G →L[ℝ] K) {α ε : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 2) (hε : 0 < ε) (u : K) :
    ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ α) u))‖ ≤
      ε ^ (α - 1 / 2) * ‖u‖ :=
  norm_cfc_tikhonov_le S hα0 hε (Real.rpow_nonneg hε.le _) (fun x hx ↦ by
    have hx0 := spectrum_nonneg_of_nonneg (comp_adjoint_nonneg S) hx
    have hprod : Real.sqrt x * x ^ α = x ^ (α + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hx0 (by linarith)]; ring_nf
    calc Real.sqrt x * (x + ε)⁻¹ * x ^ α = (x + ε)⁻¹ * x ^ (α + 1 / 2) := by rw [← hprod]; ring
      _ ≤ ε ^ ((α + 1 / 2) - 1) := rpow_mul_inv_add_le hx0 hε (by linarith) (by linarith)
      _ = ε ^ (α - 1 / 2) := by ring_nf) u

/-- Generalized Lemma 24 `[cme]` for `1/2 ≤ α`:
`‖(S^* S + ε I)⁻¹ S^* ((S S^*)^α u)‖ ≤ ‖S S^*‖^(α - 1/2) ‖u‖`. -/
theorem norm_tikhonovOp_rpow_le_of_half_le (S : G →L[ℝ] K) {α ε : ℝ} (hα : 1 / 2 ≤ α)
    (hε : 0 < ε) (u : K) :
    ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ α) u))‖ ≤
      ‖S.comp S.adjoint‖ ^ (α - 1 / 2) * ‖u‖ := by
  by_cases hK : Nontrivial K
  · refine norm_cfc_tikhonov_le S (by linarith) hε (Real.rpow_nonneg (norm_nonneg _) _)
      (fun x hx ↦ ?_) u
    have hx0 := spectrum_nonneg_of_nonneg (comp_adjoint_nonneg S) hx
    have hmem := spectrum.subset_closedBall_norm (S.comp S.adjoint) hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp only [Real.sqrt_zero, zero_mul]; positivity
    · have hprod : Real.sqrt x * x ^ α = x * x ^ (α - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos,
          ← Real.rpow_one_add' hx_pos.le (by linarith)]; ring_nf
      calc Real.sqrt x * (x + ε)⁻¹ * x ^ α = (x * (x + ε)⁻¹) * x ^ (α - 1 / 2) := by
            rw [mul_right_comm, hprod]; ring
        _ ≤ 1 * ‖S.comp S.adjoint‖ ^ (α - 1 / 2) := mul_le_mul
            (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
            (Real.rpow_le_rpow hx0 (le_trans (le_abs_self x) hmem) (by linarith))
            (Real.rpow_nonneg hx0 _) zero_le_one
        _ = ‖S.comp S.adjoint‖ ^ (α - 1 / 2) := one_mul _
  · have hsub := not_nontrivial_iff_subsingleton.mp hK
    rw [Subsingleton.elim (((S.comp S.adjoint) ^ α) u) 0, map_zero, map_zero, norm_zero]
    positivity

/-- Combined generalized Lemma 24 `[cme]`: `∃ M, ∀ 0 < ε < 1, ... ≤ M * ε ^ min (α - 1 / 2) 0`. -/
theorem norm_tikhonovOp_rpow_le (S : G →L[ℝ] K) {α : ℝ} (hα : 0 ≤ α) (u : K) :
    ∃ M : ℝ, ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 →
      ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ α) u))‖ ≤
        M * ε ^ min (α - 1 / 2) 0 := by
  by_cases hhalf : α ≤ 1 / 2
  · refine ⟨‖u‖, fun ε hε _ ↦ ?_⟩; rw [min_eq_left (by linarith)]
    exact (norm_tikhonovOp_rpow_le_of_le_half S hα hhalf hε u).trans_eq (mul_comm _ _)
  · push Not at hhalf; refine ⟨‖S.comp S.adjoint‖ ^ (α - 1 / 2) * ‖u‖, fun ε hε _ ↦ ?_⟩
    rw [min_eq_right (by linarith), Real.rpow_zero, mul_one]
    exact norm_tikhonovOp_rpow_le_of_half_le S hhalf.le hε u

/-- Bias identity on `B := S.comp S.adjoint`: `‖(B (B + ε I)⁻¹ - 1) (B^θ u)‖ ≤ ε^θ * ‖u‖`. -/
theorem norm_tikhonovBias_rpow_le (S : G →L[ℝ] K) {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε : 0 < ε) (u : K) :
    ‖((S.comp S.adjoint).comp ((S.adjoint).tikhonovNormalEquiv hε).symm.toContinuousLinearMap - 1)
        (((S.comp S.adjoint) ^ θ) u)‖ ≤ ε ^ θ * ‖u‖ := by
  let B : K →L[ℝ] K := S.comp S.adjoint; have hB : 0 ≤ B := comp_adjoint_nonneg S
  let eK := (S.adjoint).tikhonovNormalEquiv hε
  have heq : B (eK.symm ((B ^ θ) u)) + ε • eK.symm ((B ^ θ) u) = (B ^ θ) u := by
    have h := (S.adjoint).tikhonovNormalOp_tikhonovNormalEquiv_symm hε ((B ^ θ) u)
    rwa [ContinuousLinearMap.tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint] at h
  have hbias_id : (B.comp eK.symm.toContinuousLinearMap - 1) ((B ^ θ) u) =
      -(ε • (eK.symm.toContinuousLinearMap * (B ^ θ)) u) := by
    change B (eK.symm ((B ^ θ) u)) - (B ^ θ) u = -(ε • eK.symm ((B ^ θ) u))
    nth_rw 2 [← heq]; abel
  have hcfc : eK.symm.toContinuousLinearMap * (B ^ θ) = cfc (fun x : ℝ ↦ (x + ε)⁻¹ * x ^ θ) B := by
    rw [resolvent_comp_adjoint_eq_cfc S hε, CFC.rpow_eq_cfc_real hB,
      ← cfc_mul (fun x ↦ (x + ε)⁻¹) (fun x ↦ x ^ θ) B
        (continuousOn_inv_add B hB hε) (continuousOn_rpow_const B hθ0)]
  have hle : ‖cfc (fun x : ℝ ↦ (x + ε)⁻¹ * x ^ θ) B‖ ≤ ε ^ (θ - 1) :=
    norm_cfc_le (Real.rpow_nonneg hε.le _) fun x hx ↦ by
      have hx0 := spectrum_nonneg_of_nonneg hB hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact rpow_mul_inv_add_le hx0 hε hθ0 hθ1
  have hnorm_cfc : ‖ε • cfc (fun x : ℝ ↦ (x + ε)⁻¹ * x ^ θ) B‖ ≤ ε ^ θ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    refine (mul_le_mul_of_nonneg_left hle hε.le).trans_eq ?_
    calc ε * ε ^ (θ - 1) = ε ^ (1 : ℝ) * ε ^ (θ - 1) := by rw [Real.rpow_one]
      _ = ε ^ θ := by rw [← Real.rpow_add hε]; ring_nf
  rw [hbias_id, norm_neg, ← smul_apply, hcfc]
  exact ((ε • cfc _ B).le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm_cfc (norm_nonneg u))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Generalization of E.3 `[cme]` approximation rate (`Chapter1.tex` L981). -/
theorem norm_approxError_rpow_le (S : G →L[ℝ] K) (R : H →L[ℝ] K) (M : K →L[ℝ] H)
    {r s ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s ≤ 1) (hε : 0 < ε) (u : K)
    (hR : R.adjoint = M.comp ((S.comp S.adjoint) ^ s)) :
    let B := S.comp S.adjoint
    ‖(R.adjoint.comp S) ((S.tikhonovNormalEquiv hε).symm (S.adjoint ((B ^ r) u))) -
        R.adjoint ((B ^ r) u)‖ ≤ ‖M‖ * ‖u‖ * ε ^ (r + s) := by
  intro B; have hB : 0 ≤ B := comp_adjoint_nonneg S; let eK := (S.adjoint).tikhonovNormalEquiv hε
  have heq1 : S ((S.tikhonovNormalEquiv hε).symm (S.adjoint ((B ^ r) u))) =
      B (eK.symm ((B ^ r) u)) :=
    congr_arg (fun T : K →L[ℝ] G ↦ S (T ((B ^ r) u))) (resolvent_adjoint_eq_adjoint_resolvent S hε)
  have hc_r := continuousOn_rpow_const B hr; have hc_s := continuousOn_rpow_const B hs
  have hmul_rpow : (B ^ s) * (B ^ r) = B ^ (r + s) := by
    rw [CFC.rpow_eq_cfc_real hB, CFC.rpow_eq_cfc_real hB, CFC.rpow_eq_cfc_real hB,
      ← cfc_mul (fun x ↦ x ^ s) (fun x ↦ x ^ r) B hc_s hc_r]
    refine cfc_congr fun x hx ↦ ?_; have hx0 := spectrum_nonneg_of_nonneg hB hx
    rcases eq_or_lt_of_le (add_nonneg hr hs) with h0 | hpos
    · simp [show r = 0 by linarith, show s = 0 by linarith]
    · rw [← Real.rpow_add' hx0 (by linarith : s + r ≠ 0), add_comm s r]
  have heq_err : (R.adjoint.comp S) ((S.tikhonovNormalEquiv hε).symm (S.adjoint ((B ^ r) u))) -
        R.adjoint ((B ^ r) u) =
      M ((B.comp eK.symm.toContinuousLinearMap - 1) ((B ^ (r + s)) u)) := by
    rw [ContinuousLinearMap.comp_apply, heq1, ← map_sub, hR, ContinuousLinearMap.comp_apply]
    congr 1; have hc_res := continuousOn_inv_add B hB hε
    have hBe : B * eK.symm.toContinuousLinearMap = cfc (fun x : ℝ ↦ x * (x + ε)⁻¹) B := by
      nth_rw 1 [(cfc_id' ℝ B).symm]
      rw [resolvent_comp_adjoint_eq_cfc S hε,
        ← cfc_mul (fun x ↦ x) (fun x ↦ (x + ε)⁻¹) B continuousOn_id hc_res]
    have hcomm1 : (B ^ s) * (B * eK.symm.toContinuousLinearMap) =
        (B * eK.symm.toContinuousLinearMap) * (B ^ s) := by
      rw [CFC.rpow_eq_cfc_real hB, hBe,
        ← cfc_mul (fun x ↦ x ^ s) (fun x ↦ x * (x + ε)⁻¹) B hc_s (continuousOn_id.mul hc_res),
        ← cfc_mul (fun x ↦ x * (x + ε)⁻¹) (fun x ↦ x ^ s) B (continuousOn_id.mul hc_res) hc_s]
      exact cfc_congr fun _ _ ↦ by ring
    have h1 := congr_arg (fun T : K →L[ℝ] K ↦ T ((B ^ r) u)) hcomm1
    change (B ^ s) (B (eK.symm ((B ^ r) u))) = B (eK.symm (((B ^ s) * (B ^ r)) u)) at h1
    rw [hmul_rpow] at h1; rw [map_sub, h1, ← mul_apply_eq_comp, hmul_rpow]; rfl
  rw [heq_err]; exact (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (norm_tikhonovBias_rpow_le S (add_nonneg hr hs) hrs hε u) (norm_nonneg M)).trans_eq (by ring))

/-- Corollary 2 approximation rate (`Chapter1.tex` L721, L981) for `r = α`, `s = β / 2`. -/
theorem norm_approxError_rpow_le_of_add_le_one (S : G →L[ℝ] K) (R : H →L[ℝ] K) (M : K →L[ℝ] H)
    {α β ε : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (u : K) (hR : R.adjoint = M.comp ((S.comp S.adjoint) ^ (β / 2))) :
    let B := S.comp S.adjoint
    ‖(R.adjoint.comp S) ((S.tikhonovNormalEquiv hε0).symm (S.adjoint ((B ^ α) u))) -
        R.adjoint ((B ^ α) u)‖ ≤ ‖M‖ * ‖u‖ * ε ^ ((α + β) / 2) :=
  (norm_approxError_rpow_le S R M hα (by positivity) (by linarith) hε0 u hR).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith))
      (by positivity))

/-- Approximation rate for `r = α / 2`, `s = β / 2` with `α + β ≤ 2` for all `ε > 0`. -/
theorem norm_approxError_rpow_le_of_add_le_two (S : G →L[ℝ] K) (R : H →L[ℝ] K) (M : K →L[ℝ] H)
    {α β ε : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 2) (hε0 : 0 < ε) (u : K)
    (hR : R.adjoint = M.comp ((S.comp S.adjoint) ^ (β / 2))) :
    let B := S.comp S.adjoint
    ‖(R.adjoint.comp S) ((S.tikhonovNormalEquiv hε0).symm (S.adjoint ((B ^ (α / 2)) u))) -
        R.adjoint ((B ^ (α / 2)) u)‖ ≤ ‖M‖ * ‖u‖ * ε ^ ((α + β) / 2) := by
  simpa [add_div] using
    norm_approxError_rpow_le S R M (by positivity) (by positivity) (by linarith) hε0 u hR
end SpectralSetup

/-- Deterministic rate-balancing algebra lemma for Corollary 2 (`Chapter1.tex` L721--724). -/
theorem corollary2_rate_balance {α β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    let d : ℝ := 1 + β + max (1 - α) α
    let ε : ℝ := c * (n : ℝ) ^ (-(1 / d))
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (n : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (min (-1 + α) (-1 / 2)) ≤ C₁ * (n : ℝ) ^ (-(α + β) / (2 * d)) ∧
      ε ^ ((α + β) / 2) ≤ C₂ * (n : ℝ) ^ (-(α + β) / (2 * d)) := by
  intro d ε
  have hmax : (1 / 2 : ℝ) ≤ max (1 - α) α := by
    rcases le_total α (1 / 2) with h | h <;>
      [exact le_trans (by linarith) (le_max_left _ _); exact le_trans h (le_max_right _ _)]
  have hd : 0 < d := by dsimp [d]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨c ^ min (-1 + α) (-1 / 2), c ^ ((α + β) / 2),
    Real.rpow_pos_of_pos hc _, Real.rpow_pos_of_pos hc _, le_of_eq ?_, le_of_eq ?_⟩
  · have hexp : (-1 / 2 : ℝ) + -(1 / d) * min (-1 + α) (-1 / 2) = -(α + β) / (2 * d) := by
      rcases le_total α (1 / 2) with h | h
      · have hd_eq : d = 1 + β + (1 - α) := by dsimp [d]; rw [max_eq_left (by linarith)]
        have hnz : 1 + β + (1 - α) ≠ 0 := by linarith
        rw [min_eq_left (by linarith), hd_eq]; field_simp [hd.ne', hnz]; ring
      · have hd_eq : d = 1 + β + α := by dsimp [d]; rw [max_eq_right (by linarith)]
        have hnz : 1 + β + α ≠ 0 := by linarith
        rw [min_eq_right (by linarith), hd_eq]; field_simp [hd.ne', hnz]; ring
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      mul_left_comm, ← Real.rpow_add hn_pos, hexp]
  · have hexp : -(1 / d) * ((α + β) / 2) = -(α + β) / (2 * d) := by field_simp [hd.ne']
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le, hexp]
end CFCRates

end
end Papers.arxiv_2306_11704
