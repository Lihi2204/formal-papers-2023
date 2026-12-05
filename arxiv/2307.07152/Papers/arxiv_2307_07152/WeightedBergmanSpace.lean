module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang,
"Minimum number-phase uncertainty states via weighted Bergman spaces",
arXiv:2307.07152 (v1), https://arxiv.org/abs/2307.07152.
Original paper copyright (c) 2023 Yi C. Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Weighted Bergman Hilbert Spaces and Orthonormal Monomial Basis

Constructs the probability-normalized weighted Bergman measure `Complex.weightedBergmanProbMeasure`
on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ for weight parameter
$\lambda > 1$, the weighted Bergman Hilbert space `Complex.WeightedBergmanHilbert`
($\mathcal{H}_\lambda(\mathbb{D})$) with inner product
$$
  \langle f, g \rangle = \frac{\lambda - 1}{\pi} \iint_{\mathbb{D}} \overline{f(z)}\, g(z)\,
    (1 - |z|^2)^{\lambda - 2}\, \mathrm{d}A(z),
$$
the orthonormal monomial Hilbert basis `Complex.bergmanBasis`
$$
  e_n(z) = \sqrt{\frac{\Gamma(n + \lambda)}{n!\, \Gamma(\lambda)}}\, z^n \qquad (n \ge 0),
$$
Taylor and term-by-term derivative expansions along `Complex.bergmanBasis`, the Gamma weight factor
`Complex.bergmanWeightFactor`
$$
  G_\lambda(n, k) = \frac{(n + k)!}{n!}\, \frac{\Gamma(n + \lambda)}{\Gamma(n + k + \lambda)},
$$
and the contractive multiplication operators `Complex.WeightedBergmanHilbert.mulPowCLM` sending
$f(z) \mapsto z^k f(z)$ on $\mathcal{H}_\lambda(\mathbb{D})$.

## Main declarations

* `Papers.arxiv_2307_07152.weightedBergmanProbMeasure`,
  `Papers.arxiv_2307_07152.instIsProbabilityMeasureWeightedBergmanProbMeasure`,
  `Papers.arxiv_2307_07152.ae_mem_ball_weightedBergmanProbMeasure`,
  `Papers.arxiv_2307_07152.integral_weightedBergmanProbMeasure_eq_setIntegral_ball`:
  probability-normalized weighted area measure
  $\frac{\lambda - 1}{\pi} (1 - |z|^2)^{\lambda - 2}\, \mathrm{d}x\, \mathrm{d}y$ on $\mathbb{D}$.
* `Papers.arxiv_2307_07152.WeightedBergmanHilbert`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.toL2`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.equivDiskWeightedBergman`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.instCompleteSpace`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.inner_eq_integral_prob`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.inner_eq_setIntegral_ball`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.norm_sq_eq_setIntegral_ball`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.evalCLM`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.taylorCoeffCLM`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.hasSum_taylorCoeffCLM_mul_pow`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.ext_of_taylorCoeffCLM_eq`:
  weighted Bergman Hilbert space $\mathcal{H}_\lambda(\mathbb{D})$, canonical linear isometry into
  $L^2$, topological isomorphism with $A_{\lambda - 2}^2(\mathbb{D})$, area-integral inner-product
  and norm identities, and bounded evaluation and Taylor functionals.
* `Papers.arxiv_2307_07152.bergmanBasisCoeff`,
  `Papers.arxiv_2307_07152.tendsto_bergmanBasisCoeff_nhdsGT_one`,
  `Papers.arxiv_2307_07152.bergmanBasis`,
  `Papers.arxiv_2307_07152.bergmanBasis_apply_of_mem`,
  `Papers.arxiv_2307_07152.taylorCoeffCLM_eq_inner_bergmanBasis`,
  `Papers.arxiv_2307_07152.apply_zero_eq_inner_bergmanBasis_zero`,
  `Papers.arxiv_2307_07152.hasSum_inner_bergmanBasis_mul`,
  `Papers.arxiv_2307_07152.hasSum_nat_mul_inner_bergmanBasis`:
  orthonormal monomial `HilbertBasis` $\{e_n\}_{n \ge 0}$ of $\mathcal{H}_\lambda(\mathbb{D})$,
  its Hardy limit $\lambda \to 1^+$, and Taylor and $z f'(z)$ basis series expansions on
  $\mathbb{D}$.
* `Papers.arxiv_2307_07152.bergmanWeightFactor`,
  `Papers.arxiv_2307_07152.bergmanWeightFactor_le_one`,
  `Papers.arxiv_2307_07152.bergmanWeightFactor_succ_div`,
  `Papers.arxiv_2307_07152.bergmanWeightFactor_lt_succ`,
  `Papers.arxiv_2307_07152.tendsto_bergmanWeightFactor_nhdsGT_one`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.mulPowCLM`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.norm_mulPowCLM_apply_le`,
  `Papers.arxiv_2307_07152.WeightedBergmanHilbert.mulPowCLM_bergmanBasis`:
  Gamma weight factor $G_\lambda(n, k)$ and contractive multiplication by $z^k$ on
  $\mathcal{H}_\lambda(\mathbb{D})$.

## Source correspondence

* `arXiv:2307.07152v1`, Section 1 (Introduction):
  - Weighted Bergman Hilbert space $\mathcal{H}_\lambda(\mathbb{D})$ ($\lambda > 1$) and probability
    normalization: `weightedBergmanProbMeasure`, `WeightedBergmanHilbert`,
    `WeightedBergmanHilbert.inner_eq_setIntegral_ball`,
    `WeightedBergmanHilbert.norm_sq_eq_setIntegral_ball`.
  - Orthonormal monomial basis $\{e_n\}_{n \ge 0}$ and Hardy-space $\lambda \to 1^+$ limit of
    coefficients: `bergmanBasisCoeff`, `bergmanBasis`,
    `tendsto_bergmanBasisCoeff_nhdsGT_one`.
  - Differential representation $z \frac{\partial}{\partial z} f(z)$ on basis expansions and
    multiplication by $z^k$: `hasSum_nat_mul_inner_bergmanBasis`,
    `WeightedBergmanHilbert.mulPowCLM`.
* `arXiv:2307.07152v1`, Section 2 (Proof of `\label{thm:main}`):
  - Gamma weight factor $G(n, k)$ and its $\lambda = 1$ specialization and $\lambda \to 1^+$ limit:
    `bergmanWeightFactor`, `bergmanWeightFactor_one_left`,
    `tendsto_bergmanWeightFactor_nhdsGT_one`,
    `WeightedBergmanHilbert.mulPowCLM_bergmanBasis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_07152

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Probability-Normalized Weighted Bergman Measure -/

section WeightedBergmanProbMeasure

/-- The probability-normalized weighted Bergman measure
$\mathrm{d}\mu_\lambda(z) = \frac{\lambda - 1}{\pi} (1 - |z|^2)^{\lambda - 2}\,
\mathrm{d}x\, \mathrm{d}y$ on the open unit disc `Metric.ball (0 : ℂ) 1` for $\lambda > 1$. -/
def weightedBergmanProbMeasure (lam : ℝ) : Measure ℂ :=
  ENNReal.ofReal (lam - 1) • weightedDiskAreaMeasure (lam - 2)

/-- Definitional expansion of `weightedBergmanProbMeasure`. -/
theorem weightedBergmanProbMeasure_def (lam : ℝ) :
    weightedBergmanProbMeasure lam =
      ENNReal.ofReal (lam - 1) • weightedDiskAreaMeasure (lam - 2) :=
  rfl

/-- Lift `Fact (1 < lam)` to `Fact (-1 < lam - 2)` for compatibility with
`Complex.weightedDiskAreaMeasure (lam - 2)` and `Complex.DiskWeightedBergmanSpace 2 (lam - 2)`. -/
scoped instance instFactNegOneLtSubTwo (lam : ℝ) [Fact (1 < lam)] : Fact (-1 < lam - 2) :=
  ⟨by linarith [(Fact.out : 1 < lam)]⟩

/-- For `1 < lam`, `Complex.weightedBergmanProbMeasure lam` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureWeightedBergmanProbMeasure (lam : ℝ) [Fact (1 < lam)] :
    IsProbabilityMeasure (weightedBergmanProbMeasure lam) := ⟨by
  have hsub : 0 < lam - 1 := by linarith [(Fact.out : 1 < lam)]
  rw [weightedBergmanProbMeasure_def, smul_apply, smul_eq_mul,
    weightedDiskAreaMeasure_univ (lam - 2), show lam - 2 + 1 = lam - 1 by ring,
    ← ENNReal.ofReal_mul hsub.le, mul_one_div_cancel hsub.ne', ENNReal.ofReal_one]⟩

/-- `Complex.weightedBergmanProbMeasure lam` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_weightedBergmanProbMeasure (lam : ℝ) :
    ∀ᵐ z ∂weightedBergmanProbMeasure lam, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, weightedBergmanProbMeasure_def, smul_apply, smul_eq_mul,
    ae_iff.mp (ae_mem_ball_weightedDiskAreaMeasure (lam - 2)), mul_zero]

/-- Bochner integration against `Complex.weightedBergmanProbMeasure lam` (`1 < lam`) equals
`((lam - 1) / Real.pi)` times Lebesgue integration over `Metric.ball (0 : ℂ) 1` weighted by
`(1 - ‖z‖ ^ 2) ^ (lam - 2)`. -/
theorem integral_weightedBergmanProbMeasure_eq_setIntegral_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : ℝ) [Fact (1 < lam)] (g : ℂ → E) :
    ∫ z, g z ∂weightedBergmanProbMeasure lam =
      ((lam - 1) / Real.pi) •
        ∫ z in ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ (lam - 2)) • g z := by
  have hsub : 0 ≤ lam - 1 := by linarith [(Fact.out : 1 < lam)]
  rw [weightedBergmanProbMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hsub,
    integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_smul, div_eq_mul_inv]

end WeightedBergmanProbMeasure

/-! ### 2. Weighted Bergman Hilbert Space $\mathcal{H}_\lambda(\mathbb{D})$ -/

/-- The weighted Bergman Hilbert space $\mathcal{H}_\lambda(\mathbb{D})$ ($\lambda > 1$) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside
`Metric.ball (0 : ℂ) 1`) belonging to $L^2(\mathbb{D}, \mathrm{d}\mu_\lambda)$, where
$\mathrm{d}\mu_\lambda$ is `Complex.weightedBergmanProbMeasure lam`. -/
structure WeightedBergmanHilbert (lam : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Square-integrability with respect to `Complex.weightedBergmanProbMeasure lam`. -/
  memLp' : MemLp toFun 2 (weightedBergmanProbMeasure lam)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedBergmanHilbert

section BasicAPI

variable {lam : ℝ}

/-- `FunLike` instance viewing an element of `WeightedBergmanHilbert lam` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (WeightedBergmanHilbert lam) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (weightedBergmanProbMeasure lam))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : WeightedBergmanHilbert lam) z = f z :=
  rfl

/-- Every element of `WeightedBergmanHilbert lam` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedBergmanHilbert lam) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `WeightedBergmanHilbert lam` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : WeightedBergmanHilbert lam) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `WeightedBergmanHilbert lam` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedBergmanHilbert lam) :
    ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `WeightedBergmanHilbert lam` belongs to
`MemLp _ 2 (weightedBergmanProbMeasure lam)`. -/
theorem memLp (f : WeightedBergmanHilbert lam) :
    MemLp f 2 (weightedBergmanProbMeasure lam) :=
  f.memLp'

/-- For `f : WeightedBergmanHilbert lam`, `z ↦ ‖f z‖ ^ 2` is integrable against
`weightedBergmanProbMeasure lam`. -/
theorem integrable_norm_sq_prob (f : WeightedBergmanHilbert lam) :
    Integrable (fun z ↦ ‖f z‖ ^ 2) (weightedBergmanProbMeasure lam) :=
  (memLp_two_iff_integrable_sq_norm f.memLp.aestronglyMeasurable).mp f.memLp

/-- Every element of `WeightedBergmanHilbert lam` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : WeightedBergmanHilbert lam) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `WeightedBergmanHilbert lam` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : WeightedBergmanHilbert lam}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Construct an element of `WeightedBergmanHilbert lam` from any holomorphic `L²` function on
the open unit disc by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
def mkOfDifferentiableOn (lam : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (weightedBergmanProbMeasure lam)) :
    WeightedBergmanHilbert lam where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <|
    (ae_mem_ball_weightedBergmanProbMeasure lam).mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `WeightedBergmanHilbert.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (lam : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (weightedBergmanProbMeasure lam)) (z : ℂ) :
    mkOfDifferentiableOn lam f hf hm z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (lam : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (weightedBergmanProbMeasure lam))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn lam f hf hm z = f z :=
  indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedBergmanHilbert.mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (lam : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (weightedBergmanProbMeasure lam))
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn lam f hf hm z = 0 :=
  indicator_of_notMem hz f

/-- Zero element of `WeightedBergmanHilbert lam`. -/
instance instZero : Zero (WeightedBergmanHilbert lam) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

/-- Pointwise addition on `WeightedBergmanHilbert lam`. -/
instance instAdd : Add (WeightedBergmanHilbert lam) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

/-- Pointwise negation on `WeightedBergmanHilbert lam`. -/
instance instNeg : Neg (WeightedBergmanHilbert lam) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

/-- Pointwise subtraction on `WeightedBergmanHilbert lam`. -/
instance instSub : Sub (WeightedBergmanHilbert lam) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeightedBergmanHilbert lam`. -/
instance instSMulComplex : SMul ℂ (WeightedBergmanHilbert lam) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedBergmanHilbert lam) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : WeightedBergmanHilbert lam) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : WeightedBergmanHilbert lam) (z : ℂ) :
    (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : WeightedBergmanHilbert lam) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedBergmanHilbert lam) (z : ℂ) :
    (c • f) z = c * f z := rfl

/-- `AddCommGroup` structure on `WeightedBergmanHilbert lam`. -/
instance instAddCommGroup : AddCommGroup (WeightedBergmanHilbert lam) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `WeightedBergmanHilbert lam`. -/
instance instModuleComplex : Module ℂ (WeightedBergmanHilbert lam) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `WeightedBergmanHilbert lam`. -/
instance instModuleReal : Module ℝ (WeightedBergmanHilbert lam) :=
  Module.complexToReal (WeightedBergmanHilbert lam)

/-- Scalar tower `ℝ → ℂ → WeightedBergmanHilbert lam`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (WeightedBergmanHilbert lam) :=
  IsScalarTower.complexToReal

@[simp, grind =]
theorem real_smul_apply (c : ℝ) (f : WeightedBergmanHilbert lam) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z :=
  rfl

/-- The canonical `ℂ`-linear map embedding `WeightedBergmanHilbert lam` into
`Lp ℂ 2 (weightedBergmanProbMeasure lam)`. -/
def toL2LinearMap (lam : ℝ) :
    WeightedBergmanHilbert lam →ₗ[ℂ] Lp ℂ 2 (weightedBergmanProbMeasure lam) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

end BasicAPI

section HilbertStructure

/-- Transfer `MemLp _ 2 (weightedBergmanProbMeasure lam)` to
`MemLp _ (ENNReal.ofReal 2) (weightedDiskAreaMeasure (lam - 2))` for `1 < lam`. -/
theorem memLp_weightedDiskAreaMeasure {lam : ℝ} [Fact (1 < lam)] {f : ℂ → ℂ}
    (hf : MemLp f 2 (weightedBergmanProbMeasure lam)) :
    MemLp f (ENNReal.ofReal 2) (weightedDiskAreaMeasure (lam - 2)) := by
  have hsub : 0 < lam - 1 := by linarith [(Fact.out : 1 < lam)]
  have hc0 : ENNReal.ofReal (lam - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hsub).ne'
  have hmeas_eq : (ENNReal.ofReal (lam - 1))⁻¹ • weightedBergmanProbMeasure lam =
      weightedDiskAreaMeasure (lam - 2) := by
    rw [weightedBergmanProbMeasure_def, smul_smul,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
  rw [ENNReal.ofReal_ofNat, ← hmeas_eq]
  exact hf.smul_measure (ENNReal.inv_ne_top.mpr hc0)

/-- Transfer `MemLp _ (ENNReal.ofReal 2) (weightedDiskAreaMeasure (lam - 2))` to
`MemLp _ 2 (weightedBergmanProbMeasure lam)`. -/
theorem memLp_weightedBergmanProbMeasure_of_disk {lam : ℝ} {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) (weightedDiskAreaMeasure (lam - 2))) :
    MemLp f 2 (weightedBergmanProbMeasure lam) := by
  rw [ENNReal.ofReal_ofNat] at hf
  rw [weightedBergmanProbMeasure_def]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- For `1 < lam`, `WeightedBergmanHilbert.toL2LinearMap lam` is injective. -/
theorem toL2LinearMap_injective (lam : ℝ) [Fact (1 < lam)] :
    Function.Injective (toL2LinearMap lam) := by
  intro f g hfg
  have hsub : 0 < lam - 1 := by linarith [(Fact.out : 1 < lam)]
  have hc0 : ENNReal.ofReal (lam - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hsub).ne'
  have hcoe : ((f.memLp.toLp f : Lp ℂ 2 (weightedBergmanProbMeasure lam)) : ℂ → ℂ) =
      ((g.memLp.toLp g : Lp ℂ 2 (weightedBergmanProbMeasure lam)) : ℂ → ℂ) := by
    change ((toL2LinearMap lam f : Lp ℂ 2 (weightedBergmanProbMeasure lam)) : ℂ → ℂ) =
      ((toL2LinearMap lam g : Lp ℂ 2 (weightedBergmanProbMeasure lam)) : ℂ → ℂ)
    rw [hfg]
  have hae_prob : (f : ℂ → ℂ) =ᵐ[weightedBergmanProbMeasure lam] (g : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg, hcoe]
  rw [weightedBergmanProbMeasure_def] at hae_prob
  have hae_disk : (f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure (lam - 2)] (g : ℂ → ℂ) :=
    Measure.absolutelyContinuous_smul hc0 hae_prob
  let f' : DiskWeightedBergmanSpace 2 (lam - 2) :=
    ⟨f, f.differentiableOn, memLp_weightedDiskAreaMeasure f.memLp, f.eq_zero_of_notMem'⟩
  let g' : DiskWeightedBergmanSpace 2 (lam - 2) :=
    ⟨g, g.differentiableOn, memLp_weightedDiskAreaMeasure g.memLp, g.eq_zero_of_notMem'⟩
  have hlp : DiskWeightedBergmanSpace.toLp 2 (lam - 2) f' =
      DiskWeightedBergmanSpace.toLp 2 (lam - 2) g' := by
    apply Lp.ext
    filter_upwards [f'.toLp_coeFn_ae, g'.toLp_coeFn_ae, hae_disk] with z hf' hg' hfg_z
    rw [hf', hg']; exact hfg_z
  have heq := (DiskWeightedBergmanSpace.toLp 2 (lam - 2)).injective hlp
  ext z _
  exact congrArg (fun u : DiskWeightedBergmanSpace 2 (lam - 2) ↦ u z) heq

/-- `NormedAddCommGroup` structure on `WeightedBergmanHilbert lam` (`1 < lam`) induced by its
embedding into `Lp ℂ 2 (weightedBergmanProbMeasure lam)`. -/
instance instNormedAddCommGroup {lam : ℝ} [Fact (1 < lam)] :
    NormedAddCommGroup (WeightedBergmanHilbert lam) :=
  NormedAddCommGroup.induced (WeightedBergmanHilbert lam)
    (Lp ℂ 2 (weightedBergmanProbMeasure lam))
    (toL2LinearMap lam).toAddMonoidHom (toL2LinearMap_injective lam)

/-- Complex `InnerProductSpace` structure on `WeightedBergmanHilbert lam` (`1 < lam`) induced
directly from `Lp ℂ 2 (weightedBergmanProbMeasure lam)` via `toL2LinearMap lam`. -/
instance instInnerProductSpace {lam : ℝ} [Fact (1 < lam)] :
    InnerProductSpace ℂ (WeightedBergmanHilbert lam) :=
  InnerProductSpace.induced (toL2LinearMap lam)

/-- The canonical linear isometry embedding `WeightedBergmanHilbert lam` into
`Lp ℂ 2 (weightedBergmanProbMeasure lam)` for `1 < lam`. -/
def toL2 (lam : ℝ) [Fact (1 < lam)] :
    WeightedBergmanHilbert lam →ₗᵢ[ℂ] Lp ℂ 2 (weightedBergmanProbMeasure lam) where
  toLinearMap := toL2LinearMap lam
  norm_map' _ := rfl

end HilbertStructure

section IntegralAndEquivAPI

variable {lam : ℝ} [Fact (1 < lam)]

/-- Definitional expansion of `WeightedBergmanHilbert.toL2`. -/
theorem toL2_def (f : WeightedBergmanHilbert lam) :
    toL2 lam f = f.memLp.toLp f :=
  rfl

/-- `toL2 lam f` agrees almost everywhere with `f` under `weightedBergmanProbMeasure lam`. -/
theorem toL2_coeFn_ae (f : WeightedBergmanHilbert lam) :
    (toL2 lam f : ℂ → ℂ) =ᵐ[weightedBergmanProbMeasure lam] f :=
  f.memLp.coeFn_toLp

@[simp]
theorem inner_toL2 (f g : WeightedBergmanHilbert lam) :
    ⟪toL2 lam f, toL2 lam g⟫_ℂ = ⟪f, g⟫_ℂ :=
  rfl

/-- For `f, g : WeightedBergmanHilbert lam`, `z ↦ starRingEnd ℂ (f z) * g z` is integrable against
`weightedBergmanProbMeasure lam`. -/
theorem integrable_conj_mul_prob (f g : WeightedBergmanHilbert lam) :
    Integrable (fun z ↦ starRingEnd ℂ (f z) * g z) (weightedBergmanProbMeasure lam) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (toL2 lam f) (toL2 lam g)).congr ?_
  filter_upwards [f.toL2_coeFn_ae, g.toL2_coeFn_ae] with z hf hg
  change ⟪(toL2 lam f : ℂ → ℂ) z, (toL2 lam g : ℂ → ℂ) z⟫_ℂ = starRingEnd ℂ (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Inner product on `WeightedBergmanHilbert lam` as an integral against
`weightedBergmanProbMeasure lam`. -/
theorem inner_eq_integral_prob (f g : WeightedBergmanHilbert lam) :
    ⟪f, g⟫_ℂ = ∫ z, starRingEnd ℂ (f z) * g z ∂weightedBergmanProbMeasure lam := by
  rw [← inner_toL2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.toL2_coeFn_ae, g.toL2_coeFn_ae] with z hf hg
  change ⟪(toL2 lam f : ℂ → ℂ) z, (toL2 lam g : ℂ → ℂ) z⟫_ℂ = starRingEnd ℂ (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Squared norm on `WeightedBergmanHilbert lam` as an integral against
`weightedBergmanProbMeasure lam`. -/
theorem norm_sq_eq_integral_prob (f : WeightedBergmanHilbert lam) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂weightedBergmanProbMeasure lam := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_integral_prob, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (f.integrable_conj_mul_prob f)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.reCLM_apply]
  exact Complex.ofReal_re _

/-- Explicit area-integral formula on `Metric.ball (0 : ℂ) 1` for the inner product on
`WeightedBergmanHilbert lam`. -/
theorem inner_eq_setIntegral_ball (f g : WeightedBergmanHilbert lam) :
    ⟪f, g⟫_ℂ = (((lam - 1) / Real.pi : ℝ) : ℂ) *
      ∫ z in ball (0 : ℂ) 1,
        starRingEnd ℂ (f z) * g z * (((1 - ‖z‖ ^ 2) ^ (lam - 2) : ℝ) : ℂ) := by
  rw [inner_eq_integral_prob, integral_weightedBergmanProbMeasure_eq_setIntegral_ball,
    Complex.real_smul]
  congr 1
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- Explicit area-integral formula on `Metric.ball (0 : ℂ) 1` for the squared norm on
`WeightedBergmanHilbert lam`. -/
theorem norm_sq_eq_setIntegral_ball (f : WeightedBergmanHilbert lam) :
    ‖f‖ ^ 2 = (lam - 1) / Real.pi *
      ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ (lam - 2) := by
  rw [norm_sq_eq_integral_prob, integral_weightedBergmanProbMeasure_eq_setIntegral_ball,
    smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

end IntegralAndEquivAPI

section EquivDiskWeightedBergman

variable (lam : ℝ) [Fact (1 < lam)]

private lemma norm_sq_eq_lam_sub_one_mul_raw (f : WeightedBergmanHilbert lam) :
    ‖f‖ ^ 2 = (lam - 1) * ‖(⟨f, f.differentiableOn, memLp_weightedDiskAreaMeasure f.memLp,
      f.eq_zero_of_notMem'⟩ : DiskWeightedBergmanSpace 2 (lam - 2))‖ ^ 2 := by
  have hsub : 0 ≤ lam - 1 := by linarith [(Fact.out : 1 < lam)]
  rw [norm_sq_eq_integral_prob, weightedBergmanProbMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal hsub, smul_eq_mul]
  congr 1
  let g : DiskWeightedBergmanSpace 2 (lam - 2) :=
    ⟨f, f.differentiableOn, memLp_weightedDiskAreaMeasure f.memLp, f.eq_zero_of_notMem'⟩
  have hrpow := g.norm_rpow_eq_integral
  rw [Real.rpow_two] at hrpow
  rw [hrpow]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change ‖f z‖ ^ 2 = ‖f z‖ ^ (2 : ℝ)
  rw [Real.rpow_two]

/-- Continuous `ℂ`-linear equivalence identifying `WeightedBergmanHilbert lam` (`1 < lam`) with
`DiskWeightedBergmanSpace 2 (lam - 2)` via the underlying holomorphic functions, rescaling squared
norms by `lam - 1`. -/
def equivDiskWeightedBergman :
    WeightedBergmanHilbert lam ≃L[ℂ] DiskWeightedBergmanSpace 2 (lam - 2) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      ({ toFun := fun f ↦
           ⟨f, f.differentiableOn, memLp_weightedDiskAreaMeasure f.memLp, f.eq_zero_of_notMem'⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        WeightedBergmanHilbert lam →ₗ[ℂ] DiskWeightedBergmanSpace 2 (lam - 2))
      (Real.sqrt (lam - 1))⁻¹
      fun f ↦ by
        have hsub : 0 < lam - 1 := by linarith [(Fact.out : 1 < lam)]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt hsub.le, norm_sq_eq_lam_sub_one_mul_raw lam f,
          inv_mul_cancel_left₀ hsub.ne']
        exact le_rfl)
    (LinearMap.mkContinuous
      ({ toFun := fun g ↦
           ⟨g, g.differentiableOn, memLp_weightedBergmanProbMeasure_of_disk g.memLp,
             g.eq_zero_of_notMem'⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        DiskWeightedBergmanSpace 2 (lam - 2) →ₗ[ℂ] WeightedBergmanHilbert lam)
      (Real.sqrt (lam - 1))
      fun g ↦ by
        have hsub : 0 < lam - 1 := by linarith [(Fact.out : 1 < lam)]
        let f : WeightedBergmanHilbert lam :=
          ⟨g, g.differentiableOn, memLp_weightedBergmanProbMeasure_of_disk g.memLp,
            g.eq_zero_of_notMem'⟩
        change ‖f‖ ≤ Real.sqrt (lam - 1) * ‖g‖
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt hsub.le, norm_sq_eq_lam_sub_one_mul_raw lam f]
        exact le_rfl)
    (fun f ↦ by cases f; rfl)
    (fun g ↦ by cases g; rfl)

end EquivDiskWeightedBergman

section EquivAndFunctionalsAPI

variable {lam : ℝ} [Fact (1 < lam)]

@[simp, grind =]
theorem coe_equivDiskWeightedBergman (f : WeightedBergmanHilbert lam) :
    (equivDiskWeightedBergman lam f : ℂ → ℂ) = f :=
  rfl

@[simp, grind =]
theorem equivDiskWeightedBergman_apply (f : WeightedBergmanHilbert lam) (z : ℂ) :
    equivDiskWeightedBergman lam f z = f z :=
  rfl

@[simp, grind =]
theorem coe_equivDiskWeightedBergman_symm (g : DiskWeightedBergmanSpace 2 (lam - 2)) :
    ((equivDiskWeightedBergman lam).symm g : ℂ → ℂ) = g :=
  rfl

@[simp, grind =]
theorem equivDiskWeightedBergman_symm_apply (g : DiskWeightedBergmanSpace 2 (lam - 2)) (z : ℂ) :
    (equivDiskWeightedBergman lam).symm g z = g z :=
  rfl

/-- Exact norm-square scaling relation between `WeightedBergmanHilbert lam` and
`DiskWeightedBergmanSpace 2 (lam - 2)`:
`‖f‖ ^ 2 = (lam - 1) * ‖equivDiskWeightedBergman lam f‖ ^ 2`. -/
theorem norm_sq_equivDiskWeightedBergman (f : WeightedBergmanHilbert lam) :
    ‖f‖ ^ 2 = (lam - 1) * ‖equivDiskWeightedBergman lam f‖ ^ 2 :=
  norm_sq_eq_lam_sub_one_mul_raw lam f

/-- `WeightedBergmanHilbert lam` (`1 < lam`) is a complete normed space (Hilbert space). -/
instance instCompleteSpace : CompleteSpace (WeightedBergmanHilbert lam) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((equivDiskWeightedBergman lam).toContinuousLinearMap.uniformContinuous.comp_cauchySeq hf)
  refine ⟨(equivDiskWeightedBergman lam).symm u, ?_⟩
  simpa [Function.comp_def] using
    ((equivDiskWeightedBergman lam).symm.continuous.tendsto u).comp hu

/-- `WeightedBergmanHilbert lam` (`1 < lam`) is nontrivial. -/
instance instNontrivial : Nontrivial (WeightedBergmanHilbert lam) :=
  (equivDiskWeightedBergman lam).surjective.nontrivial

end EquivAndFunctionalsAPI

section Functionals

variable (lam : ℝ) [Fact (1 < lam)]

/-- Bounded point-evaluation functional `f ↦ f z` on `WeightedBergmanHilbert lam` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : WeightedBergmanHilbert lam →L[ℂ] ℂ :=
  (DiskWeightedBergmanSpace.evalCLM 2 (lam - 2) z hz).comp
    (equivDiskWeightedBergman lam).toContinuousLinearMap

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0` on
`WeightedBergmanHilbert lam`. -/
def taylorCoeffCLM (n : ℕ) : WeightedBergmanHilbert lam →L[ℂ] ℂ :=
  (DiskWeightedBergmanSpace.taylorCoeffCLM 2 (lam - 2) n).comp
    (equivDiskWeightedBergman lam).toContinuousLinearMap

end Functionals

section FunctionalLemmas

variable {lam : ℝ} [Fact (1 < lam)]

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : WeightedBergmanHilbert lam) :
    evalCLM lam z hz f = f z :=
  rfl

@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : WeightedBergmanHilbert lam) :
    taylorCoeffCLM lam n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

/-- Every `f : WeightedBergmanHilbert lam` is represented on `Metric.ball (0 : ℂ) 1` by its Taylor
series with coefficients `taylorCoeffCLM lam n f`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : WeightedBergmanHilbert lam) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM lam n f * z ^ n) (f z) :=
  (equivDiskWeightedBergman lam f).hasSum_taylorCoeffCLM_mul_pow hz

/-- Two elements of `WeightedBergmanHilbert lam` with identical Taylor coefficients at `0` are
equal. -/
theorem ext_of_taylorCoeffCLM_eq {f g : WeightedBergmanHilbert lam}
    (h : ∀ n : ℕ, taylorCoeffCLM lam n f = taylorCoeffCLM lam n g) : f = g :=
  (equivDiskWeightedBergman lam).injective (DiskWeightedBergmanSpace.ext_of_taylorCoeffCLM_eq h)

end FunctionalLemmas

end WeightedBergmanHilbert

/-! ### 3. Orthonormal Monomial Basis `bergmanBasis` -/

section BergmanBasisCoeff

/-- Normalization coefficient $\sqrt{\Gamma(n + \lambda) / (n!\, \Gamma(\lambda))}$ of the `n`-th
orthonormal monomial in `WeightedBergmanHilbert lam`. -/
def bergmanBasisCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.Gamma ((n : ℝ) + lam) / ((n.factorial : ℝ) * Real.Gamma lam))

/-- Definitional expansion of `Complex.bergmanBasisCoeff`. -/
theorem bergmanBasisCoeff_def (lam : ℝ) (n : ℕ) :
    bergmanBasisCoeff lam n =
      Real.sqrt (Real.Gamma ((n : ℝ) + lam) / ((n.factorial : ℝ) * Real.Gamma lam)) :=
  rfl

/-- For `0 < lam`, `bergmanBasisCoeff lam n` is strictly positive. -/
theorem bergmanBasisCoeff_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < bergmanBasisCoeff lam n := by
  rw [bergmanBasisCoeff_def]
  have hnlam : 0 < (n : ℝ) + lam := by positivity
  have hG1 : 0 < Real.Gamma ((n : ℝ) + lam) := Real.Gamma_pos_of_pos hnlam
  have hG2 : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact Real.sqrt_pos.mpr (div_pos hG1 (mul_pos hfac hG2))

@[simp]
theorem bergmanBasisCoeff_zero {lam : ℝ} (hlam : 0 < lam) :
    bergmanBasisCoeff lam 0 = 1 := by
  rw [bergmanBasisCoeff_def]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [div_self (Real.Gamma_pos_of_pos hlam).ne', Real.sqrt_one]

@[simp]
theorem bergmanBasisCoeff_one (n : ℕ) :
    bergmanBasisCoeff 1 n = 1 := by
  rw [bergmanBasisCoeff_def, Real.Gamma_nat_eq_factorial n, Real.Gamma_one, mul_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Real.sqrt_one]

private lemma continuousAt_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt

/-- As `lam → 1⁺`, the weighted Bergman monomial normalization `bergmanBasisCoeff lam n` converges
to the Hardy-space coefficient `1`. -/
theorem tendsto_bergmanBasisCoeff_nhdsGT_one (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ bergmanBasisCoeff lam n) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hcont_num : ContinuousAt (fun lam : ℝ ↦ Real.Gamma ((n : ℝ) + lam)) 1 :=
    (continuousAt_gamma_of_pos (by positivity)).comp
      (continuous_const.add continuous_id).continuousAt
  have hcont_den : ContinuousAt (fun lam : ℝ ↦ (n.factorial : ℝ) * Real.Gamma lam) 1 :=
    continuousAt_const.mul (continuousAt_gamma_of_pos zero_lt_one)
  have hden_ne : (n.factorial : ℝ) * Real.Gamma 1 ≠ 0 := by
    rw [Real.Gamma_one, mul_one]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcont : ContinuousAt (fun lam : ℝ ↦ bergmanBasisCoeff lam n) 1 :=
    Real.continuous_sqrt.continuousAt.comp (hcont_num.div hcont_den hden_ne)
  simpa only [bergmanBasisCoeff_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end BergmanBasisCoeff

section BergmanBasis

/-- The `n`-th normalized monomial
$e_n(z) = \sqrt{\Gamma(n + \lambda) / (n!\, \Gamma(\lambda))}\, z^n$ in
`WeightedBergmanHilbert lam` (`1 < lam`). -/
def bergmanMonomial (lam : ℝ) [Fact (1 < lam)] (n : ℕ) : WeightedBergmanHilbert lam :=
  (bergmanBasisCoeff lam n : ℂ) •
    (WeightedBergmanHilbert.equivDiskWeightedBergman lam).symm
      (DiskWeightedBergmanSpace.monomial 2 (lam - 2) n)

/-- Definitional expansion of `Complex.bergmanMonomial`. -/
theorem bergmanMonomial_def (lam : ℝ) [Fact (1 < lam)] (n : ℕ) :
    bergmanMonomial lam n =
      (bergmanBasisCoeff lam n : ℂ) •
        (WeightedBergmanHilbert.equivDiskWeightedBergman lam).symm
          (DiskWeightedBergmanSpace.monomial 2 (lam - 2) n) :=
  rfl

@[simp, grind =]
theorem bergmanMonomial_apply_of_mem (lam : ℝ) [Fact (1 < lam)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanMonomial lam n z = (bergmanBasisCoeff lam n : ℂ) * z ^ n := by
  simp [bergmanMonomial_def, hz]

private lemma circleAverage_star_pow_mul_pow_of_ne {m n : ℕ} (hmn : m ≠ n) (r : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r = 0 := by
  rw [Real.circleAverage_def]
  have hpt : ∀ θ : ℝ, star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
      ((r ^ (m + n) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ) := fun θ ↦ by
    have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
    have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_r, hexp]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
          ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
        ((r : ℂ) ^ m * (r : ℂ) ^ n) *
          (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
      ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hnm_int : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
  have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hnm_int) Complex.I_ne_zero
  rw [integral_exp_mul_complex hne]
  have hper : Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) =
      1 := by
    rw [show (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
      (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero,
    smul_zero]

private lemma norm_bergmanMonomial (lam : ℝ) [Fact (1 < lam)] (n : ℕ) :
    ‖bergmanMonomial lam n‖ = 1 := by
  have hlam1 : 1 < lam := Fact.out
  have hlam0 : 0 < lam := by linarith
  have hsub : 0 < lam - 1 := by linarith
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, bergmanMonomial_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (bergmanBasisCoeff_pos hlam0 n).le, mul_pow,
    WeightedBergmanHilbert.norm_sq_equivDiskWeightedBergman,
    ContinuousLinearEquiv.apply_symm_apply]
  have hrpow := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := lam - 2) n
  rw [Real.rpow_two, show (n : ℝ) * 2 / 2 + 1 = (n : ℝ) + 1 by ring,
    show lam - 2 + 1 = lam - 1 by ring,
    show (n : ℝ) * 2 / 2 + (lam - 2) + 2 = (n : ℝ) + lam by ring,
    Real.Gamma_nat_eq_factorial n] at hrpow
  rw [hrpow, bergmanBasisCoeff_def, Real.sq_sqrt (by
    have := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + lam by positivity)
    have := Real.Gamma_pos_of_pos hlam0
    have : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity)]
  have hGlam : Real.Gamma lam = (lam - 1) * Real.Gamma (lam - 1) := by
    conv_lhs => rw [show lam = (lam - 1) + 1 by ring, Real.Gamma_add_one hsub.ne']
  have hG1_ne : Real.Gamma ((n : ℝ) + lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2_ne : Real.Gamma (lam - 1) ≠ 0 := (Real.Gamma_pos_of_pos hsub).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hGlam]
  field_simp [hG1_ne, hG2_ne, hfac_ne, hsub.ne']

private lemma inner_bergmanMonomial_of_ne (lam : ℝ) [Fact (1 < lam)] {m n : ℕ} (hmn : m ≠ n) :
    ⟪bergmanMonomial lam m, bergmanMonomial lam n⟫_ℂ = 0 := by
  have hsub : 0 ≤ lam - 1 := by linarith [(Fact.out : 1 < lam)]
  rw [WeightedBergmanHilbert.inner_eq_integral_prob, weightedBergmanProbMeasure_def,
    integral_smul_measure, ENNReal.toReal_ofReal hsub]
  have hcont : Continuous (fun z : ℂ ↦ star (z ^ m) * z ^ n) := by fun_prop
  have hint_pow : Integrable (fun z : ℂ ↦ star (z ^ m) * z ^ n)
      (weightedDiskAreaMeasure (lam - 2)) := by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_norm_lt_one_weightedDiskAreaMeasure (lam - 2)] with z hz
    rw [norm_mul, norm_star, norm_pow, norm_pow, ← pow_add]
    exact pow_le_one₀ (norm_nonneg z) hz.le
  let c : ℂ := ((bergmanBasisCoeff lam m * bergmanBasisCoeff lam n : ℝ) : ℂ)
  have hcongr : ∫ z, starRingEnd ℂ (bergmanMonomial lam m z) * bergmanMonomial lam n z
        ∂weightedDiskAreaMeasure (lam - 2) =
      c * ∫ z, star (z ^ m) * z ^ n ∂weightedDiskAreaMeasure (lam - 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (lam - 2)).mono fun z hz ↦ ?_)
    dsimp only
    rw [bergmanMonomial_apply_of_mem lam m hz, bergmanMonomial_apply_of_mem lam n hz,
      map_mul, Complex.conj_ofReal, ← Complex.star_def]
    dsimp only [c]; push_cast; ring
  rw [hcongr, integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint_pow]
  have hzero : ∫ r in Ioo (0 : ℝ) 1,
      (2 * r * (1 - r ^ 2) ^ (lam - 2)) •
        Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r = 0 := by
    simp_rw [circleAverage_star_pow_mul_pow_of_ne hmn, smul_zero, integral_zero]
  rw [hzero, mul_zero, smul_zero]

/-- Normalized monomials `bergmanMonomial lam` form an orthonormal family in
`WeightedBergmanHilbert lam` (`1 < lam`). -/
theorem orthonormal_bergmanMonomial (lam : ℝ) [Fact (1 < lam)] :
    Orthonormal ℂ (bergmanMonomial lam) :=
  ⟨norm_bergmanMonomial lam, fun _ _ hmn ↦ inner_bergmanMonomial_of_ne lam hmn⟩

/-- The complex linear span of `bergmanMonomial lam` is dense in `WeightedBergmanHilbert lam`. -/
theorem top_le_span_bergmanMonomial_closure (lam : ℝ) [Fact (1 < lam)] :
    ⊤ ≤ (Submodule.span ℂ (Set.range (bergmanMonomial lam))).topologicalClosure := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  intro f _
  change f ∈ closure (Submodule.span ℂ (Set.range (bergmanMonomial lam)) :
    Set (WeightedBergmanHilbert lam))
  rw [Metric.mem_closure_iff]
  let e := (WeightedBergmanHilbert.equivDiskWeightedBergman lam).symm
  have hdense := DiskWeightedBergmanSpace.dense_span_monomial (p := 2) (α := lam - 2)
  rw [Metric.dense_iff] at hdense
  intro ε hε
  let C : ℝ := ‖e.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨q, hq_dist, hq_mem⟩ := hdense (WeightedBergmanHilbert.equivDiskWeightedBergman lam f)
    (ε / C) (div_pos hε hC_pos)
  refine ⟨e q, ?_, ?_⟩
  · have hspan_le : Submodule.span ℂ
        (Set.range (DiskWeightedBergmanSpace.monomial 2 (lam - 2))) ≤
        (Submodule.span ℂ (Set.range (bergmanMonomial lam))).comap e.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have heq : e (DiskWeightedBergmanSpace.monomial 2 (lam - 2) n) =
          (((bergmanBasisCoeff lam n)⁻¹ : ℝ) : ℂ) • bergmanMonomial lam n := by
        rw [bergmanMonomial_def, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (bergmanBasisCoeff_pos hlam0 n).ne', Complex.ofReal_one, one_smul]
      change e (DiskWeightedBergmanSpace.monomial 2 (lam - 2) n) ∈ _
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    exact hspan_le hq_mem
  · rw [Metric.mem_ball, dist_eq_norm] at hq_dist
    rw [dist_eq_norm]
    calc ‖f - e q‖
        = ‖e.toContinuousLinearMap
            (WeightedBergmanHilbert.equivDiskWeightedBergman lam f - q)‖ := by
          rw [map_sub, ContinuousLinearEquiv.coe_coe,
            (WeightedBergmanHilbert.equivDiskWeightedBergman lam).symm_apply_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ *
            ‖WeightedBergmanHilbert.equivDiskWeightedBergman lam f - q‖ :=
          e.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ‖WeightedBergmanHilbert.equivDiskWeightedBergman lam f - q‖ := by
          dsimp only [C]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < C * (ε / C) := by
          rw [norm_sub_rev] at hq_dist
          exact mul_lt_mul_of_pos_left hq_dist hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Orthonormal monomial `HilbertBasis` $\{e_n\}_{n \ge 0}$ of `WeightedBergmanHilbert lam`
($\lambda > 1$), where $e_n(z) = \sqrt{\Gamma(n + \lambda) / (n!\, \Gamma(\lambda))}\, z^n$ on
`Metric.ball (0 : ℂ) 1`. -/
def bergmanBasis (lam : ℝ) [Fact (1 < lam)] : HilbertBasis ℕ ℂ (WeightedBergmanHilbert lam) :=
  HilbertBasis.mk (orthonormal_bergmanMonomial lam) (top_le_span_bergmanMonomial_closure lam)

/-- Coercion of `Complex.bergmanBasis lam` agrees with `Complex.bergmanMonomial lam`. -/
theorem coe_bergmanBasis (lam : ℝ) [Fact (1 < lam)] :
    ⇑(bergmanBasis lam) = bergmanMonomial lam :=
  HilbertBasis.coe_mk (orthonormal_bergmanMonomial lam) (top_le_span_bergmanMonomial_closure lam)

/-- Pointwise evaluation of `bergmanBasis lam n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem bergmanBasis_apply_of_mem (lam : ℝ) [Fact (1 < lam)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanBasis lam n z = (bergmanBasisCoeff lam n : ℂ) * z ^ n := by
  rw [coe_bergmanBasis, bergmanMonomial_apply_of_mem lam n hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanBasis lam n` vanishes. -/
@[grind =]
theorem bergmanBasis_apply_of_notMem (lam : ℝ) [Fact (1 < lam)] (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanBasis lam n z = 0 :=
  (bergmanBasis lam n).eq_zero_of_notMem hz

/-- The `n`-th Taylor coefficient of `f : WeightedBergmanHilbert lam` equals
`bergmanBasisCoeff lam n * ⟪bergmanBasis lam n, f⟫_ℂ`. -/
theorem taylorCoeffCLM_eq_inner_bergmanBasis {lam : ℝ} [Fact (1 < lam)]
    (f : WeightedBergmanHilbert lam) (n : ℕ) :
    WeightedBergmanHilbert.taylorCoeffCLM lam n f =
      (bergmanBasisCoeff lam n : ℂ) * ⟪bergmanBasis lam n, f⟫_ℂ := by
  have hsum := ((bergmanBasis lam).hasSum_repr f).mapL
    (WeightedBergmanHilbert.taylorCoeffCLM lam n)
  have hterm : ∀ m : ℕ,
      WeightedBergmanHilbert.taylorCoeffCLM lam n
          ((bergmanBasis lam).repr f m • bergmanBasis lam m) =
        if m = n then (bergmanBasisCoeff lam n : ℂ) * ⟪bergmanBasis lam n, f⟫_ℂ else 0 :=
    fun m ↦ by
      rw [map_smul, (bergmanBasis lam).repr_apply_apply]
      conv_lhs =>
        arg 2
        rw [coe_bergmanBasis, bergmanMonomial_def]
      rw [map_smul, WeightedBergmanHilbert.taylorCoeffCLM,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, DiskWeightedBergmanSpace.taylorCoeffCLM_monomial]
      by_cases hmn : m = n
      · subst hmn; simp [mul_comm]
      · have hnm : n ≠ m := Ne.symm hmn
        simp [hmn, hnm]
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq n _)

/-- Evaluation at the origin on `WeightedBergmanHilbert lam` equals the inner product with the
zeroth basis state `bergmanBasis lam 0`. -/
theorem apply_zero_eq_inner_bergmanBasis_zero {lam : ℝ} [Fact (1 < lam)]
    (f : WeightedBergmanHilbert lam) :
    f 0 = ⟪bergmanBasis lam 0, f⟫_ℂ := by
  have h := taylorCoeffCLM_eq_inner_bergmanBasis f 0
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  simp only [WeightedBergmanHilbert.taylorCoeffCLM_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, iteratedDeriv_zero, bergmanBasisCoeff_zero hlam0, Complex.ofReal_one] at h
  exact h

/-- Pointwise convergence of the orthonormal basis expansion of `f : WeightedBergmanHilbert lam` at
every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_inner_bergmanBasis_mul {lam : ℝ} [Fact (1 < lam)]
    (f : WeightedBergmanHilbert lam) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ⟪bergmanBasis lam n, f⟫_ℂ * bergmanBasis lam n z) (f z) := by
  have h := ((bergmanBasis lam).hasSum_repr f).mapL (WeightedBergmanHilbert.evalCLM lam z hz)
  rw [WeightedBergmanHilbert.evalCLM_apply] at h
  refine h.congr_fun fun n ↦ ?_
  rw [WeightedBergmanHilbert.evalCLM_apply, WeightedBergmanHilbert.smul_apply,
    (bergmanBasis lam).repr_apply_apply]

/-- Term-by-term radial derivative expansion
$\sum_{n = 0}^\infty n \langle e_n, f \rangle e_n(z) = z f'(z)$ on `Metric.ball (0 : ℂ) 1` for
every `f : WeightedBergmanHilbert lam`. -/
theorem hasSum_nat_mul_inner_bergmanBasis {lam : ℝ} [Fact (1 < lam)]
    (f : WeightedBergmanHilbert lam) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * ⟪bergmanBasis lam n, f⟫_ℂ * bergmanBasis lam n z)
      (z * deriv f z) := by
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    f.differentiableOn.deriv isOpen_ball
  have htaylor_deriv := (Complex.hasSum_taylorSeries_on_ball hderiv_diff hz).mul_left z
  let u : ℕ → ℂ := fun n ↦ (n : ℂ) * ⟪bergmanBasis lam n, f⟫_ℂ * bergmanBasis lam n z
  have hu_succ : ∀ k : ℕ,
      u (k + 1) = z * ((k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k (deriv f) 0) :=
    fun k ↦ by
      dsimp only [u]
      rw [bergmanBasis_apply_of_mem lam (k + 1) hz,
        show ((k + 1 : ℕ) : ℂ) * ⟪bergmanBasis lam (k + 1), f⟫_ℂ *
            ((bergmanBasisCoeff lam (k + 1) : ℂ) * z ^ (k + 1)) =
          ((k + 1 : ℕ) : ℂ) * ((bergmanBasisCoeff lam (k + 1) : ℂ) *
            ⟪bergmanBasis lam (k + 1), f⟫_ℂ) * z ^ (k + 1) by ring,
        ← taylorCoeffCLM_eq_inner_bergmanBasis f (k + 1),
        WeightedBergmanHilbert.taylorCoeffCLM_apply, ← iteratedDeriv_succ', sub_zero,
        smul_eq_mul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [pow_succ']
      field_simp [hk1, hkfac]
  have hshift : HasSum (fun k : ℕ ↦ u (k + 1)) (z * deriv f z) :=
    htaylor_deriv.congr_fun hu_succ
  change HasSum u (z * deriv f z)
  rw [← hasSum_nat_add_iff' 1]
  simpa [u] using hshift

end BergmanBasis

/-! ### 4. Gamma Weight Factor $G_\lambda(n, k)$ and Multiplication by $z^k$ -/

section BergmanWeightFactor

/-- The Gamma weight factor
$G_\lambda(n, k) = \frac{(n + k)!}{n!}\, \frac{\Gamma(n + \lambda)}{\Gamma(n + k + \lambda)}$
governing multiplication by $z^k$ on the orthonormal basis `Complex.bergmanBasis lam`. -/
def bergmanWeightFactor (lam : ℝ) (n k : ℕ) : ℝ :=
  ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
    (Real.Gamma ((n : ℝ) + lam) / Real.Gamma (((n + k : ℕ) : ℝ) + lam))

/-- Definitional expansion of `Complex.bergmanWeightFactor`. -/
theorem bergmanWeightFactor_def (lam : ℝ) (n k : ℕ) :
    bergmanWeightFactor lam n k =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
        (Real.Gamma ((n : ℝ) + lam) / Real.Gamma (((n + k : ℕ) : ℝ) + lam)) :=
  rfl

@[simp]
theorem bergmanWeightFactor_zero_right {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    bergmanWeightFactor lam n 0 = 1 := by
  rw [bergmanWeightFactor_def]
  simp only [add_zero]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hG : Real.Gamma ((n : ℝ) + lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [div_self hfac, div_self hG, one_mul]

@[simp]
theorem bergmanWeightFactor_one_left (n k : ℕ) :
    bergmanWeightFactor 1 n k = 1 := by
  rw [bergmanWeightFactor_def, Real.Gamma_nat_eq_factorial n,
    Real.Gamma_nat_eq_factorial (n + k)]
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  field_simp [h1, h2]

/-- For `0 < lam`, `bergmanWeightFactor lam n k` is strictly positive. -/
theorem bergmanWeightFactor_pos {lam : ℝ} (hlam : 0 < lam) (n k : ℕ) :
    0 < bergmanWeightFactor lam n k := by
  rw [bergmanWeightFactor_def]
  have h1 : 0 < ((n + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + k))
  have h2 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h3 : 0 < Real.Gamma ((n : ℝ) + lam) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.Gamma (((n + k : ℕ) : ℝ) + lam) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma bergmanWeightFactor_succ_right {lam : ℝ} (hlam : 0 < lam) (n k : ℕ) :
    bergmanWeightFactor lam n (k + 1) =
      bergmanWeightFactor lam n k * (((n : ℝ) + k + 1) / ((n : ℝ) + k + lam)) := by
  rw [bergmanWeightFactor_def, bergmanWeightFactor_def,
    show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ (n + k)]
  have hpos : 0 < ((n + k : ℕ) : ℝ) + lam := by positivity
  have hG_step : Real.Gamma ((((n + k) + 1 : ℕ) : ℝ) + lam) =
      (((n + k : ℕ) : ℝ) + lam) * Real.Gamma (((n + k : ℕ) : ℝ) + lam) := by
    rw [show (((n + k) + 1 : ℕ) : ℝ) + lam = (((n + k : ℕ) : ℝ) + lam) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne']
  rw [hG_step]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hG : Real.Gamma (((n + k : ℕ) : ℝ) + lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos hpos).ne'
  push_cast
  field_simp [hfac, hG, (show (n : ℝ) + k + lam ≠ 0 by linarith)]

/-- For `1 ≤ lam`, `bergmanWeightFactor lam n k ≤ 1`. -/
theorem bergmanWeightFactor_le_one {lam : ℝ} (hlam : 1 ≤ lam) (n k : ℕ) :
    bergmanWeightFactor lam n k ≤ 1 := by
  have hlam0 : 0 < lam := by linarith
  induction k with
  | zero => exact (bergmanWeightFactor_zero_right hlam0 n).le
  | succ k ih =>
    rw [bergmanWeightFactor_succ_right hlam0 n k]
    have hden : 0 < (n : ℝ) + k + lam := by positivity
    have hrat_le : ((n : ℝ) + k + 1) / ((n : ℝ) + k + lam) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    calc bergmanWeightFactor lam n k * (((n : ℝ) + k + 1) / ((n : ℝ) + k + lam))
        ≤ 1 * 1 := mul_le_mul ih hrat_le (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Ratio identity for `bergmanWeightFactor` upon incrementing `n`:
`bergmanWeightFactor lam (n + 1) k / bergmanWeightFactor lam n k =
  ((n + 1 + k) * (n + lam)) / ((n + 1) * (n + k + lam))`. -/
theorem bergmanWeightFactor_succ_div {lam : ℝ} (hlam : 0 < lam) (n k : ℕ) :
    bergmanWeightFactor lam (n + 1) k / bergmanWeightFactor lam n k =
      (((n : ℝ) + 1 + k) * ((n : ℝ) + lam)) /
        (((n : ℝ) + 1) * ((n : ℝ) + k + lam)) := by
  have hnlam : 0 < (n : ℝ) + lam := by positivity
  have hnk_lam : 0 < ((n + k : ℕ) : ℝ) + lam := by positivity
  have hG1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + lam) =
      ((n : ℝ) + lam) * Real.Gamma ((n : ℝ) + lam) := by
    rw [show ((n + 1 : ℕ) : ℝ) + lam = ((n : ℝ) + lam) + 1 by push_cast; ring,
      Real.Gamma_add_one hnlam.ne']
  have hG2 : Real.Gamma (((n + 1 + k : ℕ) : ℝ) + lam) =
      (((n + k : ℕ) : ℝ) + lam) * Real.Gamma (((n + k : ℕ) : ℝ) + lam) := by
    rw [show n + 1 + k = (n + k) + 1 by omega,
      show (((n + k) + 1 : ℕ) : ℝ) + lam = (((n + k : ℕ) : ℝ) + lam) + 1 by push_cast; ring,
      Real.Gamma_add_one hnk_lam.ne']
  rw [bergmanWeightFactor_def, bergmanWeightFactor_def, hG1, hG2,
    show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ (n + k), Nat.factorial_succ n]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfnk : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hGn : Real.Gamma ((n : ℝ) + lam) ≠ 0 := (Real.Gamma_pos_of_pos hnlam).ne'
  have hGnk : Real.Gamma (((n + k : ℕ) : ℝ) + lam) ≠ 0 := (Real.Gamma_pos_of_pos hnk_lam).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnkl : (n : ℝ) + k + lam ≠ 0 := by positivity
  push_cast at *
  field_simp [hfn, hfnk, hGn, hGnk, hn1, hnkl]
  ring

/-- For `1 < lam` and `1 ≤ k`, `n ↦ bergmanWeightFactor lam n k` is strictly increasing. -/
theorem bergmanWeightFactor_lt_succ {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bergmanWeightFactor lam n k < bergmanWeightFactor lam (n + 1) k := by
  have hlam0 : 0 < lam := by linarith
  have hpos := bergmanWeightFactor_pos hlam0 n k
  rw [← one_lt_div hpos, bergmanWeightFactor_succ_div hlam0 n k]
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + k + lam) := by positivity
  rw [one_lt_div hden]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- As `lam → 1⁺`, `bergmanWeightFactor lam n k` converges to `1`. -/
theorem tendsto_bergmanWeightFactor_nhdsGT_one (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ bergmanWeightFactor lam n k) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hcont1 : ContinuousAt (fun lam : ℝ ↦ Real.Gamma ((n : ℝ) + lam)) 1 :=
    (continuousAt_gamma_of_pos (by positivity)).comp
      (continuous_const.add continuous_id).continuousAt
  have hcont2 : ContinuousAt (fun lam : ℝ ↦ Real.Gamma (((n + k : ℕ) : ℝ) + lam)) 1 :=
    (continuousAt_gamma_of_pos (by positivity)).comp
      (continuous_const.add continuous_id).continuousAt
  have hne : Real.Gamma (((n + k : ℕ) : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial (n + k)]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hcont : ContinuousAt (fun lam : ℝ ↦ bergmanWeightFactor lam n k) 1 :=
    continuousAt_const.mul (hcont1.div hcont2 hne)
  simpa only [bergmanWeightFactor_one_left] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end BergmanWeightFactor

namespace WeightedBergmanHilbert

section MulPowCLM

/-- Multiplication by $z^k$ preserves `L²(weightedBergmanProbMeasure lam)` membership. -/
theorem memLp_pow_mul {lam : ℝ} (k : ℕ) (f : WeightedBergmanHilbert lam) :
    MemLp (fun z ↦ z ^ k * f z) 2 (weightedBergmanProbMeasure lam) :=
  f.memLp.of_le_mul (c := 1) ((continuous_pow k).aestronglyMeasurable.mul
      f.memLp.aestronglyMeasurable) <|
    (ae_mem_ball_weightedBergmanProbMeasure lam).mono fun z hz ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le) (norm_nonneg (f z))

private lemma norm_mkOfDifferentiableOn_pow_mul_le {lam : ℝ} [Fact (1 < lam)] (k : ℕ)
    (f : WeightedBergmanHilbert lam) :
    ‖mkOfDifferentiableOn lam (fun z ↦ z ^ k * f z)
      ((differentiableOn_pow k).mul f.differentiableOn) (memLp_pow_mul k f)‖ ≤ ‖f‖ := by
  let F := mkOfDifferentiableOn lam (fun z ↦ z ^ k * f z)
    ((differentiableOn_pow k).mul f.differentiableOn) (memLp_pow_mul k f)
  refine (sq_le_sq₀ (norm_nonneg F) (norm_nonneg f)).mp ?_
  rw [F.norm_sq_eq_integral_prob, f.norm_sq_eq_integral_prob]
  refine integral_mono_ae F.integrable_norm_sq_prob f.integrable_norm_sq_prob ?_
  filter_upwards [ae_mem_ball_weightedBergmanProbMeasure lam] with z hz
  rw [mkOfDifferentiableOn_apply_of_mem lam _ _ _ hz, norm_mul, norm_pow, mul_pow]
  have hz1 : (‖z‖ ^ k) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  calc (‖z‖ ^ k) ^ 2 * ‖f z‖ ^ 2 ≤ 1 * ‖f z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hz1 (sq_nonneg _)
    _ = ‖f z‖ ^ 2 := one_mul _

/-- Contractive continuous linear operator multiplying elements of `WeightedBergmanHilbert lam`
($\lambda > 1$) by $z^k$ on `Metric.ball (0 : ℂ) 1`. -/
def mulPowCLM (lam : ℝ) [Fact (1 < lam)] (k : ℕ) :
    WeightedBergmanHilbert lam →L[ℂ] WeightedBergmanHilbert lam :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn lam (fun z ↦ z ^ k * f z)
        ((differentiableOn_pow k).mul f.differentiableOn) (memLp_pow_mul k f)
      map_add' := fun f g ↦ by ext z hz; simp [hz, mul_add]
      map_smul' := fun c f ↦ by ext z hz; simp [hz, mul_left_comm] }
    1 (fun f ↦ by simpa using norm_mkOfDifferentiableOn_pow_mul_le k f)

/-- Definitional expansion of `WeightedBergmanHilbert.mulPowCLM`. -/
theorem mulPowCLM_def {lam : ℝ} [Fact (1 < lam)] (k : ℕ) (f : WeightedBergmanHilbert lam)
    (z : ℂ) :
    mulPowCLM lam k f z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ k * f w) z :=
  rfl

@[simp, grind =]
theorem mulPowCLM_apply_of_mem {lam : ℝ} [Fact (1 < lam)] (k : ℕ)
    (f : WeightedBergmanHilbert lam) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mulPowCLM lam k f z = z ^ k * f z := by
  rw [mulPowCLM_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedBergmanHilbert.mulPowCLM` vanishes. -/
@[grind =]
theorem mulPowCLM_apply_of_notMem {lam : ℝ} [Fact (1 < lam)] (k : ℕ)
    (f : WeightedBergmanHilbert lam) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mulPowCLM lam k f z = 0 := by
  rw [mulPowCLM_def, indicator_of_notMem hz]

/-- Multiplication by $z^k$ is a contraction on `WeightedBergmanHilbert lam`:
`‖mulPowCLM lam k f‖ ≤ ‖f‖`. -/
theorem norm_mulPowCLM_apply_le {lam : ℝ} [Fact (1 < lam)] (k : ℕ)
    (f : WeightedBergmanHilbert lam) :
    ‖mulPowCLM lam k f‖ ≤ ‖f‖ :=
  norm_mkOfDifferentiableOn_pow_mul_le k f

/-- Operator norm bound `‖mulPowCLM lam k‖ ≤ 1` on `WeightedBergmanHilbert lam`. -/
theorem norm_mulPowCLM_le (lam : ℝ) [Fact (1 < lam)] (k : ℕ) :
    ‖mulPowCLM lam k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Action of `WeightedBergmanHilbert.mulPowCLM` on the orthonormal basis `bergmanBasis`:
$z^k e_n = \sqrt{G_\lambda(n, k)}\, e_{n + k}$. -/
theorem mulPowCLM_bergmanBasis (lam : ℝ) [Fact (1 < lam)] (k n : ℕ) :
    mulPowCLM lam k (bergmanBasis lam n) =
      (Real.sqrt (bergmanWeightFactor lam n k) : ℂ) • bergmanBasis lam (n + k) := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  ext z hz
  rw [mulPowCLM_apply_of_mem k _ hz, smul_apply, bergmanBasis_apply_of_mem lam n hz,
    bergmanBasis_apply_of_mem lam (n + k) hz, mul_left_comm (z ^ k), ← pow_add, add_comm k n,
    ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [bergmanBasisCoeff_def, bergmanBasisCoeff_def,
    ← Real.sqrt_mul (bergmanWeightFactor_pos hlam0 n k).le, bergmanWeightFactor_def]
  congr 1
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfnk : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hGlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam0).ne'
  have hGnk : Real.Gamma (((n + k : ℕ) : ℝ) + lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hfn, hfnk, hGlam, hGnk]

end MulPowCLM

end WeightedBergmanHilbert

end Papers.arxiv_2307_07152
