module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_18634.AlphaStarCgf
public import Papers.arxiv_2305_18634.AlphaStarProperties
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.ShotNoise
public import Papers.arxiv_2305_18634.SpectralDiscretization
public import Papers.arxiv_2305_18634.TriangularArray
public import Papers.arxiv_2305_18634.VervaatAndDickman
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Asymptotics.RegularVariation
import PaperLib.Probability.LevyProcess.RealExponentialMoments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Simulation Methods for Multivariate Dickman Distributions

Formalization of Sections 4–5 (`\label{sec: sim methods}` and `\label{sec: sim study}`) of
Grabchak and Zhang (`arXiv:2305.18634`, `GrabchakZhangArXiv.tex` lines 264–370) using standard
Lean axioms:

- Mean vector and covariance matrix formulas `eq: mean and var MD` for $\mathrm{MD}(\sigma)$.
- Exact finite-support discretization–simulation (DS) sum representation
  $\sum_{i=1}^k Y_i s_i \sim \mathrm{MD}(\sigma_k)$ with independent $Y_i \sim \mathrm{GD}(a_i)$
  for $\sigma_k = \sum_{i=1}^k a_i \delta_{s_i}$ (`eq: sigma k`), together with a canonical
  product-space realization.
- General weak convergence of the DS method: weak convergence of spectral measures on
  $\mathbb{S}^{d-1}$ implies weak convergence of $\mathrm{MD}(\sigma_n)$ to $\mathrm{MD}(\sigma)$,
  and every $\mathrm{MD}(\sigma)$ is the weak limit of finitely supported $\mathrm{MD}(\sigma_n)$.
- Bivariate polar representation on $[0, 2\pi)$ and polar formulas for the coordinate means,
  variances, and covariance.
- Bivariate simulation approximations **SN** (`snApprox`, a.s. and weak convergence to
  $\mathrm{MD}(\sigma)$), **TA** (`taApprox`, weak convergence via Theorem 3), and **DS**
  (`bivariateDiscretization`, nonzero-weight bin realization and weak convergence to
  $\mathrm{MD}(\sigma)$).
- Concrete Section 5 simulation models: the beta spectral model (`betaSpectralMeasure`), its
  $\alpha = \beta = 1$ moment reduction (`(0, 0)` mean, `1/4` coordinate variances, `0`
  covariance), convergence of SN, TA, and DS for all $\alpha, \beta > 0$, and the uniform discrete
  spectral model (`uniformDiscreteSpectralMeasure`) with its exact finite sum and moment formulas.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 266–282 (`eq: mean and var MD`, `eq: sigma k`, DS weak
  convergence).
- `GrabchakZhangArXiv.tex` lines 284–321 (bivariate polar representation, polar moments, SN, TA,
  and DS bivariate methods).
- `GrabchakZhangArXiv.tex` lines 323–369 (Section 5 beta and uniform discrete models).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 0. Internal helpers for product spaces and weak convergence -/

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  have _ : IsProbabilityMeasure P' := hind.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro S
  have hm : ∀ i : S, AEMeasurable (fun ω ↦ f i.1 (π ω)) P := fun i ↦
    ((hf i.1).comp hπ.measurable).aemeasurable
  change iIndepFun (fun (i : S) ω ↦ f i.1 (π ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hmap1 : P.map (fun ω (i : S) ↦ f i.1 (π ω)) = P'.map (fun ω' (i : S) ↦ f i.1 ω') := by
    rw [← hπ.map_eq, Measure.map_map (measurable_pi_iff.mpr fun i ↦ hf i.1) hπ.measurable]
    rfl
  have hmap2 : ∀ i : S, P.map (fun ω ↦ f i.1 (π ω)) = P'.map (f i.1) := fun i ↦ by
    rw [← hπ.map_eq, Measure.map_map (hf i.1) hπ.measurable]; rfl
  simp_rw [hmap1, hmap2]
  exact ((iIndepFun_iff_finset.mp hind) S).map_fun_eq_pi_map fun i ↦ (hf i.1).aemeasurable

private lemma tendstoInDistribution_of_eq_law {ι E Ω' : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω']
    {l : Filter ι} {X : ι → Ω' → E} {Z : Ω' → E}
    {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    (h : TendstoInDistribution X l Z (fun _ ↦ P) P) (hlaw : P.map Z = μ) :
    TendstoInDistribution X l (id : E → E) (fun _ ↦ P) μ := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap : P.map Z = μ.map id := by rw [hlaw, Measure.map_id]
  simpa only [hmap] using h.tendsto

private lemma measure_real_univ_pos_of_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hμ : μ ≠ 0) : 0 < μ.real Set.univ := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ Set.univ)

private lemma isProbabilityMeasure_norm_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure ((ENNReal.ofReal (μ.real Set.univ))⁻¹ • μ) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ Set.univ)]

/-! ### 1. Mean Vector and Covariance Matrix of $\mathrm{MD}(\sigma)$ (`eq: mean and var MD`) -/

private lemma eq_alphaStarLaw_of_isMultivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) :
    have _ : IsFiniteMeasure σ := (isMultivariateDickman_iff.mp hμ).1
    μ = alphaStarLaw 1 σ
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
        (isMultivariateDickman_iff.mp hμ).2.1)
      0 := by
  obtain ⟨hfin, hsph, hne, _, _⟩ := isMultivariateDickman_iff.mp hμ
  exact (thrm_char_md_of_spectral hsph hne μ).mp hμ

/-- Every multivariate Dickman distribution $\mathrm{MD}(\sigma)$ has finite first moment. -/
theorem integrable_id_of_isMultivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) : Integrable id μ := by
  obtain ⟨hfin, hsph, _, _, _⟩ := isMultivariateDickman_iff.mp hμ
  rw [eq_alphaStarLaw_of_isMultivariateDickman hμ]
  exact integrable_id_alphaStarLaw_of_unitSphere hsph
    (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hsph) 0

/-- Every multivariate Dickman distribution $\mathrm{MD}(\sigma)$ lies in $L^2$. -/
theorem memLp_two_id_of_isMultivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) : MemLp id 2 μ := by
  obtain ⟨hfin, hsph, _, _, _⟩ := isMultivariateDickman_iff.mp hμ
  rw [eq_alphaStarLaw_of_isMultivariateDickman hμ]
  exact memLp_two_id_alphaStarLaw_of_unitSphere hsph
    (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hsph) 0

/-- Mean vector formula for $\mathrm{MD}(\sigma)$ (`GrabchakZhangArXiv.tex` equation
`eq: mean and var MD`): $\mathbb{E}[X] = \int_{\mathbb{S}^{d-1}} s\,\sigma(\mathrm{d}s)$. -/
theorem integral_id_multivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) :
    ∫ x, x ∂μ = ∫ s in unitSphere d, s ∂σ := by
  obtain ⟨hfin, hsph, _, _, _⟩ := isMultivariateDickman_iff.mp hμ
  rw [eq_alphaStarLaw_of_isMultivariateDickman hμ,
    integral_id_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hsph)
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hsph) 0
      (integrable_id_of_unitSphere hsph),
    zero_add, Real.Gamma_one, one_smul,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsph)]

/-- Mean vector of $\mathrm{MD}(\sigma)$ written as a full-space integral against $\sigma$. -/
theorem integral_id_multivariateDickman_eq_integral {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) :
    ∫ x, x ∂μ = ∫ s, s ∂σ := by
  obtain ⟨hfin, hsph, _, _, _⟩ := isMultivariateDickman_iff.mp hμ
  rw [integral_id_multivariateDickman hμ, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsph)]

/-- Entrywise covariance formula for $\mathrm{MD}(\sigma)$ (`GrabchakZhangArXiv.tex` equation
`eq: mean and var MD`):
$\mathrm{cov}(X_i, X_j) = \frac{1}{2} \int_{\mathbb{S}^{d-1}} s_i s_j\,\sigma(\mathrm{d}s)$. -/
theorem cov_coord_multivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) (i j : Fin d) :
    cov[fun x : Vec d ↦ x i, fun x : Vec d ↦ x j; μ] =
      (1 / 2 : ℝ) * ∫ s in unitSphere d, s i * s j ∂σ := by
  obtain ⟨hfin, hsph, _, _, _⟩ := isMultivariateDickman_iff.mp hμ
  rw [eq_alphaStarLaw_of_isMultivariateDickman hμ,
    cov_coord_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hsph)
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hsph) 0
      (memLp_two_id_of_unitSphere hsph) i j,
    Real.Gamma_one, Real.rpow_one, one_div,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsph)]

/-- Coordinate variance formula for $\mathrm{MD}(\sigma)$:
$\mathrm{Var}(X_i) = \frac{1}{2} \int_{\mathbb{S}^{d-1}} s_i^2\,\sigma(\mathrm{d}s)$. -/
theorem variance_coord_multivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) (i : Fin d) :
    variance (fun x : Vec d ↦ x i) μ =
      (1 / 2 : ℝ) * ∫ s in unitSphere d, s i ^ 2 ∂σ := by
  have hm : AEMeasurable (fun x : Vec d ↦ x i) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.aemeasurable
  rw [← ProbabilityTheory.covariance_self hm, cov_coord_multivariateDickman hμ i i]
  simp_rw [sq]

/-- Covariance matrix formula for $\mathrm{MD}(\sigma)$ (`GrabchakZhangArXiv.tex` equation
`eq: mean and var MD`):
$\mathrm{cov}(X)_{i,j} = \frac{1}{2} \int_{\mathbb{S}^{d-1}} s_i s_j\,\sigma(\mathrm{d}s)$. -/
theorem covMatrix_multivariateDickman {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) (i j : Fin d) :
    TauCeti.covMatrix μ i j = (1 / 2 : ℝ) * ∫ s in unitSphere d, s i * s j ∂σ := by
  rw [TauCeti.covMatrix_apply]
  exact cov_coord_multivariateDickman hμ i j

/-! ### 2. Exact Finite-Support DS Sum Formula (`eq: sigma k`, lines 272–280) -/

/-- A discrete spectral measure `discreteSpectralMeasure a s` is nonzero whenever `0 < k` and
all weights `a i` are strictly positive. -/
theorem discreteSpectralMeasure_ne_zero {d k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (s : Fin k → Vec d) :
    discreteSpectralMeasure a s ≠ 0 := by
  intro h0
  have huniv := congrArg (fun m : Measure (Vec d) ↦ m Set.univ) h0
  rw [discreteSpectralMeasure_apply, FunLike.coe_zero, Pi.zero_apply] at huniv
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one] at huniv
  have hle : ENNReal.ofReal (a ⟨0, hk⟩) ≤ ∑ i : Fin k, ENNReal.ofReal (a i) :=
    Finset.single_le_sum (f := fun i : Fin k ↦ ENNReal.ofReal (a i)) (fun _ _ ↦ bot_le)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  have hpos : 0 < ENNReal.ofReal (a ⟨0, hk⟩) := ENNReal.ofReal_pos.mpr (ha ⟨0, hk⟩)
  exact (hpos.trans_le hle).ne' huniv

/-- **Exact finite-support DS sum representation** (`GrabchakZhangArXiv.tex` lines 272–280,
`eq: sigma k`): if $\sigma_k = \sum_{i=1}^k a_i \delta_{s_i}$ with $k > 0$, $a_i > 0$,
$s_i \in \mathbb{S}^{d-1}$, and $Y_1, \dots, Y_k$ are independent with $Y_i \sim \mathrm{GD}(a_i)$,
then $\sum_{i=1}^k Y_i s_i \sim \mathrm{MD}(\sigma_k)$. -/
theorem isMultivariateDickman_sum_smul_gd {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {s : Fin k → Vec d} (hs : ∀ i, s i ∈ unitSphere d)
    {μs : Fin k → Measure ℝ} (hμs : ∀ i, IsGeneralizedDickman (a i) (μs i))
    {Y : Fin k → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) (μs i) P) :
    IsMultivariateDickman (discreteSpectralMeasure a s)
      (P.map (fun ω ↦ ∑ i : Fin k, Y i ω • s i)) := by
  have _ : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  let σ : Measure (Vec d) := discreteSpectralMeasure a s
  have hσ_sph : σ (unitSphere d)ᶜ = 0 := discreteSpectralMeasure_unitSphere a hs
  have hσ_ne : σ ≠ 0 := discreteSpectralMeasure_ne_zero hk ha s
  have hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 σ) :=
    hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph
  rw [thrm_char_md_of_spectral hσ_sph hσ_ne]
  have hm_sum : AEMeasurable (fun ω ↦ ∑ i : Fin k, Y i ω • s i) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY_law i).aemeasurable.smul_const (s i)
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin k, Y i ω • s i)) :=
    (Measure.isProbabilityMeasure_map_iff hm_sum).mpr inferInstance
  rw [alphaStarLaw_def]
  refine finVarInfDivDist_eq_of_charFun hM fun z ↦ ?_
  let W : Fin k → Ω → Vec d := fun i ω ↦ Y i ω • s i
  have hW_meas : ∀ i, AEMeasurable (W i) P := fun i ↦ (hY_law i).aemeasurable.smul_const (s i)
  have hW_indep : iIndepFun W P :=
    hY_indep.comp (fun i y ↦ y • s i) fun i ↦ (continuous_id.smul continuous_const).measurable
  have hcf := congrFun (iIndepFun.charFun_map_fun_sum_eq_prod hW_meas hW_indep) z
  simp only [Finset.prod_apply] at hcf
  have hW_cf : ∀ i : Fin k,
      charFun (P.map (W i)) z = Complex.exp ((a i : ℂ) * ∫ r in Ioo (0 : ℝ) 1,
        (Complex.exp (((r * ⟪z, s i⟫ : ℝ) : ℂ) * Complex.I) - 1) / (r : ℂ) ∂volume) := by
    intro i
    have hm_smul : Measurable (fun y : ℝ ↦ y • s i) :=
      (continuous_id.smul continuous_const).measurable
    have hmap_W : P.map (W i) = (μs i).map (fun y : ℝ ↦ y • s i) := by
      have hcomp : W i = (fun y : ℝ ↦ y • s i) ∘ Y i := rfl
      rw [hcomp,
        ← AEMeasurable.map_map_of_aemeasurable hm_smul.aemeasurable (hY_law i).aemeasurable,
        (hY_law i).map_eq]
    have hcf_inner : charFun ((μs i).map (fun y : ℝ ↦ y • s i)) z =
        charFun (μs i) ⟪z, s i⟫ := by
      rw [charFun_apply, charFun_apply_real, integral_map hm_smul.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm (s i) z,
        mul_comm, Complex.ofReal_mul]
    rw [hmap_W, hcf_inner, charFun_generalizedDickman (hμs i) ⟪z, s i⟫]
  rw [hcf]
  simp_rw [hW_cf, ← Complex.exp_sum, finVarInfDivCgf_bdlmMeasure_eq zero_lt_one
    (isFiniteBDLM_one_of_unitSphere hσ_sph) 0 z]
  congr 1
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add, sub_self, Real.rpow_zero,
    one_mul]
  rw [integral_discreteSpectralMeasure (fun i ↦ (ha i).le)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.real_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [Complex.ofReal_inv, div_eq_mul_inv]

/-- **Canonical product-space non-vacuity witness for the finite-support DS method**:
for every `0 < k`, `a : Fin k → ℝ` with `∀ i, 0 < a i`, and `s : Fin k → Vec d` on
`unitSphere d`, there exists an explicit probability space carrying independent
`Y i ~ GD(a i)` whose sum realizes `MD(discreteSpectralMeasure a s)`. -/
theorem exists_discreteMD_sum_gd {d k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) {s : Fin k → Vec d} (hs : ∀ i, s i ∈ unitSphere d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (μs : Fin k → Measure ℝ)
      (Y : Fin k → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, IsGeneralizedDickman (a i) (μs i)) ∧
      (∀ i, Measurable (Y i)) ∧
      iIndepFun Y P ∧
      (∀ i, HasLaw (Y i) (μs i) P) ∧
      IsMultivariateDickman (discreteSpectralMeasure a s)
        (P.map (fun ω ↦ ∑ i : Fin k, Y i ω • s i)) := by
  let μs : Fin k → Measure ℝ :=
    fun i ↦ Classical.choose (existsUnique_generalizedDickman (ha i)).exists
  have hμs : ∀ i, IsGeneralizedDickman (a i) (μs i) := fun i ↦
    Classical.choose_spec (existsUnique_generalizedDickman (ha i)).exists
  have _ : ∀ i, IsProbabilityMeasure (μs i) := fun i ↦ (isGeneralizedDickman_iff.mp (hμs i)).2.1
  let Ω := Fin k → ℝ
  let P : Measure Ω := Measure.infinitePi μs
  have _ : IsProbabilityMeasure P := inferInstance
  let Y : Fin k → Ω → ℝ := fun i ω ↦ ω i
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hY_indep : iIndepFun Y P := TauCeti.Probability.iIndepFun_eval_infinitePi μs
  have hY_law : ∀ i, HasLaw (Y i) (μs i) P := fun i ↦
    (measurePreserving_eval_infinitePi μs i).hasLaw
  exact ⟨Ω, inferInstance, P, μs, Y, inferInstance, hμs, hY_meas, hY_indep, hY_law,
    isMultivariateDickman_sum_smul_gd hk ha hs hμs hY_indep hY_law⟩

/-! ### 3. General Weak Convergence of the DS Method (`GrabchakZhangArXiv.tex:282`) -/

/-- **General weak convergence of the DS method** (`GrabchakZhangArXiv.tex:282`):
if `σs → σ` in `FiniteMeasure (Vec d)` and `μs n ~ MD(σs n)`, `μ ~ MD(σ)`, then `μs n → μ`
both in `ProbabilityMeasure (Vec d)` and in distribution (`TendstoInDistribution`). -/
theorem tendsto_md_of_tendsto_finiteMeasure {d : ℕ}
    {σs : ℕ → FiniteMeasure (Vec d)} {σ : FiniteMeasure (Vec d)}
    (hσs : Tendsto σs atTop (𝓝 σ))
    {μs : ℕ → Measure (Vec d)} {μ : Measure (Vec d)}
    (hμs : ∀ n, IsMultivariateDickman (σs n : Measure (Vec d)) (μs n))
    (hμ : IsMultivariateDickman (σ : Measure (Vec d)) μ) :
    Tendsto (β := ProbabilityMeasure (Vec d))
      (fun n ↦ ⟨μs n, (isMultivariateDickman_iff.mp (hμs n)).2.2.2.1⟩)
      atTop (𝓝 ⟨μ, (isMultivariateDickman_iff.mp hμ).2.2.2.1⟩) ∧
    @TendstoInDistribution ℕ (Vec d) (Vec d) (fun _ ↦ Vec d) _ _ _ _ _
      (fun _ ↦ id) atTop id μs (fun n ↦ (isMultivariateDickman_iff.mp (hμs n)).2.2.2.1)
      μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 := by
  have hσs_sph : ∀ n, (σs n : Measure (Vec d)) (unitSphere d)ᶜ = 0 := fun n ↦
    (isMultivariateDickman_iff.mp (hμs n)).2.1
  have hσ_sph : (σ : Measure (Vec d)) (unitSphere d)ᶜ = 0 :=
    (isMultivariateDickman_iff.mp hμ).2.1
  have hμs_eq : ∀ n, μs n = alphaStarLaw 1 (σs n : Measure (Vec d))
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere (hσs_sph n)) 0 := fun n ↦
    eq_alphaStarLaw_of_isMultivariateDickman (hμs n)
  have hμ_eq : μ = alphaStarLaw 1 (σ : Measure (Vec d))
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph) 0 :=
    eq_alphaStarLaw_of_isMultivariateDickman hμ
  have ht1 := tendsto_alphaStarLaw_of_tendsto_finiteMeasure hσs hσs_sph hσ_sph
  have ht2 := tendstoInDistribution_alphaStarLaw_of_tendsto_finiteMeasure hσs hσs_sph hσ_sph
  simp_rw [← hμs_eq, ← hμ_eq] at ht1 ht2
  exact ⟨ht1, ht2⟩

/-- **Existence of finitely supported DS approximations converging to any $\mathrm{MD}(\sigma)$**
(`GrabchakZhangArXiv.tex:282`): for any `IsMultivariateDickman σ μ`, there exist finitely supported
spectral measures `discreteSpectralMeasure (a n) (s n)` on `unitSphere d` with `k n > 0` and
`a n i > 0` whose multivariate Dickman laws `μs n` converge weakly to `μ`. -/
theorem exists_discrete_md_tendsto {d : ℕ} {σ μ : Measure (Vec d)}
    (hμ : IsMultivariateDickman σ μ) :
    ∃ (k : ℕ → ℕ) (a : ∀ n, Fin (k n) → ℝ) (s : ∀ n, Fin (k n) → Vec d)
      (μs : ℕ → Measure (Vec d)),
      (∀ n, 0 < k n) ∧
      (∀ n i, 0 < a n i) ∧
      (∀ n i, s n i ∈ unitSphere d) ∧
      (∀ n, IsMultivariateDickman (discreteSpectralMeasure (a n) (s n)) (μs n)) ∧
      Tendsto (β := FiniteMeasure (Vec d))
        (fun n ↦ (⟨discreteSpectralMeasure (a n) (s n),
          isFiniteMeasure_discreteSpectralMeasure (a n) (s n)⟩ : FiniteMeasure (Vec d)))
        atTop (𝓝 (⟨σ, (isMultivariateDickman_iff.mp hμ).1⟩ : FiniteMeasure (Vec d))) ∧
      (∃ (hprob_s : ∀ n, IsProbabilityMeasure (μs n)) (hprob : IsProbabilityMeasure μ),
        Tendsto (β := ProbabilityMeasure (Vec d))
          (fun n ↦ ⟨μs n, hprob_s n⟩) atTop (𝓝 ⟨μ, hprob⟩) ∧
        @TendstoInDistribution ℕ (Vec d) (Vec d) (fun _ ↦ Vec d) _ _ _ _ _
          (fun _ ↦ id) atTop id μs hprob_s μ hprob) := by
  obtain ⟨hσ_fin, hσ_sph, hσ_ne, hμ_prob, _⟩ := isMultivariateDickman_iff.mp hμ
  obtain ⟨k, a, s, hk, ha, hs, hσ_tend, _⟩ :=
    exists_discreteSpectralMeasure_tendsto hσ_sph hσ_ne
  let μs : ℕ → Measure (Vec d) := fun n ↦
    alphaStarLaw 1 (discreteSpectralMeasure (a n) (s n))
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
        (discreteSpectralMeasure_unitSphere (a n) (hs n))) 0
  have hμs : ∀ n, IsMultivariateDickman (discreteSpectralMeasure (a n) (s n)) (μs n) := fun n ↦
    (thrm_char_md_of_spectral (discreteSpectralMeasure_unitSphere (a n) (hs n))
      (discreteSpectralMeasure_ne_zero (hk n) (ha n) (s n)) (μs n)).mpr rfl
  have ht := tendsto_md_of_tendsto_finiteMeasure hσ_tend hμs hμ
  exact ⟨k, a, s, μs, hk, ha, hs, hμs, hσ_tend, _, hμ_prob, ht.1, ht.2⟩

/-! ### 4. Bivariate Polar Representation & Moments (`GrabchakZhangArXiv.tex:284-298`) -/

private noncomputable def vec2ToComplex (s : Vec 2) : ℂ := (s 0 : ℂ) + (s 1 : ℂ) * Complex.I

private noncomputable def angle2pi (s : Vec 2) : ℝ :=
  if 0 ≤ (vec2ToComplex s).arg then (vec2ToComplex s).arg
  else (vec2ToComplex s).arg + 2 * Real.pi

private lemma measurable_angle2pi : Measurable angle2pi := by
  have hc : Continuous vec2ToComplex :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
      ((Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).mul continuous_const)
  have hm_arg : Measurable fun s : Vec 2 ↦ (vec2ToComplex s).arg :=
    Complex.measurable_arg.comp hc.measurable
  exact Measurable.ite (measurableSet_le measurable_const hm_arg) hm_arg
    (hm_arg.add measurable_const)

private lemma angle2pi_mem_Ico (s : Vec 2) : angle2pi s ∈ Ico 0 (2 * Real.pi) := by
  dsimp only [angle2pi]
  split_ifs with h0
  · exact ⟨h0, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
  · push Not at h0
    exact ⟨by linarith [Complex.neg_pi_lt_arg (vec2ToComplex s), Real.pi_pos], by linarith⟩

private lemma bivariateAngleMap_angle2pi {s : Vec 2} (hs : s ∈ unitSphere 2) :
    bivariateAngleMap (angle2pi s) = s := by
  have hnorm_s : ‖s‖ = 1 := mem_unitSphere_iff.mp hs
  have hsq : s 0 ^ 2 + s 1 ^ 2 = 1 := by
    have h2 : ‖s‖ ^ 2 = 1 := by rw [hnorm_s, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h2
  have hnorm_c : ‖vec2ToComplex s‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm]
    have hre : (vec2ToComplex s).re = s 0 := by simp [vec2ToComplex]
    have him : (vec2ToComplex s).im = s 1 := by simp [vec2ToComplex]
    rw [Complex.normSq_apply, hre, him, ← sq, ← sq, hsq]
  have hc_ne : vec2ToComplex s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_c
    norm_num at hnorm_c
  have hcos : Real.cos (angle2pi s) = s 0 := by
    have hre : (vec2ToComplex s).re = s 0 := by simp [vec2ToComplex]
    dsimp only [angle2pi]
    split_ifs
    · rw [Complex.cos_arg hc_ne, hnorm_c, div_one, hre]
    · rw [Real.cos_add_two_pi, Complex.cos_arg hc_ne, hnorm_c, div_one, hre]
  have hsin : Real.sin (angle2pi s) = s 1 := by
    have him : (vec2ToComplex s).im = s 1 := by simp [vec2ToComplex]
    dsimp only [angle2pi]
    split_ifs
    · rw [Complex.sin_arg, hnorm_c, div_one, him]
    · rw [Real.sin_add_two_pi, Complex.sin_arg, hnorm_c, div_one, him]
  ext i
  fin_cases i
  · simpa [bivariateAngleMap_zero] using hcos
  · simpa [bivariateAngleMap_one] using hsin

/-- **Existence of bivariate polar representation** (`GrabchakZhangArXiv.tex:284-286`):
every finite measure $\sigma$ on $\mathbb{S}^1$ is the pushforward under `bivariateAngleMap`
of a finite measure $\sigma'$ supported on $[0, 2\pi)$. -/
theorem exists_polarMeasure_of_unitSphere {σ : Measure (Vec 2)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere 2)ᶜ = 0) :
    ∃ σ' : Measure ℝ, IsFiniteMeasure σ' ∧ σ' (Ico 0 (2 * Real.pi))ᶜ = 0 ∧
      σ'.map bivariateAngleMap = σ := by
  let σ' : Measure ℝ := σ.map angle2pi
  refine ⟨σ', inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply measurable_angle2pi (measurableSet_Ico.compl)]
    have hemp : angle2pi ⁻¹' (Ico 0 (2 * Real.pi))ᶜ = ∅ := by
      ext s; simp [angle2pi_mem_Ico s]
    rw [hemp, measure_empty]
  · rw [Measure.map_map measurable_bivariateAngleMap measurable_angle2pi]
    have hae : (bivariateAngleMap ∘ angle2pi) =ᵐ[σ] id := by
      filter_upwards [ae_iff.mpr hσ] with s hs
      exact bivariateAngleMap_angle2pi hs
    rw [Measure.map_congr hae, Measure.map_id]

/-- Pushforward of a nonzero measure on $\mathbb{R}$ by `bivariateAngleMap` is nonzero. -/
theorem map_bivariateAngleMap_ne_zero {σ' : Measure ℝ} (hσ'_ne : σ' ≠ 0) :
    σ'.map bivariateAngleMap ≠ 0 := by
  intro h0
  have hu := congrArg (fun m : Measure (Vec 2) ↦ m Set.univ) h0
  rw [Measure.map_apply measurable_bivariateAngleMap MeasurableSet.univ, preimage_univ,
    FunLike.coe_zero, Pi.zero_apply] at hu
  exact hσ'_ne (Measure.measure_univ_eq_zero.mp hu)

/-- Evaluation of `σ'.map bivariateAngleMap` on measurable sets via the polar integral over
`[0, 2π)` (`GrabchakZhangArXiv.tex:285-287`). -/
theorem map_bivariateAngleMap_apply {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {B : Set (Vec 2)} (hB : MeasurableSet B) :
    (σ'.map bivariateAngleMap) B =
      ∫⁻ φ in Ico 0 (2 * Real.pi), B.indicator 1 (bivariateAngleMap φ) ∂σ' := by
  rw [Measure.map_apply measurable_bivariateAngleMap hB,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ'),
    ← lintegral_indicator_one (measurable_bivariateAngleMap hB)]
  refine lintegral_congr fun φ ↦ ?_
  by_cases hφ : bivariateAngleMap φ ∈ B <;> simp [hφ]

private lemma integral_map_bivariateAngleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ' : Measure ℝ} (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0)
    {f : Vec 2 → E} (hf : Continuous f) :
    ∫ s, f s ∂(σ'.map bivariateAngleMap) =
      ∫ φ in Ico 0 (2 * Real.pi), f (bivariateAngleMap φ) ∂σ' := by
  rw [integral_map measurable_bivariateAngleMap.aemeasurable hf.aestronglyMeasurable,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ')]

/-- First-coordinate expectation formula for bivariate $\mathrm{MD}$ in polar form
(`GrabchakZhangArXiv.tex:290`):
$\mathbb{E}[X_1] = \int_{[0, 2\pi)} \cos\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem integral_coord_zero_bivariate_md {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    ∫ x, x 0 ∂μ = ∫ φ in Ico 0 (2 * Real.pi), Real.cos φ ∂σ' := by
  have _ : IsFiniteMeasure (σ'.map bivariateAngleMap) := (isMultivariateDickman_iff.mp hμ).1
  have hint := integrable_id_of_isMultivariateDickman hμ
  have hproj : (∫ x, x 0 ∂μ) = (∫ x, x ∂μ) 0 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint
    simpa [EuclideanSpace.proj] using hL
  have hσ_int : Integrable id (σ'.map bivariateAngleMap) :=
    integrable_id_of_unitSphere (map_bivariateAngleMap_unitSphere σ')
  have hproj_σ : (∫ s, s 0 ∂(σ'.map bivariateAngleMap)) =
      (∫ s, s ∂(σ'.map bivariateAngleMap)) 0 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hσ_int
    simpa [EuclideanSpace.proj] using hL
  rw [hproj, integral_id_multivariateDickman_eq_integral hμ, ← hproj_σ,
    integral_map_bivariateAngleMap hσ' (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)]
  simp only [bivariateAngleMap_zero]

/-- Second-coordinate expectation formula for bivariate $\mathrm{MD}$ in polar form
(`GrabchakZhangArXiv.tex:290`, corrected from the misprint $\mathrm{E}[X_1]$):
$\mathbb{E}[X_2] = \int_{[0, 2\pi)} \sin\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem integral_coord_one_bivariate_md {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    ∫ x, x 1 ∂μ = ∫ φ in Ico 0 (2 * Real.pi), Real.sin φ ∂σ' := by
  have _ : IsFiniteMeasure (σ'.map bivariateAngleMap) := (isMultivariateDickman_iff.mp hμ).1
  have hint := integrable_id_of_isMultivariateDickman hμ
  have hproj : (∫ x, x 1 ∂μ) = (∫ x, x ∂μ) 1 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint
    simpa [EuclideanSpace.proj] using hL
  have hσ_int : Integrable id (σ'.map bivariateAngleMap) :=
    integrable_id_of_unitSphere (map_bivariateAngleMap_unitSphere σ')
  have hproj_σ : (∫ s, s 1 ∂(σ'.map bivariateAngleMap)) =
      (∫ s, s ∂(σ'.map bivariateAngleMap)) 1 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hσ_int
    simpa [EuclideanSpace.proj] using hL
  rw [hproj, integral_id_multivariateDickman_eq_integral hμ, ← hproj_σ,
    integral_map_bivariateAngleMap hσ' (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)]
  simp only [bivariateAngleMap_one]

/-- First-coordinate variance formula for bivariate $\mathrm{MD}$ in polar form
(`GrabchakZhangArXiv.tex:293`):
$\mathrm{Var}(X_1) = \frac{1}{2} \int_{[0, 2\pi)} \cos^2\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem variance_coord_zero_bivariate_md {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    variance (fun x : Vec 2 ↦ x 0) μ =
      (1 / 2 : ℝ) * ∫ φ in Ico 0 (2 * Real.pi), Real.cos φ ^ 2 ∂σ' := by
  rw [variance_coord_multivariateDickman hμ 0,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (map_bivariateAngleMap_unitSphere σ')),
    integral_map_bivariateAngleMap hσ' (by fun_prop : Continuous fun s : Vec 2 ↦ s 0 ^ 2)]
  simp only [bivariateAngleMap_zero]

/-- Second-coordinate variance formula for bivariate $\mathrm{MD}$ in polar form
(`GrabchakZhangArXiv.tex:293`):
$\mathrm{Var}(X_2) = \frac{1}{2} \int_{[0, 2\pi)} \sin^2\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem variance_coord_one_bivariate_md {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    variance (fun x : Vec 2 ↦ x 1) μ =
      (1 / 2 : ℝ) * ∫ φ in Ico 0 (2 * Real.pi), Real.sin φ ^ 2 ∂σ' := by
  rw [variance_coord_multivariateDickman hμ 1,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (map_bivariateAngleMap_unitSphere σ')),
    integral_map_bivariateAngleMap hσ' (by fun_prop : Continuous fun s : Vec 2 ↦ s 1 ^ 2)]
  simp only [bivariateAngleMap_one]

/-- Covariance formula for bivariate $\mathrm{MD}$ in polar form (`GrabchakZhangArXiv.tex:297`):
$\mathrm{Cov}(X_1, X_2) =
\frac{1}{2} \int_{[0, 2\pi)} \cos\phi\sin\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem cov_coords_bivariate_md {σ' : Measure ℝ}
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    cov[fun x : Vec 2 ↦ x 0, fun x : Vec 2 ↦ x 1; μ] =
      (1 / 2 : ℝ) * ∫ φ in Ico 0 (2 * Real.pi), Real.cos φ * Real.sin φ ∂σ' := by
  rw [cov_coord_multivariateDickman hμ 0 1,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (map_bivariateAngleMap_unitSphere σ')),
    integral_map_bivariateAngleMap hσ' (by fun_prop : Continuous fun s : Vec 2 ↦ s 0 * s 1)]
  simp only [bivariateAngleMap_zero, bivariateAngleMap_one]

/-! ### 5. Bivariate Simulation Methods: SN, TA, and DS Convergence
(`GrabchakZhangArXiv.tex:300-321`) -/

/-- Truncated shot-noise simulation approximation (**SN** method,
`GrabchakZhangArXiv.tex` lines 300–304):
$\sum_{i=1}^k (U_1 \cdots U_i)^{1/\theta} (\cos \phi_i, \sin \phi_i)$. -/
noncomputable def snApprox {Ω : Type*} (θ : ℝ) (U φ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Vec 2 :=
  ∑ i ∈ Finset.range k,
    ((∏ j ∈ Finset.range (i + 1), max 0 (U j ω)) ^ θ⁻¹) • bivariateAngleMap (φ i ω)

/-- Definitional unfolding of `snApprox`. -/
theorem snApprox_def {Ω : Type*} (θ : ℝ) (U φ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    snApprox θ U φ k ω = ∑ i ∈ Finset.range k,
      ((∏ j ∈ Finset.range (i + 1), max 0 (U j ω)) ^ θ⁻¹) • bivariateAngleMap (φ i ω) := (rfl)

/-- Measurability of `snApprox θ U φ k`. -/
@[fun_prop]
theorem measurable_snApprox {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ) {U φ : ℕ → Ω → ℝ}
    (hU : ∀ k, Measurable (U k)) (hφ : ∀ i, Measurable (φ i)) (k : ℕ) :
    Measurable (snApprox θ U φ k) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hwt : Measurable fun ω ↦ ((∏ j ∈ Finset.range (i + 1), max 0 (U j ω)) ^ θ⁻¹) :=
    (Finset.measurable_prod _ fun j _ ↦ measurable_const.max (hU j)).pow_const θ⁻¹
  exact hwt.smul (measurable_bivariateAngleMap.comp (hφ i))

/-- **Convergence of the bivariate SN simulation method** (`GrabchakZhangArXiv.tex` lines 300–304):
`snApprox θ U φ k` converges almost surely to `mvpSeries θ U (fun i ω ↦ bivariateAngleMap (φ i ω))`,
which has law `μ` (`IsMultivariateDickman (σ'.map bivariateAngleMap) μ`), and hence `snApprox θ U φ`
converges in distribution to `μ`. -/
theorem snApprox_tendsto_ae_and_md {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ'_ne : σ' ≠ 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ)
    {U φ : ℕ → Ω → ℝ} (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_indep : iIndepFun φ P)
    (hφ_law : ∀ i, HasLaw (φ i) ((ENNReal.ofReal (σ'.real Set.univ))⁻¹ • σ') P)
    (hUφ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ φ i ω) P) :
    let θ := σ'.real Set.univ
    let Z : ℕ → Ω → Vec 2 := fun i ω ↦ bivariateAngleMap (φ i ω)
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ snApprox θ U φ k ω) atTop (𝓝 (mvpSeries θ U Z ω))) ∧
    HasLaw (mvpSeries θ U Z) μ P ∧
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Ω) _ _ _ _ _
      (snApprox θ U φ) atTop id (fun _ ↦ P) _ μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 := by
  intro θ Z
  have _ : IsProbabilityMeasure μ := (isMultivariateDickman_iff.mp hμ).2.2.2.1
  have hθ : 0 < θ := measure_real_univ_pos_of_ne_zero hσ'_ne
  let σ'₁ : Measure ℝ := (ENNReal.ofReal θ)⁻¹ • σ'
  have _ : IsProbabilityMeasure σ'₁ := isProbabilityMeasure_norm_smul hσ'_ne
  let ν₁ : Measure (Vec 2) := σ'₁.map bivariateAngleMap
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_bivariateAngleMap.aemeasurable).mpr
      inferInstance
  have hν₁_sph : ν₁ (unitSphere 2)ᶜ = 0 := map_bivariateAngleMap_unitSphere σ'₁
  have hfin : (∫⁻ x in {x : Vec 2 | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ := by
    have hsub : {x : Vec 2 | 2 < ‖x‖} ⊆ (unitSphere 2)ᶜ := by
      intro x hx hs
      change 2 < ‖x‖ at hx
      rw [mem_unitSphere_iff] at hs
      linarith
    rw [Measure.restrict_eq_zero.mpr (measure_mono_null hsub hν₁_sph), lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_bivariateAngleMap.comp (hφ_meas i)
  have hZ_indep : iIndepFun Z P :=
    hφ_indep.comp (fun _ ↦ bivariateAngleMap) fun _ ↦ measurable_bivariateAngleMap
  have hZ_law : ∀ i, HasLaw (Z i) ν₁ P := fun i ↦
    (hasLaw_map measurable_bivariateAngleMap.aemeasurable).fun_comp (hφ_law i)
  have hUZ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P := by
    let ψ : (ℕ → ℝ) → (ℕ → Vec 2) := fun f i ↦ bivariateAngleMap (f i)
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦
      measurable_bivariateAngleMap.comp (measurable_pi_apply i)
    exact hUφ_indep.comp measurable_id hψ
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ snApprox θ U φ k ω) atTop (𝓝 (mvpSeries θ U Z ω)) := by
    simpa only [snApprox_def] using
      ae_tendsto_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_law
  have hlaw_alpha := hasLaw_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_meas hZ_indep hZ_law
    hUZ_indep
  have hν₁_pos : ν₁.restrict {x : Vec 2 | 0 < ‖x‖} = ν₁ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_iff.mpr hν₁_sph] with x hx
    rw [mem_unitSphere_iff] at hx
    simp [hx]
  have hσ_eq : ENNReal.ofReal θ • ν₁.restrict {x : Vec 2 | 0 < ‖x‖} = σ'.map bivariateAngleMap := by
    rw [hν₁_pos]
    dsimp only [ν₁, σ'₁]
    rw [← Measure.map_smul _ measurable_bivariateAngleMap.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top, one_smul]
  have hμ_alpha := eq_alphaStarLaw_of_isMultivariateDickman hμ
  have hlaw_μ : HasLaw (mvpSeries θ U Z) μ P := by
    refine ⟨hlaw_alpha.aemeasurable, ?_⟩
    rw [hlaw_alpha.map_eq, hμ_alpha]
    simp_rw [alphaStarLaw_def, hσ_eq]
  have hdist_mvp :
      TendstoInDistribution (snApprox θ U φ) atTop (mvpSeries θ U Z) (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun k ↦ (measurable_snApprox θ hU_meas hφ_meas k).aemeasurable)
      (measurable_mvpSeries θ hU_meas hZ_meas).aemeasurable hae
  exact ⟨hae, hlaw_μ, tendstoInDistribution_of_eq_law hdist_mvp hlaw_μ.map_eq⟩

/-- Triangular-array power simulation approximation (**TA** method,
`GrabchakZhangArXiv.tex` lines 304–309):
$\sum_{i=1}^{\lfloor k\theta \rfloor} U_i^k (\cos \phi_i, \sin \phi_i)$. -/
noncomputable def taApprox {Ω : Type*} (θ : ℝ) (U φ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Vec 2 :=
  ∑ i ∈ Finset.range (Nat.floor ((k : ℝ) * θ)), (U i ω ^ k) • bivariateAngleMap (φ i ω)

/-- Definitional unfolding of `taApprox`. -/
theorem taApprox_def {Ω : Type*} (θ : ℝ) (U φ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    taApprox θ U φ k ω =
      ∑ i ∈ Finset.range (Nat.floor ((k : ℝ) * θ)),
        (U i ω ^ k) • bivariateAngleMap (φ i ω) := (rfl)

/-- Measurability of `taApprox θ U φ k`. -/
@[fun_prop]
theorem measurable_taApprox {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ) {U φ : ℕ → Ω → ℝ}
    (hU : ∀ k, Measurable (U k)) (hφ : ∀ i, Measurable (φ i)) (k : ℕ) :
    Measurable (taApprox θ U φ k) :=
  Finset.measurable_sum _ fun i _ ↦
    ((hU i).pow_const k).smul (measurable_bivariateAngleMap.comp (hφ i))

/-- **Convergence of the bivariate TA simulation method** (`GrabchakZhangArXiv.tex` lines 304–309):
applying Theorem 3 (`thrm_conv_of_powers`) with $\alpha = 1$, $\ell \equiv 1$,
$N_k = \lfloor k\theta \rfloor$, and $c = \theta$, `taApprox θ U φ k` converges in distribution
to $\mathrm{MD}(\sigma' \circ \mathrm{angle}^{-1})$. -/
theorem taApprox_tendsto_md {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ'_ne : σ' ≠ 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ)
    {U φ : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hφ_indep : iIndepFun φ P)
    (hφ_law : ∀ i, HasLaw (φ i) ((ENNReal.ofReal (σ'.real Set.univ))⁻¹ • σ') P)
    (hUφ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ φ i ω) P) :
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Ω) _ _ _ _ _
      (taApprox (σ'.real Set.univ) U φ) atTop id (fun _ ↦ P) _ μ
      (isMultivariateDickman_iff.mp hμ).2.2.2.1 := by
  have _ : IsProbabilityMeasure μ := (isMultivariateDickman_iff.mp hμ).2.2.2.1
  let θ := σ'.real Set.univ
  have hθ : 0 < θ := measure_real_univ_pos_of_ne_zero hσ'_ne
  let σ'₁ : Measure ℝ := (ENNReal.ofReal θ)⁻¹ • σ'
  have _ : IsProbabilityMeasure σ'₁ := isProbabilityMeasure_norm_smul hσ'_ne
  let ν₀ : Measure (Vec 2) := σ'₁.map bivariateAngleMap
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_bivariateAngleMap.aemeasurable).mpr
      inferInstance
  have hν₀_sph : ν₀ (unitSphere 2)ᶜ = 0 := map_bivariateAngleMap_unitSphere σ'₁
  have hℓ : Asymptotics.IsSlowlyVaryingAtZero (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine ⟨Filter.Eventually.of_forall fun _ ↦ zero_lt_one, fun c _ ↦ ?_⟩
    simp
  have hℓ_comp : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ (1 : ℝ)) ∧ (∃ M > 0, ∀ u ∈ K, (1 : ℝ) ≤ M) :=
    fun _ _ _ ↦ ⟨⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩, ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩⟩
  have hU_supp : (TauCeti.Probability.uniformMeasure 0 1) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with
      u hu
    exact ⟨hu.1.le, hu.2⟩
  have hU_tail : ∀ x ∈ Icc (0 : ℝ) 1,
      (TauCeti.Probability.uniformMeasure 0 1).real (Ioi x) = (1 - x) ^ (1 : ℝ) * 1 := by
    intro x hx
    have hsing : (TauCeti.Probability.uniformMeasure 0 1) {x} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hsub : ({x} ∩ Ioc (0 : ℝ) 1) ⊆ {x} := inter_subset_left
      have hv0 : volume ({x} ∩ Ioc (0 : ℝ) 1) = 0 := measure_mono_null hsub (by simp)
      rw [hv0, mul_zero]
    have hIci : (TauCeti.Probability.uniformMeasure 0 1) (Ici x) =
        (TauCeti.Probability.uniformMeasure 0 1) (Ioi x) := by
      have hunion : Ioi x ∪ {x} = Ici x := by
        ext y; simp [le_iff_lt_or_eq]
      rw [← hunion, measure_union (disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton x), hsing, add_zero]
    rw [Measure.real_def, ← hIci, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hx.1,
      sub_zero, div_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2), Real.rpow_one, mul_one]
  have hγ_int : Integrable (fun x : Vec 2 ↦ ‖x‖ ^ (1 / 2 : ℝ)) ν₀ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_iff.mpr hν₀_sph] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mem_unitSphere_iff.mp hx,
      Real.one_rpow]
  let Z : ℕ → Ω → Vec 2 := fun i ω ↦ bivariateAngleMap (φ i ω)
  have hZ_indep : iIndepFun Z P :=
    hφ_indep.comp (fun _ ↦ bivariateAngleMap) fun _ ↦ measurable_bivariateAngleMap
  have hZ_law : ∀ i, HasLaw (Z i) ν₀ P := fun i ↦
    (hasLaw_map measurable_bivariateAngleMap.aemeasurable).fun_comp (hφ_law i)
  have hUZ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P := by
    let ψ : (ℕ → ℝ) → (ℕ → Vec 2) := fun f i ↦ bivariateAngleMap (f i)
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦
      measurable_bivariateAngleMap.comp (measurable_pi_apply i)
    exact hUφ_indep.comp measurable_id hψ
  let N : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) * θ)
  have hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) * 1) atTop (𝓝 θ) := by
    have hlow : Tendsto (fun n : ℕ ↦ θ - (n : ℝ)⁻¹) atTop (𝓝 (θ - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * θ)
      rw [Real.rpow_neg_one, mul_one]
      have hle : (n : ℝ) * θ - 1 ≤ (N n : ℝ) := by dsimp [N]; linarith
      calc θ - (n : ℝ)⁻¹ = ((n : ℝ) * θ - 1) * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne']
        _ ≤ (N n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hn_pos).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.rpow_neg_one, mul_one]
      have hle : (N n : ℝ) ≤ (n : ℝ) * θ := Nat.floor_le (mul_nonneg hn_pos.le hθ.le)
      calc (N n : ℝ) * (n : ℝ)⁻¹ ≤ ((n : ℝ) * θ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (inv_pos.mpr hn_pos).le
        _ = θ := by field_simp [hn_pos.ne']
  have hconv := thrm_conv_of_powers zero_lt_one hθ (by norm_num) (by norm_num) hℓ hℓ_comp
    hU_supp hU_tail hγ_int hU_indep hU_law hZ_indep hZ_law hUZ_indep hN
  have hν₀_pos : ν₀.restrict {x : Vec 2 | 0 < ‖x‖} = ν₀ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_iff.mpr hν₀_sph] with x hx
    rw [mem_unitSphere_iff] at hx
    simp [hx]
  have hσ_eq : ENNReal.ofReal ((1 : ℝ) * θ) • ν₀.restrict {x : Vec 2 | 0 < ‖x‖} =
      σ'.map bivariateAngleMap := by
    rw [one_mul, hν₀_pos]
    dsimp only [ν₀, σ'₁]
    rw [← Measure.map_smul _ measurable_bivariateAngleMap.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top, one_smul]
  have hμ_alpha := eq_alphaStarLaw_of_isMultivariateDickman hμ
  have hlim_eq : alphaStarLaw 1 (ENNReal.ofReal (1 * θ) • ν₀.restrict {x : Vec 2 | 0 < ‖x‖})
      (hasFiniteVarLevyMeasure_bdlmMeasure_smul_restrict zero_lt_one hθ.le (by norm_num)
        (by norm_num) hγ_int) 0 = μ := by
    rw [hμ_alpha]
    simp_rw [alphaStarLaw_def, hσ_eq]
  change @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Ω) _ _ _ _ _
    (fun k ω ↦ ∑ i ∈ Finset.range (N k), (U i ω ^ k) • Z i ω) atTop id (fun _ ↦ P) _ _ _
    at hconv
  simp_rw [hlim_eq] at hconv
  exact hconv

/-- **Canonical product-space witness for bivariate SN and TA simulation**: for any finite nonzero
measure `σ'` on `[0, 2π)`, there exists a probability space carrying independent i.i.d. sequences
`U_k ~ U(0, 1)` and `φ_i ~ σ' / σ'(ℝ)`. -/
theorem exists_bivariate_sn_ta_probSpace {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ'_ne : σ' ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U φ : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (U k)) ∧ iIndepFun U P ∧
      (∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      (∀ i, Measurable (φ i)) ∧ iIndepFun φ P ∧
      (∀ i, HasLaw (φ i) ((ENNReal.ofReal (σ'.real Set.univ))⁻¹ • σ') P) ∧
      IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ φ i ω) P := by
  let θ := σ'.real Set.univ
  let σ'₁ : Measure ℝ := (ENNReal.ofReal θ)⁻¹ • σ'
  have _ : IsProbabilityMeasure σ'₁ := isProbabilityMeasure_norm_smul hσ'_ne
  let P_U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let P_φ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ σ'₁
  let Ω := (ℕ → ℝ) × (ℕ → ℝ)
  let P : Measure Ω := P_U.prod P_φ
  have _ : IsProbabilityMeasure P := inferInstance
  let U : ℕ → Ω → ℝ := fun k p ↦ p.1 k
  let φ : ℕ → Ω → ℝ := fun i p ↦ p.2 i
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hU_indep : iIndepFun U P := iIndepFun_comp_measurePreserving measurePreserving_fst
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hφ_indep : iIndepFun φ P := iIndepFun_comp_measurePreserving measurePreserving_snd
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P := fun k ↦
    ((measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) k).comp
      measurePreserving_fst).hasLaw
  have hφ_law : ∀ i, HasLaw (φ i) σ'₁ P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ σ'₁) i).comp
      measurePreserving_snd).hasLaw
  have hUφ_indep : IndepFun (fun p i ↦ U i p) (fun p i ↦ φ i p) P :=
    indepFun_prod (measurable_pi_iff.mpr measurable_pi_apply)
      (measurable_pi_iff.mpr measurable_pi_apply)
  exact ⟨Ω, inferInstance, P, U, φ, inferInstance, hU_meas, hU_indep, hU_law,
    hφ_meas, hφ_indep, hφ_law, hUφ_indep⟩

/-- For any finite nonzero measure `σ'` supported on `[0, 2π)` and `k ≥ 1`,
`bivariateDiscretization σ' k` is nonzero. -/
theorem bivariateDiscretization_ne_zero {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) (hσ'_ne : σ' ≠ 0) {k : ℕ} (hk : 0 < k) :
    bivariateDiscretization σ' k ≠ 0 := by
  intro h0
  have hu := congrArg (fun m : Measure (Vec 2) ↦ m Set.univ) h0
  rw [bivariateDiscretization_univ hσ' hk, FunLike.coe_zero, Pi.zero_apply] at hu
  exact hσ'_ne (Measure.measure_univ_eq_zero.mp hu)

/-- Nonzero-weight bin reduction for `bivariateDiscretization σ' k`: restricting to the positive
mass bins `{i : Fin k | 0 < σ'.real (Ico (2π i / k) (2π (i + 1) / k))}` gives an equivalent
strictly positive discrete spectral measure. -/
theorem bivariateDiscretization_eq_discreteSpectralMeasure_pos {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) (hσ'_ne : σ' ≠ 0) {k : ℕ} (hk : 0 < k) :
    let a : Fin k → ℝ := fun i ↦
      σ'.real (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k))
    let s : Fin k → Vec 2 := fun i ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / k)
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < a i
    0 < S.card ∧
      bivariateDiscretization σ' k =
        discreteSpectralMeasure (fun j : Fin S.card ↦ a (S.equivFin.symm j).1)
          (fun j : Fin S.card ↦ s (S.equivFin.symm j).1) := by
  intro a s S
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have ha0 : ∀ i : Fin k, a i = 0 := fun i ↦ by
      have hi : i ∉ S := h_empty ▸ Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi measureReal_nonneg
    have hzero : bivariateDiscretization σ' k = 0 := by
      rw [bivariateDiscretization_def, discreteSpectralMeasure_def]
      exact Finset.sum_eq_zero fun i _ ↦ by
        change ENNReal.ofReal (a i) • Measure.dirac (s i) = 0
        rw [ha0 i, ENNReal.ofReal_zero, zero_smul]
    exact bivariateDiscretization_ne_zero hσ' hσ'_ne hk hzero
  refine ⟨Finset.card_pos.mpr hS_ne, ?_⟩
  rw [bivariateDiscretization_def, discreteSpectralMeasure_def, discreteSpectralMeasure_def]
  have hsub : ∑ i : Fin k, ENNReal.ofReal (a i) • Measure.dirac (s i) =
      ∑ i ∈ S, ENNReal.ofReal (a i) • Measure.dirac (s i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [ENNReal.ofReal_eq_zero.mpr hi, zero_smul]
  change (∑ i : Fin k, ENNReal.ofReal (a i) • Measure.dirac (s i)) =
    ∑ j : Fin S.card, ENNReal.ofReal (a (S.equivFin.symm j).1) •
      Measure.dirac (s (S.equivFin.symm j).1)
  rw [hsub]
  symm
  exact (Fintype.sum_equiv S.equivFin.symm
    (fun j ↦ ENNReal.ofReal (a (S.equivFin.symm j).1) • Measure.dirac (s (S.equivFin.symm j).1))
    (fun i : S ↦ ENNReal.ofReal (a i.1) • Measure.dirac (s i.1))
    (fun _ ↦ rfl)).trans (Finset.sum_coe_sort S
      fun i ↦ ENNReal.ofReal (a i) • Measure.dirac (s i))

/-- **Exact sum realization of the bivariate DS approximation over nonzero-weight bins**
(`GrabchakZhangArXiv.tex:310-320`): for `k ≥ 1`, summing independent `GD(a_k i)` variables over
the nonzero-weight bins `{i : Fin k | 0 < a_k i}` realizes
`MD(bivariateDiscretization σ' k)`. -/
theorem isMultivariateDickman_bivariateDiscretization_sum_gd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) (hσ'_ne : σ' ≠ 0) {k : ℕ} (hk : 0 < k)
    {ν : {i : Fin k // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / k)
      (2 * Real.pi * ((i : ℝ) + 1) / k))} → Measure ℝ}
    (hν : ∀ i, IsGeneralizedDickman
      (σ'.real (Ico (2 * Real.pi * (i.1 : ℝ) / k) (2 * Real.pi * ((i.1 : ℝ) + 1) / k)))
      (ν i))
    {Y : {i : Fin k // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / k)
      (2 * Real.pi * ((i : ℝ) + 1) / k))} → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) (ν i) P) :
    IsMultivariateDickman (bivariateDiscretization σ' k)
      (P.map (fun ω ↦ ∑ i : {i : Fin k // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / k)
        (2 * Real.pi * ((i : ℝ) + 1) / k))},
        Y i ω • bivariateAngleMap (2 * Real.pi * (i.1 : ℝ) / k))) := by
  let a : Fin k → ℝ := fun i ↦
    σ'.real (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k))
  let s : Fin k → Vec 2 := fun i ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / k)
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < a i
  obtain ⟨hS_pos, hdisc_eq⟩ :=
    bivariateDiscretization_eq_discreteSpectralMeasure_pos hσ' hσ'_ne hk
  let e_sub : {i : Fin k // 0 < a i} ≃ S :=
    Equiv.subtypeEquivRight fun i ↦ by simp [S]
  let φ : Fin S.card → {i : Fin k // 0 < a i} := fun j ↦ e_sub.symm (S.equivFin.symm j)
  have hφ_bij : Function.Bijective φ := e_sub.symm.bijective.comp S.equivFin.symm.bijective
  have hY'_indep : iIndepFun (fun j ω ↦ Y (φ j) ω) P := hY_indep.precomp hφ_bij.injective
  have hY'_law : ∀ j, HasLaw (Y (φ j)) (ν (φ j)) P := fun j ↦ hY_law (φ j)
  have ha' : ∀ j : Fin S.card, 0 < a (S.equivFin.symm j).1 := fun j ↦
    (Finset.mem_filter.mp (S.equivFin.symm j).2).2
  have hs' : ∀ j : Fin S.card, s (S.equivFin.symm j).1 ∈ unitSphere 2 := fun _ ↦
    bivariateAngleMap_mem_unitSphere _
  have hν' : ∀ j : Fin S.card, IsGeneralizedDickman (a (S.equivFin.symm j).1) (ν (φ j)) :=
    fun j ↦ hν (φ j)
  have hsum_eq : (fun ω ↦ ∑ j : Fin S.card, Y (φ j) ω • s (S.equivFin.symm j).1) =
      (fun ω ↦ ∑ i : {i : Fin k // 0 < a i}, Y i ω • s i.1) := by
    funext ω
    exact Fintype.sum_bijective φ hφ_bij
      (fun j ↦ Y (φ j) ω • s (S.equivFin.symm j).1)
      (fun i ↦ Y i ω • s i.1) fun _ ↦ rfl
  rw [hdisc_eq, ← hsum_eq]
  exact isMultivariateDickman_sum_smul_gd hS_pos ha' hs' hν' hY'_indep hY'_law

/-- **Convergence of the bivariate DS simulation method** (`GrabchakZhangArXiv.tex:310-321`):
if `μs k ~ MD(bivariateDiscretization σ' (k + 1))` and `μ ~ MD(σ'.map bivariateAngleMap)`,
then `μs k → μ` in `ProbabilityMeasure (Vec 2)` and in distribution (`TendstoInDistribution`). -/
theorem dsBivariate_tendsto_md {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0)
    {μs : ℕ → Measure (Vec 2)} {μ : Measure (Vec 2)}
    (hμs : ∀ k, IsMultivariateDickman (bivariateDiscretization σ' (k + 1)) (μs k))
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    Tendsto (β := ProbabilityMeasure (Vec 2))
      (fun k ↦ ⟨μs k, (isMultivariateDickman_iff.mp (hμs k)).2.2.2.1⟩)
      atTop (𝓝 ⟨μ, (isMultivariateDickman_iff.mp hμ).2.2.2.1⟩) ∧
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Vec 2) _ _ _ _ _
      (fun _ ↦ id) atTop id μs (fun k ↦ (isMultivariateDickman_iff.mp (hμs k)).2.2.2.1)
      μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 :=
  tendsto_md_of_tendsto_finiteMeasure (tendsto_bivariateDiscretization hσ') hμs hμ

/-- **Non-vacuous finite-sum GD realization of bivariate DS convergence**: for any finite nonzero
`σ'` on `[0, 2π)` and `μ ~ MD(σ'.map bivariateAngleMap)`, there exist explicit probability spaces
`(Ω_k, P_k)` and independent `GD`-distributed bin variables `Y_k` over the nonzero-weight bins of
`bivariateDiscretization σ' (k + 1)` whose sums realize `μ_k ~ MD(bivariateDiscretization σ' (k+1))`
and converge weakly to `μ`. -/
theorem exists_dsBivariate_sum_gd_tendsto_md {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) (hσ'_ne : σ' ≠ 0) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (σ'.map bivariateAngleMap) μ) :
    ∃ (Ωs : ℕ → Type) (mΩ : ∀ k, MeasurableSpace (Ωs k)) (Ps : ∀ k, Measure (Ωs k))
      (hPs : ∀ k, IsProbabilityMeasure (Ps k))
      (Ys : ∀ k : ℕ,
        {i : Fin (k + 1) // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / ((k + 1 : ℕ) : ℝ))
          (2 * Real.pi * ((i : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))} → Ωs k → ℝ),
      (∀ k, iIndepFun (Ys k) (Ps k)) ∧
      (∀ (k : ℕ) i, ∃ ν, IsGeneralizedDickman
        (σ'.real (Ico (2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ))
          (2 * Real.pi * ((i.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))) ν ∧
        HasLaw (Ys k i) ν (Ps k)) ∧
      (let Xs : ∀ k : ℕ, Ωs k → Vec 2 := fun k ω ↦
        ∑ i : {i : Fin (k + 1) // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / ((k + 1 : ℕ) : ℝ))
          (2 * Real.pi * ((i : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))},
          Ys k i ω • bivariateAngleMap (2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      (∀ k, IsMultivariateDickman (bivariateDiscretization σ' (k + 1)) ((Ps k).map (Xs k))) ∧
      @TendstoInDistribution ℕ (Vec 2) (Vec 2) Ωs mΩ _ _ _ _
        Xs atTop id Ps hPs μ (isMultivariateDickman_iff.mp hμ).2.2.2.1) := by
  have _ : IsProbabilityMeasure μ := (isMultivariateDickman_iff.mp hμ).2.2.2.1
  let I : ℕ → Type := fun k ↦
    {i : Fin (k + 1) // 0 < σ'.real (Ico (2 * Real.pi * (i : ℝ) / ((k + 1 : ℕ) : ℝ))
      (2 * Real.pi * ((i : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))}
  let νs : ∀ k, I k → Measure ℝ := fun k i ↦
    Classical.choose (existsUnique_generalizedDickman i.2).exists
  have hνs : ∀ k (i : I k), IsGeneralizedDickman
      (σ'.real (Ico (2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        (2 * Real.pi * ((i.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))) (νs k i) := fun k i ↦
    Classical.choose_spec (existsUnique_generalizedDickman i.2).exists
  have _ : ∀ k (i : I k), IsProbabilityMeasure (νs k i) := fun k i ↦
    (isGeneralizedDickman_iff.mp (hνs k i)).2.1
  let Ωs : ℕ → Type := fun k ↦ I k → ℝ
  let Ps : ∀ k, Measure (Ωs k) := fun k ↦ Measure.infinitePi (νs k)
  have hPs : ∀ k, IsProbabilityMeasure (Ps k) := fun k ↦ inferInstance
  let Ys : ∀ k, I k → Ωs k → ℝ := fun k i ω ↦ ω i
  have hY_indep : ∀ k, iIndepFun (Ys k) (Ps k) := fun k ↦
    TauCeti.Probability.iIndepFun_eval_infinitePi (νs k)
  have hY_law : ∀ k (i : I k), HasLaw (Ys k i) (νs k i) (Ps k) := fun k i ↦
    (measurePreserving_eval_infinitePi (νs k) i).hasLaw
  let Xs : ∀ k, Ωs k → Vec 2 := fun k ω ↦
    ∑ i : I k, Ys k i ω • bivariateAngleMap (2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hmd : ∀ k, IsMultivariateDickman (bivariateDiscretization σ' (k + 1)) ((Ps k).map (Xs k)) :=
    fun k ↦ isMultivariateDickman_bivariateDiscretization_sum_gd hσ' hσ'_ne
      (Nat.add_pos_right k zero_lt_one) (hνs k) (hY_indep k) (hY_law k)
  have hds := dsBivariate_tendsto_md hσ' hmd hμ
  have hm_X : ∀ k, AEMeasurable (Xs k) (Ps k) := fun k ↦
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const _).aemeasurable
  have hdist : @TendstoInDistribution ℕ (Vec 2) (Vec 2) Ωs (fun _ ↦ inferInstance) _ _ _ _
      Xs atTop id Ps hPs μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 := by
    refine ⟨hm_X, aemeasurable_id, ?_⟩
    simpa only [Measure.map_id] using hds.1
  exact ⟨Ωs, fun _ ↦ inferInstance, Ps, hPs, Ys, hY_indep,
    fun k i ↦ ⟨νs k i, hνs k i, hY_law k i⟩, hmd, hdist⟩

/-! ### 6. Section 5 Concrete Models Summary (`GrabchakZhangArXiv.tex:323-369`) -/

/-- **Existence and uniqueness of the bivariate beta $\mathrm{MD}$ model**
(`GrabchakZhangArXiv.tex:327-331`): for every $\alpha, \beta > 0$, there exists a unique
multivariate Dickman distribution $\mathrm{MD}(\sigma^{\alpha,\beta})$. -/
theorem existsUnique_betaMD {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃! μ : Measure (Vec 2), IsMultivariateDickman (betaSpectralMeasure α β) μ := by
  have _ : IsProbabilityMeasure (betaSpectralMeasure α β) :=
    isProbabilityMeasure_betaSpectralMeasure hα hβ
  exact existsUnique_multivariateDickman (betaSpectralMeasure_unitSphere α β)
    (betaSpectralMeasure_ne_zero hα hβ)

/-- **Moments of the $\alpha = \beta = 1$ bivariate beta $\mathrm{MD}$ model**
(`GrabchakZhangArXiv.tex:331, 344-348`): when $\alpha = \beta = 1$ (uniform angle on $[0, 2\pi)$),
$X \sim \mathrm{MD}(\sigma^{1,1})$ has mean $(0, 0)$, coordinate variances $1/4$, and covariance
$0$. -/
theorem betaMD_moments_one_one {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (betaSpectralMeasure 1 1) μ) :
    (∫ x, x 0 ∂μ = 0) ∧
    (∫ x, x 1 ∂μ = 0) ∧
    variance (fun x : Vec 2 ↦ x 0) μ = 1 / 4 ∧
    variance (fun x : Vec 2 ↦ x 1) μ = 1 / 4 ∧
    cov[fun x : Vec 2 ↦ x 0, fun x : Vec 2 ↦ x 1; μ] = 0 := by
  let σ' := TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  have hσ'_supp : σ' (Ico 0 (2 * Real.pi))ᶜ = 0 := by
    have hne : ∀ᵐ x ∂σ', x ≠ 2 * Real.pi := ae_iff.mpr (by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hv : volume ({2 * Real.pi} ∩ Ioc (0 : ℝ) (2 * Real.pi)) = 0 :=
        measure_mono_null inter_subset_left (by simp)
      simp [hv])
    have hae : ∀ᵐ φ ∂σ', φ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ))
        (b := 2 * Real.pi), hne] with φ hmem hne'
      exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne'⟩
    exact ae_iff.mp hae
  have hμ' : IsMultivariateDickman (σ'.map bivariateAngleMap) μ := by
    rwa [← betaSpectralMeasure_one_one]
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hres : ∀ f : ℝ → ℝ, (∫ φ in Ico 0 (2 * Real.pi), f φ ∂σ') =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := fun f ↦ by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ'_supp),
      TauCeti.Probability.integral_uniformMeasure h2pi_pos.le, sub_zero, smul_eq_mul]
  have hcos_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]
  have hsin_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
    rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hcos_sq : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
    rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
    ring
  have hsin_sq : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
    rw [integral_sin_sq, Real.sin_two_pi, Real.sin_zero]
    ring
  have hcossin : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ = 0 := by
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t ^ 2) (Real.cos φ * Real.sin φ) φ := by
      intro φ _
      have hs := (Real.hasDerivAt_sin φ).pow 2
      have hc := hs.const_mul (1 / 2 : ℝ)
      convert hc using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.sin_two_pi, Real.sin_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_coord_zero_bivariate_md hσ'_supp hμ', hres, hcos_int, mul_zero]
  · rw [integral_coord_one_bivariate_md hσ'_supp hμ', hres, hsin_int, mul_zero]
  · rw [variance_coord_zero_bivariate_md hσ'_supp hμ', hres, hcos_sq]
    field_simp [Real.pi_pos.ne']
    ring
  · rw [variance_coord_one_bivariate_md hσ'_supp hμ', hres, hsin_sq]
    field_simp [Real.pi_pos.ne']
    ring
  · rw [cov_coords_bivariate_md hσ'_supp hμ', hres, hcossin, mul_zero, mul_zero]

/-- **Convergence of SN, TA, and DS simulation methods for the bivariate beta $\mathrm{MD}$ model**
(`GrabchakZhangArXiv.tex` lines 327–331, 344–351): for all $\alpha, \beta > 0$, all three
simulation methods converge to $\mathrm{MD}(\sigma^{\alpha,\beta})$. -/
theorem betaMD_methods_converge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {μ : Measure (Vec 2)} (hμ : IsMultivariateDickman (betaSpectralMeasure α β) μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U φ : ℕ → Ω → ℝ} (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_indep : iIndepFun φ P)
    (hφ_law : ∀ i, HasLaw (φ i)
      (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)) P)
    (hUφ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ φ i ω) P)
    {μs_ds : ℕ → Measure (Vec 2)}
    (hμs_ds : ∀ k, IsMultivariateDickman
      (bivariateDiscretization
        (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)) (k + 1))
      (μs_ds k)) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ snApprox 1 U φ k ω) atTop
      (𝓝 (mvpSeries 1 U (fun i ω ↦ bivariateAngleMap (φ i ω)) ω))) ∧
    HasLaw (mvpSeries 1 U (fun i ω ↦ bivariateAngleMap (φ i ω))) μ P ∧
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Ω) _ _ _ _ _
      (snApprox 1 U φ) atTop id (fun _ ↦ P) _ μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 ∧
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Ω) _ _ _ _ _
      (taApprox 1 U φ) atTop id (fun _ ↦ P) _ μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 ∧
    Tendsto (β := ProbabilityMeasure (Vec 2))
      (fun k ↦ ⟨μs_ds k, (isMultivariateDickman_iff.mp (hμs_ds k)).2.2.2.1⟩)
      atTop (𝓝 ⟨μ, (isMultivariateDickman_iff.mp hμ).2.2.2.1⟩) ∧
    @TendstoInDistribution ℕ (Vec 2) (Vec 2) (fun _ ↦ Vec 2) _ _ _ _ _
      (fun _ ↦ id) atTop id μs_ds (fun k ↦ (isMultivariateDickman_iff.mp (hμs_ds k)).2.2.2.1)
      μ (isMultivariateDickman_iff.mp hμ).2.2.2.1 := by
  let σ' : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hσ'_eq : σ' = (ProbabilityTheory.betaMeasure α β).map (fun t ↦ 2 * Real.pi * t) :=
    betaAngularMeasure_eq_map_betaMeasure α β
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have hσ'_prob : IsProbabilityMeasure σ' := by
    rw [hσ'_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_id).aemeasurable).mpr inferInstance
  have hσ'_supp : σ' (Ico 0 (2 * Real.pi))ᶜ = 0 := by
    rw [hσ'_eq, Measure.map_apply (by fun_prop) measurableSet_Ico.compl]
    refine ae_iff.mp ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with t ht
    change 2 * Real.pi * t ∈ Ico (0 : ℝ) (2 * Real.pi)
    exact ⟨mul_nonneg h2pi_pos.le ht.1.le, (mul_lt_iff_lt_one_right h2pi_pos).mpr ht.2⟩
  have hσ'_ne : σ' ≠ 0 := IsProbabilityMeasure.ne_zero σ'
  have hθ_eq : σ'.real Set.univ = 1 := by simp [Measure.real_def]
  have hσ'₁_eq : (ENNReal.ofReal (σ'.real Set.univ))⁻¹ • σ' = σ' := by simp [hθ_eq]
  have hφ_law' : ∀ i, HasLaw (φ i) ((ENNReal.ofReal (σ'.real Set.univ))⁻¹ • σ') P := fun i ↦ by
    rw [hσ'₁_eq]; exact hφ_law i
  have hμ' : IsMultivariateDickman (σ'.map bivariateAngleMap) μ := by
    rwa [← betaSpectralMeasure_def]
  have hsn := snApprox_tendsto_ae_and_md hσ'_ne hμ' hU_meas hU_indep hU_law
    hφ_meas hφ_indep hφ_law' hUφ_indep
  have hta := taApprox_tendsto_md hσ'_ne hμ' hU_indep hU_law
    hφ_indep hφ_law' hUφ_indep
  have hds := dsBivariate_tendsto_md hσ'_supp hμs_ds hμ'
  rw [hθ_eq] at hsn hta
  exact ⟨hsn.1, hsn.2.1, hsn.2.2, hta, hds.1, hds.2⟩

/-- **Existence and uniqueness of the bivariate uniform discrete $\mathrm{MD}$ model**
(`GrabchakZhangArXiv.tex:352`): for every `r > 0`, there exists a unique multivariate Dickman
distribution `MD(uniformDiscreteSpectralMeasure r)`. -/
theorem existsUnique_uniformDiscreteMD {r : ℕ} (hr : 0 < r) :
    ∃! μ : Measure (Vec 2), IsMultivariateDickman (uniformDiscreteSpectralMeasure r) μ := by
  have _ : IsProbabilityMeasure (uniformDiscreteSpectralMeasure r) :=
    isProbabilityMeasure_uniformDiscreteSpectralMeasure hr
  exact existsUnique_multivariateDickman (uniformDiscreteSpectralMeasure_unitSphere r)
    (uniformDiscreteSpectralMeasure_ne_zero hr)

/-- **Finite-sum moment formulas for the uniform discrete $\mathrm{MD}$ model**
(`GrabchakZhangArXiv.tex:352`): coordinate means, variances, and covariance of
`MD(uniformDiscreteSpectralMeasure r)` expressed as finite trigonometric sums. -/
theorem uniformDiscreteMD_moments {r : ℕ} {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (uniformDiscreteSpectralMeasure r) μ) :
    (∫ x, x 0 ∂μ = (r : ℝ)⁻¹ * ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r)) ∧
    (∫ x, x 1 ∂μ = (r : ℝ)⁻¹ * ∑ i : Fin r, Real.sin (2 * Real.pi * (i : ℝ) / r)) ∧
    (variance (fun x : Vec 2 ↦ x 0) μ =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ * ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r) ^ 2)) ∧
    (variance (fun x : Vec 2 ↦ x 1) μ =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ * ∑ i : Fin r, Real.sin (2 * Real.pi * (i : ℝ) / r) ^ 2)) ∧
    (cov[fun x : Vec 2 ↦ x 0, fun x : Vec 2 ↦ x 1; μ] =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ *
        ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r) *
          Real.sin (2 * Real.pi * (i : ℝ) / r))) := by
  have _ : IsFiniteMeasure (uniformDiscreteSpectralMeasure r) := inferInstance
  have hint := integrable_id_of_isMultivariateDickman hμ
  have hproj0 : (∫ x, x 0 ∂μ) = (∫ x, x ∂μ) 0 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint
    simpa [EuclideanSpace.proj] using hL
  have hproj1 : (∫ x, x 1 ∂μ) = (∫ x, x ∂μ) 1 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint
    simpa [EuclideanSpace.proj] using hL
  have hσ_int : Integrable id (uniformDiscreteSpectralMeasure r) :=
    integrable_id_of_unitSphere (uniformDiscreteSpectralMeasure_unitSphere r)
  have hproj0_σ : (∫ s, s 0 ∂(uniformDiscreteSpectralMeasure r)) =
      (∫ s, s ∂(uniformDiscreteSpectralMeasure r)) 0 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hσ_int
    simpa [EuclideanSpace.proj] using hL
  have hproj1_σ : (∫ s, s 1 ∂(uniformDiscreteSpectralMeasure r)) =
      (∫ s, s ∂(uniformDiscreteSpectralMeasure r)) 1 := by
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hσ_int
    simpa [EuclideanSpace.proj] using hL
  have hres : (uniformDiscreteSpectralMeasure r).restrict (unitSphere 2) =
      uniformDiscreteSpectralMeasure r :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (uniformDiscreteSpectralMeasure_unitSphere r))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj0, integral_id_multivariateDickman_eq_integral hμ, ← hproj0_σ,
      integral_uniformDiscreteSpectralMeasure]
    simp [smul_eq_mul]
  · rw [hproj1, integral_id_multivariateDickman_eq_integral hμ, ← hproj1_σ,
      integral_uniformDiscreteSpectralMeasure]
    simp [smul_eq_mul]
  · rw [variance_coord_multivariateDickman hμ 0, hres, integral_uniformDiscreteSpectralMeasure]
    simp [smul_eq_mul]
  · rw [variance_coord_multivariateDickman hμ 1, hres, integral_uniformDiscreteSpectralMeasure]
    simp [smul_eq_mul]
  · rw [cov_coord_multivariateDickman hμ 0 1, hres, integral_uniformDiscreteSpectralMeasure]
    simp [smul_eq_mul]

/-- **Exact DS finite-sum realization and moment formulas for `uniformDiscreteSpectralMeasure r`**
(`GrabchakZhangArXiv.tex:352`): for `0 < r`, independent i.i.d. $Y_0, \dots, Y_{r-1} \sim
\mathrm{GD}(1/r)$ satisfy $\sum_{i=0}^{r-1} Y_i (\cos(2\pi i/r), \sin(2\pi i/r)) \sim
\mathrm{MD}(\sigma^{(r)})$, matching `μ` and its finite-sum mean, variance, and covariance
formulas. -/
theorem uniformDiscreteMD_exact_sum_and_moments {r : ℕ} (hr : 0 < r) {μ : Measure (Vec 2)}
    (hμ : IsMultivariateDickman (uniformDiscreteSpectralMeasure r) μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
    (hν : IsGeneralizedDickman ((1 : ℝ) / r) ν)
    {Y : Fin r → Ω → ℝ} (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) ν P) :
    IsMultivariateDickman (uniformDiscreteSpectralMeasure r)
      (P.map (fun ω ↦ ∑ i : Fin r, Y i ω • bivariateAngleMap (2 * Real.pi * (i : ℝ) / r))) ∧
    P.map (fun ω ↦ ∑ i : Fin r, Y i ω • bivariateAngleMap (2 * Real.pi * (i : ℝ) / r)) = μ ∧
    (∫ x, x 0 ∂μ = (r : ℝ)⁻¹ * ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r)) ∧
    (∫ x, x 1 ∂μ = (r : ℝ)⁻¹ * ∑ i : Fin r, Real.sin (2 * Real.pi * (i : ℝ) / r)) ∧
    (variance (fun x : Vec 2 ↦ x 0) μ =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ * ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r) ^ 2)) ∧
    (variance (fun x : Vec 2 ↦ x 1) μ =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ * ∑ i : Fin r, Real.sin (2 * Real.pi * (i : ℝ) / r) ^ 2)) ∧
    (cov[fun x : Vec 2 ↦ x 0, fun x : Vec 2 ↦ x 1; μ] =
      (1 / 2 : ℝ) * ((r : ℝ)⁻¹ *
        ∑ i : Fin r, Real.cos (2 * Real.pi * (i : ℝ) / r) *
          Real.sin (2 * Real.pi * (i : ℝ) / r))) := by
  have ha : ∀ _ : Fin r, (0 : ℝ) < (1 : ℝ) / r := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hr)
  have hs : ∀ i : Fin r, bivariateAngleMap (2 * Real.pi * (i : ℝ) / r) ∈ unitSphere 2 :=
    fun _ ↦ bivariateAngleMap_mem_unitSphere _
  have hsum_md : IsMultivariateDickman (uniformDiscreteSpectralMeasure r)
      (P.map (fun ω ↦ ∑ i : Fin r, Y i ω • bivariateAngleMap (2 * Real.pi * (i : ℝ) / r))) := by
    rw [uniformDiscreteSpectralMeasure_def]
    exact isMultivariateDickman_sum_smul_gd hr ha hs (fun _ ↦ hν) hY_indep hY_law
  have heq : P.map (fun ω ↦ ∑ i : Fin r, Y i ω • bivariateAngleMap (2 * Real.pi * (i : ℝ) / r)) =
      μ :=
    (existsUnique_uniformDiscreteMD hr).unique hsum_md hμ
  exact ⟨hsum_md, heq, uniformDiscreteMD_moments hμ⟩

end

end Papers.arxiv_2305_18634
