module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.GeneralBounds

import PaperLib.InformationTheory.KullbackLeibler.CondMutualInfo
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.Probability.Moments.SquaredSubgaussianMGF
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Trajectory Rate-Distortion Generalization Bounds

Formalization of trajectory rate-distortion functions (`def:RDProcess1`, `def:RDProcess2`) and
trajectory generalization bounds (`th:RDProcessSup`, `th:RDProcess`, Appendices E.7 & E.8) from
`main.tex` under standard Lean axioms. For Euclidean grid
coverings, Assumption `a:M`, and the continuous-time SGD Hausdorff-dimension bound of Appendix B
(`sec:HausdorffSGD`), see `Papers/arxiv-2303.05369/HausdorffSGD.lean`.

## Main declarations

* `Papers.«arxiv-2303.05369».trajAvgDistortion`, `trajAvgDistortion_def`,
  `trajAvgDistortion_empty`, `trajAvgDistortion_singleton`, `trajAvgDistortion_nonneg`:
  trajectory-averaged distortion along an index finset `T`.
* `Papers.«arxiv-2303.05369».rdProcessSup`, `rdProcessSup_def`, `rdProcessSup_le_mutualInfo`,
  `rdProcessSup_eq_rdDistortion`, `rdProcessSup_antitone_eps`: trajectory rate-distortion
  function $\mathfrak{RD}(\nu_S, \epsilon; Q_{W^{\mathbb{T}}|S})$ (`def:RDProcess1`, eq. `(30)`).
* `Papers.«arxiv-2303.05369».rdProcessCond`, `rdProcessCond_def`, `rdProcessCond_le_mutualInfo`,
  `rdProcessCond_antitone_eps`, `rdProcessCond_eq_top_of_empty`: dataset-conditional trajectory
  rate-distortion function $\mathfrak{RD}(s, \epsilon; P_{W^{\mathbb{T}}|s})$
  (`def:RDProcess2`, eq. `(31)`).
* `Papers.«arxiv-2303.05369».prob_trajGenError_le_of_rdProcessSup`,
  `prob_trajGenError_le_of_rdProcessSup_const`,
  `erratum_thRDProcessSup_forall_counterexample`: trajectory rate-distortion generalization tail
  bounds (`th:RDProcessSup`, Proof E.7) and discrete `Bool` counterexample to the unrestricted
  `∀ π` quantifier.
* `Papers.«arxiv-2303.05369».prob_trajGenError_le_of_rdProcessCond_kernel`,
  `prob_trajGenError_le_of_rdProcessCond`: data-dependent trajectory rate-distortion
  generalization tail bounds (`th:RDProcess`, Proof E.8).

## Source correspondence

* `\label{def:RDProcess1}` (`main.tex`, eq. `(30)`, ll. 418–422): `rdProcessSup`,
  `rdProcessSup_def`, `rdProcessSup_le_mutualInfo`, `rdProcessSup_eq_rdDistortion`.
* `\label{th:RDProcessSup}` (`main.tex`, ll. 426–430; proof Appendix E.7 `\label{pr:RDProcessSup}`,
  ll. 1020–1039): `prob_trajGenError_le_of_rdProcessSup`,
  `prob_trajGenError_le_of_rdProcessSup_const`,
  `erratum_thRDProcessSup_forall_counterexample`.
* `\label{def:RDProcess2}` (`main.tex`, eq. `(31)`, ll. 432–435): `trajAvgDistortion`,
  `rdProcessCond`, `rdProcessCond_def`, `rdProcessCond_le_mutualInfo`.
* `\label{th:RDProcess}` (`main.tex`, ll. 438–444; proof Appendix E.8 `\label{pr:RDProcess}`,
  ll. 1046–1105): `prob_trajGenError_le_of_rdProcessCond_kernel`,
  `prob_trajGenError_le_of_rdProcessCond`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Topology

section TrajectoryDistortion

variable {ι W Wh : Type*}

/-- Trajectory-averaged distortion $\rho(w^{\mathbb{T}}, \hat{w}^{\mathbb{T}}) =
\frac{1}{|T|} \sum_{t \in T} \rho(w_t, \hat{w}_t)$ along a finite index set `T`. -/
noncomputable def trajAvgDistortion (ρ : W → Wh → ℝ) (T : Finset ι)
    (w : ι → W) (wh : ι → Wh) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ t ∈ T, ρ (w t) (wh t)

/-- Definitional unfolding of `trajAvgDistortion`. -/
theorem trajAvgDistortion_def (ρ : W → Wh → ℝ) (T : Finset ι) (w : ι → W) (wh : ι → Wh) :
    trajAvgDistortion ρ T w wh = (T.card : ℝ)⁻¹ * ∑ t ∈ T, ρ (w t) (wh t) := by rfl

/-- Trajectory average distortion over the empty index finset is `0`. -/
@[simp]
theorem trajAvgDistortion_empty (ρ : W → Wh → ℝ) (w : ι → W) (wh : ι → Wh) :
    trajAvgDistortion ρ ∅ w wh = 0 := by
  simp [trajAvgDistortion_def]

/-- Trajectory average distortion over a singleton index finset `{t}` equals `ρ (w t) (wh t)`. -/
@[simp]
theorem trajAvgDistortion_singleton (ρ : W → Wh → ℝ) (t : ι) (w : ι → W) (wh : ι → Wh) :
    trajAvgDistortion ρ {t} w wh = ρ (w t) (wh t) := by
  simp [trajAvgDistortion_def]

/-- Nonnegativity of `trajAvgDistortion` when `ρ` takes nonnegative values on `T`. -/
theorem trajAvgDistortion_nonneg {ρ : W → Wh → ℝ} {T : Finset ι} {w : ι → W} {wh : ι → Wh}
    (hρ : ∀ t ∈ T, 0 ≤ ρ (w t) (wh t)) :
    0 ≤ trajAvgDistortion ρ T w wh := by
  rw [trajAvgDistortion_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hρ)

end TrajectoryDistortion

section TrajectoryRateDistortionDefs

variable {ι Z W Wh : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Wh] {n : ℕ}

/-- Trajectory rate-distortion function $\mathfrak{RD}(\nu_S, \epsilon; Q_{W^{\mathbb{T}}|S})$
(`def:RDProcess1`, eq. `(30)`), defined as the infimum of $I_{\nu_S p_{\hat{W}^{\mathbb{T}}|S}}
(S; \hat{W}^{\mathbb{T}})$ subject to average generalization distortion $\le \epsilon$. -/
noncomputable def rdProcessSup (ν_S : Measure (Fin n → Z)) (μ : Measure Z) (ℓ : Z → W → ℝ)
    (T : Finset ι) (ε : ℝ) (Q_W : Kernel (Fin n → Z) (ι → W)) : ℝ≥0∞ :=
  ⨅ (p : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel p)
    (_ : Integrable
          (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
            trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
          ((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst) ∧
        ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
          (trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
          ∂((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε),
    mutualInfo (ν_S ⊗ₘ p)

/-- Definitional unfolding of `rdProcessSup`. -/
theorem rdProcessSup_def (ν_S : Measure (Fin n → Z)) (μ : Measure Z) (ℓ : Z → W → ℝ)
    (T : Finset ι) (ε : ℝ) (Q_W : Kernel (Fin n → Z) (ι → W)) :
    rdProcessSup ν_S μ ℓ T ε Q_W =
      ⨅ (p : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel p)
        (_ : Integrable
              (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
                trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
              ((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst) ∧
            ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
              (trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
              ∂((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε),
        mutualInfo (ν_S ⊗ₘ p) := by rfl

/-- Any distortion-feasible Markov kernel gives an upper bound on `rdProcessSup`. -/
theorem rdProcessSup_le_mutualInfo {ν_S : Measure (Fin n → Z)} {μ : Measure Z}
    {ℓ : Z → W → ℝ} {T : Finset ι} {ε : ℝ} {Q_W : Kernel (Fin n → Z) (ι → W)}
    (p : Kernel (Fin n → Z) (ι → W)) [IsMarkovKernel p]
    (hint : Integrable
      (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
        trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
      ((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst))
    (hle : ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
      (trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
      ∂((ν_S ⊗ₘ Q_W) ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε) :
    rdProcessSup ν_S μ ℓ T ε Q_W ≤ mutualInfo (ν_S ⊗ₘ p) :=
  iInf_le_of_le p (iInf_le_of_le inferInstance (iInf_le_of_le ⟨hint, hle⟩ le_rfl))

/-- For a Markov kernel `Q_W`, `rdProcessSup` coincides with `rdDistortion` of `ν_S ⊗ₘ Q_W`
under trajectory generalization-error distortion. -/
theorem rdProcessSup_eq_rdDistortion (ν_S : Measure (Fin n → Z)) [SFinite ν_S] (μ : Measure Z)
    (ℓ : Z → W → ℝ) (T : Finset ι) (ε : ℝ) (Q_W : Kernel (Fin n → Z) (ι → W))
    [IsMarkovKernel Q_W] :
    rdProcessSup ν_S μ ℓ T ε Q_W =
      rdDistortion (ν_S ⊗ₘ Q_W)
        (fun s w wh ↦ trajGenError μ ℓ s T w - trajGenError μ ℓ s T wh) ε := by
  rw [rdProcessSup_def, rdDistortion_def, Measure.fst_compProd]

/-- Antitonicity of `rdProcessSup` in the distortion threshold `ε`. -/
theorem rdProcessSup_antitone_eps (ν_S : Measure (Fin n → Z)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (T : Finset ι) (Q_W : Kernel (Fin n → Z) (ι → W))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    rdProcessSup ν_S μ ℓ T ε₂ Q_W ≤ rdProcessSup ν_S μ ℓ T ε₁ Q_W :=
  le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun h ↦
    iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le ⟨h.1, h.2.trans hε⟩ le_rfl))

/-- Dataset-conditional trajectory rate-distortion function
$\mathfrak{RD}(s, \epsilon; P_{W^{\mathbb{T}}|s})$ (`def:RDProcess2`, eq. `(31)`). -/
noncomputable def rdProcessCond (π_s : Measure (ι → W)) (ρ : W → Wh → ℝ)
    (T : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (p : Kernel (ι → W) (ι → Wh)) (_ : IsMarkovKernel p)
    (_ : Integrable (fun z : (ι → W) × (ι → Wh) ↦ trajAvgDistortion ρ T z.1 z.2) (π_s ⊗ₘ p) ∧
        ∫ z : (ι → W) × (ι → Wh), trajAvgDistortion ρ T z.1 z.2 ∂(π_s ⊗ₘ p) ≤ ε),
    mutualInfo (π_s ⊗ₘ p)

/-- Definitional unfolding of `rdProcessCond`. -/
theorem rdProcessCond_def (π_s : Measure (ι → W)) (ρ : W → Wh → ℝ) (T : Finset ι) (ε : ℝ) :
    rdProcessCond π_s ρ T ε =
      ⨅ (p : Kernel (ι → W) (ι → Wh)) (_ : IsMarkovKernel p)
        (_ : Integrable (fun z : (ι → W) × (ι → Wh) ↦ trajAvgDistortion ρ T z.1 z.2) (π_s ⊗ₘ p) ∧
            ∫ z : (ι → W) × (ι → Wh), trajAvgDistortion ρ T z.1 z.2 ∂(π_s ⊗ₘ p) ≤ ε),
        mutualInfo (π_s ⊗ₘ p) := by rfl

/-- Any distortion-feasible Markov kernel gives an upper bound on `rdProcessCond`. -/
theorem rdProcessCond_le_mutualInfo {π_s : Measure (ι → W)} {ρ : W → Wh → ℝ}
    {T : Finset ι} {ε : ℝ} (p : Kernel (ι → W) (ι → Wh)) [IsMarkovKernel p]
    (hint : Integrable (fun z : (ι → W) × (ι → Wh) ↦ trajAvgDistortion ρ T z.1 z.2) (π_s ⊗ₘ p))
    (hle : ∫ z : (ι → W) × (ι → Wh), trajAvgDistortion ρ T z.1 z.2 ∂(π_s ⊗ₘ p) ≤ ε) :
    rdProcessCond π_s ρ T ε ≤ mutualInfo (π_s ⊗ₘ p) :=
  iInf_le_of_le p (iInf_le_of_le inferInstance (iInf_le_of_le ⟨hint, hle⟩ le_rfl))

/-- Antitonicity of `rdProcessCond` in the distortion threshold `ε`. -/
theorem rdProcessCond_antitone_eps (π_s : Measure (ι → W)) (ρ : W → Wh → ℝ)
    (T : Finset ι) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    rdProcessCond π_s ρ T ε₂ ≤ rdProcessCond π_s ρ T ε₁ :=
  le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun h ↦
    iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le ⟨h.1, h.2.trans hε⟩ le_rfl))

/-- When no Markov kernel meets the trajectory distortion threshold, `rdProcessCond` equals `⊤`. -/
theorem rdProcessCond_eq_top_of_empty (π_s : Measure (ι → W)) (ρ : W → Wh → ℝ)
    (T : Finset ι) (ε : ℝ)
    (hempty : ∀ (p : Kernel (ι → W) (ι → Wh)), IsMarkovKernel p →
      ¬ (Integrable (fun z : (ι → W) × (ι → Wh) ↦ trajAvgDistortion ρ T z.1 z.2) (π_s ⊗ₘ p) ∧
        ∫ z : (ι → W) × (ι → Wh), trajAvgDistortion ρ T z.1 z.2 ∂(π_s ⊗ₘ p) ≤ ε)) :
    rdProcessCond π_s ρ T ε = ⊤ :=
  eq_top_iff.2 (le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun h ↦ absurd h (hempty p hp))

end TrajectoryRateDistortionDefs

section TrajectoryMeasurabilityHelpers

private lemma measurable_popRisk_of_mem_Icc {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable fun w : W ↦ popRisk μ ℓ w := by
  have hswap : Measurable (Function.uncurry fun w z ↦ ℓ z w) :=
    hℓ.comp (measurable_snd.prodMk measurable_fst)
  have hint := (MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := μ) hswap.stronglyMeasurable).measurable
  simpa only [popRisk_def] using hint

private lemma measurable_uncurry_genError {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry fun (s : Fin n → Z) (w : W) ↦ genError μ ℓ s w) := by
  have hpop : Measurable fun p : (Fin n → Z) × W ↦ popRisk μ ℓ p.2 :=
    (measurable_popRisk_of_mem_Icc μ hℓ).comp measurable_snd
  have hemp : Measurable fun p : (Fin n → Z) × W ↦ empRisk ℓ p.1 p.2 := by
    simp_rw [empRisk_def]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
    have hcomp : Measurable (Function.uncurry ℓ ∘ fun p : (Fin n → Z) × W ↦ (p.1 i, p.2)) :=
      hℓ.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    exact hcomp
  simp only [genError_def]
  exact hpop.sub hemp

private lemma measurable_uncurry_trajGenError {ι Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
    (μ : Measure Z) [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (T : Finset ι) :
    Measurable (Function.uncurry fun (s : Fin n → Z) (wTraj : ι → W) ↦
      trajGenError μ ℓ s T wTraj) := by
  simp only [trajGenError_def]
  refine (Finset.measurable_sum T fun t _ ↦ ?_).const_mul _
  exact (measurable_uncurry_genError μ hℓ).comp
    (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))

private lemma measurableSet_diagonal_probabilityMeasure {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] :
    MeasurableSet (Set.diagonal (ProbabilityMeasure X)) := by
  let _ : TopologicalSpace X := (upgradeStandardBorel X).toTopologicalSpace
  have : PolishSpace X := (upgradeStandardBorel X).toPolishSpace
  have : BorelSpace X := ⟨eq_borel_upgradeStandardBorel X⟩
  have : IsSuslinSpace X := IsSuslinSpace.of_polishSpace X
  have : IsSuslinSpace (ProbabilityMeasure X) := IsSuslinSpace.probabilityMeasure X
  have : BorelSpace (ProbabilityMeasure X) := ⟨ProbabilityMeasure.measurableSpace_eq_borel X⟩
  exact measurableSet_diagonal

private lemma integrable_trajGenError_of_mem_Icc {ι Z W Ω : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {T : Finset ι} (hT : T.Nonempty)
    {P : Measure Ω} [IsFiniteMeasure P]
    {sMap : Ω → Fin n → Z} (hsMap : Measurable sMap)
    {wMap : Ω → ι → W} (hwMap : Measurable wMap) :
    Integrable (fun ω ↦ trajGenError μ ℓ (sMap ω) T (wMap ω)) P := by
  refine Integrable.of_mem_Icc (-1) 1
    ((measurable_uncurry_trajGenError μ hℓ T).comp (hsMap.prodMk hwMap)).aemeasurable
    (ae_of_all _ fun ω ↦ abs_le.mp ?_)
  have hle := abs_trajGenError_le_of_mem_Icc (μ := μ) hn (s := sMap ω) hT (w := wMap ω)
    (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _)
    (fun t _ i ↦ hℓ01 _ _)
  linarith

end TrajectoryMeasurabilityHelpers

section TrajectoryRateDistortionSup

/-- **Trajectory rate-distortion generalization tail bound** (`th:RDProcessSup`, Proof E.7) for
any fixed Markov kernel $\pi_S : \mathcal{Z}^n \leadsto W^{\mathbb{T}}$: when
$\ell : \mathcal{Z} \times W \to [0, 1]$, $n \ge 1$, $T \neq \emptyset$, and
$\sup_{\nu \in \mathcal{G}_S^\delta} \mathfrak{RD}(\nu, \epsilon; \pi_S) < \infty$, with
probability at least $1 - \delta$ over $S \sim \mu^{\otimes n}$,
$$\mathbb{E}_{W^{\mathbb{T}} \sim \pi_S}[\mathrm{gen}(S, W^{\mathbb{T}})] \le
\sqrt{\frac{\sup_{\nu \in \mathcal{G}_S^\delta} \mathfrak{RD}(\nu, \epsilon; \pi_S) +
\log(1/\delta)}{2n}} + \epsilon.$$ -/
theorem prob_trajGenError_le_of_rdProcessSup {ι Z W : Type*}
    [Countable ι] [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {T : Finset ι} (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ)
    (π_S : Kernel (Fin n → Z) (ι → W)) [IsMarkovKernel π_S]
    (hRsup : (⨆ ν ∈ gDeltaSet (Measure.pi fun _ : Fin n ↦ μ) δ,
      rdProcessSup ν μ ℓ T ε π_S) ≠ ⊤) :
    let P_S : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
    let Rsup : ℝ := (⨆ ν ∈ gDeltaSet P_S δ, rdProcessSup ν μ ℓ T ε π_S).toReal
    P_S {s : Fin n → Z |
      Real.sqrt ((Rsup + Real.log (1 / δ)) / (2 * (n : ℝ))) + ε <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)} ≤
      ENNReal.ofReal δ := by
  intro P_S Rsup
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hδ1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_nonneg : 0 ≤ Rsup := ENNReal.toReal_nonneg
  have harg_pos : 0 < (Rsup + Real.log (1 / δ)) / (2 * (n : ℝ)) := by positivity
  let Δ₀ : ℝ := Real.sqrt ((Rsup + Real.log (1 / δ)) / (2 * (n : ℝ))) + ε
  let f : (Fin n → Z) → (ι → W) → ℝ := fun s wTraj ↦ trajGenError μ ℓ s T wTraj
  let π_map : (Fin n → Z) → ProbabilityMeasure (ι → W) := fun s ↦ ⟨π_S s, inferInstance⟩
  have hπ_map_meas : Measurable π_map :=
    ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun _ hC ↦
      π_S.measurable_coe hC
  let Dom : (Fin n → Z) → ProbabilityMeasure (ι → W) → Prop := fun s π ↦ π = π_map s
  have hDom_meas : MeasurableSet {p : (Fin n → Z) × ProbabilityMeasure (ι → W) | Dom p.1 p.2} := by
    have heq : {p : (Fin n → Z) × ProbabilityMeasure (ι → W) | Dom p.1 p.2} =
        (fun p : (Fin n → Z) × ProbabilityMeasure (ι → W) ↦ (π_map p.1, p.2)) ⁻¹'
          Set.diagonal (ProbabilityMeasure (ι → W)) := by
      ext ⟨s, π⟩; simp [Dom, eq_comm]
    rw [heq]
    exact ((hπ_map_meas.comp measurable_fst).prodMk measurable_snd)
      measurableSet_diagonal_probabilityMeasure
  have hevent : {s : Fin n → Z | Δ₀ < ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)} ⊆
      {s : Fin n → Z | ∃ π : ProbabilityMeasure (ι → W),
        Dom s π ∧ Integrable (f s) (π : Measure (ι → W)) ∧
          Δ₀ < ∫ wTraj, f s wTraj ∂(π : Measure (ι → W))} := by
    intro s hs
    refine ⟨π_map s, rfl, ?_, hs⟩
    exact integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT
      measurable_const measurable_id
  refine (measure_mono hevent).trans ?_
  refine prob_forall_expectation_le_of_kl_on P_S (measurable_uncurry_trajGenError μ hℓ T)
    measurable_const (measurable_uncurry_trajGenError μ hℓ T) hDom_meas (ε := ε) hδ ?_
  intro π hπ_meas ν hν hdom_ae
  let νm : Measure (Fin n → Z) := (ν : Measure (Fin n → Z))
  have : IsProbabilityMeasure νm := ν.prop
  have hπ_ae : probMeasureKernel π hπ_meas =ᵐ[νm] π_S := by
    filter_upwards [hdom_ae] with s hs
    rw [probMeasureKernel_apply]
    exact congrArg (fun x : ProbabilityMeasure (ι → W) ↦ (x : Measure (ι → W))) hs.1
  have hrd_le : rdProcessSup νm μ ℓ T ε π_S ≤ ENNReal.ofReal Rsup := by
    have hsup_le : rdProcessSup νm μ ℓ T ε π_S ≤
        ⨆ ν' ∈ gDeltaSet P_S δ, rdProcessSup ν' μ ℓ T ε π_S :=
      le_iSup_of_le νm (le_iSup_of_le hν.1 le_rfl)
    exact hsup_le.trans (le_of_eq (ENNReal.ofReal_toReal hRsup).symm)
  suffices hforall : ∀ r : ℝ, Real.log δ < r →
      (⨅ (p : Kernel (Fin n → Z) (ι → W))
        (_ : p ∈ tailExpDistortionSet νm π (fun _ _ ↦ Δ₀)
          (fun s wTraj ↦ trajGenError μ ℓ s T wTraj) ε)
        (q : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P_S νm p q (fun s wh ↦ lam * trajGenError μ ℓ s T wh) -
          ((lam * (∫ s, Δ₀ ∂νm - ε) : ℝ) : EReal)) ≤ (r : EReal) by
    cases hLHS : (⨅ (p : Kernel (Fin n → Z) (ι → W))
        (_ : p ∈ tailExpDistortionSet νm π (fun _ _ ↦ Δ₀)
          (fun s wTraj ↦ trajGenError μ ℓ s T wTraj) ε)
        (q : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P_S νm p q (fun s wh ↦ lam * trajGenError μ ℓ s T wh) -
          ((lam * (∫ s, Δ₀ ∂νm - ε) : ℝ) : EReal)) with
    | top =>
      have h1 := hforall (Real.log δ + (1 : ℝ)) (by linarith)
      rw [hLHS] at h1
      exact absurd h1 (EReal.coe_lt_top _).not_ge
    | bot => exact bot_le
    | coe x =>
      exact EReal.coe_le_coe_iff.2 (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ by
        have h1 := hforall r hr
        rw [hLHS] at h1
        exact EReal.coe_le_coe_iff.1 h1)
  intro r hr
  let η : ℝ := r - Real.log δ
  have hη : 0 < η := sub_pos.2 hr
  have hrd_lt : rdProcessSup νm μ ℓ T ε π_S < ENNReal.ofReal (Rsup + η) :=
    hrd_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  rw [rdProcessSup_def] at hrd_lt
  obtain ⟨p, hp⟩ := iInf_lt_iff.1 hrd_lt
  obtain ⟨hp_markov, hp⟩ := iInf_lt_iff.1 hp
  obtain ⟨hfeas, hmi_lt⟩ := iInf_lt_iff.1 hp
  have hmi_ne_top : mutualInfo (νm ⊗ₘ p) ≠ ⊤ := (hmi_lt.trans ENNReal.ofReal_lt_top).ne
  have hf_int_p : Integrable (Function.uncurry f) (νm ⊗ₘ p) :=
    integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT measurable_fst measurable_snd
  have hp_mem : p ∈ tailExpDistortionSet νm π (fun _ _ ↦ Δ₀)
      (fun s wTraj ↦ trajGenError μ ℓ s T wTraj) ε := by
    refine mem_tailExpDistortionSet_iff.2 ⟨hp_markov,
      (integrable_const Δ₀).sub hf_int_p, integrable_const Δ₀, hf_int_p, ?_⟩
    change ∫ z : (Fin n → Z) × (ι → W), (Δ₀ - Function.uncurry f z) ∂(νm ⊗ₘ p) ≤ ε
    rw [integral_sub (integrable_const Δ₀) hf_int_p]
    let fstMap : (Fin n → Z) × (ι → W) → Fin n → Z := Prod.fst
    have hfstMeas : Measurable fstMap := measurable_fst
    let Q := (νm ⊗ₘ π_S) ⊗ₘ p.comap fstMap hfstMeas
    have : IsProbabilityMeasure Q := inferInstance
    have h1_eq : ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W), trajGenError μ ℓ z.1.1 T z.1.2 ∂Q =
        ∫ s, ∫ w, f s w ∂(π s : Measure (ι → W)) ∂νm := by
      have hfstQ : Q.map Prod.fst = νm ⊗ₘ π_S :=
        Measure.fst_compProd (νm ⊗ₘ π_S) (p.comap fstMap hfstMeas)
      have hf_int_prod : Integrable (Function.uncurry f) (νm ⊗ₘ π_S) :=
        integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT measurable_fst measurable_snd
      have hf_int_prob : Integrable (Function.uncurry f) (νm ⊗ₘ probMeasureKernel π hπ_meas) :=
        (Measure.compProd_congr hπ_ae).symm ▸ hf_int_prod
      calc ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W), Function.uncurry f z.1 ∂Q
          = ∫ u : (Fin n → Z) × (ι → W), Function.uncurry f u ∂(Q.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable
              (hfstQ ▸ hf_int_prod).aestronglyMeasurable).symm
        _ = ∫ u : (Fin n → Z) × (ι → W), f u.1 u.2 ∂(νm ⊗ₘ π_S) := by rw [hfstQ]; rfl
        _ = ∫ u : (Fin n → Z) × (ι → W), Function.uncurry f u
              ∂(νm ⊗ₘ probMeasureKernel π hπ_meas) := by
            rw [Measure.compProd_congr hπ_ae]; rfl
        _ = ∫ s, ∫ w, f s w ∂(π s : Measure (ι → W)) ∂νm := by
            rw [Measure.integral_compProd hf_int_prob]
            simp_rw [probMeasureKernel_apply]; rfl
    have h2_eq : ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W), trajGenError μ ℓ z.1.1 T z.2 ∂Q =
        ∫ z : (Fin n → Z) × (ι → W), f z.1 z.2 ∂(νm ⊗ₘ p) := by
      have hproj : Q.map (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (z.1.1, z.2)) =
          νm ⊗ₘ p := by
        ext A hA
        have hm : Measurable (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (z.1.1, z.2)) :=
          measurable_fst.fst.prodMk measurable_snd
        rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
        have hg_meas : Measurable fun a : (Fin n → Z) × (ι → W) ↦
            ((p.comap fstMap hfstMeas) a)
              (Prod.mk a ⁻¹' ((fun z ↦ (z.1.1, z.2)) ⁻¹' A)) :=
          (p.comap fstMap hfstMeas).measurable_kernel_prodMk_left (hm hA)
        rw [Measure.lintegral_compProd hg_meas]
        refine lintegral_congr fun s ↦ ?_
        have hconst_fn : (fun w : ι → W ↦
            ((p.comap fstMap hfstMeas) (s, w))
              (Prod.mk (s, w) ⁻¹' ((fun z ↦ (z.1.1, z.2)) ⁻¹' A))) =
            fun _ ↦ (p s) (Prod.mk s ⁻¹' A) := by
          ext w; simp only [Kernel.comap_apply]; rfl
        rw [hconst_fn, lintegral_const, measure_univ, mul_one]
      calc ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
            Function.uncurry f (z.1.1, z.2) ∂Q
          = ∫ u : (Fin n → Z) × (ι → W), Function.uncurry f u
              ∂(Q.map fun z ↦ (z.1.1, z.2)) :=
            (integral_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable
              (hproj ▸ hf_int_p).aestronglyMeasurable).symm
        _ = ∫ u : (Fin n → Z) × (ι → W), f u.1 u.2 ∂(νm ⊗ₘ p) := by rw [hproj]; rfl
    have hΔ_lt_f : ∫ s, Δ₀ ∂νm ≤ ∫ s, ∫ w, f s w ∂(π s : Measure (ι → W)) ∂νm := by
      have hsupp := (mem_fSupportSet_iff.1 hν.2).2
      have h_int_f : Integrable (fun s ↦ ∫ w, f s w ∂(π s : Measure (ι → W))) νm := by
        have hcomp := (integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT
          (P := νm ⊗ₘ probMeasureKernel π hπ_meas) measurable_fst measurable_snd).integral_compProd
        simpa [probMeasureKernel_apply] using hcomp
      exact integral_mono_ae (integrable_const Δ₀) h_int_f
        (hsupp.mono fun s hs ↦ by
          change 0 < ∫ w, f s w ∂(π s : Measure (ι → W)) - Δ₀ at hs; linarith)
    have hsub_ε : ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
        trajGenError μ ℓ z.1.1 T z.1.2 ∂Q -
        ∫ z : ((Fin n → Z) × (ι → W)) × (ι → W),
        trajGenError μ ℓ z.1.1 T z.2 ∂Q ≤ ε := by
      have hint1 : Integrable (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
          trajGenError μ ℓ z.1.1 T z.1.2) Q :=
        integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT
          measurable_fst.fst measurable_fst.snd
      have hint2 : Integrable (fun z : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
          trajGenError μ ℓ z.1.1 T z.2) Q :=
        integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT
          measurable_fst.fst measurable_snd
      rw [← integral_sub hint1 hint2]
      exact hfeas.2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hΔ_lt_f ⊢
    change Δ₀ - ∫ u : (Fin n → Z) × (ι → W), f u.1 u.2 ∂(νm ⊗ₘ p) ≤ ε
    linarith
  refine iInf₂_le_of_le p hp_mem ?_
  let q : Kernel (Fin n → Z) (ι → W) := Kernel.const (Fin n → Z) (νm ⊗ₘ p).snd
  have : IsProbabilityMeasure (νm ⊗ₘ p).snd := inferInstance
  let lam : ℝ := 4 * (n : ℝ) * (Δ₀ - ε)
  have hΔ_sub : Δ₀ - ε = Real.sqrt ((Rsup + Real.log (1 / δ)) / (2 * (n : ℝ))) := by
    dsimp [Δ₀]; ring
  have hlam_pos : 0 < lam := by
    dsimp [lam]; rw [hΔ_sub]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr harg_pos)
  refine iInf_le_of_le q
    (iInf_le_of_le inferInstance (iInf_le_of_le lam (iInf_le_of_le hlam_pos ?_)))
  have hdiv_eq : ∫⁻ s, renyiDiv 1 (p s) (q s) ∂νm = mutualInfo (νm ⊗ₘ p) := by
    simp_rw [renyiDiv_one]
    rw [← TauCeti.klDiv_compProd_right (μ := νm) (κ := p) (η := q)]
    have hq_prod : νm ⊗ₘ q = (νm ⊗ₘ p).fst.prod (νm ⊗ₘ p).snd := by
      rw [Measure.fst_compProd, show q = Kernel.const (Fin n → Z) (νm ⊗ₘ p).snd from rfl,
        Measure.compProd_const]
    rw [hq_prod, mutualInfo_def]
  have hexp_bound : ∫⁻ x : (Fin n → Z) × (ι → W),
      EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P_S ⊗ₘ q) ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 / (8 * (n : ℝ)))) := by
    have hPq : P_S ⊗ₘ q = P_S.prod (νm ⊗ₘ p).snd := by
      rw [show q = Kernel.const (Fin n → Z) (νm ⊗ₘ p).snd from rfl, Measure.compProd_const]
    have hmeas_exp : Measurable fun x : (Fin n → Z) × (ι → W) ↦
        ENNReal.ofReal (Real.exp (lam * f x.1 x.2)) :=
      (((measurable_uncurry_trajGenError μ hℓ T).const_mul lam).exp).ennreal_ofReal
    have hofReal : (fun x : (Fin n → Z) × (ι → W) ↦ EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal)) =
        fun x ↦ ENNReal.ofReal (Real.exp (lam * f x.1 x.2)) := by
      ext x; rw [EReal.exp_coe]
    rw [hPq, hofReal, lintegral_prod_symm _ hmeas_exp.aemeasurable]
    have hinner : ∀ wTraj : ι → W,
        ∫⁻ s : Fin n → Z, ENNReal.ofReal (Real.exp (lam * f s wTraj)) ∂P_S ≤
          ENNReal.ofReal (Real.exp (lam ^ 2 / (8 * (n : ℝ)))) := by
      intro wTraj
      have hsubG : HasSubgaussianMGF (fun s : Fin n → Z ↦ f s wTraj)
          ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 / n) P_S :=
        trajGenError_hasSubgaussianMGF_of_mem_Icc hn hT
          (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
          (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hsubG.integrable_exp_mul lam)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ((hsubG.mgf_le lam).trans_eq ?_)
      congr 1
      have hnn : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 / n : ℝ≥0) : ℝ) = 1 / (4 * (n : ℝ)) := by
        push_cast; norm_num; ring
      rw [hnn]; ring
    exact (lintegral_mono hinner).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [frakTEReal_of_ne_top _ (hdiv_eq ▸ hmi_ne_top), hdiv_eq,
    ← ENNReal.ofReal_toReal hmi_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  have hlog_le : ENNReal.log (∫⁻ x : (Fin n → Z) × (ι → W),
      EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P_S ⊗ₘ q)) ≤
      ((lam ^ 2 / (8 * (n : ℝ)) : ℝ) : EReal) := by
    refine (ENNReal.log_monotone hexp_bound).trans_eq ?_
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hInt_const : ∫ _ : Fin n → Z, Δ₀ ∂νm = Δ₀ := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hInt_const]
  refine (EReal.sub_le_sub (add_le_add_right hlog_le _) le_rfl).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hmi_real : (mutualInfo (νm ⊗ₘ p)).toReal ≤ Rsup + η := by
    have hlt := (ENNReal.toReal_lt_toReal hmi_ne_top ENNReal.ofReal_ne_top).2 hmi_lt
    rw [ENNReal.toReal_ofReal (by positivity)] at hlt
    exact hlt.le
  have hquad : lam ^ 2 / (8 * (n : ℝ)) - lam * (Δ₀ - ε) = -(Rsup + Real.log (1 / δ)) := by
    dsimp [lam]; rw [hΔ_sub, mul_pow, Real.sq_sqrt harg_pos.le]
    field_simp [hn_pos.ne']
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
    ring
  rw [one_div, Real.log_inv] at hquad
  dsimp [η] at hmi_real
  linarith

/-- Specialization of `prob_trajGenError_le_of_rdProcessSup` (`th:RDProcessSup`) to any fixed
data-independent posterior distribution $\pi$ (`Kernel.const _ π`). -/
theorem prob_trajGenError_le_of_rdProcessSup_const {ι Z W : Type*}
    [Countable ι] [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {T : Finset ι} (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ)
    (π : Measure (ι → W)) [IsProbabilityMeasure π]
    (hRsup : (⨆ ν ∈ gDeltaSet (Measure.pi fun _ : Fin n ↦ μ) δ,
      rdProcessSup ν μ ℓ T ε (Kernel.const (Fin n → Z) π)) ≠ ⊤) :
    let P_S : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
    let Rsup : ℝ := (⨆ ν ∈ gDeltaSet P_S δ,
      rdProcessSup ν μ ℓ T ε (Kernel.const (Fin n → Z) π)).toReal
    P_S {s : Fin n → Z |
      Real.sqrt ((Rsup + Real.log (1 / δ)) / (2 * (n : ℝ))) + ε <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂π} ≤
      ENNReal.ofReal δ :=
  prob_trajGenError_le_of_rdProcessSup hn μ hℓ hℓ01 hT hδ ε (Kernel.const (Fin n → Z) π) hRsup

/-- **Erratum witness for `\label{th:RDProcessSup}` (`main.tex` l. 428)**: if $\pi$ is allowed to
vary freely inside the high-probability event ($\mathbb{P}(\exists \pi, \dots) \le \delta$), the
claim fails on $Z = W = \mathrm{Bool}$, $\iota = \mathrm{Fin}\ 1$, $T = \{0\}$, $n = 2$,
$\epsilon = 0$, $\delta = 2 / 5$: for both constant posteriors $\pi_b = \delta_{\mathrm{const}\ b}$,
$\sup_{\nu \in \mathcal{G}_S^\delta} \mathfrak{RD}(\nu, 0; \pi_b) = 0$ so
$\Delta(\pi_b) = \sqrt{\log(5/2) / 4} < 1/2$, whereas on the diagonal datasets
$\{(\mathrm{false}, \mathrm{false}), (\mathrm{true}, \mathrm{true})\}$ of probability
$1/2 > 2/5$, choosing $\pi_{s_0}$ yields $\mathrm{gen}(s, \pi_{s_0}) = 1/2 > \Delta(\pi_{s_0})$. -/
theorem erratum_thRDProcessSup_forall_counterexample :
    let μ : Measure Bool := uniformBoolMeasure
    let P_S : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ
    let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
    let T : Finset (Fin 1) := Finset.univ
    let δ : ℝ := 2 / 5
    (∀ b : Bool,
      (⨆ ν ∈ gDeltaSet P_S δ,
        rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
          (Measure.dirac fun _ : Fin 1 ↦ b))) = 0) ∧
    ENNReal.ofReal δ <
      P_S {s : Fin 2 → Bool | ∃ b : Bool,
        Real.sqrt (((⨆ ν ∈ gDeltaSet P_S δ,
          rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
            (Measure.dirac fun _ : Fin 1 ↦ b))).toReal + Real.log (1 / δ)) / (2 * (2 : ℝ))) + 0 <
          ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(Measure.dirac fun _ : Fin 1 ↦ b)} := by
  intro μ P_S ℓ T δ
  have hrd_zero : ∀ b : Bool,
      (⨆ ν ∈ gDeltaSet P_S δ,
        rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
          (Measure.dirac fun _ : Fin 1 ↦ b))) = 0 := by
    intro b
    refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) zero_le
    have : IsProbabilityMeasure ν := (mem_gDeltaSet_iff.1 hν).1
    let p₀ : Kernel (Fin 2 → Bool) (Fin 1 → Bool) :=
      Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 1 ↦ b)
    have hmi0 : mutualInfo (ν ⊗ₘ p₀) = 0 := by
      rw [show p₀ = Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 1 ↦ b) from rfl,
        Measure.compProd_const, mutualInfo_prod]
    let fstMap : (Fin 2 → Bool) × (Fin 1 → Bool) → Fin 2 → Bool := Prod.fst
    have hfstMap : Measurable fstMap := measurable_fst
    have hdist0 : ∫ z : ((Fin 2 → Bool) × (Fin 1 → Bool)) × (Fin 1 → Bool),
        (trajGenError μ ℓ z.1.1 T z.1.2 - trajGenError μ ℓ z.1.1 T z.2)
        ∂((ν ⊗ₘ Kernel.const (Fin 2 → Bool) (Measure.dirac fun _ : Fin 1 ↦ b)) ⊗ₘ
          p₀.comap fstMap hfstMap) = 0 := by
      rw [Measure.integral_compProd Integrable.of_finite]
      have hinner : ∀ x : (Fin 2 → Bool) × (Fin 1 → Bool),
          ∫ y : Fin 1 → Bool, (trajGenError μ ℓ x.1 T x.2 - trajGenError μ ℓ x.1 T y)
            ∂(p₀.comap fstMap hfstMap x) =
          trajGenError μ ℓ x.1 T x.2 - trajGenError μ ℓ x.1 T (fun _ : Fin 1 ↦ b) := fun x ↦ by
        simp only [Kernel.comap_apply]
        dsimp [p₀]
        rw [integral_dirac _ (fun _ : Fin 1 ↦ b)]
      simp_rw [hinner]
      rw [Measure.compProd_const, integral_prod _ Integrable.of_finite]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [integral_dirac _ (fun _ : Fin 1 ↦ b), sub_self]
      rfl
    exact (rdProcessSup_le_mutualInfo p₀ Integrable.of_finite hdist0.le).trans hmi0.le
  refine ⟨hrd_zero, ?_⟩
  have hsqrt_lt : Real.sqrt ((0 + Real.log (1 / δ)) / (2 * (2 : ℝ))) + 0 < 1 / 2 := by
    rw [zero_add, add_zero]
    have hlog_lt : Real.log (1 / δ) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by dsimp [δ]; positivity)]
      have hexp := Real.exp_one_gt_d9
      dsimp [δ]; linarith
    have hdiv_lt : Real.log (1 / δ) / (2 * (2 : ℝ)) < (1 / 2 : ℝ) ^ 2 := by linarith
    calc Real.sqrt (Real.log (1 / δ) / (2 * (2 : ℝ)))
        < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hpop : ∀ b : Bool, popRisk μ ℓ b = 1 / 2 := fun b ↦ by
    rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases b <;> simp [ℓ, μ, Measure.real, smul_eq_mul]
  let sf : Fin 2 → Bool := fun _ ↦ false
  let st : Fin 2 → Bool := fun _ ↦ true
  have hmem_sf : sf ∈ {s : Fin 2 → Bool | ∃ b : Bool,
      Real.sqrt (((⨆ ν ∈ gDeltaSet P_S δ,
        rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
          (Measure.dirac fun _ : Fin 1 ↦ b))).toReal + Real.log (1 / δ)) / (2 * (2 : ℝ))) + 0 <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(Measure.dirac fun _ : Fin 1 ↦ b)} := by
    refine ⟨false, ?_⟩
    rw [hrd_zero false, ENNReal.toReal_zero,
      integral_dirac _ (fun _ : Fin 1 ↦ false)]
    have hval : trajGenError μ ℓ sf T (fun _ : Fin 1 ↦ false) = 1 / 2 := by
      simp [trajGenError_def, genError_def, hpop false, empRisk_def, ℓ, sf, T]
    linarith
  have hmem_st : st ∈ {s : Fin 2 → Bool | ∃ b : Bool,
      Real.sqrt (((⨆ ν ∈ gDeltaSet P_S δ,
        rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
          (Measure.dirac fun _ : Fin 1 ↦ b))).toReal + Real.log (1 / δ)) / (2 * (2 : ℝ))) + 0 <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(Measure.dirac fun _ : Fin 1 ↦ b)} := by
    refine ⟨true, ?_⟩
    rw [hrd_zero true, ENNReal.toReal_zero,
      integral_dirac _ (fun _ : Fin 1 ↦ true)]
    have hval : trajGenError μ ℓ st T (fun _ : Fin 1 ↦ true) = 1 / 2 := by
      simp [trajGenError_def, genError_def, hpop true, empRisk_def, ℓ, st, T]
    linarith
  have hPS_sf : P_S {sf} = 4⁻¹ := by
    rw [show ({sf} : Set (Fin 2 → Bool)) = Set.pi Set.univ fun i ↦ {sf i} by
      ext x; simp [funext_iff]]
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp [sf, μ, uniformBoolMeasure_singleton, ← ENNReal.mul_inv]
    norm_num
  have hPS_st : P_S {st} = 4⁻¹ := by
    rw [show ({st} : Set (Fin 2 → Bool)) = Set.pi Set.univ fun i ↦ {st i} by
      ext x; simp [funext_iff]]
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp [st, μ, uniformBoolMeasure_singleton, ← ENNReal.mul_inv]
    norm_num
  have hsub : ({sf} ∪ {st} : Set (Fin 2 → Bool)) ⊆ {s : Fin 2 → Bool | ∃ b : Bool,
      Real.sqrt (((⨆ ν ∈ gDeltaSet P_S δ,
        rdProcessSup ν μ ℓ T 0 (Kernel.const (Fin 2 → Bool)
          (Measure.dirac fun _ : Fin 1 ↦ b))).toReal + Real.log (1 / δ)) / (2 * (2 : ℝ))) + 0 <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(Measure.dirac fun _ : Fin 1 ↦ b)} := by
    rintro s (rfl | rfl) <;> assumption
  have hdisj : Disjoint ({sf} : Set (Fin 2 → Bool)) {st} := by
    rw [Set.disjoint_singleton]
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hunion_eq : P_S ({sf} ∪ {st}) = (1 / 2 : ℝ≥0∞) := by
    rw [measure_union hdisj MeasurableSet.of_discrete, hPS_sf, hPS_st,
      ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hlt_enn : ENNReal.ofReal δ < (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (by simp),
      ENNReal.toReal_ofReal (by dsimp [δ]; positivity)]
    dsimp [δ]; norm_num
  exact hlt_enn.trans_le (hunion_eq ▸ measure_mono hsub)

end TrajectoryRateDistortionSup

section TrajectoryRateDistortionCond

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, g ω ∂μ
  have hsq : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ g ω ^ 2 - 2 * m * g ω + m ^ 2 := by
    ext ω; ring
  have hint_sub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω) μ := hg2.sub (hg.const_mul _)
  have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [hsq, integral_add hint_sub (integrable_const _),
    integral_sub hg2 (hg.const_mul _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  dsimp [m] at hnonneg ⊢
  nlinarith

private lemma measurable_trajAvgDistortion {ι W Wh : Type*}
    [MeasurableSpace W] [MeasurableSpace Wh]
    {ρ : W → Wh → ℝ} (hρ : Measurable (Function.uncurry ρ)) (T : Finset ι) :
    Measurable (Function.uncurry fun (w : ι → W) (wh : ι → Wh) ↦
      trajAvgDistortion ρ T w wh) := by
  simp only [trajAvgDistortion_def]
  refine (Finset.measurable_sum T fun t _ ↦ ?_).const_mul _
  have hcomp : Measurable (Function.uncurry ρ ∘
      fun p : (ι → W) × (ι → Wh) ↦ (p.1 t, p.2 t)) :=
    hρ.comp (((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd))
  exact hcomp

private lemma abs_trajGenError_sub_le_of_lip {ι Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {ρ : W → W → ℝ} {𝔏 : ℝ}
    (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * ρ w wh)
    (s : Fin n → Z) {T : Finset ι} (hT : T.Nonempty) (w wh : ι → W) :
    |trajGenError μ ℓ s T w - trajGenError μ ℓ s T wh| ≤
      2 * 𝔏 * trajAvgDistortion ρ T w wh := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have hgen_diff : ∀ t : ι, |genError μ ℓ s (w t) - genError μ ℓ s (wh t)| ≤
      2 * 𝔏 * ρ (w t) (wh t) := by
    intro t
    have hpop_int1 : Integrable (fun z ↦ ℓ z (w t)) μ :=
      Integrable.of_mem_Icc 0 1
        (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z _)
    have hpop_int2 : Integrable (fun z ↦ ℓ z (wh t)) μ :=
      Integrable.of_mem_Icc 0 1
        (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z _)
    have hpop_diff : |popRisk μ ℓ (w t) - popRisk μ ℓ (wh t)| ≤ 𝔏 * ρ (w t) (wh t) := by
      rw [popRisk_def, popRisk_def, ← integral_sub hpop_int1 hpop_int2]
      calc |∫ z, (ℓ z (w t) - ℓ z (wh t)) ∂μ|
          ≤ ∫ z, |ℓ z (w t) - ℓ z (wh t)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, 𝔏 * ρ (w t) (wh t) ∂μ :=
          integral_mono_ae (hpop_int1.sub hpop_int2).abs (integrable_const _)
            (ae_of_all _ fun z ↦ hLip z (w t) (wh t))
        _ = 𝔏 * ρ (w t) (wh t) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hemp_diff : |empRisk ℓ s (w t) - empRisk ℓ s (wh t)| ≤ 𝔏 * ρ (w t) (wh t) := by
      rw [empRisk_def, empRisk_def, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.sum_sub_distrib]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, (ℓ (s i) (w t) - ℓ (s i) (wh t))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |ℓ (s i) (w t) - ℓ (s i) (wh t)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (𝔏 * ρ (w t) (wh t)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hLip (s i) (w t) (wh t))
              (inv_nonneg.mpr hn_pos.le)
        _ = 𝔏 * ρ (w t) (wh t) := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    rw [genError_def, genError_def]
    calc |(popRisk μ ℓ (w t) - empRisk ℓ s (w t)) - (popRisk μ ℓ (wh t) - empRisk ℓ s (wh t))|
        = |(popRisk μ ℓ (w t) - popRisk μ ℓ (wh t)) -
            (empRisk ℓ s (w t) - empRisk ℓ s (wh t))| := by ring_nf
      _ ≤ |popRisk μ ℓ (w t) - popRisk μ ℓ (wh t)| +
            |empRisk ℓ s (w t) - empRisk ℓ s (wh t)| := abs_sub _ _
      _ ≤ 𝔏 * ρ (w t) (wh t) + 𝔏 * ρ (w t) (wh t) := add_le_add hpop_diff hemp_diff
      _ = 2 * 𝔏 * ρ (w t) (wh t) := by ring
  rw [trajGenError_def, trajGenError_def, trajAvgDistortion_def,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), ← Finset.sum_sub_distrib]
  calc (T.card : ℝ)⁻¹ * |∑ t ∈ T, (genError μ ℓ s (w t) - genError μ ℓ s (wh t))|
      ≤ (T.card : ℝ)⁻¹ * ∑ t ∈ T, |genError μ ℓ s (w t) - genError μ ℓ s (wh t)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hT_pos.le)
    _ ≤ (T.card : ℝ)⁻¹ * ∑ t ∈ T, (2 * 𝔏 * ρ (w t) (wh t)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ ↦ hgen_diff t)
          (inv_nonneg.mpr hT_pos.le)
    _ = 2 * 𝔏 * ((T.card : ℝ)⁻¹ * ∑ t ∈ T, ρ (w t) (wh t)) := by
        rw [← Finset.mul_sum]; ring

/-- **Data-dependent trajectory rate-distortion generalization tail bound** (`th:RDProcess`,
Proof E.8) with an explicit measurable domain `DomS` and nonnegative measurable upper bound
`R_bd s` on $\mathfrak{RD}(s, \epsilon; \pi_s)$: when $\ell : \mathcal{Z} \times W \to [0, 1]$
is $\mathfrak{L}$-Lipschitz with respect to $\rho : W \times W \to \mathbb{R}_{\ge 0}$, $n \ge 1$,
$T \neq \emptyset$, and $\sup_{\nu \in \mathcal{G}_S^\delta} I(\nu \otimes_m \pi_S) \le
\log M$ with $M \ge 1$,
$$\mathbb{P}_{S \sim \mu^{\otimes n}}\!\left(S \in \mathrm{Dom}_S \;\wedge\;
\mathbb{E}_{W^{\mathbb{T}} \sim \pi_S}[\mathrm{gen}(S, W^{\mathbb{T}})] >
\sqrt{\frac{R_{\mathrm{bd}}(S) + \log(\sqrt{2n}M/\delta)}{2n - 1} + 4\mathfrak{L}\epsilon}
\right) \le \delta.$$ -/
theorem prob_trajGenError_le_of_rdProcessCond_kernel {ι Z W : Type*}
    [Countable ι] [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {ρ : W → W → ℝ} (hρ : Measurable (Function.uncurry ρ)) (hρ0 : ∀ w wh, 0 ≤ ρ w wh)
    {𝔏 : ℝ} (h𝔏 : 0 ≤ 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * ρ w wh)
    {T : Finset ι} (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ)
    (π_S : Kernel (Fin n → Z) (ι → W)) [IsMarkovKernel π_S]
    {M : ℝ} (hM : 1 ≤ M)
    (hM_mi : ∀ ν ∈ gDeltaSet (Measure.pi fun _ : Fin n ↦ μ) δ,
      mutualInfo (ν ⊗ₘ π_S) ≤ ENNReal.ofReal (Real.log M))
    {DomS : Set (Fin n → Z)} (hDomS : MeasurableSet DomS)
    {R_bd : (Fin n → Z) → ℝ} (hR_meas : Measurable R_bd) (hR0 : ∀ s ∈ DomS, 0 ≤ R_bd s)
    (hR_le : ∀ s ∈ DomS, rdProcessCond (π_S s) ρ T ε ≤ ENNReal.ofReal (R_bd s)) :
    let P_S : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
    P_S {s : Fin n → Z |
      s ∈ DomS ∧
      Real.sqrt ((R_bd s + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) /
        (2 * (n : ℝ) - 1) + 4 * 𝔏 * ε) <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)} ≤
      ENNReal.ofReal δ := by
  intro P_S
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  rcases Set.eq_empty_or_nonempty DomS with rfl | ⟨s₀, hs₀⟩
  · simp
  have hε0 : 0 ≤ ε := by
    have hrd_lt : rdProcessCond (π_S s₀) ρ T ε < ENNReal.ofReal (R_bd s₀ + 1) :=
      (hR_le s₀ hs₀).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by have := hR0 s₀ hs₀; linarith)).2 (by linarith))
    rw [rdProcessCond_def] at hrd_lt
    obtain ⟨ps₀, hps₀⟩ := iInf_lt_iff.1 hrd_lt
    obtain ⟨hps₀_m, hps₀⟩ := iInf_lt_iff.1 hps₀
    obtain ⟨hfeas₀, _⟩ := iInf_lt_iff.1 hps₀
    exact (integral_nonneg fun z ↦ trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _).trans hfeas₀.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hsqrt2n_gt1 : 1 < Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM
  have hconst_pos : 1 < Real.sqrt (2 * (n : ℝ)) * M / δ := by
    rw [one_lt_div hδ]; nlinarith
  have hlog_const_pos : 0 < Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ) :=
    Real.log_pos hconst_pos
  let f_sq : (Fin n → Z) → (ι → W) → ℝ := fun s wTraj ↦ trajGenError μ ℓ s T wTraj ^ 2
  have hf_sq_meas : Measurable (Function.uncurry f_sq) :=
    (measurable_uncurry_trajGenError μ hℓ T).pow_const 2
  have hf_sq_bound : ∀ s wTraj, f_sq s wTraj ∈ Set.Icc (0 : ℝ) 1 := by
    intro s wTraj
    have habs := abs_trajGenError_le_of_mem_Icc (μ := μ) hn (s := s) hT (w := wTraj)
      (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _) (fun t _ i ↦ hℓ01 _ _)
    exact ⟨sq_nonneg _, by nlinarith [abs_le.mp habs]⟩
  let Δ_raw : (Fin n → Z) → ℝ := fun s ↦
    (R_bd s + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * ε
  let Δ : (Fin n → Z) → ProbabilityMeasure (ι → W) → ℝ := fun s _ ↦ max 0 (Δ_raw s)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    measurable_const.max (((hR_meas.add measurable_const).div_const _).add measurable_const
      |>.comp measurable_fst)
  have hΔ0 : ∀ s π, 0 ≤ Δ s π := fun _ _ ↦ le_max_left 0 _
  let π_map : (Fin n → Z) → ProbabilityMeasure (ι → W) := fun s ↦ ⟨π_S s, inferInstance⟩
  have hπ_map_meas : Measurable π_map :=
    ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun _ hC ↦
      π_S.measurable_coe hC
  let Dom : (Fin n → Z) → ProbabilityMeasure (ι → W) → Prop :=
    fun s π ↦ s ∈ DomS ∧ π = π_map s
  have hDom_meas : MeasurableSet {p : (Fin n → Z) × ProbabilityMeasure (ι → W) | Dom p.1 p.2} := by
    rw [show {p : (Fin n → Z) × ProbabilityMeasure (ι → W) | Dom p.1 p.2} =
        (DomS ×ˢ Set.univ) ∩
          ((fun p : (Fin n → Z) × ProbabilityMeasure (ι → W) ↦ (π_map p.1, p.2)) ⁻¹'
            Set.diagonal (ProbabilityMeasure (ι → W))) by ext ⟨s, π⟩; simp [Dom, eq_comm]]
    exact (hDomS.prod MeasurableSet.univ).inter
      (((hπ_map_meas.comp measurable_fst).prodMk measurable_snd)
        measurableSet_diagonal_probabilityMeasure)
  have hevent : {s : Fin n → Z |
        s ∈ DomS ∧ Real.sqrt (Δ_raw s) < ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)} ⊆
      {s : Fin n → Z | ∃ π : ProbabilityMeasure (ι → W),
        Dom s π ∧ Δ s π < ∫ wTraj, f_sq s wTraj ∂(π : Measure (ι → W))} := by
    rintro s ⟨hsDom, hlt⟩
    have hg_int : Integrable (fun wTraj ↦ trajGenError μ ℓ s T wTraj) (π_S s) :=
      integrable_trajGenError_of_mem_Icc (μ := μ) hn hℓ hℓ01 hT measurable_const measurable_id
    have hf_int : Integrable (f_sq s) (π_S s) :=
      Integrable.of_mem_Icc 0 1 (hf_sq_meas.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun w ↦ hf_sq_bound s w)
    refine ⟨π_map s, ⟨hsDom, rfl⟩, ?_⟩
    have hjensen := sq_integral_le_integral_sq (π_S s) hg_int hf_int
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Δ_raw s) := Real.sqrt_nonneg _
    have hint_pos : 0 < ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s) :=
      lt_of_le_of_lt hsqrt_nonneg hlt
    have hsq_lt : max 0 (Δ_raw s) < (∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)) ^ 2 := by
      rcases le_total (Δ_raw s) 0 with hle0 | hgt0
      · rw [max_eq_left hle0]; exact sq_pos_of_pos hint_pos
      · rw [max_eq_right hgt0, ← Real.sq_sqrt hgt0]
        exact pow_lt_pow_left₀ hlt hsqrt_nonneg two_ne_zero
    exact hsq_lt.trans_le hjensen
  refine (measure_mono hevent).trans ?_
  refine prob_forall_expectation_le_of_kl_on_nonneg P_S hf_sq_meas hΔ_meas hDom_meas
    (fun s π _ ↦ hΔ0 s π) (ε := 4 * 𝔏 * ε) hδ hf_sq_meas ?_
  intro π hπ_meas ν hν hdom_ae
  let νm : Measure (Fin n → Z) := (ν : Measure (Fin n → Z))
  have : IsProbabilityMeasure νm := ν.prop
  have hπ_ae : probMeasureKernel π hπ_meas =ᵐ[νm] π_S := by
    filter_upwards [hdom_ae] with s hs
    rw [probMeasureKernel_apply]
    exact congrArg (fun x : ProbabilityMeasure (ι → W) ↦ (x : Measure (ι → W))) hs.2
  have hDomS_ae : ∀ᵐ s ∂νm, s ∈ DomS := hdom_ae.mono fun _ hs ↦ hs.1
  have hΔ_le_one_ae : ∀ᵐ s ∂νm, Δ s (π s) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [(mem_fSupportSet_iff.1 hν.2).2] with s hs
    refine ⟨hΔ0 s (π s), ?_⟩
    have h_int_le_one : ∫ w, f_sq s w ∂(π s : Measure (ι → W)) ≤ 1 := by
      calc ∫ w, f_sq s w ∂(π s : Measure (ι → W))
          ≤ ∫ _, (1 : ℝ) ∂(π s : Measure (ι → W)) :=
            integral_mono_ae
              (Integrable.of_mem_Icc 0 1 (hf_sq_meas.comp measurable_prodMk_left).aemeasurable
                (ae_of_all _ fun w ↦ hf_sq_bound s w))
              (integrable_const 1) (ae_of_all _ fun w ↦ (hf_sq_bound s w).2)
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change 0 < ∫ w, f_sq s w ∂(π s : Measure (ι → W)) - Δ s (π s) at hs
    linarith
  have hΔ_int : Integrable (fun s ↦ Δ s (π s)) νm :=
    Integrable.of_mem_Icc 0 1
      (hΔ_meas.comp (measurable_id.prodMk hπ_meas)).aemeasurable hΔ_le_one_ae
  have hR_bound_ae : ∀ᵐ s ∂νm, R_bd s ∈ Set.Icc (0 : ℝ)
      ((2 * (n : ℝ) - 1) * (1 - 4 * 𝔏 * ε)) := by
    filter_upwards [hDomS_ae, hΔ_le_one_ae] with s hsDom hsΔ
    refine ⟨hR0 s hsDom, ?_⟩
    have hraw_le1 : Δ_raw s ≤ 1 := (le_max_right 0 _).trans hsΔ.2
    dsimp [Δ_raw] at hraw_le1
    have h1 := (div_le_iff₀ h2n1_pos).1 (by linarith :
      (R_bd s + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) / (2 * (n : ℝ) - 1) ≤
        1 - 4 * 𝔏 * ε)
    linarith
  have hR_int : Integrable R_bd νm :=
    Integrable.of_mem_Icc 0 ((2 * (n : ℝ) - 1) * (1 - 4 * 𝔏 * ε))
      hR_meas.aemeasurable hR_bound_ae
  suffices hforall : ∀ r : ℝ, Real.log δ < r →
      (⨅ (p : Kernel (Fin n → Z) (ι → W))
        (_ : p ∈ tailExpDistortionSet νm π Δ f_sq (4 * 𝔏 * ε))
        (q : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P_S νm p q (fun s wh ↦ lam * f_sq s wh) -
          ((lam * (∫ s, Δ s (π s) ∂νm - 4 * 𝔏 * ε) : ℝ) : EReal)) ≤ (r : EReal) by
    cases hLHS : (⨅ (p : Kernel (Fin n → Z) (ι → W))
        (_ : p ∈ tailExpDistortionSet νm π Δ f_sq (4 * 𝔏 * ε))
        (q : Kernel (Fin n → Z) (ι → W)) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P_S νm p q (fun s wh ↦ lam * f_sq s wh) -
          ((lam * (∫ s, Δ s (π s) ∂νm - 4 * 𝔏 * ε) : ℝ) : EReal)) with
    | top =>
      have h1 := hforall (Real.log δ + (1 : ℝ)) (by linarith)
      rw [hLHS] at h1; exact absurd h1 (EReal.coe_lt_top _).not_ge
    | bot => exact bot_le
    | coe x =>
      exact EReal.coe_le_coe_iff.2 (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ by
        have h1 := hforall r hr; rw [hLHS] at h1; exact EReal.coe_le_coe_iff.1 h1)
  intro r hr
  let η : ℝ := r - Real.log δ
  have hη : 0 < η := sub_pos.2 hr
  let _ : TopologicalSpace (ι → W) := (upgradeStandardBorel (ι → W)).toTopologicalSpace
  have : PolishSpace (ι → W) := (upgradeStandardBorel (ι → W)).toPolishSpace
  have : BorelSpace (ι → W) := ⟨eq_borel_upgradeStandardBorel (ι → W)⟩
  have : IsSuslinSpace (ι → W) := IsSuslinSpace.of_polishSpace (ι → W)
  have : IsSuslinSpace (ProbabilityMeasure (ι → W)) :=
    IsSuslinSpace.probabilityMeasure (ι → W)
  have : BorelSpace (ProbabilityMeasure (ι → W)) :=
    ⟨ProbabilityMeasure.measurableSpace_eq_borel (ι → W)⟩
  let X := (ι → W) × (ι → W)
  have : Nonempty (ProbabilityMeasure X) := ⟨⟨(π_S s₀).prod (π_S s₀), inferInstance⟩⟩
  have : IsSuslinSpace X := IsSuslinSpace.of_polishSpace X
  have : IsSuslinSpace (ProbabilityMeasure X) := IsSuslinSpace.probabilityMeasure X
  have : BorelSpace (ProbabilityMeasure X) := ⟨ProbabilityMeasure.measurableSpace_eq_borel X⟩
  let κ_eval : Kernel ((Fin n → Z) × ProbabilityMeasure X) X :=
    ⟨fun p ↦ (p.2 : Measure X), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ_eval := ⟨fun p ↦ p.2.prop⟩
  let distMap : X → ℝ := fun x ↦ trajAvgDistortion ρ T x.1 x.2
  have hdistMap_meas : Measurable distMap := measurable_trajAvgDistortion hρ T
  have hdistMap_uncurry : Measurable (Function.uncurry
      fun (_ : (Fin n → Z) × ProbabilityMeasure X) (x : X) ↦ ENNReal.ofReal (distMap x)) :=
    hdistMap_meas.ennreal_ofReal.comp measurable_snd
  have hlint_dist_meas : Measurable fun p : (Fin n → Z) × ProbabilityMeasure X ↦
      ∫⁻ x : X, ENNReal.ofReal (distMap x) ∂(p.2 : Measure X) :=
    hdistMap_uncurry.lintegral_kernel_prod_right (κ := κ_eval)
  have hmi_eval_meas : Measurable fun p : (Fin n → Z) × ProbabilityMeasure X ↦
      mutualInfo (p.2 : Measure X) :=
    ProbabilityTheory.Kernel.measurable_mutualInfo κ_eval
  have hfst_map_meas : Measurable fun γ : ProbabilityMeasure X ↦ γ.map Prod.fst :=
    (ProbabilityMeasure.continuous_map continuous_fst).measurable
  let F_sel : (Fin n → Z) → Set (ProbabilityMeasure X) :=
    fun s ↦ {γ : ProbabilityMeasure X |
      γ.map Prod.fst = π_map s ∧
      ∫⁻ x : X, ENNReal.ofReal (distMap x) ∂(γ : Measure X) ≤ ENNReal.ofReal ε ∧
      mutualInfo (γ : Measure X) ≤ ENNReal.ofReal (R_bd s + η / 2)}
  have hG_sel_meas : MeasurableSet (SetValuedMap.graph F_sel) := by
    have hgraph_eq : SetValuedMap.graph F_sel =
        {p : (Fin n → Z) × ProbabilityMeasure X | p.2.map Prod.fst = π_map p.1} ∩
          ({p | ∫⁻ x : X, ENNReal.ofReal (distMap x) ∂(p.2 : Measure X) ≤ ENNReal.ofReal ε} ∩
            {p | mutualInfo (p.2 : Measure X) ≤ ENNReal.ofReal (R_bd p.1 + η / 2)}) := by
      ext ⟨s, γ⟩
      simp [SetValuedMap.mem_graph_iff, F_sel]
    rw [hgraph_eq]
    have h1 : MeasurableSet
        {p : (Fin n → Z) × ProbabilityMeasure X | p.2.map Prod.fst = π_map p.1} := by
      rw [show {p : (Fin n → Z) × ProbabilityMeasure X | p.2.map Prod.fst = π_map p.1} =
          (fun p : (Fin n → Z) × ProbabilityMeasure X ↦
            (p.2.map Prod.fst, π_map p.1)) ⁻¹'
            Set.diagonal (ProbabilityMeasure (ι → W)) by ext p; simp]
      exact ((hfst_map_meas.comp measurable_snd).prodMk (hπ_map_meas.comp measurable_fst))
        measurableSet_diagonal
    exact h1.inter ((measurableSet_le hlint_dist_meas measurable_const).inter
      (measurableSet_le hmi_eval_meas
        (ENNReal.measurable_ofReal.comp ((hR_meas.add measurable_const).comp measurable_fst))))
  have hnonempty_ae : ∀ᵐ s ∂νm, (F_sel s).Nonempty := by
    filter_upwards [hDomS_ae] with s hs
    have hrd_lt : rdProcessCond (π_S s) ρ T ε < ENNReal.ofReal (R_bd s + η / 2) :=
      (hR_le s hs).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by have := hR0 s hs; linarith)).2 (by linarith))
    rw [rdProcessCond_def] at hrd_lt
    obtain ⟨ps, hps⟩ := iInf_lt_iff.1 hrd_lt
    obtain ⟨hps_markov, hps⟩ := iInf_lt_iff.1 hps
    obtain ⟨hfeas_s, hmi_s_lt⟩ := iInf_lt_iff.1 hps
    refine ⟨⟨π_S s ⊗ₘ ps, inferInstance⟩,
      Subtype.ext (Measure.fst_compProd (π_S s) ps), ?_, hmi_s_lt.le⟩
    change ∫⁻ x : X, ENNReal.ofReal (distMap x) ∂(π_S s ⊗ₘ ps) ≤ ENNReal.ofReal ε
    rw [← ofReal_integral_eq_lintegral_ofReal hfeas_s.1
      (ae_of_all _ fun x ↦ trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _)]
    exact ENNReal.ofReal_le_ofReal hfeas_s.2
  obtain ⟨γ_sel, hγ_meas, hγ_ae⟩ :=
    exists_measurable_ae_mem_of_measurableSet_graph νm hG_sel_meas hnonempty_ae
  let κ_joint : Kernel (Fin n → Z) X := probMeasureKernel γ_sel hγ_meas
  let Q : Measure ((Fin n → Z) × X) := νm ⊗ₘ κ_joint
  have : IsProbabilityMeasure Q := inferInstance
  have hQ_fst_comp : Q.map (fun z : (Fin n → Z) × X ↦ (z.1, z.2.1)) = νm ⊗ₘ π_S := by
    have hfst_ae : Kernel.fst κ_joint =ᵐ[νm] π_S := by
      filter_upwards [hγ_ae] with s hs
      rw [Kernel.fst_apply, probMeasureKernel_apply]
      exact congrArg (fun m : ProbabilityMeasure (ι → W) ↦ (m : Measure (ι → W))) hs.1
    have hmap_eq : Q.map (fun z : (Fin n → Z) × X ↦ (z.1, z.2.1)) = νm ⊗ₘ Kernel.fst κ_joint := by
      ext A hA
      have hm : Measurable (fun z : (Fin n → Z) × X ↦ (z.1, z.2.1)) :=
        measurable_fst.prodMk measurable_snd.fst
      rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
      refine lintegral_congr fun s ↦ ?_
      rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hA)]
      rfl
    rw [hmap_eq, Measure.compProd_congr hfst_ae]
  have hdist_ker_int : ∀ᵐ s ∂νm, Integrable distMap (κ_joint s) := by
    filter_upwards [hγ_ae] with s hs
    rw [probMeasureKernel_apply]
    exact (lintegral_ofReal_ne_top_iff_integrable hdistMap_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _)).1
      (hs.2.1.trans_lt ENNReal.ofReal_lt_top).ne
  have hdist_s_le : ∀ᵐ s ∂νm, ∫ x : X, distMap x ∂(κ_joint s) ≤ ε := by
    filter_upwards [hγ_ae, hdist_ker_int] with s hs hint_s
    have hle := hs.2.1
    rw [probMeasureKernel_apply] at hint_s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun x ↦ trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _)] at hle
    rw [probMeasureKernel_apply]
    exact (ENNReal.ofReal_le_ofReal_iff hε0).1 hle
  have hdist_Q_int : Integrable (fun z : (Fin n → Z) × X ↦ distMap z.2) Q := by
    change Integrable (distMap ∘ Prod.snd) (νm ⊗ₘ κ_joint)
    rw [Measure.integrable_compProd_iff (hdistMap_meas.comp measurable_snd).aestronglyMeasurable]
    refine ⟨hdist_ker_int, Integrable.of_mem_Icc 0 ε
      ((hdistMap_meas.comp measurable_snd).norm.stronglyMeasurable.integral_kernel_prod_right
        |>.aemeasurable) ?_⟩
    filter_upwards [hdist_s_le] with s hs
    have habs_eq : (fun x : X ↦ ‖(distMap ∘ Prod.snd) (s, x)‖) = distMap := by
      ext x; exact Real.norm_of_nonneg (trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _)
    rw [habs_eq]
    exact ⟨integral_nonneg fun _ ↦ trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _, hs⟩
  have hdist_Q_le : ∫ z : (Fin n → Z) × X, distMap z.2 ∂Q ≤ ε := by
    rw [Measure.integral_compProd hdist_Q_int]
    calc ∫ s, ∫ x, distMap x ∂(κ_joint s) ∂νm
        ≤ ∫ _, ε ∂νm :=
          integral_mono_ae hdist_Q_int.integral_compProd (integrable_const ε) hdist_s_le
      _ = ε := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hm_chain : Measurable (fun z : (Fin n → Z) × X ↦ (z.2.1, (z.1, z.2.2))) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  let Q_chain : Measure ((ι → W) × ((Fin n → Z) × (ι → W))) :=
    Q.map fun z : (Fin n → Z) × X ↦ (z.2.1, (z.1, z.2.2))
  have : IsProbabilityMeasure Q_chain :=
    ⟨by rw [Measure.map_apply hm_chain MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmi_chain : mutualInfo Q_chain ≤
      ENNReal.ofReal (Real.log M + ∫ s, R_bd s ∂νm + η / 2) := by
    have hcr := mutualInfo_pair_eq_add_condMutualInfoJoint Q
    change mutualInfo Q_chain =
      mutualInfo (Q.map fun z : (Fin n → Z) × X ↦ (z.1, z.2.1)) + condMutualInfoJoint Q at hcr
    rw [hcr, hQ_fst_comp, condMutualInfoJoint_compProd, condMutualInfoKernel_def]
    have hmi2 : ∫⁻ s, mutualInfo (κ_joint s) ∂νm ≤
        ENNReal.ofReal (∫ s, R_bd s ∂νm + η / 2) := by
      calc ∫⁻ s, mutualInfo (κ_joint s) ∂νm
          ≤ ∫⁻ s, ENNReal.ofReal (R_bd s + η / 2) ∂νm := by
            refine lintegral_mono_ae (hγ_ae.mono fun s hs ↦ ?_)
            rw [probMeasureKernel_apply]
            exact hs.2.2
        _ = ENNReal.ofReal (∫ s, R_bd s ∂νm + η / 2) := by
            have hR_eta_int : Integrable (fun s ↦ R_bd s + η / 2) νm :=
              hR_int.add (integrable_const (η / 2))
            rw [← ofReal_integral_eq_lintegral_ofReal hR_eta_int
              (hR_bound_ae.mono fun s hs ↦ add_nonneg hs.1 (half_pos hη).le)]
            congr 1
            exact (integral_add hR_int (integrable_const (η / 2))).trans
              (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    calc mutualInfo (νm ⊗ₘ π_S) + ∫⁻ s, mutualInfo (κ_joint s) ∂νm
        ≤ ENNReal.ofReal (Real.log M) + ENNReal.ofReal (∫ s, R_bd s ∂νm + η / 2) :=
          add_le_add (hM_mi νm hν.1) hmi2
      _ = ENNReal.ofReal (Real.log M + ∫ s, R_bd s ∂νm + η / 2) := by
          rw [add_assoc (Real.log M),
            ← ENNReal.ofReal_add hlogM_nonneg (by
              have := integral_nonneg_of_ae (hR_bound_ae.mono fun s hs ↦ hs.1); linarith)]
  let Q_WWh : Measure X := Q.snd
  have : IsProbabilityMeasure Q_WWh := inferInstance
  have hQ_WWh_fst : Q_WWh.fst = (νm ⊗ₘ π_S).snd := by
    have h1 : (Q.snd).fst =
        (Q.map fun z : (Fin n → Z) × (ι → W) × (ι → W) ↦ (z.1, z.2.1)).snd := by
      rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd,
        Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
    change (Q.snd).fst = (νm ⊗ₘ π_S).snd
    rw [h1, hQ_fst_comp]
  let κ_tilde : Kernel (ι → W) (ι → W) := Q_WWh.condKernel
  let Q_tilde : Measure (((Fin n → Z) × (ι → W)) × (ι → W)) :=
    (νm ⊗ₘ π_S) ⊗ₘ κ_tilde.prodMkLeft (Fin n → Z)
  have : IsProbabilityMeasure Q_tilde := inferInstance
  have hQt_fst : Q_tilde.fst = νm ⊗ₘ π_S := Measure.fst_compProd _ _
  have hQt_WWh : Q_tilde.map (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (p.1.2, p.2)) =
      Q_WWh := by
    ext A hA
    have hm : Measurable (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (p.1.2, p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA)]
    have hmap_snd : ∫⁻ u : (Fin n → Z) × (ι → W),
        (κ_tilde.prodMkLeft (Fin n → Z) u)
          (Prod.mk u ⁻¹' ((fun p ↦ (p.1.2, p.2)) ⁻¹' A)) ∂(νm ⊗ₘ π_S) =
        ∫⁻ w : ι → W, κ_tilde w (Prod.mk w ⁻¹' A) ∂(νm ⊗ₘ π_S).snd := by
      rw [Measure.snd, lintegral_map (κ_tilde.measurable_kernel_prodMk_left hA) measurable_snd]
      refine lintegral_congr fun u ↦ ?_
      rw [Kernel.prodMkLeft_apply]; rfl
    rw [hmap_snd, ← hQ_WWh_fst, ← Measure.compProd_apply hA, Q_WWh.disintegrate Q_WWh.condKernel]
  let Q_SWh : Measure ((Fin n → Z) × (ι → W)) :=
    Q_tilde.map (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (p.1.1, p.2))
  let p : Kernel (Fin n → Z) (ι → W) := Kernel.snd (π_S ⊗ₖ κ_tilde.prodMkLeft (Fin n → Z))
  have hp_comp : νm ⊗ₘ p = Q_SWh := by
    ext A hA
    have hm : Measurable (fun q : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (q.1.1, q.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    rw [Measure.compProd_apply hA, Measure.map_apply hm hA, Measure.compProd_apply (hm hA),
      Measure.lintegral_compProd
        ((κ_tilde.prodMkLeft (Fin n → Z)).measurable_kernel_prodMk_left (hm hA))]
    refine lintegral_congr fun s ↦ ?_
    rw [Kernel.snd_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hA),
      Kernel.compProd_apply (measurable_snd (measurable_prodMk_left hA))]
    rfl
  have hmi_p : mutualInfo (νm ⊗ₘ p) ≤
      ENNReal.ofReal (Real.log M + ∫ s, R_bd s ∂νm + η / 2) := by
    rw [hp_comp]
    have hdpi1 : mutualInfo Q_SWh ≤ mutualInfo Q_WWh := by
      have hQ_SWh_comp : Q_SWh = νm ⊗ₘ (κ_tilde ∘ₖ π_S) := by
        ext A hA
        have hm : Measurable (fun q : ((Fin n → Z) × (ι → W)) × (ι → W) ↦ (q.1.1, q.2)) :=
          measurable_fst.fst.prodMk measurable_snd
        rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA),
          Measure.lintegral_compProd
            ((κ_tilde.prodMkLeft (Fin n → Z)).measurable_kernel_prodMk_left (hm hA)),
          Measure.compProd_apply hA]
        refine lintegral_congr fun s ↦ ?_
        rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
        rfl
      have hQ_SWh_fst : Q_SWh.fst = νm := by rw [hQ_SWh_comp, Measure.fst_compProd]
      have hQ_SWh_snd : Q_SWh.snd = Q_WWh.snd := by
        rw [← hQt_WWh, Measure.snd, Measure.snd,
          Measure.map_map measurable_snd (measurable_fst.fst.prodMk measurable_snd),
          Measure.map_map measurable_snd (measurable_fst.snd.prodMk measurable_snd)]
        rfl
      have hQ_SWh_prod : Q_SWh.fst.prod Q_SWh.snd =
          νm ⊗ₘ Kernel.const (Fin n → Z) Q_WWh.snd := by
        rw [hQ_SWh_fst, hQ_SWh_snd, Measure.compProd_const]
      have hQ_WWh_comp : Q_WWh = Q_WWh.fst ⊗ₘ κ_tilde :=
        (Q_WWh.disintegrate Q_WWh.condKernel).symm
      have hQ_WWh_prod : Q_WWh.fst.prod Q_WWh.snd =
          Q_WWh.fst ⊗ₘ Kernel.const (ι → W) Q_WWh.snd := by
        rw [Measure.compProd_const]
      have hmi_WWh : mutualInfo Q_WWh =
          ∫⁻ w : ι → W, klDiv (κ_tilde w) Q_WWh.snd ∂Q_WWh.fst := by
        conv_lhs => rw [mutualInfo_def, hQ_WWh_prod]; arg 1; rw [hQ_WWh_comp]
        exact TauCeti.klDiv_compProd_right
      rw [mutualInfo_def, hQ_SWh_prod, hQ_SWh_comp, TauCeti.klDiv_compProd_right, hmi_WWh]
      calc ∫⁻ s, klDiv ((κ_tilde ∘ₖ π_S) s) Q_WWh.snd ∂νm
          ≤ ∫⁻ s, ∫⁻ w, klDiv (κ_tilde w) Q_WWh.snd ∂(π_S s) ∂νm := by
            refine lintegral_mono fun s ↦ ?_
            have h1 : ((π_S s) ⊗ₘ κ_tilde).snd = (κ_tilde ∘ₖ π_S) s := by
              rw [Measure.snd_compProd, Kernel.comp_apply]
            have h2 : ((π_S s) ⊗ₘ Kernel.const (ι → W) Q_WWh.snd).snd = Q_WWh.snd := by
              rw [Measure.compProd_const, Measure.snd_prod]
            conv_lhs => rw [← h1, ← h2]
            exact (klDiv_map_le _ _ measurable_snd).trans_eq TauCeti.klDiv_compProd_right
        _ = ∫⁻ u : (Fin n → Z) × (ι → W), klDiv (κ_tilde u.2) Q_WWh.snd ∂(νm ⊗ₘ π_S) :=
            (Measure.lintegral_compProd
              ((ProbabilityTheory.Kernel.measurable_klDiv κ_tilde
                (Kernel.const (ι → W) Q_WWh.snd)).comp measurable_snd)).symm
        _ = ∫⁻ w : ι → W, klDiv (κ_tilde w) Q_WWh.snd ∂(νm ⊗ₘ π_S).snd := by
            rw [Measure.snd]
            exact (lintegral_map
              (ProbabilityTheory.Kernel.measurable_klDiv κ_tilde (Kernel.const (ι → W) Q_WWh.snd))
              measurable_snd).symm
        _ = ∫⁻ w : ι → W, klDiv (κ_tilde w) Q_WWh.snd ∂Q_WWh.fst := by rw [hQ_WWh_fst]
    have hWWh_map : Q_WWh = Q_chain.map (Prod.map id Prod.snd) := by
      change Q.snd = Q_chain.map (Prod.map id Prod.snd)
      rw [Measure.snd, Measure.map_map (measurable_id.prodMap measurable_snd) hm_chain]; rfl
    exact hdpi1.trans ((hWWh_map ▸ mutualInfo_map_snd_le Q_chain).trans hmi_chain)
  have hf_sq_p_int : Integrable (Function.uncurry f_sq) (νm ⊗ₘ p) :=
    Integrable.of_mem_Icc 0 1 hf_sq_meas.aemeasurable
      (ae_of_all _ fun z ↦ hf_sq_bound z.1 z.2)
  have hΔ_p_int : Integrable (fun z : (Fin n → Z) × (ι → W) ↦ Δ z.1 (π z.1)) (νm ⊗ₘ p) := by
    have hfst_int : Integrable (fun s ↦ Δ s (π s)) ((νm ⊗ₘ p).map Prod.fst) := by
      change Integrable (fun s ↦ Δ s (π s)) (νm ⊗ₘ p).fst
      rwa [Measure.fst_compProd]
    exact hfst_int.comp_measurable measurable_fst
  have hp_mem : p ∈ tailExpDistortionSet νm π Δ f_sq (4 * 𝔏 * ε) := by
    refine mem_tailExpDistortionSet_iff.2 ⟨inferInstance,
      hΔ_p_int.sub hf_sq_p_int, hΔ_int, hf_sq_p_int, ?_⟩
    change ∫ z : (Fin n → Z) × (ι → W), (Δ z.1 (π z.1) - Function.uncurry f_sq z) ∂(νm ⊗ₘ p) ≤
      4 * 𝔏 * ε
    rw [integral_sub hΔ_p_int hf_sq_p_int]
    have hΔ_eq : ∫ z : (Fin n → Z) × (ι → W), Δ z.1 (π z.1) ∂(νm ⊗ₘ p) =
        ∫ s, Δ s (π s) ∂νm := by
      rw [Measure.integral_compProd hΔ_p_int]
      simp [integral_const, probReal_univ]
    have hf_prod_int : Integrable (Function.uncurry f_sq) (νm ⊗ₘ π_S) :=
      Integrable.of_mem_Icc 0 1 hf_sq_meas.aemeasurable (ae_of_all _ fun u ↦ hf_sq_bound u.1 u.2)
    have hf_prob_int : Integrable (Function.uncurry f_sq) (νm ⊗ₘ probMeasureKernel π hπ_meas) :=
      (Measure.compProd_congr hπ_ae).symm ▸ hf_prod_int
    have hΔ_le_f : ∫ s, Δ s (π s) ∂νm ≤
        ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), f_sq p.1.1 p.1.2 ∂Q_tilde := by
      have h_int_f : Integrable (fun s ↦ ∫ w, f_sq s w ∂(π s : Measure (ι → W))) νm := by
        simpa [probMeasureKernel_apply] using hf_prob_int.integral_compProd
      calc ∫ s, Δ s (π s) ∂νm
          ≤ ∫ s, ∫ w, f_sq s w ∂(π s : Measure (ι → W)) ∂νm :=
            integral_mono_ae hΔ_int h_int_f ((mem_fSupportSet_iff.1 hν.2).2.mono fun s hs ↦ by
              change 0 < ∫ w, f_sq s w ∂(π s : Measure (ι → W)) - Δ s (π s) at hs; linarith)
        _ = ∫ u : (Fin n → Z) × (ι → W), Function.uncurry f_sq u
              ∂(νm ⊗ₘ probMeasureKernel π hπ_meas) := by
            rw [Measure.integral_compProd hf_prob_int]; simp_rw [probMeasureKernel_apply]; rfl
        _ = ∫ u : (Fin n → Z) × (ι → W), Function.uncurry f_sq u ∂Q_tilde.fst := by
            rw [hQt_fst, Measure.compProd_congr hπ_ae]
        _ = ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), Function.uncurry f_sq p.1 ∂Q_tilde :=
            integral_map measurable_fst.aemeasurable (hQt_fst ▸ hf_prod_int).aestronglyMeasurable
    have hf_SWh_eq : ∫ z : (Fin n → Z) × (ι → W), Function.uncurry f_sq z ∂(νm ⊗ₘ p) =
        ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), f_sq p.1.1 p.2 ∂Q_tilde := by
      rw [hp_comp]
      exact integral_map (by fun_prop) (hp_comp ▸ hf_sq_p_int).aestronglyMeasurable
    have hQt_int1 : Integrable (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
        f_sq p.1.1 p.1.2) Q_tilde :=
      Integrable.of_mem_Icc 0 1 (hf_sq_meas.comp measurable_fst).aemeasurable
        (ae_of_all _ fun p ↦ hf_sq_bound p.1.1 p.1.2)
    have hQt_int2 : Integrable (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
        f_sq p.1.1 p.2) Q_tilde :=
      Integrable.of_mem_Icc 0 1
        (hf_sq_meas.comp (measurable_fst.fst.prodMk measurable_snd)).aemeasurable
        (ae_of_all _ fun p ↦ hf_sq_bound p.1.1 p.2)
    have hdist_WWh_int : Integrable distMap Q_WWh :=
      (integrable_map_measure hdistMap_meas.aestronglyMeasurable
        measurable_snd.aemeasurable).2 hdist_Q_int
    have hQt_dist_eq : ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W),
        distMap (p.1.2, p.2) ∂Q_tilde = ∫ z : (Fin n → Z) × X, distMap z.2 ∂Q := by
      calc ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), distMap (p.1.2, p.2) ∂Q_tilde
          = ∫ x : X, distMap x ∂(Q_tilde.map fun p ↦ (p.1.2, p.2)) :=
            (integral_map (by fun_prop) (hQt_WWh ▸ hdist_WWh_int).aestronglyMeasurable).symm
        _ = ∫ x : X, distMap x ∂(Q.map Prod.snd) := by rw [hQt_WWh]; rfl
        _ = ∫ z : (Fin n → Z) × X, distMap z.2 ∂Q :=
            integral_map measurable_snd.aemeasurable hdistMap_meas.aestronglyMeasurable
    have hQt_dist_int : Integrable (fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
        distMap (p.1.2, p.2)) Q_tilde :=
      (integrable_map_measure hdistMap_meas.aestronglyMeasurable
        (by fun_prop : Measurable fun p : ((Fin n → Z) × (ι → W)) × (ι → W) ↦
          (p.1.2, p.2)).aemeasurable).1 (hQt_WWh ▸ hdist_WWh_int)
    have hdiff_le : ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W),
        (f_sq p.1.1 p.1.2 - f_sq p.1.1 p.2) ∂Q_tilde ≤ 4 * 𝔏 * ε := by
      calc ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), (f_sq p.1.1 p.1.2 - f_sq p.1.1 p.2) ∂Q_tilde
          ≤ ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W),
              (4 * 𝔏 * distMap (p.1.2, p.2)) ∂Q_tilde := by
            refine integral_mono_ae (hQt_int1.sub hQt_int2)
              (hQt_dist_int.const_mul _) (ae_of_all _ fun p ↦ ?_)
            have habs1 := abs_trajGenError_le_of_mem_Icc (μ := μ) hn (s := p.1.1) hT (w := p.1.2)
              (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _) (fun t _ i ↦ hℓ01 _ _)
            have habs2 := abs_trajGenError_le_of_mem_Icc (μ := μ) hn (s := p.1.1) hT (w := p.2)
              (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _) (fun t _ i ↦ hℓ01 _ _)
            have hlip_diff := abs_trajGenError_sub_le_of_lip hn μ hℓ hℓ01 hLip
              p.1.1 hT p.1.2 p.2
            have hsum_le : |trajGenError μ ℓ p.1.1 T p.1.2 + trajGenError μ ℓ p.1.1 T p.2| ≤ 2 :=
              (abs_add_le _ _).trans (by linarith)
            have hprod_le : |trajGenError μ ℓ p.1.1 T p.1.2 - trajGenError μ ℓ p.1.1 T p.2| *
                |trajGenError μ ℓ p.1.1 T p.1.2 + trajGenError μ ℓ p.1.1 T p.2| ≤
                (2 * 𝔏 * distMap (p.1.2, p.2)) * 2 :=
              mul_le_mul hlip_diff hsum_le (abs_nonneg _)
                (mul_nonneg (by positivity) (trajAvgDistortion_nonneg fun t _ ↦ hρ0 _ _))
            have hsq_id : f_sq p.1.1 p.1.2 - f_sq p.1.1 p.2 =
                (trajGenError μ ℓ p.1.1 T p.1.2 - trajGenError μ ℓ p.1.1 T p.2) *
                  (trajGenError μ ℓ p.1.1 T p.1.2 + trajGenError μ ℓ p.1.1 T p.2) := by
              dsimp [f_sq]; ring
            calc f_sq p.1.1 p.1.2 - f_sq p.1.1 p.2
                ≤ |f_sq p.1.1 p.1.2 - f_sq p.1.1 p.2| := le_abs_self _
              _ = |trajGenError μ ℓ p.1.1 T p.1.2 - trajGenError μ ℓ p.1.1 T p.2| *
                    |trajGenError μ ℓ p.1.1 T p.1.2 + trajGenError μ ℓ p.1.1 T p.2| := by
                  rw [hsq_id, abs_mul]
              _ ≤ 4 * 𝔏 * distMap (p.1.2, p.2) := by linarith
        _ = 4 * 𝔏 * ∫ p : ((Fin n → Z) × (ι → W)) × (ι → W), distMap (p.1.2, p.2) ∂Q_tilde :=
            integral_const_mul _ _
        _ ≤ 4 * 𝔏 * ε := by
            rw [hQt_dist_eq]; exact mul_le_mul_of_nonneg_left hdist_Q_le (by positivity)
    rw [integral_sub hQt_int1 hQt_int2] at hdiff_le
    linarith
  refine iInf₂_le_of_le p hp_mem ?_
  let q : Kernel (Fin n → Z) (ι → W) := Kernel.const (Fin n → Z) (νm ⊗ₘ p).snd
  have : IsProbabilityMeasure (νm ⊗ₘ p).snd := inferInstance
  let lam : ℝ := 2 * (n : ℝ) - 1
  refine iInf_le_of_le q
    (iInf_le_of_le inferInstance (iInf_le_of_le lam (iInf_le_of_le h2n1_pos ?_)))
  have hmi_ne_top : mutualInfo (νm ⊗ₘ p) ≠ ⊤ := (hmi_p.trans_lt ENNReal.ofReal_lt_top).ne
  have hdiv_eq : ∫⁻ s, renyiDiv 1 (p s) (q s) ∂νm = mutualInfo (νm ⊗ₘ p) := by
    simp_rw [renyiDiv_one]
    rw [← TauCeti.klDiv_compProd_right (μ := νm) (κ := p) (η := q),
      show νm ⊗ₘ q = (νm ⊗ₘ p).fst.prod (νm ⊗ₘ p).snd by
        rw [Measure.fst_compProd, show q = Kernel.const _ (νm ⊗ₘ p).snd from rfl,
          Measure.compProd_const], mutualInfo_def]
  have hexp_bound : ∫⁻ x : (Fin n → Z) × (ι → W),
      EReal.exp ((lam * f_sq x.1 x.2 : ℝ) : EReal) ∂(P_S ⊗ₘ q) ≤
      ENNReal.ofReal (Real.sqrt (2 * (n : ℝ))) := by
    have hPq : P_S ⊗ₘ q = P_S.prod (νm ⊗ₘ p).snd := by
      rw [show q = Kernel.const (Fin n → Z) (νm ⊗ₘ p).snd from rfl, Measure.compProd_const]
    have hmeas_exp : Measurable fun x : (Fin n → Z) × (ι → W) ↦
        ENNReal.ofReal (Real.exp (lam * f_sq x.1 x.2)) :=
      ((hf_sq_meas.const_mul lam).exp).ennreal_ofReal
    have hofReal : (fun x : (Fin n → Z) × (ι → W) ↦
        EReal.exp ((lam * f_sq x.1 x.2 : ℝ) : EReal)) =
        fun x ↦ ENNReal.ofReal (Real.exp (lam * f_sq x.1 x.2)) := by
      ext x; rw [EReal.exp_coe]
    rw [hPq, hofReal, lintegral_prod_symm _ hmeas_exp.aemeasurable]
    refine (lintegral_mono fun wTraj ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 / n
    have hc_pos : 0 < c := by
      dsimp [c]
      exact div_pos (pow_pos (by norm_num) 2) (Nat.cast_pos.mpr hn)
    have hc_val : (c : ℝ) = 1 / (4 * (n : ℝ)) := by dsimp [c]; push_cast; norm_num; ring
    have hsubG : HasSubgaussianMGF (fun s : Fin n → Z ↦ trajGenError μ ℓ s T wTraj) c P_S :=
      trajGenError_hasSubgaussianMGF_of_mem_Icc hn hT
        (fun t _ ↦ (hℓ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
        (fun t _ ↦ ae_of_all _ fun z ↦ hℓ01 z _)
    have hsq_mgf := hsubG.integral_exp_two_mul_sub_one_sq_div_le hc_pos hn
    have hsq_int := hsubG.integrable_exp_two_mul_sub_one_sq_div hc_pos hn
    have hfun_eq : (fun s : Fin n → Z ↦
        Real.exp ((2 * (n : ℝ) - 1) * trajGenError μ ℓ s T wTraj ^ 2 /
          (4 * (n : ℝ) * (c : ℝ)))) = fun s ↦ Real.exp (lam * f_sq s wTraj) := by
      ext s; congr 1; dsimp [lam, f_sq]; rw [hc_val]; field_simp [hn_pos.ne']
    rw [hfun_eq] at hsq_mgf hsq_int
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hsq_mgf
  rw [frakTEReal_of_ne_top _ (hdiv_eq ▸ hmi_ne_top), hdiv_eq,
    ← ENNReal.ofReal_toReal hmi_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  have hlog_le : ENNReal.log (∫⁻ x : (Fin n → Z) × (ι → W),
      EReal.exp ((lam * f_sq x.1 x.2 : ℝ) : EReal) ∂(P_S ⊗ₘ q)) ≤
      ((Real.log (Real.sqrt (2 * (n : ℝ))) : ℝ) : EReal) :=
    (ENNReal.log_monotone hexp_bound).trans_eq
      (ENNReal.log_ofReal_of_pos (Real.sqrt_pos.mpr (by positivity)))
  refine (EReal.sub_le_sub (add_le_add_right hlog_le _) le_rfl).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hmi_real : (mutualInfo (νm ⊗ₘ p)).toReal ≤ Real.log M + ∫ s, R_bd s ∂νm + η / 2 :=
    (ENNReal.le_ofReal_iff_toReal_le hmi_ne_top (by
      have := integral_nonneg_of_ae (hR_bound_ae.mono fun s hs ↦ hs.1); linarith)).1 hmi_p
  have hΔ_ge_raw : ∫ s, Δ_raw s ∂νm ≤ ∫ s, Δ s (π s) ∂νm :=
    integral_mono (((hR_int.add (integrable_const _)).div_const _).add (integrable_const _))
      hΔ_int fun s ↦ le_max_right 0 (Δ_raw s)
  have hΔ_raw_eval : ∫ s, Δ_raw s ∂νm =
      (∫ s, R_bd s ∂νm + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) /
        (2 * (n : ℝ) - 1) + 4 * 𝔏 * ε := by
    dsimp [Δ_raw]
    simp_rw [add_div]
    simp [integral_add, hR_int.div_const _, integrable_const, integral_div, probReal_univ]
  have hlam_mul : ∫ s, R_bd s ∂νm + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ) ≤
      lam * (∫ s, Δ s (π s) ∂νm - 4 * 𝔏 * ε) := by
    have h1 := (div_le_iff₀ h2n1_pos).1 (by linarith :
      (∫ s, R_bd s ∂νm + Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) / (2 * (n : ℝ) - 1) ≤
        ∫ s, Δ s (π s) ∂νm - 4 * 𝔏 * ε)
    dsimp [lam]; linarith
  have hlog_split : Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ) =
      Real.log (Real.sqrt (2 * (n : ℝ))) + Real.log M - Real.log δ := by
    rw [Real.log_div (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hM_pos.ne') hδ.ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hM_pos.ne']
  dsimp [η] at hmi_real
  linarith

/-- **Data-dependent trajectory rate-distortion generalization tail bound** (`th:RDProcess`,
Proof E.8) specialized to `R_bd s := (rdProcessCond (π_S s) ρ T ε).toReal` on the finite-rate
locus `{s | rdProcessCond (π_S s) ρ T ε ≠ ⊤}` whenever `s ↦ rdProcessCond (π_S s) ρ T ε` is
measurable. -/
theorem prob_trajGenError_le_of_rdProcessCond {ι Z W : Type*}
    [Countable ι] [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {ρ : W → W → ℝ} (hρ : Measurable (Function.uncurry ρ)) (hρ0 : ∀ w wh, 0 ≤ ρ w wh)
    {𝔏 : ℝ} (h𝔏 : 0 ≤ 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * ρ w wh)
    {T : Finset ι} (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ)
    (π_S : Kernel (Fin n → Z) (ι → W)) [IsMarkovKernel π_S]
    {M : ℝ} (hM : 1 ≤ M)
    (hM_mi : ∀ ν ∈ gDeltaSet (Measure.pi fun _ : Fin n ↦ μ) δ,
      mutualInfo (ν ⊗ₘ π_S) ≤ ENNReal.ofReal (Real.log M))
    (h_rd_meas : Measurable fun s : Fin n → Z ↦ rdProcessCond (π_S s) ρ T ε) :
    let P_S : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
    P_S {s : Fin n → Z |
      rdProcessCond (π_S s) ρ T ε ≠ ⊤ ∧
      Real.sqrt (((rdProcessCond (π_S s) ρ T ε).toReal +
        Real.log (Real.sqrt (2 * (n : ℝ)) * M / δ)) /
        (2 * (n : ℝ) - 1) + 4 * 𝔏 * ε) <
        ∫ wTraj, trajGenError μ ℓ s T wTraj ∂(π_S s)} ≤
      ENNReal.ofReal δ :=
  prob_trajGenError_le_of_rdProcessCond_kernel hn μ hℓ hℓ01 hρ hρ0 h𝔏 hLip hT hδ ε π_S hM hM_mi
    (h_rd_meas (measurableSet_singleton ⊤).compl)
    (ENNReal.measurable_toReal.comp h_rd_meas)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ hs ↦ le_of_eq (ENNReal.ofReal_toReal hs).symm)

end TrajectoryRateDistortionCond

end Papers.arxiv_2303_05369
