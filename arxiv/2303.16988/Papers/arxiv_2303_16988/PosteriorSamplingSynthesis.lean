module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16988.HierarchicalModel
public import Papers.arxiv_2303_16988.IASMapEstimation
public import Papers.arxiv_2303_16988.HybridHypermodels
public import Papers.arxiv_2303_16988.GaussianChains
public import Papers.arxiv_2303_16988.PolarTwoPhasePCN
public import Papers.arxiv_2303_16988.ReparametrizedPosterior
public import Papers.arxiv_2303_16988.DeconvolutionModel

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# End-to-End Posterior Reparametrization, Two-Phase pCN Stationarity, and Deconvolution Synthesis

This module synthesizes under standard Lean axioms the physical-coordinate hierarchical Gibbs
posterior, the measure-theoretic pushforward chain from white-noise $(v, \tau)$ coordinates through
non-dimensionalized $(\xi, \lambda)$ coordinates to physical $(x, \theta)$ coordinates, diagonal
variance-conditioned Gaussian pCN chains, the modified two-phase radial-angular pCN transition
kernel for reparametrized hierarchical posteriors, and the complete one-dimensional deconvolution
benchmark pipeline from Calvetti and Somersalo (`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.physicalPosteriorMeasure`,
  `Papers.arxiv_2303_16988.isProbabilityMeasure_physicalPosteriorMeasure`,
  `Papers.arxiv_2303_16988.scaledPosteriorMeasure_map_fromNondim`,
  `Papers.arxiv_2303_16988.reparametrizedPosteriorMeasure_map_fromNondim_comp_reparamMap`:
  normalized Gibbs posterior in physical $(x, \theta)$ coordinates and exact pushforwards from
  `scaledPosteriorMeasure` and `reparametrizedPosteriorMeasure`.
* `Papers.arxiv_2303_16988.pcnLinearStep_diagonal_sqrt_eq`,
  `Papers.arxiv_2303_16988.diagGaussian_pcn_chain_and_mhAcceptProb`: diagonal variance
  conditioning connecting `scaleDiagSqrt` and `misfitPotential` with `pcnLinearStep`,
  `pcnChainSeq`, and Metropolis–Hastings prior cancellation.
* `Papers.arxiv_2303_16988.reparamRadialAngularPCNKernel`,
  `Papers.arxiv_2303_16988.isMarkovKernel_reparamRadialAngularPCNKernel`,
  `Papers.arxiv_2303_16988.isReversible_reparamRadialAngularPCNKernel`,
  `Papers.arxiv_2303_16988.invariant_reparamRadialAngularPCNKernel`,
  `Papers.arxiv_2303_16988.reparamRadialAngularPCNKernel_neg_one_eq`,
  `Papers.arxiv_2303_16988.isReversible_reparamRadialAngularPCNKernel_neg_one`,
  `Papers.arxiv_2303_16988.invariant_reparamRadialAngularPCNKernel_neg_one`: modified two-phase
  radial-angular pCN kernel specialized to `reparamPotential`, its detailed balance and
  stationarity with respect to `reparametrizedPosteriorMeasure`, and inverse-gamma ($r = -1$)
  specializations.
* `Papers.arxiv_2303_16988.section4_deconvolution_full_pipeline`: joint end-to-end theorem on the
  benchmark dimensions $(m, n) = (22, 128)$ unifying SNR non-exchangeability and restoration, Phase
  I IAS global convergence and zero-$\eta$ $\ell^1$ limit, Phase II hybrid hyperparameter
  compatibility, four-model reparametrized posterior pushforwards and pCN stationarity, radial-
  angular pCN stationarity at $r = -1$, and the Gamma compressibility threshold identity.

## Source correspondence

* Section 2, Eqs. `\label{joint prior}`, and `\label{scaled posterior}`
  (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 129–162), together with Section 3.3
  (lines 327–358): `physicalPosteriorMeasure`, `scaledPosteriorMeasure_map_fromNondim`,
  `reparametrizedPosteriorMeasure_map_fromNondim_comp_reparamMap`.
* Section 3.2 (lines 293–323): `pcnLinearStep_diagonal_sqrt_eq`,
  `diagGaussian_pcn_chain_and_mhAcceptProb`.
* Section 4.3, Eqs. `\label{radial prop}` and `\label{angular prop}` (lines 580–631):
  `reparamRadialAngularPCNKernel`, `isMarkovKernel_reparamRadialAngularPCNKernel`,
  `isReversible_reparamRadialAngularPCNKernel`, `invariant_reparamRadialAngularPCNKernel`,
  `reparamRadialAngularPCNKernel_neg_one_eq`,
  `isReversible_reparamRadialAngularPCNKernel_neg_one`,
  `invariant_reparamRadialAngularPCNKernel_neg_one`.
* Sections 2–4, Theorems 2.2 and 3.1, Table `\label{tab:params}`, and Section 4.1–4.3
  (lines 179–191, 245–291, 382–679): `section4_deconvolution_full_pipeline`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2303_16988

/-! ### Physical-coordinate posterior measure and pushforward chain -/

/-- Normalized posterior probability measure in physical $(x, \theta)$ coordinates, defined as the
Gibbs posterior of `jointPriorMeasure ϑ β r` with quadratic data-misfit potential
$(x, \theta) \mapsto \|b - f(x)\|^2 / 2$. -/
def physicalPosteriorMeasure {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  ProbabilityTheory.gibbsPosterior (jointPriorMeasure ϑ β r) (fun p ↦ ‖b - f p.1‖ ^ 2 / 2)

/-- Defining formula for `physicalPosteriorMeasure`. -/
theorem physicalPosteriorMeasure_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    physicalPosteriorMeasure f ϑ β r b =
      ProbabilityTheory.gibbsPosterior (jointPriorMeasure ϑ β r)
        (fun p ↦ ‖b - f p.1‖ ^ 2 / 2) := by rfl

/-- `physicalPosteriorMeasure` is a probability measure whenever $f$ is measurable, all
$\vartheta_j > 0$, $\beta > 0$, and $r \neq 0$. -/
theorem isProbabilityMeasure_physicalPosteriorMeasure {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (physicalPosteriorMeasure f ϑ β r b) := by
  let _ : IsProbabilityMeasure (jointPriorMeasure ϑ β r) :=
    isProbabilityMeasure_jointPriorMeasure hβ hr hϑ
  have hΦ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      ‖b - f p.1‖ ^ 2 / 2) :=
    (((measurable_const.sub (hf.comp measurable_fst)).norm).pow_const 2).div_const 2
  have hL : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        Real.exp (-(‖b - f p.1‖ ^ 2 / 2))) (jointPriorMeasure ϑ β r) := by
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using
      ProbabilityTheory.integrable_weightedGibbsLikelihood
        (integrable_const (1 : ℝ)) hΦ_meas.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by positivity :
          ∀ᵐ p ∂jointPriorMeasure ϑ β r, (0 : ℝ) ≤ ‖b - f p.1‖ ^ 2 / 2)
  rw [physicalPosteriorMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL

private lemma eq_of_smul_eq_prob {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (h : μ = c • ν) : μ = ν := by
  have hc : c = 1 := by simpa using (congrArg (fun m : Measure α ↦ m univ) h).symm
  rw [h, hc, one_smul]

/-- Pushing `scaledPosteriorMeasure f ϑ β r b` forward along `fromNondim ϑ` recovers
`physicalPosteriorMeasure f ϑ β r b` whenever $f$ is measurable, all $\vartheta_j > 0$,
$\beta > 0$, and $r \neq 0$. -/
theorem scaledPosteriorMeasure_map_fromNondim {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) :
    (scaledPosteriorMeasure f ϑ β r b).map (fromNondim ϑ) =
      physicalPosteriorMeasure f ϑ β r b := by
  let _ : IsProbabilityMeasure (jointPriorMeasure ϑ β r) :=
    isProbabilityMeasure_jointPriorMeasure hβ hr hϑ
  let _ : IsProbabilityMeasure (scaledPosteriorMeasure f ϑ β r b) :=
    isProbabilityMeasure_scaledPosteriorMeasure hf ϑ hβ hr b
  let _ : IsProbabilityMeasure ((scaledPosteriorMeasure f ϑ β r b).map (fromNondim ϑ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fromNondim ϑ).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (physicalPosteriorMeasure f ϑ β r b) :=
    isProbabilityMeasure_physicalPosteriorMeasure hf hϑ hβ hr b
  set Φphys : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ := fun p ↦ ‖b - f p.1‖ ^ 2 / 2
  have hΦ_meas : Measurable Φphys :=
    (((measurable_const.sub (hf.comp measurable_fst)).norm).pow_const 2).div_const 2
  set wMis : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (-Φphys p))
  have hw_meas : Measurable wMis := (Real.measurable_exp.comp hΦ_meas.neg).ennreal_ofReal
  have hcomp_pot : (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      ‖b - f (scaleDiagSqrt ϑ q.1)‖ ^ 2 / 2) = Φphys ∘ fromNondim ϑ := by
    ext q; simp [Φphys]
  have hlhs :
      (scaledPosteriorMeasure f ϑ β r b).map (fromNondim ϑ) =
        ENNReal.ofReal (ProbabilityTheory.gibbsPartition (scaledPriorMeasure n β r)
          (Φphys ∘ fromNondim ϑ))⁻¹ • (jointPriorMeasure ϑ β r).withDensity wMis := by
    rw [scaledPosteriorMeasure_def, hcomp_pot,
      ProbabilityTheory.gibbsPosterior_eq_smul_withDensity _
        (hΦ_meas.comp (measurable_fromNondim ϑ)),
      Measure.map_smul _ (measurable_fromNondim ϑ).aemeasurable,
      show (fun q ↦ ENNReal.ofReal (Real.exp (-(Φphys ∘ fromNondim ϑ) q))) =
        wMis ∘ fromNondim ϑ from rfl,
      Measure.map_withDensity_comp (measurable_fromNondim ϑ) hw_meas,
      scaledPriorMeasure_map_fromNondim hϑ β r]
  have hrhs :
      physicalPosteriorMeasure f ϑ β r b =
        ENNReal.ofReal (ProbabilityTheory.gibbsPartition (jointPriorMeasure ϑ β r) Φphys)⁻¹ •
          (jointPriorMeasure ϑ β r).withDensity wMis := by
    rw [physicalPosteriorMeasure_def,
      ProbabilityTheory.gibbsPosterior_eq_smul_withDensity _ hΦ_meas]
  have hZ_pos : 0 < ProbabilityTheory.gibbsPartition (jointPriorMeasure ϑ β r) Φphys := by
    refine ProbabilityTheory.gibbsPartition_pos ?_
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using
      ProbabilityTheory.integrable_weightedGibbsLikelihood
        (integrable_const (1 : ℝ)) hΦ_meas.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by dsimp [Φphys]; positivity)
  have hc_ne_zero :
      ENNReal.ofReal (ProbabilityTheory.gibbsPartition (jointPriorMeasure ϑ β r) Φphys)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZ_pos)
  have hwd :
      (jointPriorMeasure ϑ β r).withDensity wMis =
        (ENNReal.ofReal (ProbabilityTheory.gibbsPartition (jointPriorMeasure ϑ β r) Φphys)⁻¹)⁻¹ •
          physicalPosteriorMeasure f ϑ β r b := by
    rw [hrhs, smul_smul, ENNReal.inv_mul_cancel hc_ne_zero ENNReal.ofReal_ne_top, one_smul]
  rw [hwd, smul_smul] at hlhs
  exact eq_of_smul_eq_prob hlhs

/-- Pushing `reparametrizedPosteriorMeasure f ϑ β r b` forward along the composite map
`fromNondim ϑ ∘ reparamMap r` yields `physicalPosteriorMeasure f ϑ β r b` whenever $f$ is
measurable, all $\vartheta_j > 0$, $\beta > 0$, and $r \neq 0$. -/
theorem reparametrizedPosteriorMeasure_map_fromNondim_comp_reparamMap {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) :
    (reparametrizedPosteriorMeasure f ϑ β r b).map (fromNondim ϑ ∘ reparamMap r) =
      physicalPosteriorMeasure f ϑ β r b := by
  rw [← Measure.map_map (measurable_fromNondim ϑ) (measurable_reparamMap r),
    reparametrizedPosteriorMeasure_map_reparamMap hf ϑ hβ hr b,
    scaledPosteriorMeasure_map_fromNondim hf hϑ hβ hr b]

/-! ### Diagonal variance-conditioned pCN chains and Metropolis–Hastings ratio -/

/-- With diagonal square-root factor $L = \mathrm{diag}(\sqrt{\theta})$, `pcnLinearStep L h x w`
equals $\sqrt{1 - h^2}\,x + h\,D_\theta^{1/2} w$. -/
theorem pcnLinearStep_diagonal_sqrt_eq {n : ℕ} (θ : Fin n → ℝ) (h : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    pcnLinearStep (Matrix.diagonal fun j ↦ √(θ j)) h x w =
      √(1 - h ^ 2) • x + h • scaleDiagSqrt θ w := by
  rw [pcnLinearStep_apply, Matrix.diagonal_transpose, ← scaleDiagSqrt_eq_diagonal_toEuclideanLin]

/-- For strictly positive variance vector $\theta$ ($\theta_j > 0$) and step size $0 < h < 1$, the
diagonal-factor autoregressive chain `pcnChainSeq (Matrix.diagonal (fun j ↦ √(θ j))) h` preserves
$\mathcal{N}(0, \mathrm{diag}(\theta))$ across all steps and its Metropolis–Hastings acceptance
probability against `misfitPotential f b` reduces to `gibbsAcceptProb (misfitPotential f b)`. -/
theorem diagGaussian_pcn_chain_and_mhAcceptProb {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : Fin n → ℝ} (hθ : ∀ j, 0 < θ j) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 (Matrix.diagonal θ)) P)
    (hW : ∀ k, HasLaw (W k) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : iIndepFun (fun i : Option ℕ ↦ Option.elim i X₀ W) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m)) :
    let L := Matrix.diagonal fun j ↦ √(θ j)
    let C := Matrix.diagonal θ
    (∀ j : ℕ, HasLaw (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j)
      (multivariateGaussian 0 C) P) ∧
    (∀ x y : EuclideanSpace ℝ (Fin n),
      let pi := fun z ↦
        Real.exp (-misfitPotential f b z) * TauCeti.Probability.multivariateGaussianPDFReal 0 C z
      let q := fun u v ↦
        TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • u) (h ^ 2 • C) v
      mhAcceptProb (fun z ↦ ENNReal.ofReal (pi z)) (fun u v ↦ ENNReal.ofReal (q u v)) x y =
        gibbsAcceptProb (misfitPotential f b) x y) := by
  have hC : Matrix.diagonal θ =
      (Matrix.diagonal fun j ↦ √(θ j)).transpose * Matrix.diagonal fun j ↦ √(θ j) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; exact (Real.mul_self_sqrt (hθ j).le).symm
  have hPD : (Matrix.diagonal θ).PosDef := Matrix.PosDef.diagonal hθ
  exact ⟨fun j ↦ hasLaw_pcnChainSeq_of_pos_of_lt_one hC hh0 hh1 hX₀ hW hind j,
    fun x y ↦ mhAcceptProb_pcn_eq_gibbsAcceptProb hPD hh0 hh1 (misfitPotential f b) x y⟩

/-! ### Modified two-phase radial-angular pCN kernel on reparametrized posteriors -/

/-- Modified two-phase radial-angular pCN Metropolis–Hastings transition kernel targeting
`reparametrizedPosteriorMeasure f ϑ β r b` with angular step size $h$ and radial step size $k$. -/
def reparamRadialAngularPCNKernel {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h k : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  twoPhaseRadialAngularPCNKernel n h k (reparamPotential f ϑ β r b)

/-- Defining formula for `reparamRadialAngularPCNKernel`. -/
theorem reparamRadialAngularPCNKernel_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h k : ℝ) :
    reparamRadialAngularPCNKernel f ϑ β r b h k =
      twoPhaseRadialAngularPCNKernel n h k (reparamPotential f ϑ β r b) := by rfl

/-- `reparamRadialAngularPCNKernel` is a Markov kernel whenever $f$ is measurable. -/
theorem isMarkovKernel_reparamRadialAngularPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h k : ℝ) :
    IsMarkovKernel (reparamRadialAngularPCNKernel f ϑ β r b h k) := by
  rw [reparamRadialAngularPCNKernel_def]
  exact isMarkovKernel_twoPhaseRadialAngularPCNKernel n h k
    (measurable_reparamPotential hf ϑ β r b)

/-- Detailed balance (`Kernel.IsReversible`) of `reparamRadialAngularPCNKernel` with respect to
`reparametrizedPosteriorMeasure f ϑ β r b` for measurable $f$, $h \in \mathbb{R}$, and
$k \in [0, 1]$. -/
theorem isReversible_reparamRadialAngularPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (reparamRadialAngularPCNKernel f ϑ β r b h k).IsReversible
      (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparamRadialAngularPCNKernel_def, reparametrizedPosteriorMeasure_def, whiteNoiseMeasure_def]
  exact isReversible_twoPhaseRadialAngularPCNKernel n hk h
    (measurable_reparamPotential hf ϑ β r b)

/-- Stationarity (`Kernel.Invariant`) of `reparametrizedPosteriorMeasure f ϑ β r b` under
`reparamRadialAngularPCNKernel` for measurable $f$, $h \in \mathbb{R}$, and $k \in [0, 1]$. -/
theorem invariant_reparamRadialAngularPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (reparamRadialAngularPCNKernel f ϑ β r b h k).Invariant
      (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparamRadialAngularPCNKernel_def, reparametrizedPosteriorMeasure_def, whiteNoiseMeasure_def]
  exact invariant_twoPhaseRadialAngularPCNKernel n hk h
    (measurable_reparamPotential hf ϑ β r b)

/-- Explicit inverse-gamma ($r = -1$) representation of `reparamRadialAngularPCNKernel` in terms of
the ray-slope potential $\frac{1}{2}\|b - f(\sqrt{2} D_\vartheta^{1/2}(v / |\tau|))\|^2 -
(2\beta - 1)\sum_j \log |\tau_j|$. -/
theorem reparamRadialAngularPCNKernel_neg_one_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h k : ℝ) :
    reparamRadialAngularPCNKernel f ϑ β (-1) b h k =
      twoPhaseRadialAngularPCNKernel n h k (fun p ↦
        (1 / 2) * ‖b - f (√2 • scaleDiagSqrt ϑ (WithLp.toLp 2 fun j ↦ p.1 j / |p.2 j|))‖ ^ 2 -
          (2 * β - 1) * ∑ j, Real.log |p.2 j|) := by
  rw [reparamRadialAngularPCNKernel_def]
  congr 1; ext ⟨v, τ⟩
  exact reparamPotential_neg_one f ϑ β b v τ

/-- Inverse-gamma ($r = -1$) specialization: `reparamRadialAngularPCNKernel f ϑ β (-1) b h k` is
reversible with respect to `reparametrizedPosteriorMeasure f ϑ β (-1) b` for measurable $f$,
$h \in \mathbb{R}$, and $k \in [0, 1]$. -/
theorem isReversible_reparamRadialAngularPCNKernel_neg_one {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (reparamRadialAngularPCNKernel f ϑ β (-1) b h k).IsReversible
      (reparametrizedPosteriorMeasure f ϑ β (-1) b) :=
  isReversible_reparamRadialAngularPCNKernel hf ϑ β (-1) b h hk

/-- Inverse-gamma ($r = -1$) specialization: `reparametrizedPosteriorMeasure f ϑ β (-1) b` is
stationary under `reparamRadialAngularPCNKernel f ϑ β (-1) b h k` for measurable $f$,
$h \in \mathbb{R}$, and $k \in [0, 1]$. -/
theorem invariant_reparamRadialAngularPCNKernel_neg_one {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (reparamRadialAngularPCNKernel f ϑ β (-1) b h k).Invariant
      (reparametrizedPosteriorMeasure f ϑ β (-1) b) :=
  invariant_reparamRadialAngularPCNKernel hf ϑ β (-1) b h hk

/-! ### Complete deconvolution benchmark pipeline and joint non-vacuity theorem -/

private lemma linear_hypermodel_sampling_props {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ϑ₀ β r h : ℝ} (hϑ₀ : 0 < ϑ₀) (hβ : 0 < β) (hr : r ≠ 0) (hh : |h| ≤ 1)
    (b : EuclideanSpace ℝ (Fin m)) :
    let f := A.toEuclideanLin
    let ϑ : Fin n → ℝ := fun _ ↦ ϑ₀
    IsProbabilityMeasure (reparametrizedPosteriorMeasure f ϑ β r b) ∧
    (reparametrizedPosteriorMeasure f ϑ β r b).map (fromNondim ϑ ∘ reparamMap r) =
      physicalPosteriorMeasure f ϑ β r b ∧
    (reparamPCNKernel f ϑ β r b h).IsReversible (reparametrizedPosteriorMeasure f ϑ β r b) ∧
    (reparamPCNKernel f ϑ β r b h).Invariant (reparametrizedPosteriorMeasure f ϑ β r b) := by
  have hf : Measurable A.toEuclideanLin :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hϑ : ∀ _ : Fin n, 0 < ϑ₀ := fun _ ↦ hϑ₀
  exact ⟨isProbabilityMeasure_reparametrizedPosteriorMeasure hf _ hβ r b,
    reparametrizedPosteriorMeasure_map_fromNondim_comp_reparamMap hf hϑ hβ hr b,
    isReversible_reparamPCNKernel hf _ β r b hh,
    invariant_reparamPCNKernel hf _ β r b hh⟩

/-- **Joint end-to-end deconvolution pipeline theorem** on the benchmark dimensions
$(m, n) = (22, 128)$ with kernel amplitude $A_0 = 62 / 10$, width $w = 2 / 100$, noise standard
deviation $\sigma = 3 / 100$, sparsity parameter $\eta = 1 / 1000$, Phase I Gamma scale
$\vartheta_1 = 5 / 100$, and shape $\beta_1 = 3 / 2 + \eta = 1501 / 1000$: for any observation
nodes `tNodes : Fin 22 → ℝ` and whitened observation vector `bHat : EuclideanSpace ℝ (Fin 22)`,
all four methodological pillars — SNR column-sensitivity analysis, Phase I IAS MAP convergence and
zero-$\eta$ $\ell^1$ limit, Phase II hybrid hyperparameter matching, and pCN / two-phase
radial-angular pCN posterior stationarity with Gamma compressibility thresholding — hold
simultaneously on the same concrete operator `A_hat`. -/
theorem section4_deconvolution_full_pipeline
    (tNodes : Fin 22 → ℝ) (bHat : EuclideanSpace ℝ (Fin 22)) :
    let A₀ : ℝ := 62 / 10
    let w : ℝ := 2 / 100
    let σ : ℝ := 3 / 100
    let η : ℝ := 1 / 1000
    let ϑ₁ : ℝ := 5 / 100
    let β₁ : ℝ := 3 / 2 + η
    let A_hat : Matrix (Fin 22) (Fin 128) ℝ :=
      whitenedDeconvMatrix σ (piecewiseConstConvMatrix A₀ w tNodes)
    let ϑ : Fin 128 → ℝ := fun _ ↦ ϑ₁
    let ϑ_snr : Fin 128 → ℝ := fun j ↦ 1 / ‖WithLp.toLp 2 (fun i ↦ A_hat i j)‖ ^ 2
    let β₂ : ℝ := hybridBetaHalf η
    let ϑ₂ : ℝ := hybridVarthetaHalf ϑ₁ η
    let β₃ : ℝ := hybridBetaNegHalf η
    let ϑ₃ : ℝ := hybridVarthetaNegHalf ϑ₁ η
    let β₄ : ℝ := hybridBetaNegOne η
    let ϑ₄ : ℝ := hybridVarthetaNegOne ϑ₁ η
    -- 1. Entry positivity, strictly decreasing column norms, and SNR-exchangeability contrast
    (∀ i : Fin 22, ∀ j : Fin 128, 0 < A_hat i j) ∧
    (∀ j₁ j₂ : Fin 128, j₁ < j₂ →
      ‖WithLp.toLp 2 (fun i ↦ A_hat i j₂)‖ < ‖WithLp.toLp 2 (fun i ↦ A_hat i j₁)‖) ∧
    ¬ IsSNRExchangeable A_hat ϑ β₁ 1 ∧
    IsSNRExchangeable A_hat ϑ_snr β₁ 1 ∧
    -- 2. Phase I IAS unique global minimizer, global iterate convergence, and zero-η L1 limit
    (∀ j : Fin 128, 0 < iasGammaOptLambda A_hat ϑ η bHat j) ∧
    (∀ p : EuclideanSpace ℝ (Fin 128) × (Fin 128 → ℝ), (∀ j, 0 < p.2 j) →
      (IsMinOn (fun q ↦ gibbsEnergy A_hat.toEuclideanLin ϑ β₁ 1 bHat q.1 q.2)
        {q | ∀ j, 0 < q.2 j} p ↔
        p = (iasGammaOptXi A_hat ϑ η bHat, iasGammaOptLambda A_hat ϑ η bHat))) ∧
    (∀ lam₀ : Fin 128 → ℝ, (∀ j, 0 < lam₀ j) →
      Tendsto (fun t : ℕ ↦
        (iasXiSeq A_hat ϑ η bHat lam₀ (t + 1), iasLambdaSeq A_hat ϑ η bHat lam₀ (t + 1)))
        atTop (nhds (iasGammaOptXi A_hat ϑ η bHat, iasGammaOptLambda A_hat ϑ η bHat))) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin 128),
      Tendsto (fun η' ↦ reducedGibbsEnergyGamma A_hat ϑ η' bHat ξ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (iasLimitL1Energy A_hat ϑ bHat ξ))) ∧
    -- 3. Phase II hybrid hyperparameter compatibility for r = 1/2, -1/2, -1
    IsHybridCompatible 1 β₁ ϑ₁ (1 / 2) β₂ ϑ₂ ∧
    IsHybridCompatible 1 β₁ ϑ₁ (-1 / 2) β₃ ϑ₃ ∧
    IsHybridCompatible 1 β₁ ϑ₁ (-1) β₄ ϑ₄ ∧
    -- 4. Posterior pushforwards, pCN stationarity across all four models, radial-angular pCN at
    --    r = -1 (h = 1/1000, k = 5/100), and Gamma mean-plus-SD compressibility threshold
    (IsProbabilityMeasure (reparametrizedPosteriorMeasure A_hat.toEuclideanLin ϑ β₁ 1 bHat) ∧
      (reparametrizedPosteriorMeasure A_hat.toEuclideanLin ϑ β₁ 1 bHat).map
        (fromNondim ϑ ∘ reparamMap 1) =
        physicalPosteriorMeasure A_hat.toEuclideanLin ϑ β₁ 1 bHat ∧
      (reparamPCNKernel A_hat.toEuclideanLin ϑ β₁ 1 bHat (5 / 100)).IsReversible
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin ϑ β₁ 1 bHat) ∧
      (reparamPCNKernel A_hat.toEuclideanLin ϑ β₁ 1 bHat (5 / 100)).Invariant
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin ϑ β₁ 1 bHat)) ∧
    (IsProbabilityMeasure
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat) ∧
      (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat).map
        (fromNondim (fun _ ↦ ϑ₂) ∘ reparamMap (1 / 2)) =
        physicalPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat (3 / 100)).IsReversible
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat) ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat (3 / 100)).Invariant
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₂) β₂ (1 / 2) bHat)) ∧
    (IsProbabilityMeasure
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat) ∧
      (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat).map
        (fromNondim (fun _ ↦ ϑ₃) ∘ reparamMap (-1 / 2)) =
        physicalPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat (8 / 1000)).IsReversible
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat) ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat (8 / 1000)).Invariant
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₃) β₃ (-1 / 2) bHat)) ∧
    (IsProbabilityMeasure
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat) ∧
      (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat).map
        (fromNondim (fun _ ↦ ϑ₄) ∘ reparamMap (-1)) =
        physicalPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat (2 / 100)).IsReversible
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat) ∧
      (reparamPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat (2 / 100)).Invariant
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat)) ∧
    (reparamRadialAngularPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat
        (1 / 1000) (5 / 100)).IsReversible
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat) ∧
    (reparamRadialAngularPCNKernel A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat
        (1 / 1000) (5 / 100)).Invariant
        (reparametrizedPosteriorMeasure A_hat.toEuclideanLin (fun _ ↦ ϑ₄) β₄ (-1) bHat) ∧
    gammaThreshold β₁ ϑ₁ =
      ∫ t, t ∂(TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ₁) +
        √(ProbabilityTheory.variance id
          (TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ₁)) := by
  intro A₀ w σ η ϑ₁ β₁ A_hat ϑ ϑ_snr β₂ ϑ₂ β₃ ϑ₃ β₄ ϑ₄
  have hA₀ : 0 < A₀ := by norm_num [A₀]
  have hσ : 0 < σ := by norm_num [σ]
  have hη : 0 < η := by norm_num [η]
  have hϑ₁ : 0 < ϑ₁ := by norm_num [ϑ₁]
  have hβ₁ : 0 < β₁ := by norm_num [β₁, η]
  have hmean₁ : 0 < β₁ + (1 : ℝ)⁻¹ := by norm_num [β₁, η]
  have hβ₁_eq : β₁ = η + 3 / 2 := by dsimp [β₁, η]; ring
  have hcell_pos : ∀ i : Fin 22, ∀ k : Fin 128, 0 < piecewiseConstConvMatrix A₀ w tNodes i k :=
    piecewiseConstConvMatrix_entry_pos (by decide) hA₀ w tNodes
  have hf_meas : Measurable A_hat.toEuclideanLin :=
    A_hat.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hβ₂ : 0 < β₂ := lt_trans (by norm_num) (three_lt_hybridBetaHalf hη)
  have hϑ₂ : 0 < ϑ₂ := hybridVarthetaHalf_pos hϑ₁ hη
  have hβ₃ : 0 < β₃ := lt_trans (by norm_num) (two_lt_hybridBetaNegHalf hη)
  have hϑ₃ : 0 < ϑ₃ := hybridVarthetaNegHalf_pos hϑ₁ hη
  have hβ₄ : 0 < β₄ := lt_trans zero_lt_one (one_lt_hybridBetaNegOne hη)
  have hϑ₄ : 0 < ϑ₄ := hybridVarthetaNegOne_pos hϑ₁ hη
  have hk_mem : (5 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun i j ↦ whitenedDeconvMatrix_entry_pos hσ hcell_pos i j,
    fun _ _ hj ↦ whitenedDeconvMatrix_colNorm_strictAnti (by decide) hσ hcell_pos hj,
    not_isSNRExchangeable_whitenedDeconvMatrix_const (by decide) (by decide) hσ hcell_pos
      hϑ₁ hβ₁ one_ne_zero hmean₁,
    isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq (by decide) (by decide) hσ hcell_pos
      zero_lt_one hβ₁ one_ne_zero hmean₁,
    iasGammaOptLambda_pos A_hat ϑ η bHat,
    fun p hp ↦ hβ₁_eq ▸ isMinOn_gibbsEnergy_gamma_iff_eq_iasGammaOptPair A_hat ϑ hη bHat hp,
    fun lam₀ hlam₀ ↦ tendsto_iasSeq A_hat ϑ hη bHat hlam₀,
    fun ξ ↦ tendsto_reducedGibbsEnergyGamma_nhdsGT_zero A_hat ϑ bHat ξ,
    (isHybridCompatible_half_iff hη hϑ₁).mpr ⟨rfl, rfl⟩,
    (isHybridCompatible_negHalf_iff hη hϑ₁).mpr ⟨rfl, rfl⟩,
    (isHybridCompatible_negOne_iff hη hϑ₁).mpr ⟨rfl, rfl⟩,
    linear_hypermodel_sampling_props A_hat hϑ₁ hβ₁ one_ne_zero
      (abs_le.mpr ⟨by norm_num, by norm_num⟩) bHat,
    linear_hypermodel_sampling_props A_hat hϑ₂ hβ₂ (by norm_num)
      (abs_le.mpr ⟨by norm_num, by norm_num⟩) bHat,
    linear_hypermodel_sampling_props A_hat hϑ₃ hβ₃ (by norm_num)
      (abs_le.mpr ⟨by norm_num, by norm_num⟩) bHat,
    linear_hypermodel_sampling_props A_hat hϑ₄ hβ₄ (by norm_num)
      (abs_le.mpr ⟨by norm_num, by norm_num⟩) bHat,
    isReversible_reparamRadialAngularPCNKernel_neg_one hf_meas _ β₄ bHat (1 / 1000) hk_mem,
    invariant_reparamRadialAngularPCNKernel_neg_one hf_meas _ β₄ bHat (1 / 1000) hk_mem,
    (mean_add_stdDev_gammaHyperprior_eq_gammaThreshold hβ₁ hϑ₁).symm⟩

end Papers.arxiv_2303_16988
