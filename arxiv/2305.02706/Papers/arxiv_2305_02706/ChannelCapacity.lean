module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v1), https://arxiv.org/abs/2305.02706v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.AdditiveNoise
public import Papers.arxiv_2305_02706.DifferentialEntropy
public import Papers.arxiv_2305_02706.Moments
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant

import Mathlib.Probability.Independence.Integration

/-!
# Additive VDFAP Channel Output Moments and Capacity Formulation

Formalization of the general-$d$ covariance-constrained VDFAP channel capacity, the 3D ($d = 2$)
channel capacity definition, the differential-entropy mutual-information reduction, and the
output second-moment / covariance Loewner bounds from Sections 1 and 4 of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v1`.

## Main declarations

- **Output second-moment and covariance identities**:
  - `Papers.arxiv_2305_02706.secondMomentMatrix_add`,
    `Papers.arxiv_2305_02706.crossSecondMomentMatrix_of_indepFun`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_map_id`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_additivePositionChannel_eq_add`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_additivePositionChannel_le`: additivity and
    Loewner upper bound for $\boldsymbol{Y} = \boldsymbol{X} + \boldsymbol{N}$.
  - `Papers.arxiv_2305_02706.isProbabilityMeasure_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.memLp_id_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.integral_id_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.secondMomentMatrix_conv_vdfapMeasure_le`,
    `Papers.arxiv_2305_02706.covMatrix_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.posDef_covMatrix_conv_vdfapMeasure`,
    `Papers.arxiv_2305_02706.covMatrix_le_secondMomentMatrix`,
    `Papers.arxiv_2305_02706.covMatrix_conv_vdfapMeasure_le`: convolution output moments,
    positive definiteness of output covariance, and $\mathrm{Cov}(\boldsymbol{Y}) \preceq
    \Sigma + (\lambda / |u|) \mathbb{I}_d$.
- **Markov kernel channel, mutual information, and capacity**:
  - `Papers.arxiv_2305_02706.vdfapChannel`,
    `Papers.arxiv_2305_02706.IsAdmissibleVDFAPInput`,
    `Papers.arxiv_2305_02706.IsAdmissibleVDFAPDensityInput`,
    `Papers.arxiv_2305_02706.vdfapCapacity`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.vdfapCapacityDensity`,
    `Papers.arxiv_2305_02706.vdfapCapacity3DDensity`: canonical KL-divergence mutual-information
    channel capacity via `InformationTheory.channelMutualInfo` and `addNoiseKernel`.
  - `Papers.arxiv_2305_02706.mutualInfoRV_additivePositionChannel_eq_channelMutualInfo`,
    `Papers.arxiv_2305_02706.vdfapCapacity_eq_sSup_prod_mutualInfoRV`,
    `Papers.arxiv_2305_02706.channelMutualInfo_vdfapChannel_two_ne_top`,
    `Papers.arxiv_2305_02706.toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo`,
    `Papers.arxiv_2305_02706.coe_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfoEReal`,
    `Papers.arxiv_2305_02706.toReal_mutualInfoRV_additivePositionChannel_two_eq_sub`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D_eq_sSup_vdfapMutualInfoEReal`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D_eq_sSup_vdfapMutualInfo`,
    `Papers.arxiv_2305_02706.vdfapCapacity3DDensity_eq_sSup_vdfapMutualInfo`: rigorous
    reduction from Eq. (13) (`channelMutualInfo` / `mutualInfoRV`) to Eq. (14)
    ($h(\boldsymbol{Y}) - h(\boldsymbol{N})$).
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2305_02706

/-! ### Output second-moment and covariance bounds -/

/-- Expansion of the raw second-moment matrix of a sum of two square-integrable random vectors:
$$\mathbb{E}[(\boldsymbol{X} + \boldsymbol{N})(\boldsymbol{X} + \boldsymbol{N})^\intercal] =
\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] +
\mathbb{E}[\boldsymbol{X}\boldsymbol{N}^\intercal] +
\mathbb{E}[\boldsymbol{N}\boldsymbol{X}^\intercal] +
\mathbb{E}[\boldsymbol{N}\boldsymbol{N}^\intercal].$$ -/
theorem secondMomentMatrix_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X N : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hN : MemLp N 2 P) :
    ProbabilityTheory.secondMomentMatrix P (fun ω ↦ X ω + N ω) =
      ProbabilityTheory.secondMomentMatrix P X +
        ProbabilityTheory.crossSecondMomentMatrix P X N +
        ProbabilityTheory.crossSecondMomentMatrix P N X +
        ProbabilityTheory.secondMomentMatrix P N := by
  ext i j
  have hcoordX (k : Fin d) : MemLp (fun ω ↦ X ω k) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hX
  have hcoordN (k : Fin d) : MemLp (fun ω ↦ N ω k) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hN
  have hXX : Integrable (fun ω ↦ X ω i * X ω j) P := (hcoordX i).integrable_mul (hcoordX j)
  have hXN : Integrable (fun ω ↦ X ω i * N ω j) P := (hcoordX i).integrable_mul (hcoordN j)
  have hNX : Integrable (fun ω ↦ N ω i * X ω j) P := (hcoordN i).integrable_mul (hcoordX j)
  have hNN : Integrable (fun ω ↦ N ω i * N ω j) P := (hcoordN i).integrable_mul (hcoordN j)
  simp only [ProbabilityTheory.secondMomentMatrix_apply,
    ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.add_apply, PiLp.add_apply]
  have hpt (ω : Ω) :
      (X ω i + N ω i) * (X ω j + N ω j) =
        ((X ω i * X ω j + X ω i * N ω j) + N ω i * X ω j) + N ω i * N ω j := by
    ring
  simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ (X ω i * X ω j + X ω i * N ω j) + N ω i * X ω j)
      ((hXX.add hXN).add hNX) hNN,
    integral_add (f := fun ω ↦ X ω i * X ω j + X ω i * N ω j) (hXX.add hXN) hNX,
    integral_add hXX hXN]

/-- For independent square-integrable random vectors $\boldsymbol{X}$ and $\boldsymbol{N}$ on a
finite measure space, the cross-second-moment matrix factors as the outer product of their
means: $\mathbb{E}[\boldsymbol{X}\boldsymbol{N}^\intercal] =
\mathbb{E}[\boldsymbol{X}]\,\mathbb{E}[\boldsymbol{N}]^\intercal$
(step (a) of `\label{eq:output-power-constr}`). -/
theorem crossSecondMomentMatrix_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {X N : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.IndepFun X N P) (hX : MemLp X 2 P) (hN : MemLp N 2 P) :
    ProbabilityTheory.crossSecondMomentMatrix P X N =
      Matrix.vecMulVec (∫ ω, X ω ∂P).ofLp (∫ ω, N ω ∂P).ofLp := by
  ext i j
  have hmX : (∫ ω, X ω ∂P).ofLp i = ∫ ω, X ω i ∂P := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hX.integrable one_le_two)).symm
  have hmN : (∫ ω, N ω ∂P).ofLp j = ∫ ω, N ω j ∂P := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hN.integrable one_le_two)).symm
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.vecMulVec_apply, hmX, hmN]
  exact hindep.integral_fun_comp_mul_comp hX.aestronglyMeasurable.aemeasurable
    hN.aestronglyMeasurable.aemeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable

/-- Pushforward invariance of `ProbabilityTheory.secondMomentMatrix`: for any almost-everywhere
measurable random vector $\boldsymbol{Z}$, the second-moment matrix of its law `P.map Z`
equals `ProbabilityTheory.secondMomentMatrix P Z`. -/
theorem secondMomentMatrix_map_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : AEMeasurable Z P) :
    ProbabilityTheory.secondMomentMatrix (P.map Z) id =
      ProbabilityTheory.secondMomentMatrix P Z := by
  ext i j
  rw [ProbabilityTheory.secondMomentMatrix_apply, ProbabilityTheory.secondMomentMatrix_apply]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j) (P.map Z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
  simpa using integral_map hZ hmeas

/-- Additivity of the second-moment matrix for the additive position channel
$\boldsymbol{Y} = \boldsymbol{X} + \boldsymbol{N}$ when $\boldsymbol{X}$ and
$\boldsymbol{N} \sim \mathrm{VDFAP}^{(d)}(u, \lambda)$ are independent
(steps (a) and (b) of `\label{eq:output-power-constr}`). -/
theorem secondMomentMatrix_additivePositionChannel_eq_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u lam : ℝ} {X N : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.IndepFun X N P)
    (hX : MemLp X 2 P) (hN : AEMeasurable N P)
    (hu : u ≠ 0) (hlam : 0 < lam) (hmapN : P.map N = vdfapMeasure d u lam) :
    ProbabilityTheory.secondMomentMatrix P (additivePositionChannel X N) =
        ProbabilityTheory.secondMomentMatrix P X +
          ProbabilityTheory.secondMomentMatrix P N ∧
      ProbabilityTheory.secondMomentMatrix P (additivePositionChannel X N) =
        ProbabilityTheory.secondMomentMatrix P X +
          (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hprobN : IsProbabilityMeasure (P.map N) := by
    rw [hmapN]
    exact isProbabilityMeasure_vdfapMeasure d hu hlam
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hN).mp hprobN
  have hN_mem : MemLp N 2 P := by
    have h1 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map N) := by
      rw [hmapN]
      exact memLp_id_vdfapMeasure d hu hlam
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hN).mp h1
  have hN_mean : ∫ ω, N ω ∂P = 0 := by
    have h := integral_map hN (aestronglyMeasurable_id :
      AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (P.map N))
    rw [hmapN] at h
    simpa using h.symm.trans (integral_id_vdfapMeasure d hu hlam)
  have hXN : ProbabilityTheory.crossSecondMomentMatrix P X N = 0 := by
    rw [crossSecondMomentMatrix_of_indepFun hindep hX hN_mem, hN_mean]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hNX : ProbabilityTheory.crossSecondMomentMatrix P N X = 0 := by
    rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose, hXN, Matrix.transpose_zero]
  have hNN : ProbabilityTheory.secondMomentMatrix P N =
      (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← secondMomentMatrix_map_id hN, hmapN, secondMomentMatrix_vdfapMeasure d hu hlam]
  have hadd :
      ProbabilityTheory.secondMomentMatrix P (additivePositionChannel X N) =
        ProbabilityTheory.secondMomentMatrix P X +
          ProbabilityTheory.secondMomentMatrix P N := by
    rw [additivePositionChannel_def, secondMomentMatrix_add hX hN_mem, hXN, hNX,
      add_zero, add_zero]
  exact ⟨hadd, hadd.trans (by rw [hNN])⟩

/-- Output second-moment Loewner upper bound for the additive position channel
$\boldsymbol{Y} = \boldsymbol{X} + \boldsymbol{N}$: if
$\boldsymbol{X}$ and $\boldsymbol{N} \sim \mathrm{VDFAP}^{(d)}(u, \lambda)$ are independent and
$\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$, then
$$\mathbb{E}[\boldsymbol{Y}\boldsymbol{Y}^\intercal] \preceq
\Sigma + \frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem secondMomentMatrix_additivePositionChannel_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u lam : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    {X N : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.IndepFun X N P)
    (hX : MemLp X 2 P) (hN : AEMeasurable N P)
    (hu : u ≠ 0) (hlam : 0 < lam) (hmapN : P.map N = vdfapMeasure d u lam)
    (hS : ProbabilityTheory.secondMomentMatrix P X ≤ S) :
    ProbabilityTheory.secondMomentMatrix P (additivePositionChannel X N) ≤
      S + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [(secondMomentMatrix_additivePositionChannel_eq_add hindep hX hN hu hlam hmapN).2]
  exact add_le_add_left hS _

/-- For any input probability measure $\mu_{\boldsymbol{X}}$ and $u \ne 0$, $\lambda > 0$, the
channel output distribution $\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)$ is a
probability measure. -/
theorem isProbabilityMeasure_conv_vdfapMeasure {d : ℕ}
    (μ_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ_X]
    {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityMeasure (μ_X.conv (vdfapMeasure d u lam)) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  infer_instance

/-- For any square-integrable input probability measure $\mu_{\boldsymbol{X}}$ and $u \ne 0$,
$\lambda > 0$, the channel output distribution
$\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)$ is square-integrable
(`MemLp id 2`). -/
theorem memLp_id_conv_vdfapMeasure {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (μ_X.conv (vdfapMeasure d u lam)) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  exact InformationTheory.memLp_id_conv hX (memLp_id_vdfapMeasure d hu hlam)

/-- The mean vector of $\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)$ equals the
mean vector of $\mu_{\boldsymbol{X}}$. -/
theorem integral_id_conv_vdfapMeasure {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ y, y ∂(μ_X.conv (vdfapMeasure d u lam)) = ∫ x, x ∂μ_X := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  let P := μ_X.prod (vdfapMeasure d u lam)
  have hfst_mem : MemLp Prod.fst 2 P := by
    have hmap : P.map Prod.fst = μ_X := measurePreserving_fst.map_eq
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (hmap.symm ▸ hX)
  have hsnd_mem : MemLp Prod.snd 2 P := by
    have hmap : P.map Prod.snd = vdfapMeasure d u lam := measurePreserving_snd.map_eq
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (hmap.symm ▸ memLp_id_vdfapMeasure d hu hlam)
  have hfst_int : ∫ p, p.1 ∂P = ∫ x, x ∂μ_X := by
    have h := integral_map measurable_fst.aemeasurable
      (aestronglyMeasurable_id :
        AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (P.map Prod.fst))
    rw [measurePreserving_fst.map_eq] at h
    simpa using h.symm
  have hsnd_int : ∫ p, p.2 ∂P = 0 := by
    have h := integral_map measurable_snd.aemeasurable
      (aestronglyMeasurable_id :
        AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (P.map Prod.snd))
    rw [measurePreserving_snd.map_eq] at h
    simpa using h.symm.trans (integral_id_vdfapMeasure d hu hlam)
  have hadd_meas :
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ x.1 + x.2) P :=
    (measurable_fst.fun_add measurable_snd).aemeasurable
  have hmap_add :
      ∫ y, y ∂(μ_X.conv (vdfapMeasure d u lam)) = ∫ p, (p.1 + p.2) ∂P := by
    rw [Measure.conv]
    simpa using integral_map hadd_meas aestronglyMeasurable_id
  rw [hmap_add,
    integral_add (hfst_mem.integrable one_le_two) (hsnd_mem.integrable one_le_two),
    hfst_int, hsnd_int, add_zero]

/-- Convolution form of the output second-moment identity:
for any square-integrable input probability measure $\mu_{\boldsymbol{X}}$ and $u \ne 0$,
$\lambda > 0$,
$$\mathbb{E}_{\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)}
[\boldsymbol{Y}\boldsymbol{Y}^\intercal] =
\mathbb{E}_{\mu_{\boldsymbol{X}}}[\boldsymbol{X}\boldsymbol{X}^\intercal] +
\frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem secondMomentMatrix_conv_vdfapMeasure {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ProbabilityTheory.secondMomentMatrix (μ_X.conv (vdfapMeasure d u lam)) id =
      ProbabilityTheory.secondMomentMatrix μ_X id +
        (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  let P := μ_X.prod (vdfapMeasure d u lam)
  have hfst : MemLp Prod.fst 2 P := by
    have hmap : P.map Prod.fst = μ_X := measurePreserving_fst.map_eq
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (hmap.symm ▸ hX)
  have hindep : ProbabilityTheory.IndepFun Prod.fst Prod.snd P :=
    ProbabilityTheory.indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hconv :
      μ_X.conv (vdfapMeasure d u lam) = P.map (additivePositionChannel Prod.fst Prod.snd) := by
    rw [Measure.conv, additivePositionChannel_def]
  have hX_eq : ProbabilityTheory.secondMomentMatrix P Prod.fst =
      ProbabilityTheory.secondMomentMatrix μ_X id := by
    rw [← secondMomentMatrix_map_id measurable_fst.aemeasurable, measurePreserving_fst.map_eq]
  have hadd_meas : AEMeasurable (additivePositionChannel Prod.fst Prod.snd) P := by
    rw [additivePositionChannel_def]
    exact (measurable_fst.add measurable_snd).aemeasurable
  rw [hconv,
    secondMomentMatrix_map_id hadd_meas,
    (secondMomentMatrix_additivePositionChannel_eq_add hindep hfst measurable_snd.aemeasurable
      hu hlam measurePreserving_snd.map_eq).2,
    hX_eq]

/-- Convolution form of the output second-moment Loewner upper bound: if
$\mathbb{E}_{\mu_{\boldsymbol{X}}}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$,
then
$$\mathbb{E}_{\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)}
[\boldsymbol{Y}\boldsymbol{Y}^\intercal] \preceq
\Sigma + \frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem secondMomentMatrix_conv_vdfapMeasure_le {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ProbabilityTheory.secondMomentMatrix μ_X id ≤ S) :
    ProbabilityTheory.secondMomentMatrix (μ_X.conv (vdfapMeasure d u lam)) id ≤
      S + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [secondMomentMatrix_conv_vdfapMeasure hX hu hlam]
  exact add_le_add_left hS _

/-- Convolution form of the output covariance matrix identity:
$$\mathrm{Cov}\left(\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)\right) =
\mathrm{Cov}(\mu_{\boldsymbol{X}}) + \frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem covMatrix_conv_vdfapMeasure {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    TauCeti.covMatrix (μ_X.conv (vdfapMeasure d u lam)) =
      TauCeti.covMatrix μ_X + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have := isProbabilityMeasure_conv_vdfapMeasure μ_X hu hlam
  have hY : MemLp id 2 (μ_X.conv (vdfapMeasure d u lam)) :=
    memLp_id_conv_vdfapMeasure hX hu hlam
  have hstY := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hY
  have hstX := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hX
  simp only [Measure.map_id, id_eq, integral_id_conv_vdfapMeasure hX hu hlam] at hstY hstX
  have hsm := secondMomentMatrix_conv_vdfapMeasure hX hu hlam
  rw [hstY, hstX] at hsm
  have hcancel :
      TauCeti.covMatrix (μ_X.conv (vdfapMeasure d u lam)) +
        Matrix.vecMulVec (∫ x, x ∂μ_X).ofLp (∫ x, x ∂μ_X).ofLp =
      (TauCeti.covMatrix μ_X + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        Matrix.vecMulVec (∫ x, x ∂μ_X).ofLp (∫ x, x ∂μ_X).ofLp := by
    rw [hsm, add_right_comm]
  exact add_right_cancel hcancel

/-- The covariance matrix of $\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)$ is
positive definite for every square-integrable input probability measure $\mu_{\boldsymbol{X}}$,
$u \ne 0$, and $\lambda > 0$. -/
theorem posDef_covMatrix_conv_vdfapMeasure {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (TauCeti.covMatrix (μ_X.conv (vdfapMeasure d u lam))).PosDef := by
  rw [covMatrix_conv_vdfapMeasure hX hu hlam]
  exact Matrix.PosDef.posSemidef_add (TauCeti.posSemidef_covMatrix μ_X hX)
    (Matrix.PosDef.one.smul (div_pos hlam (abs_pos.mpr hu)))

/-- The covariance matrix of any square-integrable probability measure is bounded above by its
raw second-moment matrix in the Loewner partial order:
$\mathrm{Cov}(\mu) \preceq \mathbb{E}_\mu[\boldsymbol{X}\boldsymbol{X}^\intercal]$. -/
theorem covMatrix_le_secondMomentMatrix {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix μ ≤ ProbabilityTheory.secondMomentMatrix μ id := by
  rw [Matrix.le_iff]
  have hst := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hμ
  simp only [Measure.map_id, id_eq] at hst
  rw [hst, add_sub_cancel_left]
  simpa using Matrix.posSemidef_vecMulVec_self_star (∫ x, x ∂μ).ofLp

/-- Output covariance Loewner upper bound: if
$\mathbb{E}_{\mu_{\boldsymbol{X}}}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$,
then
$$\mathrm{Cov}\left(\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(d)}(u, \lambda)\right) \preceq
\Sigma + \frac{\lambda}{|u|}\,\mathbb{I}_d.$$ -/
theorem covMatrix_conv_vdfapMeasure_le {d : ℕ}
    {μ_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ProbabilityTheory.secondMomentMatrix μ_X id ≤ S) :
    TauCeti.covMatrix (μ_X.conv (vdfapMeasure d u lam)) ≤
      S + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have := isProbabilityMeasure_conv_vdfapMeasure μ_X hu hlam
  exact (covMatrix_le_secondMomentMatrix (memLp_id_conv_vdfapMeasure hX hu hlam)).trans
    (secondMomentMatrix_conv_vdfapMeasure_le hX hu hlam hS)

/-! ### Additive VDFAP Channel Kernel, Mutual Information, and Capacity -/

/-- Additive $d$-dimensional VDFAP Markov transition kernel
$x \mapsto \mathrm{VDFAP}^{(d)}(u, \lambda) + x$, built from `InformationTheory.addNoiseKernel`. -/
def vdfapChannel (d : ℕ) (u lam : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  InformationTheory.addNoiseKernel (vdfapMeasure d u lam)

/-- Definitional unfolding of `vdfapChannel`. -/
theorem vdfapChannel_def (d : ℕ) (u lam : ℝ) :
    vdfapChannel d u lam = InformationTheory.addNoiseKernel (vdfapMeasure d u lam) := by
  rfl

/-- Pointwise evaluation of `vdfapChannel d u lam` on input position $x$. -/
theorem vdfapChannel_apply {d : ℕ} {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    vdfapChannel d u lam x = (vdfapMeasure d u lam).map (x + ·) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  rw [vdfapChannel_def, InformationTheory.addNoiseKernel_apply]

/-- Output distribution under `vdfapChannel d u lam` equals convolution with
`vdfapMeasure d u lam`. -/
theorem comp_vdfapChannel {d : ℕ} {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ_X : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ_X] :
    vdfapChannel d u lam ∘ₘ μ_X = μ_X.conv (vdfapMeasure d u lam) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  rw [vdfapChannel_def, InformationTheory.comp_addNoiseKernel, Measure.conv]

/-- Admissibility predicate for a $d$-dimensional VDFAP channel input distribution
$\mu_{\boldsymbol{X}}$ under the covariance/second-moment matrix constraint
$\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$: $\mu_{\boldsymbol{X}}$ is a
square-integrable Borel probability measure on `EuclideanSpace ℝ (Fin d)` satisfying
`ProbabilityTheory.secondMomentMatrix μ_X id ≤ S`. -/
def IsAdmissibleVDFAPInput (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ_X : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ_X ∧ MemLp id 2 μ_X ∧
    ProbabilityTheory.secondMomentMatrix μ_X id ≤ S

/-- Definitional unfolding of `IsAdmissibleVDFAPInput`. -/
theorem isAdmissibleVDFAPInput_def (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ_X : Measure (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleVDFAPInput d S μ_X ↔
      IsProbabilityMeasure μ_X ∧ MemLp id 2 μ_X ∧
        ProbabilityTheory.secondMomentMatrix μ_X id ≤ S := by
  rfl

/-- Probability-density admissibility predicate matching `\sup_{f(\boldsymbol{X}) :
\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma}` in
`\label{eq:def-cap-VDFAP}` and `\label{eq:def-cap-3D-VDFAP}`. -/
def IsAdmissibleVDFAPDensityInput (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity f ∧
    IsAdmissibleVDFAPInput d S (volume.withDensity fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `IsAdmissibleVDFAPDensityInput`. -/
theorem isAdmissibleVDFAPDensityInput_def (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleVDFAPDensityInput d S f ↔
      InformationTheory.IsProbabilityDensity f ∧
        IsAdmissibleVDFAPInput d S (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  rfl

/-- General-$d$ covariance-constrained VDFAP channel capacity
defined from genuine KL-divergence channel mutual information `InformationTheory.channelMutualInfo`:
$$C^{(d)}(u, \lambda, \Sigma) =
\sup_{\mu_{\boldsymbol{X}} : \mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma}
I(\boldsymbol{X}; \boldsymbol{X} + \boldsymbol{N}).$$ -/
def vdfapCapacity (d : ℕ) (u lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin d)),
    IsAdmissibleVDFAPInput d S μ_X ∧
      ((InformationTheory.channelMutualInfo μ_X (vdfapChannel d u lam) : ℝ≥0∞) : EReal) =
        (r : EReal)}

/-- Definitional unfolding of `vdfapCapacity`. -/
theorem vdfapCapacity_def (d : ℕ) (u lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    vdfapCapacity d u lam S =
      sSup {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin d)),
        IsAdmissibleVDFAPInput d S μ_X ∧
          ((InformationTheory.channelMutualInfo μ_X (vdfapChannel d u lam) : ℝ≥0∞) : EReal) =
            (r : EReal)} := by
  rfl

/-- Capacity $C(u, \lambda, \Sigma)$ of the 3D ($d = 2$) VDFAP channel under the covariance matrix
constraint $\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$: specialization
of `vdfapCapacity` to $d = 2$. -/
def vdfapCapacity3D (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  vdfapCapacity 2 u lam S

/-- Definitional unfolding of `vdfapCapacity3D`. -/
theorem vdfapCapacity3D_def (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacity3D u lam S = vdfapCapacity 2 u lam S := by
  rfl

/-- Probability-density-restricted VDFAP channel capacity matching the explicit density supremum
expression $\sup_{f(\boldsymbol{X}) : \mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq
\Sigma} I(\boldsymbol{X}; \boldsymbol{Y})$. -/
def vdfapCapacityDensity (d : ℕ) (u lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    IsAdmissibleVDFAPDensityInput d S f ∧
      ((InformationTheory.channelMutualInfo
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
          (vdfapChannel d u lam) : ℝ≥0∞) : EReal) = (r : EReal)}

/-- Definitional unfolding of `vdfapCapacityDensity`. -/
theorem vdfapCapacityDensity_def (d : ℕ) (u lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    vdfapCapacityDensity d u lam S =
      sSup {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        IsAdmissibleVDFAPDensityInput d S f ∧
          ((InformationTheory.channelMutualInfo
              (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
              (vdfapChannel d u lam) : ℝ≥0∞) : EReal) = (r : EReal)} := by
  rfl

/-- 3D ($d = 2$) probability-density-restricted VDFAP channel capacity. -/
def vdfapCapacity3DDensity (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  vdfapCapacityDensity 2 u lam S

/-- Definitional unfolding of `vdfapCapacity3DDensity`. -/
theorem vdfapCapacity3DDensity_def (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacity3DDensity u lam S = vdfapCapacityDensity 2 u lam S := by
  rfl

/-- Equivalence between random-variable mutual information `InformationTheory.mutualInfoRV` for
the additive position channel $\boldsymbol{Y} = \boldsymbol{X} + \boldsymbol{N}$ and
`InformationTheory.channelMutualInfo (P.map X) (vdfapChannel d u lam)`. -/
theorem mutualInfoRV_additivePositionChannel_eq_channelMutualInfo {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {u lam : ℝ}
    {X N : Ω → EuclideanSpace ℝ (Fin d)} (hindep : ProbabilityTheory.IndepFun X N P)
    (hX : AEMeasurable X P) (hN : AEMeasurable N P)
    (hmapN : P.map N = vdfapMeasure d u lam) :
    InformationTheory.mutualInfoRV X (additivePositionChannel X N) P =
      InformationTheory.channelMutualInfo (P.map X) (vdfapChannel d u lam) := by
  rw [additivePositionChannel_def, vdfapChannel_def, ← hmapN]
  exact InformationTheory.mutualInfoRV_add_eq_channelMutualInfo hindep hX hN

/-- General-$d$ identification of `vdfapCapacity d u lam S` with the supremum of random-variable
mutual information `InformationTheory.mutualInfoRV` over canonical product-space realizations
$(\boldsymbol{X}, \boldsymbol{N})$ of independent inputs and $\mathrm{VDFAP}^{(d)}(u, \lambda)$
noise. -/
theorem vdfapCapacity_eq_sSup_prod_mutualInfoRV (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    vdfapCapacity d u lam S =
      sSup {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin d)),
        IsAdmissibleVDFAPInput d S μ_X ∧
          ((InformationTheory.mutualInfoRV (Prod.fst :
              EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (additivePositionChannel Prod.fst Prod.snd)
            (μ_X.prod (vdfapMeasure d u lam)) : ℝ≥0∞) : EReal) = (r : EReal)} := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  rw [vdfapCapacity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ_X, hadm, hr⟩
    refine ⟨μ_X, hadm, ?_⟩
    have := hadm.1
    have hindep : ProbabilityTheory.IndepFun (Prod.fst :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        Prod.snd (μ_X.prod (vdfapMeasure d u lam)) :=
      ProbabilityTheory.indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have heq := mutualInfoRV_additivePositionChannel_eq_channelMutualInfo hindep
      measurable_fst.aemeasurable measurable_snd.aemeasurable measurePreserving_snd.map_eq
    rw [measurePreserving_fst.map_eq] at heq
    rwa [heq]
  · rintro ⟨μ_X, hadm, hr⟩
    refine ⟨μ_X, hadm, ?_⟩
    have := hadm.1
    have hindep : ProbabilityTheory.IndepFun (Prod.fst :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        Prod.snd (μ_X.prod (vdfapMeasure d u lam)) :=
      ProbabilityTheory.indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have heq := mutualInfoRV_additivePositionChannel_eq_channelMutualInfo hindep
      measurable_fst.aemeasurable measurable_snd.aemeasurable measurePreserving_snd.map_eq
    rw [measurePreserving_fst.map_eq] at heq
    rwa [← heq]

/-- Mutual information objective $I(\boldsymbol{X}; \boldsymbol{Y}) = h(\boldsymbol{Y}) -
h(\boldsymbol{N})$ in `EReal` for the 3D ($d = 2$) additive VDFAP channel
$\boldsymbol{Y} = \boldsymbol{X} + \boldsymbol{N}$. -/
def vdfapMutualInfoEReal (u lam : ℝ) (μ_X : Measure (EuclideanSpace ℝ (Fin 2))) : EReal :=
  InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) -
    InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam)

/-- Definitional unfolding of `vdfapMutualInfoEReal`. -/
theorem vdfapMutualInfoEReal_def (u lam : ℝ) (μ_X : Measure (EuclideanSpace ℝ (Fin 2))) :
    vdfapMutualInfoEReal u lam μ_X =
      InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) -
        InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) := by
  rfl

/-- Real-valued mutual information objective $I(\boldsymbol{X}; \boldsymbol{Y}) =
h(\boldsymbol{Y}) - h(\boldsymbol{N})$ for the 3D ($d = 2$) additive VDFAP channel. -/
def vdfapMutualInfo (u lam : ℝ) (μ_X : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam))).toReal -
    vdfap3DDiffEntropyFormula u lam

/-- Definitional unfolding of `vdfapMutualInfo`. -/
theorem vdfapMutualInfo_def (u lam : ℝ) (μ_X : Measure (EuclideanSpace ℝ (Fin 2))) :
    vdfapMutualInfo u lam μ_X =
      (InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam))).toReal -
        vdfap3DDiffEntropyFormula u lam := by
  rfl

/-- Automatic finiteness of `channelMutualInfo` and output differential entropy for every
square-integrable probability input $\mu_{\boldsymbol{X}}$ on the 3D ($d = 2$) VDFAP channel. -/
theorem channelMutualInfo_vdfapChannel_two_ne_top {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) :
    InformationTheory.channelMutualInfo μ_X (vdfapChannel 2 u lam) ≠ ∞ ∧
      InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) ≠ ⊥ ∧
      InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) ≠ ⊤ := by
  have := isProbabilityMeasure_vdfapMeasure 2 hu hlam
  have hbot : InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) ≠ ⊥ := by
    rw [multivariateDiffEntropy_vdfapMeasure_two hu hlam]
    exact EReal.coe_ne_bot _
  rw [vdfapChannel_def]
  exact InformationTheory.channelMutualInfo_addNoiseKernel_ne_top hX
    (memLp_id_vdfapMeasure 2 hu hlam) hbot

/-- Proof of Eq. (14) in `ℝ`: for every square-integrable input
probability distribution $\mu_{\boldsymbol{X}}$, the real KL channel mutual information equals
$h(\boldsymbol{Y}) - h(\boldsymbol{N})$. -/
theorem toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) :
    (InformationTheory.channelMutualInfo μ_X (vdfapChannel 2 u lam)).toReal =
      vdfapMutualInfo u lam μ_X := by
  have := isProbabilityMeasure_vdfapMeasure 2 hu hlam
  have hbot : InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) ≠ ⊥ := by
    rw [multivariateDiffEntropy_vdfapMeasure_two hu hlam]
    exact EReal.coe_ne_bot _
  rw [vdfapChannel_def,
    InformationTheory.toReal_channelMutualInfo_addNoiseKernel_eq_sub hX
      (memLp_id_vdfapMeasure 2 hu hlam) hbot,
    vdfapMutualInfo_def, multivariateDiffEntropy_vdfapMeasure_two hu hlam, EReal.toReal_coe]

/-- Proof of Eq. (14) in `EReal`: for every square-integrable input
probability distribution $\mu_{\boldsymbol{X}}$,
`((channelMutualInfo μ_X (vdfapChannel 2 u lam) : ℝ≥0∞) : EReal)` equals
`vdfapMutualInfoEReal u lam μ_X`. -/
theorem coe_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfoEReal {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ_X]
    (hX : MemLp id 2 μ_X) :
    ((InformationTheory.channelMutualInfo μ_X (vdfapChannel 2 u lam) : ℝ≥0∞) : EReal) =
      vdfapMutualInfoEReal u lam μ_X := by
  have := isProbabilityMeasure_vdfapMeasure 2 hu hlam
  have hbot : InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) ≠ ⊥ := by
    rw [multivariateDiffEntropy_vdfapMeasure_two hu hlam]
    exact EReal.coe_ne_bot _
  rw [vdfapChannel_def,
    InformationTheory.coe_channelMutualInfo_addNoiseKernel_eq_sub hX
      (memLp_id_vdfapMeasure 2 hu hlam) hbot,
    vdfapMutualInfoEReal_def]

/-- Random-variable differential-entropy reduction from `\label{eq:def-cap-3D-VDFAP}` to
`\label{eq:cap-3D-VDFAP}`: if $\boldsymbol{X}, \boldsymbol{N} : \Omega \to \mathbb{R}^2$ are
independent with $\boldsymbol{X} \in L^2$ and $\boldsymbol{N} \sim \mathrm{VDFAP}^{(2)}(u,
\lambda)$, then `mutualInfoRV X (X + N) P` is finite and equals $h(\boldsymbol{X} +
\boldsymbol{N}) - h(\boldsymbol{N})$. -/
theorem toReal_mutualInfoRV_additivePositionChannel_two_eq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u lam : ℝ}
    {X N : Ω → EuclideanSpace ℝ (Fin 2)} (hindep : ProbabilityTheory.IndepFun X N P)
    (hX : MemLp X 2 P) (hN : AEMeasurable N P)
    (hu : u ≠ 0) (hlam : 0 < lam) (hmapN : P.map N = vdfapMeasure 2 u lam) :
    InformationTheory.mutualInfoRV X (additivePositionChannel X N) P ≠ ∞ ∧
      InformationTheory.multivariateDiffEntropy (P.map (additivePositionChannel X N)) ≠ ⊥ ∧
      InformationTheory.multivariateDiffEntropy (P.map (additivePositionChannel X N)) ≠ ⊤ ∧
      (InformationTheory.mutualInfoRV X (additivePositionChannel X N) P).toReal =
        (InformationTheory.multivariateDiffEntropy (P.map (additivePositionChannel X N))).toReal -
          (InformationTheory.multivariateDiffEntropy (P.map N)).toReal := by
  have hprobN : IsProbabilityMeasure (vdfapMeasure 2 u lam) :=
    isProbabilityMeasure_vdfapMeasure 2 hu hlam
  have hN_mem : MemLp N 2 P := by
    have h1 : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map N) := by
      rw [hmapN]
      exact memLp_id_vdfapMeasure 2 hu hlam
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hN).mp h1
  have hN_bot : InformationTheory.multivariateDiffEntropy (P.map N) ≠ ⊥ := by
    rw [hmapN, multivariateDiffEntropy_vdfapMeasure_two hu hlam]
    exact EReal.coe_ne_bot _
  rw [additivePositionChannel_def]
  exact InformationTheory.toReal_mutualInfoRV_add_eq_sub hindep hX hN_mem hN_bot

/-- Whenever the output differential entropy $h(\boldsymbol{Y})$ is finite (`≠ ⊥` and `≠ ⊤`),
`vdfapMutualInfoEReal u lam μ_X` is the coercion of `vdfapMutualInfo u lam μ_X` to `EReal`. -/
theorem vdfapMutualInfoEReal_eq_vdfapMutualInfo {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))}
    (hbot : InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) ≠ ⊥)
    (htop : InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) ≠ ⊤) :
    vdfapMutualInfoEReal u lam μ_X = (vdfapMutualInfo u lam μ_X : EReal) := by
  rw [vdfapMutualInfoEReal_def, vdfapMutualInfo_def,
    multivariateDiffEntropy_vdfapMeasure_two hu hlam, EReal.coe_sub,
    EReal.coe_toReal htop hbot]

/-- Equivalence of `vdfapCapacity3D` (defined via `InformationTheory.channelMutualInfo`) and the
`EReal` differential-entropy supremum
`\label{eq:cap-3D-VDFAP}`. -/
theorem vdfapCapacity3D_eq_sSup_vdfapMutualInfoEReal {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacity3D u lam S =
      sSup {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleVDFAPInput 2 S μ_X ∧ (r : EReal) = vdfapMutualInfoEReal u lam μ_X} := by
  rw [vdfapCapacity3D_def, vdfapCapacity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ_X, hadm, hr⟩
    have := hadm.1
    refine ⟨μ_X, hadm, ?_⟩
    rw [← coe_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfoEReal hu hlam hadm.2.1, hr]
  · rintro ⟨μ_X, hadm, hr⟩
    have := hadm.1
    refine ⟨μ_X, hadm, ?_⟩
    rw [coe_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfoEReal hu hlam hadm.2.1, hr]

/-- Equivalence of `vdfapCapacity3D` and the real-valued
differential-entropy difference supremum `\label{eq:cap-3D-VDFAP}`:
$$C(u, \lambda, \Sigma) =
\sup_{\mu_{\boldsymbol{X}} : \mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma}
\left(h(\boldsymbol{Y}) - h(\boldsymbol{N})\right).$$ -/
theorem vdfapCapacity3D_eq_sSup_vdfapMutualInfo {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacity3D u lam S =
      sSup {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleVDFAPInput 2 S μ_X ∧ r = vdfapMutualInfo u lam μ_X} := by
  rw [vdfapCapacity3D_def, vdfapCapacity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ_X, hadm, hr⟩
    have := hadm.1
    obtain ⟨hmi_ne, _, _⟩ := channelMutualInfo_vdfapChannel_two_ne_top hu hlam hadm.2.1
    have hcoe : (r : EReal) =
        ((InformationTheory.channelMutualInfo μ_X (vdfapChannel 2 u lam)).toReal : EReal) := by
      rw [← hr, EReal.coe_ennreal_toReal hmi_ne]
    rw [EReal.coe_eq_coe_iff,
      toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo hu hlam hadm.2.1] at hcoe
    exact ⟨μ_X, hadm, hcoe⟩
  · rintro ⟨μ_X, hadm, rfl⟩
    have := hadm.1
    obtain ⟨hmi_ne, _, _⟩ := channelMutualInfo_vdfapChannel_two_ne_top hu hlam hadm.2.1
    refine ⟨μ_X, hadm, ?_⟩
    rw [← EReal.coe_ennreal_toReal hmi_ne,
      toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo hu hlam hadm.2.1]

/-- Real-valued differential-entropy formulation of the probability-density-restricted 3D
capacity `vdfapCapacity3DDensity`. -/
theorem vdfapCapacity3DDensity_eq_sSup_vdfapMutualInfo {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacity3DDensity u lam S =
      sSup {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsAdmissibleVDFAPDensityInput 2 S f ∧
          r = vdfapMutualInfo u lam (volume.withDensity fun x ↦ ENNReal.ofReal (f x))} := by
  rw [vdfapCapacity3DDensity_def, vdfapCapacityDensity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hadm, hr⟩
    have := hadm.2.1
    obtain ⟨hmi_ne, _, _⟩ := channelMutualInfo_vdfapChannel_two_ne_top hu hlam hadm.2.2.1
    have hcoe : (r : EReal) =
        ((InformationTheory.channelMutualInfo
            (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
            (vdfapChannel 2 u lam)).toReal : EReal) := by
      rw [← hr, EReal.coe_ennreal_toReal hmi_ne]
    rw [EReal.coe_eq_coe_iff,
      toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo hu hlam hadm.2.2.1] at hcoe
    exact ⟨f, hadm, hcoe⟩
  · rintro ⟨f, hadm, rfl⟩
    have := hadm.2.1
    obtain ⟨hmi_ne, _, _⟩ := channelMutualInfo_vdfapChannel_two_ne_top hu hlam hadm.2.2.1
    refine ⟨f, hadm, ?_⟩
    rw [← EReal.coe_ennreal_toReal hmi_ne,
      toReal_channelMutualInfo_vdfapChannel_two_eq_vdfapMutualInfo hu hlam hadm.2.2.1]

end Papers.arxiv_2305_02706

end
