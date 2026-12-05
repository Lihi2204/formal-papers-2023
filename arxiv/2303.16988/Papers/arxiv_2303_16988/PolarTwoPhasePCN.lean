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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Polar Decomposition, Radial-Angular Proposals, and 2n-D Two-Phase pCN

Modified two-phase radial-angular preconditioned Crank–Nicolson (pCN) proposal in Lean with
standard axioms:

1. **Rayleigh(1) radius law and radial proposal**: identification of the planar standard Gaussian
   radius law with `rayleighOneMeasure` (`chiMeasure 2 1`), explicit density `r exp(-r^2 / 2)`,
   joint swap-symmetry and marginal invariance of `radialProposal` for `k ∈ [0, 1]`, plus `k = 2`
   counterexamples showing that linear and radial pCN formulas fail for `k > 1`.
2. **Planar Gaussian polar decomposition and angular proposal**: exact polar decomposition of
   `stdGaussian (EuclideanSpace ℝ (Fin 2))` into independent `rayleighOneMeasure` radius and
   normalized Haar phase angle on `AddCircle (2 * π)`, and swap-symmetry / Haar invariance of
   `angularProposal` for every `h ∈ ℝ`.
3. **Two-phase Cartesian kernel reversibility**: exact planar and `2n`-dimensional Gaussian
   detailed balance (`Kernel.IsReversible`) and stationarity of `twoPhaseProposalKernel2D` and
   `twoPhaseProposalKernel`, and detailed balance of `twoPhaseRadialAngularPCNKernel` for Gibbs
   posteriors.

## Main declarations

* `Papers.arxiv_2303_16988.rayleighOneMeasure`,
  `Papers.arxiv_2303_16988.rayleighOne_chiPDFReal_of_pos`,
  `Papers.arxiv_2303_16988.stdGaussian_map_norm_fin_two`,
  `Papers.arxiv_2303_16988.radialProposal` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.radialProposal_radicand_eq_add_sq`,
  `Papers.arxiv_2303_16988.radialProposal_joint_swap_symm`,
  `Papers.arxiv_2303_16988.radialProposal_map_eq_rayleighOneMeasure`,
  `Papers.arxiv_2303_16988.hasLaw_radialProposal`,
  `Papers.arxiv_2303_16988.linear_stdGaussian_step_two_ne_stdGaussian`,
  `Papers.arxiv_2303_16988.radialProposal_two_map_ne_rayleighOneMeasure`.
* `Papers.arxiv_2303_16988.phaseAngle` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.angularProposal` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.stdGaussian_map_norm_phaseAngle`,
  `Papers.arxiv_2303_16988.stdGaussian_map_phaseAngle`,
  `Papers.arxiv_2303_16988.hasLaw_and_indepFun_norm_phaseAngle`,
  `Papers.arxiv_2303_16988.angularProposal_joint_swap_symm`,
  `Papers.arxiv_2303_16988.angularProposal_map_eq_haarAddCircle`.
* `Papers.arxiv_2303_16988.twoPhaseProposalStep` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.twoPhaseProposalKernel2D` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.isReversible_twoPhaseProposalKernel2D`,
  `Papers.arxiv_2303_16988.invariant_twoPhaseProposalKernel2D`,
  `Papers.arxiv_2303_16988.hasLaw_twoPhaseProposalStep`,
  `Papers.arxiv_2303_16988.toCoordPairs`, `Papers.arxiv_2303_16988.fromCoordPairs`,
  `Papers.arxiv_2303_16988.twoPhaseBlockStep`,
  `Papers.arxiv_2303_16988.twoPhaseProposalKernel` (`_def`, `_apply`, `_eq_map_pi`),
  `Papers.arxiv_2303_16988.twoPhaseRadialAngularPCNKernel`,
  `Papers.arxiv_2303_16988.isReversible_twoPhaseProposalKernel`,
  `Papers.arxiv_2303_16988.isReversible_acceptRejectKernel_twoPhaseProposalKernel`,
  `Papers.arxiv_2303_16988.invariant_acceptRejectKernel_twoPhaseProposalKernel`.

## Source correspondence

* Section 4.3 (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 580–629):
  * Rayleigh(1) radius law and `\label{radial prop}`: `rayleighOneMeasure`,
    `rayleighOne_chiPDFReal_of_pos`, `stdGaussian_map_norm_fin_two`, `radialProposal`,
    `radialProposal_radicand_eq_add_sq`, `radialProposal_joint_swap_symm`,
    `radialProposal_map_eq_rayleighOneMeasure`.
  * Phase angle uniform law and `\label{angular prop}`: `phaseAngle`, `angularProposal`,
    `stdGaussian_map_norm_phaseAngle`, `angularProposal_joint_swap_symm`,
    `angularProposal_map_eq_haarAddCircle`.
  * Two-phase proposal and `2n`-dimensional kernel reversibility: `twoPhaseProposalStep`,
    `twoPhaseProposalKernel2D`, `isReversible_twoPhaseProposalKernel2D`,
    `invariant_twoPhaseProposalKernel2D`, `twoPhaseProposalKernel`,
    `twoPhaseRadialAngularPCNKernel`, `isReversible_twoPhaseProposalKernel`,
    `isReversible_acceptRejectKernel_twoPhaseProposalKernel`.

## Formalization Notes

* Section 4.3 (`arXiv:2303.16988v1`, lines 584, 594, and 612): the text writes "For any `k > 0`"
  when defining `\label{radial prop}` and `X^j = √(1 - k^2) X^{j-1} + k W` (and `k >` on line
  612), whereas both `\sqrt{1 - k^2}` and Rayleigh(1) preservation require `k ≤ 1` (e.g.
  `0 < k ≤ 1` or `k ∈ [0, 1]`; the authors' own numerical experiment on line 630 uses
  `k = 0.05`). For `k > 1`, `1 - k^2 < 0`: at `k = 2`, no real scalar `c` makes `c X^{j-1} + 2 W`
  standard normal (`linear_stdGaussian_step_two_ne_stdGaussian`), and the radial formula fails to
  preserve `Rayleigh(1)` (`radialProposal_two_map_ne_rayleighOneMeasure`). The sharp parameter
  domain `k ∈ Set.Icc 0 1` is formalized in `radialProposal_map_eq_rayleighOneMeasure` and
  `isReversible_twoPhaseProposalKernel2D`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Real MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_16988

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma compProd_map_id_const' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {F : α × β → α}
    (hF : Measurable F) :
    μ ⊗ₘ Kernel.map (Kernel.id ×ₖ Kernel.const α ν) F =
      (μ.prod ν).map (fun p ↦ (p.1, F p)) := by
  have hT : Measurable (fun p : α × β ↦ (p.1, F p)) := measurable_fst.prodMk hF
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left,
    Measure.map_apply (hF.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
  rfl

private lemma bind_eq_map_of_compProd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {F : α × β → α}
    (hF : Measurable F) :
    μ.bind (Kernel.map (Kernel.id ×ₖ Kernel.const α ν) F) = (μ.prod ν).map F := by
  rw [← Measure.snd_compProd, compProd_map_id_const' μ ν hF, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk hF)]
  congr 1

/-! ### Part 1: Rayleigh(1) radius law and radial proposal on $\mathbb{R}^2$ -/

/-- Unit-scale Rayleigh distribution $\mathrm{Rayleigh}(1)$ on $\mathbb{R}$, canonically realized
as the degree-$2$, unit-scale chi distribution `TauCeti.Probability.chiMeasure 2 1`. -/
def rayleighOneMeasure : Measure ℝ :=
  TauCeti.Probability.chiMeasure 2 1

/-- Definitional unfolding of `rayleighOneMeasure`. -/
theorem rayleighOneMeasure_def : rayleighOneMeasure = TauCeti.Probability.chiMeasure 2 1 := by rfl

instance instIsProbabilityMeasureRayleighOneMeasure :
    IsProbabilityMeasure rayleighOneMeasure := by
  rw [rayleighOneMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) zero_lt_one

/-- On $(0, \infty)$, the real Lebesgue density of `rayleighOneMeasure` (`chiPDFReal 2 1`) equals
$r \exp(-r^2 / 2)$. -/
theorem rayleighOne_chiPDFReal_of_pos {r : ℝ} (hr : 0 < r) :
    TauCeti.Probability.chiPDFReal 2 1 r = r * Real.exp (-r ^ 2 / 2) := by
  rw [TauCeti.Probability.chiPDFReal_of_pos (by norm_num) zero_lt_one hr]
  norm_num [Real.Gamma_one]

/-- Extended density representation of `rayleighOneMeasure` with respect to Lebesgue measure. -/
theorem rayleighOneMeasure_eq_withDensity :
    rayleighOneMeasure = volume.withDensity (TauCeti.Probability.chiPDF 2 1) := by
  rw [rayleighOneMeasure_def]
  exact TauCeti.Probability.chiMeasure_eq_withDensity (by norm_num)

/-- The Euclidean norm of a planar standard Gaussian vector has law `rayleighOneMeasure`. -/
theorem stdGaussian_map_norm_fin_two :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x ↦ ‖x‖) = rayleighOneMeasure := by
  rw [TauCeti.Probability.stdGaussian_map_norm, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    rayleighOneMeasure_def]

/-- Random-variable form of `stdGaussian_map_norm_fin_two`: if $X \sim \mathcal{N}(0, I_2)$, then
$\|X\| \sim \mathrm{Rayleigh}(1)$. -/
theorem hasLaw_norm_rayleighOneMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ ‖X ω‖) rayleighOneMeasure P := by
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat, rayleighOneMeasure_def] using
    hX.norm_stdGaussian

/-- Radial pCN proposal update on $[0, \infty)$ driven by $w \in \mathbb{R}^2$:
$r_{\mathrm{next}} = \sqrt{(1 - k^2)\,r^2 + 2 k \sqrt{1 - k^2}\,r\,w_0 + k^2\,\|w\|^2}$. -/
def radialProposal (k r : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √((1 - k ^ 2) * r ^ 2 + 2 * k * √(1 - k ^ 2) * r * w 0 + k ^ 2 * ‖w‖ ^ 2)

/-- Definitional unfolding of `radialProposal`. -/
theorem radialProposal_def (k : ℝ) :
    radialProposal k = fun r w ↦
      √((1 - k ^ 2) * r ^ 2 + 2 * k * √(1 - k ^ 2) * r * w 0 + k ^ 2 * ‖w‖ ^ 2) := by rfl

@[simp, grind =]
theorem radialProposal_apply (k r : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    radialProposal k r w =
      √((1 - k ^ 2) * r ^ 2 + 2 * k * √(1 - k ^ 2) * r * w 0 + k ^ 2 * ‖w‖ ^ 2) := by rfl

/-- Joint continuity of `radialProposal` in $(r, w)$. -/
@[fun_prop]
theorem continuous_radialProposal (k : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ radialProposal k p.1 p.2) := by
  have hw0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
  simp_rw [radialProposal_apply]
  fun_prop

/-- Joint measurability of `radialProposal` in $(r, w)$. -/
@[fun_prop]
theorem measurable_radialProposal (k : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ radialProposal k p.1 p.2) :=
  (continuous_radialProposal k).measurable

private lemma norm_sq_fin_two (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Sum-of-squares identity for the radicand of `radialProposal` when $k \in [0, 1]$:
$(1 - k^2)\,r^2 + 2 k \sqrt{1 - k^2}\,r\,w_0 + k^2\,\|w\|^2 =
(\sqrt{1 - k^2}\,r + k\,w_0)^2 + (k\,w_1)^2$. -/
theorem radialProposal_radicand_eq_add_sq {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (1 - k ^ 2) * r ^ 2 + 2 * k * √(1 - k ^ 2) * r * w 0 + k ^ 2 * ‖w‖ ^ 2 =
      (√(1 - k ^ 2) * r + k * w 0) ^ 2 + (k * w 1) ^ 2 := by
  have hc_sq : (√(1 - k ^ 2)) ^ 2 = 1 - k ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hk.1 hk.2))
  rw [norm_sq_fin_two w]
  linear_combination r ^ 2 * hc_sq.symm

/-- Nonnegativity of the radicand of `radialProposal` for $k \in [0, 1]$. -/
theorem radialProposal_radicand_nonneg {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (1 - k ^ 2) * r ^ 2 + 2 * k * √(1 - k ^ 2) * r * w 0 + k ^ 2 * ‖w‖ ^ 2 := by
  rw [radialProposal_radicand_eq_add_sq hk r w]
  positivity

private def planarRotToFirstAxis (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if hz : z = 0 then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  else
    let c : ℝ := z 0 / ‖z‖
    let s : ℝ := z 1 / ‖z‖
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      rw [div_pow, div_pow, ← add_div, ← norm_sq_fin_two z,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
    { toFun := fun u ↦ WithLp.toLp 2 ![c * u 0 - s * u 1, s * u 0 + c * u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a u ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦ WithLp.toLp 2 ![c * v 0 + s * v 1, -s * v 0 + c * v 1]
      left_inv := fun u ↦ by
        ext i; fin_cases i
        · change c * (c * u 0 - s * u 1) + s * (s * u 0 + c * u 1) = u 0
          linear_combination u 0 * hcs
        · change -s * (c * u 0 - s * u 1) + c * (s * u 0 + c * u 1) = u 1
          linear_combination u 1 * hcs
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · change c * (c * v 0 + s * v 1) - s * (-s * v 0 + c * v 1) = v 0
          linear_combination v 0 * hcs
        · change s * (c * v 0 + s * v 1) + c * (-s * v 0 + c * v 1) = v 1
          linear_combination v 1 * hcs
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin_two, norm_sq_fin_two]
        change (c * u 0 - s * u 1) ^ 2 + (s * u 0 + c * u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
        linear_combination (u 0 ^ 2 + u 1 ^ 2) * hcs }

private lemma norm_pcnProposalMap_planarRot {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖pcnProposalMap k 0 z (planarRotToFirstAxis z w)‖ = radialProposal k ‖z‖ w := by
  by_cases hz : z = 0
  · subst hz
    simp only [planarRotToFirstAxis, dite_true,
      pcnProposalMap_zero_mean, smul_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hk.1, norm_zero, radialProposal_apply]
    have hrefl : (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) w = w := rfl
    have hrad : (1 - k ^ 2) * (0 : ℝ) ^ 2 + 2 * k * √(1 - k ^ 2) * 0 * w 0 + k ^ 2 * ‖w‖ ^ 2 =
        (k * ‖w‖) ^ 2 := by ring
    rw [hrefl, hrad, Real.sqrt_sq (mul_nonneg hk.1 (norm_nonneg w))]
  · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hmap : planarRotToFirstAxis z (WithLp.toLp 2
        ![√(1 - k ^ 2) * ‖z‖ + k * w 0, k * w 1]) =
        pcnProposalMap k 0 z (planarRotToFirstAxis z w) := by
      simp only [planarRotToFirstAxis, dite_eq_right hz, pcnProposalMap_zero_mean]
      ext i; fin_cases i
      · change (z 0 / ‖z‖) * (√(1 - k ^ 2) * ‖z‖ + k * w 0) - (z 1 / ‖z‖) * (k * w 1) =
          √(1 - k ^ 2) * z 0 + k * ((z 0 / ‖z‖) * w 0 - (z 1 / ‖z‖) * w 1)
        field_simp [hnorm_ne]; ring
      · change (z 1 / ‖z‖) * (√(1 - k ^ 2) * ‖z‖ + k * w 0) + (z 0 / ‖z‖) * (k * w 1) =
          √(1 - k ^ 2) * z 1 + k * ((z 1 / ‖z‖) * w 0 + (z 0 / ‖z‖) * w 1)
        field_simp [hnorm_ne]; ring
    rw [← hmap, LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two]
    change √((√(1 - k ^ 2) * ‖z‖ + k * w 0) ^ 2 + (k * w 1) ^ 2) = radialProposal k ‖z‖ w
    rw [radialProposal_apply, radialProposal_radicand_eq_add_sq hk ‖z‖ w]

private lemma radialProposal_joint_eq_norm_pcn {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p ↦ (p.1, radialProposal k p.1 p.2)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun q ↦ (‖q.1‖, ‖pcnProposalMap k 0 q.1 q.2‖)) := by
  let G₂ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hprod : rayleighOneMeasure.prod G₂ =
      (G₂.prod G₂).map (Prod.map norm id) := by
    rw [← Measure.map_prod_map G₂ G₂ measurable_norm measurable_id,
      stdGaussian_map_norm_fin_two, Measure.map_id]
  have hm₁ : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1, radialProposal k p.1 p.2)) :=
    measurable_fst.prodMk (measurable_radialProposal k)
  have hm₂ : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (‖q.1‖, ‖pcnProposalMap k 0 q.1 q.2‖)) :=
    (measurable_norm.comp measurable_fst).prodMk
      (measurable_norm.comp (measurable_pcnProposalMap k 0))
  rw [hprod, Measure.map_map hm₁ (measurable_norm.prodMap measurable_id)]
  ext s hs
  rw [Measure.map_apply (hm₁.comp (measurable_norm.prodMap measurable_id)) hs,
    Measure.map_apply hm₂ hs,
    Measure.prod_apply (hm₁.comp (measurable_norm.prodMap measurable_id) hs),
    Measure.prod_apply (hm₂ hs)]
  refine lintegral_congr fun z ↦ ?_
  conv_rhs => rw [(stdGaussian_map (planarRotToFirstAxis z)).symm]
  rw [Measure.map_apply (planarRotToFirstAxis z).continuous.measurable
    (measurable_prodMk_left (hm₂ hs))]
  congr 1
  ext w
  simp only [Set.mem_preimage, Function.comp_apply, Prod.map_apply, id_eq,
    norm_pcnProposalMap_planarRot hk z w]

/-- Joint swap-symmetry (reversibility) of `radialProposal` under `rayleighOneMeasure` for
$k \in [0, 1]$. -/
theorem radialProposal_joint_swap_symm {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    ((rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p ↦ (p.1, radialProposal k p.1 p.2))).map Prod.swap =
      (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p ↦ (p.1, radialProposal k p.1 p.2)) := by
  let G₂ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have habs : |k| ≤ 1 := abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
  have hrev : (pcnProposalKernel G₂ k 0).IsReversible G₂ :=
    isReversible_pcnProposalKernel_zero integral_id_stdGaussian habs
  have hswap_G₂ : ((G₂.prod G₂).map (fun q ↦ (q.1, pcnProposalMap k 0 q.1 q.2))).map Prod.swap =
      (G₂.prod G₂).map (fun q ↦ (q.1, pcnProposalMap k 0 q.1 q.2)) := by
    rw [← compProd_map_id_const' G₂ G₂ (measurable_pcnProposalMap k 0), ← pcnProposalKernel_def]
    exact isReversible_iff_map_swap_compProd.mp hrev
  have hnorm_map : ((G₂.prod G₂).map (fun q ↦ (‖q.1‖, ‖pcnProposalMap k 0 q.1 q.2‖))) =
      ((G₂.prod G₂).map (fun q ↦ (q.1, pcnProposalMap k 0 q.1 q.2))).map
        (Prod.map (norm : EuclideanSpace ℝ (Fin 2) → ℝ) norm) := by
    rw [Measure.map_map (measurable_norm.prodMap measurable_norm)
      (measurable_fst.prodMk (measurable_pcnProposalMap k 0))]
    rfl
  have hcomm : (Prod.swap ∘ Prod.map (norm : EuclideanSpace ℝ (Fin 2) → ℝ) norm) =
      Prod.map (norm : EuclideanSpace ℝ (Fin 2) → ℝ) norm ∘ Prod.swap := by
    ext ⟨u, v⟩ <;> rfl
  rw [radialProposal_joint_eq_norm_pcn hk, hnorm_map,
    Measure.map_map measurable_swap (measurable_norm.prodMap measurable_norm),
    hcomm, ← Measure.map_map (measurable_norm.prodMap measurable_norm) measurable_swap, hswap_G₂]

/-- Preservation of `rayleighOneMeasure` under `radialProposal` for $k \in [0, 1]$. -/
theorem radialProposal_map_eq_rayleighOneMeasure {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p ↦ radialProposal k p.1 p.2) = rayleighOneMeasure := by
  have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1, radialProposal k p.1 p.2)) :=
    measurable_fst.prodMk (measurable_radialProposal k)
  have hsnd : (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
      (fun p ↦ radialProposal k p.1 p.2) =
      ((rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p ↦ (p.1, radialProposal k p.1 p.2))).map Prod.snd := by
    rw [Measure.map_map measurable_snd hm]; rfl
  rw [hsnd, ← radialProposal_joint_swap_symm hk, Measure.map_map measurable_snd measurable_swap]
  have hfst : (Prod.snd ∘ Prod.swap : ℝ × ℝ → ℝ) = Prod.fst := rfl
  rw [hfst, Measure.map_map measurable_fst hm]
  change (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- Random-variable form of `radialProposal_map_eq_rayleighOneMeasure`: if $R \sim
\mathrm{Rayleigh}(1)$ is independent of $W \sim \mathcal{N}(0, I_2)$ and $k \in [0, 1]$, then
`radialProposal k R W` has law $\mathrm{Rayleigh}(1)$. -/
theorem hasLaw_radialProposal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) {R : Ω → ℝ} {W : Ω → EuclideanSpace ℝ (Fin 2)}
    (hR : HasLaw R rayleighOneMeasure P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin 2))) P)
    (hind : R ⟂ᵢ[P] W) :
    HasLaw (fun ω ↦ radialProposal k (R ω) (W ω)) rayleighOneMeasure P := by
  have := hR.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (R ω, W ω))
      (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hR hW).mp hind
  exact (HasLaw.mk (measurable_radialProposal k).aemeasurable
    (radialProposal_map_eq_rayleighOneMeasure hk)).fun_comp hpair

/-! ### Sharpness counterexamples for $k > 1$ ($k = 2$) -/

/-- At $k = 2 > 1$, no real scalar $c \in \mathbb{R}$ makes the linear combination
$c\,X + 2\,W$ of independent planar standard Gaussians $(X, W) \sim \mathcal{N}(0, I_2) \otimes
\mathcal{N}(0, I_2)$ follow $\mathcal{N}(0, I_2)$. -/
theorem linear_stdGaussian_step_two_ne_stdGaussian (c : ℝ) :
    (((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          c • p.1 + (2 : ℝ) • p.2)) ≠
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  intro heq
  let G₂ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let S : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ c • p.1 + (2 : ℝ) • p.2
  have hS_meas : Measurable S := by dsimp [S]; fun_prop
  have hproj0 : G₂.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = gaussianReal 0 1 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := (0 : Fin 2))
    simpa only [multivariateGaussian_zero_one, PiLp.zero_apply, Matrix.one_apply_eq,
      Real.toNNReal_one] using hmp.map_eq
  have hlaw0 : HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (gaussianReal 0 1) G₂ :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable, hproj0⟩
  have hvar_G₂ : Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; G₂] = 1 := by
    rw [hlaw0.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hvar_map : Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; (G₂.prod G₂).map S] =
      c ^ 2 + 4 := by
    have hp0_aem : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ((G₂.prod G₂).map S) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable
    rw [variance_map hp0_aem hS_meas.aemeasurable]
    have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ S) =
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c * p.1 0) +
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * p.2 0) := by
      ext p; simp [S]
    have hm_fst : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0) :=
      measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hm_snd : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * x 0) :=
      measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hind : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c * p.1 0)
        ⟂ᵢ[G₂.prod G₂]
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * p.2 0) :=
      indepFun_prod hm_fst hm_snd
    have hlaw_fst : HasLaw (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0)
        (gaussianReal 0 1) (G₂.prod G₂) := hlaw0.fun_comp measurePreserving_fst.hasLaw
    have hlaw_snd : HasLaw (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0)
        (gaussianReal 0 1) (G₂.prod G₂) := hlaw0.fun_comp measurePreserving_snd.hasLaw
    rw [hcomp, hind.variance_add ((hlaw_fst.memLp IsGaussian.memLp_two_id).const_mul c)
        ((hlaw_snd.memLp IsGaussian.memLp_two_id).const_mul 2),
      variance_const_mul, variance_const_mul, hlaw_fst.variance_eq, hlaw_snd.variance_eq,
      variance_id_gaussianReal, NNReal.coe_one]
    ring
  have hcontra : c ^ 2 + 4 = 1 := by rw [← hvar_map, heq, hvar_G₂]
  nlinarith [sq_nonneg c]

/-- At $k = 2 > 1$, `radialProposal 2` fails to preserve `rayleighOneMeasure`: the radicand
$-3 r^2 + 4 \|w\|^2$ is negative on the positive-probability event $\{r > 2\} \times \{\|w\| < 1\}$,
putting a strictly positive atom at $0$ whereas `rayleighOneMeasure {0} = 0`. -/
theorem radialProposal_two_map_ne_rayleighOneMeasure :
    (rayleighOneMeasure.prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
      (fun p ↦ radialProposal 2 p.1 p.2) ≠ rayleighOneMeasure := by
  intro heq
  let G₂ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hzero_ray : rayleighOneMeasure ({0} : Set ℝ) = 0 := by
    have hae := TauCeti.Probability.ae_pos_chiMeasure (k := 2) (s := 1) (by norm_num)
    rw [rayleighOneMeasure_def]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    simp [Set.mem_singleton_iff.mp hx]
  have hA_pos : 0 < rayleighOneMeasure (Ioi (2 : ℝ)) := by
    rw [rayleighOneMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioi]
    refine lt_of_lt_of_le ?_ (lintegral_mono_set (fun (x : ℝ) (hx : x ∈ Ioo (2 : ℝ) 3) ↦ hx.1))
    have hconst : ∀ x ∈ Ioo (2 : ℝ) 3,
        ENNReal.ofReal (2 * Real.exp (-9 / 2)) ≤ TauCeti.Probability.chiPDF 2 1 x := by
      intro x hx
      rw [TauCeti.Probability.chiPDF_eq_ofReal, rayleighOne_chiPDFReal_of_pos (by linarith [hx.1])]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-9 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      nlinarith [hx.1, Real.exp_pos (-9 / 2)]
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (2 * Real.exp (-9 / 2)) * volume (Ioo (2 : ℝ) 3) := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      _ = ∫⁻ _ in Ioo (2 : ℝ) 3, ENNReal.ofReal (2 * Real.exp (-9 / 2)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Ioo (2 : ℝ) 3, TauCeti.Probability.chiPDF 2 1 x :=
          setLIntegral_mono (TauCeti.Probability.measurable_chiPDF 2 1) hconst
  have hB_pos : 0 < G₂ (Metric.ball 0 1) := by
    have hsupp := TauCeti.Probability.support_stdGaussian (EuclideanSpace ℝ (Fin 2))
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G₂.support := by
      rw [hsupp]; exact Set.mem_univ _
    exact Measure.mem_support_iff_forall 0 |>.mp h0_mem (Metric.ball 0 1)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hprod_pos : 0 < (rayleighOneMeasure.prod G₂) (Ioi (2 : ℝ) ×ˢ Metric.ball 0 1) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  have hsub : Ioi (2 : ℝ) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ radialProposal 2 p.1 p.2) ⁻¹' ({0} : Set ℝ) := by
    rintro ⟨r, w⟩ ⟨hr, hw⟩
    simp only [Set.mem_Ioi] at hr
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff, radialProposal_apply,
      Real.sqrt_eq_zero_of_nonpos (show (1 : ℝ) - 2 ^ 2 ≤ 0 by norm_num)]
    exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [norm_nonneg w])
  have hmap_pos : 0 < ((rayleighOneMeasure.prod G₂).map
      (fun p ↦ radialProposal 2 p.1 p.2)) ({0} : Set ℝ) := by
    rw [Measure.map_apply (measurable_radialProposal 2) (measurableSet_singleton 0)]
    exact lt_of_lt_of_le hprod_pos (measure_mono hsub)
  rw [heq, hzero_ray] at hmap_pos
  exact lt_irrefl 0 hmap_pos

/-! ### Part 2: Planar Gaussian polar decomposition and angular proposal on `AddCircle (2 * π)` -/

/-- Planar phase angle $\mathrm{atan2}(x_1, x_0) \in (-\pi, \pi]$, realized via `Complex.arg`
applied to $x_0 + i\,x_1$. -/
def phaseAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (⟨x 0, x 1⟩ : ℂ)

/-- Definitional unfolding of `phaseAngle`. -/
theorem phaseAngle_def : phaseAngle = fun x : EuclideanSpace ℝ (Fin 2) ↦
    Complex.arg (⟨x 0, x 1⟩ : ℂ) := by rfl

@[simp, grind =]
theorem phaseAngle_apply (x : EuclideanSpace ℝ (Fin 2)) :
    phaseAngle x = Complex.arg (⟨x 0, x 1⟩ : ℂ) := by rfl

/-- Measurability of `phaseAngle`. -/
@[fun_prop]
theorem measurable_phaseAngle : Measurable phaseAngle := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ)) =
      fun x ↦ Complex.equivRealProd.symm (x 0, x 1) := by ext x; rfl
  refine Complex.measurable_arg.comp ?_
  rw [heq]
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable))

/-- Angular random-walk proposal $\varphi + h\,\omega$ on $\mathbb{R}$. -/
def angularProposal (h φ ω : ℝ) : ℝ :=
  φ + h * ω

/-- Definitional unfolding of `angularProposal`. -/
theorem angularProposal_def (h : ℝ) : angularProposal h = fun φ ω ↦ φ + h * ω := by rfl

@[simp, grind =]
theorem angularProposal_apply (h φ ω : ℝ) : angularProposal h φ ω = φ + h * ω := by rfl

/-- Joint continuity of `angularProposal` in $(\varphi, \omega)$. -/
@[fun_prop]
theorem continuous_angularProposal (h : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ angularProposal h p.1 p.2) := by
  simp_rw [angularProposal_apply]; fun_prop

/-- Joint measurability of `angularProposal` in $(\varphi, \omega)$. -/
@[fun_prop]
theorem measurable_angularProposal (h : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ angularProposal h p.1 p.2) :=
  (continuous_angularProposal h).measurable

private def euclideanFinTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma euclideanFinTwoEquivProd_symm_apply (p : ℝ × ℝ) :
    euclideanFinTwoEquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_euclideanFinTwoEquivProd :
    MeasurePreserving euclideanFinTwoEquivProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm

private lemma norm_euclideanFinTwoEquivProd_symm (p : ℝ × ℝ) :
    ‖euclideanFinTwoEquivProd.symm p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two, euclideanFinTwoEquivProd_symm_apply]
  rfl

/-- Exact polar product-law decomposition of the planar standard Gaussian: under
`stdGaussian (EuclideanSpace ℝ (Fin 2))`, the pair $(\|x\|, \mathrm{phaseAngle}(x) \bmod 2\pi)$
has law `rayleighOneMeasure.prod AddCircle.haarAddCircle`. -/
theorem stdGaussian_map_norm_phaseAngle :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi)))) =
      rayleighOneMeasure.prod AddCircle.haarAddCircle := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ × AddCircle (2 * Real.pi) :=
    fun x ↦ (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi)))
  have hψ : Measurable ψ :=
    measurable_norm.prodMk ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
      measurable_phaseAngle)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hψ hS]
  let f : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    (ψ ⁻¹' S).indicator
      (fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)))
      (euclideanFinTwoEquivProd.symm q)
  have hf_meas : Measurable f :=
    ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))).indicator
      (hψ hS)).comp euclideanFinTwoEquivProd.symm.measurable
  have hlhs : (stdGaussian (EuclideanSpace ℝ (Fin 2))) (ψ ⁻¹' S) = ∫⁻ q : ℝ × ℝ, f q := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity, Fintype.card_fin,
      withDensity_apply _ (hψ hS), ← lintegral_indicator (hψ hS),
      ← volume_preserving_euclideanFinTwoEquivProd.symm.lintegral_comp_emb
        euclideanFinTwoEquivProd.symm.measurableEmbedding]
    rfl
  rw [hlhs, ← lintegral_comp_polarCoord_symm f]
  have hf_polar_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • f (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hf_meas.comp continuous_polarCoord_symm.measurable)
  have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [polarCoord_target, hvol_prod, ← Measure.prod_restrict,
    lintegral_prod _ hf_polar_meas.aemeasurable]
  have hinner_meas : Measurable (fun r : ℝ ↦
      ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle) :=
    (measurable_const.indicator hS).lintegral_prod_right'
  have hpoint : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) →
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • f (polarCoord.symm (r, θ))) =
        TauCeti.Probability.chiPDF 2 1 r *
          ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hθ_congr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r • f (polarCoord.symm (r, θ)) =
          (ENNReal.ofReal (2 * Real.pi)⁻¹ * TauCeti.Probability.chiPDF 2 1 r) *
            S.indicator 1 (r, (θ : AddCircle (2 * Real.pi))) := by
      intro θ hθ
      have hmem_tgt : ((r, θ) : ℝ × ℝ) ∈ polarCoord.target := by
        rw [polarCoord_target]
        exact ⟨hr, hθ⟩
      have hpr := polarCoord.right_inv hmem_tgt
      have h1 : ‖euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ))‖ = r := by
        rw [norm_euclideanFinTwoEquivProd_symm]; exact congrArg Prod.fst hpr
      have h2 : phaseAngle (euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ))) = θ := by
        have harg : phaseAngle (euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ))) =
            (polarCoord (polarCoord.symm (r, θ))).2 := by
          simp only [phaseAngle_apply, euclideanFinTwoEquivProd_symm_apply, polarCoord_apply]
          rfl
        rw [harg, hpr]
      have hψ_eq : ψ (euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ))) =
          (r, (θ : AddCircle (2 * Real.pi))) :=
        Prod.ext h1 (congrArg (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) h2)
      have hdens : ENNReal.ofReal r *
          ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-r ^ 2 / 2)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ * TauCeti.Probability.chiPDF 2 1 r := by
        rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one,
          TauCeti.Probability.chiPDF_eq_ofReal, rayleighOne_chiPDFReal_of_pos hr_pos,
          ← ENNReal.ofReal_mul hr_pos.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
        congr 1; ring
      dsimp only [f]
      by_cases hmem : (r, (θ : AddCircle (2 * Real.pi))) ∈ S
      · have hmem' : euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ)) ∈ ψ ⁻¹' S := by
          simpa only [Set.mem_preimage, hψ_eq] using hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
          smul_eq_mul, h1, hdens]
      · have hmem' : euclideanFinTwoEquivProd.symm (polarCoord.symm (r, θ)) ∉ ψ ⁻¹' S := by
          simpa only [Set.mem_preimage, hψ_eq] using hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, smul_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hθ_congr,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hslice_meas : Measurable
        (fun θ : ℝ ↦ S.indicator (1 : ℝ × AddCircle (2 * Real.pi) → ℝ≥0∞)
          (r, (θ : AddCircle (2 * Real.pi)))) :=
      (measurable_const.indicator hS).comp
        (measurable_const.prodMk (AddCircle.continuous_mk' (2 * Real.pi)).measurable)
    rw [lintegral_const_mul _ hslice_meas]
    have hpre : ∫⁻ θ in Ioc (-Real.pi) Real.pi,
        S.indicator 1 (r, (θ : AddCircle (2 * Real.pi))) =
        ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) := by
      have hIoc : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        congr 1; ring
      rw [hIoc]
      exact AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) (fun φ ↦ S.indicator 1 (r, φ))
    rw [hpre, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
    set I := ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle
    have hinv_cancel : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
    calc (ENNReal.ofReal (2 * Real.pi)⁻¹ * TauCeti.Probability.chiPDF 2 1 r) *
          (ENNReal.ofReal (2 * Real.pi) * I)
        = (ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)) *
            (TauCeti.Probability.chiPDF 2 1 r * I) := by ring
      _ = TauCeti.Probability.chiPDF 2 1 r * I := by rw [hinv_cancel, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint, ← lintegral_indicator measurableSet_Ioi]
  have hall : (fun r : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ TauCeti.Probability.chiPDF 2 1 r *
      ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle) r) =
      fun r : ℝ ↦ TauCeti.Probability.chiPDF 2 1 r *
        ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle := by
    funext r
    by_cases hr : 0 < r
    · exact Set.indicator_of_mem hr _
    · rw [Set.indicator_of_notMem hr,
        TauCeti.Probability.chiPDF_of_nonpos (le_of_not_gt hr), zero_mul]
  rw [hall]
  have hmul_eq : (fun r : ℝ ↦ TauCeti.Probability.chiPDF 2 1 r *
      ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle) =
      TauCeti.Probability.chiPDF 2 1 * fun r : ℝ ↦
        ∫⁻ φ : AddCircle (2 * Real.pi), S.indicator 1 (r, φ) ∂AddCircle.haarAddCircle := rfl
  rw [hmul_eq, ← lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_chiPDF 2 1) hinner_meas,
    ← rayleighOneMeasure_eq_withDensity,
    ← lintegral_prod (fun q : ℝ × AddCircle (2 * Real.pi) ↦ S.indicator 1 q)
      (measurable_const.indicator hS).aemeasurable,
    lintegral_indicator_one hS]

/-- Marginal uniform law of the planar standard Gaussian phase angle on `AddCircle (2 * π)`. -/
theorem stdGaussian_map_phaseAngle :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ (phaseAngle x : AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle := by
  have hψ : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi)))) :=
    measurable_norm.prodMk ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
      measurable_phaseAngle)
  have hsnd : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x ↦ (phaseAngle x : AddCircle (2 * Real.pi))) =
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi))))).map Prod.snd := by
    rw [Measure.map_map measurable_snd hψ]; rfl
  rw [hsnd, stdGaussian_map_norm_phaseAngle, Measure.map_snd_prod, measure_univ, one_smul]

/-- Random-variable form of planar Gaussian polar decomposition: if $X \sim \mathcal{N}(0, I_2)$,
then $\|X\| \sim \mathrm{Rayleigh}(1)$, $\mathrm{phaseAngle}(X) \bmod 2\pi \sim
\mathrm{Uniform}(\mathbb{R} / 2\pi\mathbb{Z})$, and $\|X\|$ and
$\mathrm{phaseAngle}(X) \bmod 2\pi$ are independent. -/
theorem hasLaw_and_indepFun_norm_phaseAngle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin 2))) P) :
    HasLaw (fun ω ↦ ‖X ω‖) rayleighOneMeasure P ∧
      HasLaw (fun ω ↦ (phaseAngle (X ω) : AddCircle (2 * Real.pi))) AddCircle.haarAddCircle P ∧
      (fun ω ↦ ‖X ω‖) ⟂ᵢ[P] (fun ω ↦ (phaseAngle (X ω) : AddCircle (2 * Real.pi))) := by
  have := hX.isProbabilityMeasure
  have hφ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (phaseAngle x : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp measurable_phaseAngle
  have hψ : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi)))) := measurable_norm.prodMk hφ_meas
  have hR := hasLaw_norm_rayleighOneMeasure hX
  have hΘ : HasLaw (fun ω ↦ (phaseAngle (X ω) : AddCircle (2 * Real.pi)))
      AddCircle.haarAddCircle P :=
    (HasLaw.mk hφ_meas.aemeasurable stdGaussian_map_phaseAngle).fun_comp hX
  have hjoint : HasLaw (fun ω ↦ (‖X ω‖, (phaseAngle (X ω) : AddCircle (2 * Real.pi))))
      (rayleighOneMeasure.prod AddCircle.haarAddCircle) P :=
    (HasLaw.mk hψ.aemeasurable stdGaussian_map_norm_phaseAngle).fun_comp hX
  exact ⟨hR, hΘ, (indepFun_iff_hasLaw_prodMk_prod hR hΘ).mpr hjoint⟩

/-- Joint swap-symmetry (reversibility) of the angular random-walk proposal on
`AddCircle (2 * π)` for every step size $h \in \mathbb{R}$. -/
theorem angularProposal_joint_swap_symm (h : ℝ) :
    ((AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map
        (fun p : AddCircle (2 * Real.pi) × ℝ ↦
          (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi))))).map Prod.swap =
      (AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map
        (fun p : AddCircle (2 * Real.pi) × ℝ ↦
          (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi)))) := by
  let μθ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let γ : Measure ℝ := gaussianReal 0 1
  let T : AddCircle (2 * Real.pi) × ℝ → AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi)))
  let U : AddCircle (2 * Real.pi) × ℝ → AddCircle (2 * Real.pi) × ℝ :=
    fun p ↦ (p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi)), -p.2)
  have hcoe_meas : Measurable (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hT_meas : Measurable T :=
    measurable_fst.prodMk
      (measurable_fst.add (hcoe_meas.comp (measurable_const.mul measurable_snd)))
  have hU_meas : Measurable U :=
    (measurable_fst.add (hcoe_meas.comp (measurable_const.mul measurable_snd))).prodMk
      (measurable_neg.comp measurable_snd)
  have hγ_neg : γ.map Neg.neg = γ := by
    have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
    have hneg_eq : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := by ext x; ring
    simpa only [hneg_eq, mul_zero, neg_sq, one_pow, NNReal.mk_one, one_mul] using hm
  have hU_pres : (μθ.prod γ).map U = μθ.prod γ := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hU_meas (hA.prod hB), Measure.prod_apply_symm (hU_meas (hA.prod hB))]
    have hsec : ∀ ω : ℝ, μθ ((fun φ : AddCircle (2 * Real.pi) ↦ (φ, ω)) ⁻¹' (U ⁻¹' (A ×ˢ B))) =
        (Neg.neg ⁻¹' B).indicator (fun _ ↦ μθ A) ω := fun ω ↦ by
      by_cases hω : -ω ∈ B
      · have hmem : ω ∈ Neg.neg ⁻¹' B := hω
        have hset : (fun φ : AddCircle (2 * Real.pi) ↦ (φ, ω)) ⁻¹' (U ⁻¹' (A ×ˢ B)) =
            (fun φ : AddCircle (2 * Real.pi) ↦
              φ + (↑(h * ω) : AddCircle (2 * Real.pi))) ⁻¹' A := by
          ext φ; simp [U, hω]
        rw [Set.indicator_of_mem hmem, hset, ← Measure.map_apply (measurable_add_const _) hA,
          map_add_right_eq_self μθ _]
      · have hmem : ω ∉ Neg.neg ⁻¹' B := hω
        have hset : (fun φ : AddCircle (2 * Real.pi) ↦ (φ, ω)) ⁻¹' (U ⁻¹' (A ×ˢ B)) = ∅ := by
          ext φ; simp [U, hω]
        rw [Set.indicator_of_notMem hmem, hset, measure_empty]
    change (∫⁻ ω : ℝ, μθ ((fun φ : AddCircle (2 * Real.pi) ↦ (φ, ω)) ⁻¹'
        (U ⁻¹' (A ×ˢ B))) ∂γ) = μθ A * γ B
    simp_rw [hsec]
    rw [lintegral_indicator (measurable_neg hB), setLIntegral_const,
      ← Measure.map_apply measurable_neg hB, hγ_neg]
  have hcomp : (Prod.swap ∘ T) ∘ U = T := by
    funext ⟨φ, ω⟩
    exact Prod.ext (by simp [T, U]) rfl
  calc ((μθ.prod γ).map T).map Prod.swap
      = (μθ.prod γ).map (Prod.swap ∘ T) := Measure.map_map measurable_swap hT_meas
    _ = ((μθ.prod γ).map U).map (Prod.swap ∘ T) := by rw [hU_pres]
    _ = (μθ.prod γ).map T := by rw [Measure.map_map (measurable_swap.comp hT_meas) hU_meas, hcomp]

/-- Preservation of `AddCircle.haarAddCircle` under the angular random-walk proposal for every
$h \in \mathbb{R}$. -/
theorem angularProposal_map_eq_haarAddCircle (h : ℝ) :
    (AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map
        (fun p : AddCircle (2 * Real.pi) × ℝ ↦
          p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle := by
  have hT_meas : Measurable (fun p : AddCircle (2 * Real.pi) × ℝ ↦
      (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi)))) :=
    measurable_fst.prodMk (measurable_fst.add
      ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
        (measurable_const.mul measurable_snd)))
  have hsnd : (AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map
      (fun p : AddCircle (2 * Real.pi) × ℝ ↦ p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi))) =
      ((AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map
        (fun p : AddCircle (2 * Real.pi) × ℝ ↦
          (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi))))).map Prod.snd := by
    rw [Measure.map_map measurable_snd hT_meas]; rfl
  rw [hsnd, ← angularProposal_joint_swap_symm h, Measure.map_map measurable_snd measurable_swap]
  have hfst : (Prod.snd ∘ Prod.swap :
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) = Prod.fst := rfl
  rw [hfst, Measure.map_map measurable_fst hT_meas]
  change (AddCircle.haarAddCircle.prod (gaussianReal 0 1)).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-! ### Part 3: Two-phase Cartesian proposal and $2n$-dimensional kernel reversibility -/

/-- Two-phase radial-angular Cartesian proposal step on $\mathbb{R}^2$: given step sizes $h, k$,
current pair $x = (\tau, v) \in \mathbb{R}^2$, planar Gaussian draw $w \in \mathbb{R}^2$, and
scalar Gaussian draw $\omega \in \mathbb{R}$, updates $r' = \mathrm{radialProposal}(k, \|x\|, w)$
and $\varphi' = \mathrm{angularProposal}(h, \mathrm{phaseAngle}(x), \omega)$ and returns
$(r' \cos \varphi', r' \sin \varphi')$. -/
def twoPhaseProposalStep (h k : ℝ) (x w : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let rNext := radialProposal k ‖x‖ w
  let φNext := angularProposal h (phaseAngle x) ω
  WithLp.toLp 2 ![rNext * Real.cos φNext, rNext * Real.sin φNext]

/-- Definitional unfolding of `twoPhaseProposalStep`. -/
theorem twoPhaseProposalStep_def (h k : ℝ) :
    twoPhaseProposalStep h k = fun x w ω ↦
      let rNext := radialProposal k ‖x‖ w
      let φNext := angularProposal h (phaseAngle x) ω
      WithLp.toLp 2 ![rNext * Real.cos φNext, rNext * Real.sin φNext] := by rfl

@[simp, grind =]
theorem twoPhaseProposalStep_apply (h k : ℝ) (x w : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    twoPhaseProposalStep h k x w ω =
      WithLp.toLp 2
        ![radialProposal k ‖x‖ w * Real.cos (angularProposal h (phaseAngle x) ω),
          radialProposal k ‖x‖ w * Real.sin (angularProposal h (phaseAngle x) ω)] := by rfl

private def fromPolarCircle (q : ℝ × AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q.1 * Real.Angle.cos q.2, q.1 * Real.Angle.sin q.2]

private lemma continuous_fromPolarCircle : Continuous fromPolarCircle := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst.mul (Real.Angle.continuous_cos.comp continuous_snd)
  · exact continuous_fst.mul (Real.Angle.continuous_sin.comp continuous_snd)

private lemma measurable_fromPolarCircle : Measurable fromPolarCircle :=
  continuous_fromPolarCircle.measurable

private lemma fromPolarCircle_coe (r φ : ℝ) :
    fromPolarCircle (r, (φ : AddCircle (2 * Real.pi))) =
      WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ] := rfl

private lemma fromPolarCircle_polar (x : EuclideanSpace ℝ (Fin 2)) :
    fromPolarCircle (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi))) = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz_norm : ‖z‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x), Complex.sq_norm, Complex.normSq_mk,
      norm_sq_fin_two x]
    ring
  rw [fromPolarCircle_coe, ← hz_norm]
  ext i; fin_cases i
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z

private lemma twoPhaseProposalStep_eq_fromPolarCircle (h k : ℝ)
    (x w : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    twoPhaseProposalStep h k x w ω =
      fromPolarCircle (radialProposal k ‖x‖ w,
        (phaseAngle x : AddCircle (2 * Real.pi)) + (↑(h * ω) : AddCircle (2 * Real.pi))) := by
  rw [← AddCircle.coe_add, fromPolarCircle_coe, twoPhaseProposalStep_apply, angularProposal_apply]

/-- Joint measurability of `twoPhaseProposalStep`. -/
@[fun_prop]
theorem measurable_twoPhaseProposalStep (h k : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      twoPhaseProposalStep h k p.1 p.2.1 p.2.2) := by
  simp_rw [twoPhaseProposalStep_eq_fromPolarCircle]
  refine measurable_fromPolarCircle.comp (Measurable.prodMk ?_ ?_)
  · exact (measurable_radialProposal k).comp
      ((measurable_norm.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · exact ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
      (measurable_phaseAngle.comp measurable_fst)).add
      ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
        (measurable_const.mul (measurable_snd.comp measurable_snd)))

/-- Planar Markov proposal kernel for the modified two-phase radial-angular pCN update, pushing
`(stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)` forward via
`twoPhaseProposalStep h k x`. -/
def twoPhaseProposalKernel2D (h k : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  Kernel.map
    (Kernel.id ×ₖ
      Kernel.const (EuclideanSpace ℝ (Fin 2))
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)))
    (fun p ↦ twoPhaseProposalStep h k p.1 p.2.1 p.2.2)

/-- Definitional unfolding of `twoPhaseProposalKernel2D`. -/
theorem twoPhaseProposalKernel2D_def (h k : ℝ) :
    twoPhaseProposalKernel2D h k =
      Kernel.map
        (Kernel.id ×ₖ
          Kernel.const (EuclideanSpace ℝ (Fin 2))
            ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)))
        (fun p ↦ twoPhaseProposalStep h k p.1 p.2.1 p.2.2) := by rfl

@[simp, grind =]
theorem twoPhaseProposalKernel2D_apply (h k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoPhaseProposalKernel2D h k x =
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)).map
        (fun q ↦ twoPhaseProposalStep h k x q.1 q.2) := by
  have hm := measurable_twoPhaseProposalStep h k
  rw [twoPhaseProposalKernel2D_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  congr 1

instance instIsMarkovKernelTwoPhaseProposalKernel2D (h k : ℝ) :
    IsMarkovKernel (twoPhaseProposalKernel2D h k) :=
  Kernel.IsMarkovKernel.map _ (measurable_twoPhaseProposalStep h k)

/-- `twoPhaseProposalKernel2D h k` is a Markov kernel for all $h, k \in \mathbb{R}$. -/
theorem isMarkovKernel_twoPhaseProposalKernel2D (h k : ℝ) :
    IsMarkovKernel (twoPhaseProposalKernel2D h k) := inferInstance

private def swapInnerFour {α β γ δ : Type*} (p : (α × β) × (γ × δ)) : (α × γ) × (β × δ) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

private lemma measurable_swapInnerFour {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (swapInnerFour : (α × β) × (γ × δ) → (α × γ) × (β × δ)) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma map_swapInnerFour_prod_prod {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (ν₁ : Measure γ) (ν₂ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map swapInnerFour =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
  have hsm : Measurable (swapInnerFour : (α × β) × (γ × δ) → (α × γ) × (β × δ)) :=
    measurable_swapInnerFour
  rw [Measure.map_apply hsm (hU.prod hV), ← lintegral_indicator_one (hsm (hU.prod hV))]
  have hind : (swapInnerFour ⁻¹' (U ×ˢ V)).indicator (1 : (α × β) × (γ × δ) → ℝ≥0∞) =
      fun p ↦ U.indicator 1 (p.1.1, p.2.1) * V.indicator 1 (p.1.2, p.2.2) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    by_cases h1 : (a, c) ∈ U <;> by_cases h2 : (b, d) ∈ V <;> simp [swapInnerFour, h1, h2]
  have hU1 : Measurable (U.indicator (1 : α × γ → ℝ≥0∞)) := measurable_const.indicator hU
  have hV1 : Measurable (V.indicator (1 : β × δ → ℝ≥0∞)) := measurable_const.indicator hV
  have hf1 : Measurable (fun p : (α × β) × (γ × δ) ↦
      U.indicator (1 : α × γ → ℝ≥0∞) (p.1.1, p.2.1)) :=
    hU1.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hf2 : Measurable (fun p : (α × β) × (γ × δ) ↦
      V.indicator (1 : β × δ → ℝ≥0∞) (p.1.2, p.2.2)) :=
    hV1.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hf_meas : Measurable (fun p : (α × β) × (γ × δ) ↦
      U.indicator (1 : α × γ → ℝ≥0∞) (p.1.1, p.2.1) *
        V.indicator (1 : β × δ → ℝ≥0∞) (p.1.2, p.2.2)) :=
    hf1.fun_mul hf2
  rw [hind, lintegral_prod _ hf_meas.aemeasurable]
  have hinner : ∀ ab : α × β,
      (∫⁻ cd : γ × δ, U.indicator 1 (ab.1, cd.1) * V.indicator 1 (ab.2, cd.2) ∂(ν₁.prod ν₂)) =
        (∫⁻ c : γ, U.indicator 1 (ab.1, c) ∂ν₁) *
          (∫⁻ d : δ, V.indicator 1 (ab.2, d) ∂ν₂) := fun ⟨a, b⟩ ↦ by
    have hm1 : Measurable (fun c : γ ↦ U.indicator (1 : α × γ → ℝ≥0∞) (a, c)) :=
      hU1.comp measurable_prodMk_left
    have hm2 : Measurable (fun d : δ ↦ V.indicator (1 : β × δ → ℝ≥0∞) (b, d)) :=
      hV1.comp measurable_prodMk_left
    have hprod_m : Measurable (fun cd : γ × δ ↦
        U.indicator (1 : α × γ → ℝ≥0∞) (a, cd.1) *
          V.indicator (1 : β × δ → ℝ≥0∞) (b, cd.2)) :=
      (hm1.comp measurable_fst).fun_mul (hm2.comp measurable_snd)
    rw [lintegral_prod _ hprod_m.aemeasurable]
    simp_rw [lintegral_const_mul _ hm2, lintegral_mul_const _ hm1]
  simp_rw [hinner]
  have hg1 : Measurable (fun a : α ↦ ∫⁻ c : γ, U.indicator 1 (a, c) ∂ν₁) :=
    hU1.lintegral_prod_right'
  have hg2 : Measurable (fun b : β ↦ ∫⁻ d : δ, V.indicator 1 (b, d) ∂ν₂) :=
    hV1.lintegral_prod_right'
  have hg_m : Measurable (fun ab : α × β ↦
      (∫⁻ c : γ, U.indicator 1 (ab.1, c) ∂ν₁) * (∫⁻ d : δ, V.indicator 1 (ab.2, d) ∂ν₂)) :=
    (hg1.comp measurable_fst).fun_mul (hg2.comp measurable_snd)
  rw [lintegral_prod _ hg_m.aemeasurable]
  simp_rw [lintegral_const_mul _ hg2, lintegral_mul_const _ hg1,
    ← lintegral_prod _ hU1.aemeasurable, ← lintegral_prod _ hV1.aemeasurable,
    lintegral_indicator_one hU, lintegral_indicator_one hV]

/-- Exact detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of `twoPhaseProposalKernel2D`
with respect to the planar standard Gaussian $\mathcal{N}(0, I_2)$ for all $k \in [0, 1]$ and
$h \in \mathbb{R}$. -/
theorem isReversible_twoPhaseProposalKernel2D {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    (twoPhaseProposalKernel2D h k).IsReversible (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let G₂ : Measure E₂ := stdGaussian E₂
  let γ : Measure ℝ := gaussianReal 0 1
  let R : Measure ℝ := rayleighOneMeasure
  let H : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let ψ : E₂ → ℝ × AddCircle (2 * Real.pi) :=
    fun x ↦ (‖x‖, (phaseAngle x : AddCircle (2 * Real.pi)))
  have hψ : Measurable ψ :=
    measurable_norm.prodMk ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
      measurable_phaseAngle)
  let F_rad : ℝ × E₂ → ℝ × ℝ := fun p ↦ (p.1, radialProposal k p.1 p.2)
  let F_ang : AddCircle (2 * Real.pi) × ℝ → AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1, p.1 + (↑(h * p.2) : AddCircle (2 * Real.pi)))
  have hFrad : Measurable F_rad := measurable_fst.prodMk (measurable_radialProposal k)
  have hFang : Measurable F_ang :=
    measurable_fst.prodMk (measurable_fst.add
      ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
        (measurable_const.mul measurable_snd)))
  let M_rad : Measure (ℝ × ℝ) := (R.prod G₂).map F_rad
  let M_ang : Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := (H.prod γ).map F_ang
  let recon : (ℝ × ℝ) × (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) → E₂ × E₂ :=
    fun q ↦ (fromPolarCircle (q.1.1, q.2.1), fromPolarCircle (q.1.2, q.2.2))
  have hrecon : Measurable recon :=
    (measurable_fromPolarCircle.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fromPolarCircle.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hcomp_eq : G₂ ⊗ₘ twoPhaseProposalKernel2D h k = (M_rad.prod M_ang).map recon := by
    rw [twoPhaseProposalKernel2D_def, compProd_map_id_const' G₂ (G₂.prod γ)
      (measurable_twoPhaseProposalStep h k)]
    have hstep1 : (R.prod G₂).prod (H.prod γ) =
        ((G₂.prod (G₂.prod γ)).map (Prod.map ψ id)).map swapInnerFour := by
      rw [← map_swapInnerFour_prod_prod R H G₂ γ,
        ← Measure.map_prod_map G₂ (G₂.prod γ) hψ measurable_id,
        stdGaussian_map_norm_phaseAngle, Measure.map_id]
    have hMprod : M_rad.prod M_ang =
        (((R.prod G₂).prod (H.prod γ)).map (Prod.map F_rad F_ang)) :=
      Measure.map_prod_map (R.prod G₂) (H.prod γ) hFrad hFang
    rw [hMprod, hstep1,
      Measure.map_map hrecon (hFrad.prodMap hFang),
      Measure.map_map (hrecon.comp (hFrad.prodMap hFang)) measurable_swapInnerFour,
      Measure.map_map ((hrecon.comp (hFrad.prodMap hFang)).comp measurable_swapInnerFour)
        (hψ.prodMap measurable_id)]
    congr 1
    funext ⟨x, ⟨w, ω⟩⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, swapInnerFour, ψ, F_rad, F_ang, recon]
    exact Prod.ext (fromPolarCircle_polar x).symm
      (twoPhaseProposalStep_eq_fromPolarCircle h k x w ω)
  refine isReversible_of_map_swap_compProd ?_
  rw [hcomp_eq, Measure.map_map measurable_swap hrecon]
  have hcomm : Prod.swap ∘ recon = recon ∘ Prod.map Prod.swap Prod.swap := by
    ext ⟨⟨r₁, r₂⟩, ⟨φ₁, φ₂⟩⟩ <;> rfl
  rw [hcomm, ← Measure.map_map hrecon (measurable_swap.prodMap measurable_swap),
    ← Measure.map_prod_map M_rad M_ang measurable_swap measurable_swap,
    show M_rad.map Prod.swap = M_rad from radialProposal_joint_swap_symm hk,
    show M_ang.map Prod.swap = M_ang from angularProposal_joint_swap_symm h]

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the planar standard Gaussian under
`twoPhaseProposalKernel2D` for all $k \in [0, 1]$ and $h \in \mathbb{R}$. -/
theorem invariant_twoPhaseProposalKernel2D {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    (twoPhaseProposalKernel2D h k).Invariant (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  (isReversible_twoPhaseProposalKernel2D hk h).invariant

/-- Random-variable form of planar two-phase Gaussian preservation: if $X \sim \mathcal{N}(0, I_2)$
is independent of $(W, \Omega_{\mathrm{ang}}) \sim \mathcal{N}(0, I_2) \otimes \mathcal{N}(0, 1)$
and $k \in [0, 1]$, then `twoPhaseProposalStep h k X W Ω_ang` has law $\mathcal{N}(0, I_2)$. -/
theorem hasLaw_twoPhaseProposalStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ)
    {X W : Ω → EuclideanSpace ℝ (Fin 2)} {ξ : Ω → ℝ}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin 2))) P)
    (hWξ : HasLaw (fun ω ↦ (W ω, ξ ω))
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)) P)
    (hind : X ⟂ᵢ[P] (fun ω ↦ (W ω, ξ ω))) :
    HasLaw (fun ω ↦ twoPhaseProposalStep h k (X ω) (W ω) (ξ ω))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) P := by
  have := hX.isProbabilityMeasure
  let G₂ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let ν₂ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := G₂.prod (gaussianReal 0 1)
  have hpair : HasLaw (fun ω ↦ (X ω, (W ω, ξ ω))) (G₂.prod ν₂) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hWξ).mp hind
  let stepFun : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × ℝ) →
      EuclideanSpace ℝ (Fin 2) := fun p ↦ twoPhaseProposalStep h k p.1 p.2.1 p.2.2
  have hm_step : Measurable stepFun := measurable_twoPhaseProposalStep h k
  have hbind : (G₂.prod ν₂).map stepFun = G₂ := by
    rw [← bind_eq_map_of_compProd' G₂ ν₂ hm_step]
    exact (invariant_twoPhaseProposalKernel2D hk h).def
  have hstep : HasLaw stepFun G₂ (G₂.prod ν₂) := ⟨hm_step.aemeasurable, hbind⟩
  exact hstep.comp (X := fun ω ↦ (X ω, (W ω, ξ ω))) hpair

/-! ### Coordinatewise lift to $n$ blocks on $\mathbb{R}^n \times \mathbb{R}^n$ -/

/-- Extracts the $n$ planar coordinate pairs $(\tau_j, v_j) \in \mathbb{R}^2$ from a block state
$(v, \tau) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
def toCoordPairs (n : ℕ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (j : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s.2 j, s.1 j]

/-- Reassembles a block state $(v, \tau) \in \mathbb{R}^n \times \mathbb{R}^n$ from $n$ planar
coordinate pairs $u_j = (\tau_j, v_j) \in \mathbb{R}^2$. -/
def fromCoordPairs (n : ℕ)
    (u : Fin n → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun j ↦ u j 1), WithLp.toLp 2 (fun j ↦ u j 0))

@[simp, grind =]
theorem fromCoordPairs_toCoordPairs (n : ℕ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fromCoordPairs n (toCoordPairs n s) = s := by
  ext j <;> rfl

@[simp, grind =]
theorem toCoordPairs_fromCoordPairs (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin 2)) :
    toCoordPairs n (fromCoordPairs n u) = u := by
  ext j i; fin_cases i <;> rfl

@[fun_prop]
theorem measurable_toCoordPairs (n : ℕ) : Measurable (toCoordPairs n) := by
  refine measurable_pi_iff.mpr fun j ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst

@[fun_prop]
theorem measurable_fromCoordPairs (n : ℕ) : Measurable (fromCoordPairs n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp
        (measurable_pi_apply j))).prodMk
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
          (measurable_pi_apply j)))

/-- Coordinatewise $n$-block two-phase proposal map on $\mathbb{R}^n \times \mathbb{R}^n$, applying
`twoPhaseProposalStep h k` independently to each pair $(\tau_j, v_j)$ for $j \in \mathrm{Fin}\,n$.
-/
def twoPhaseBlockStep (n : ℕ) (h k : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  fromCoordPairs n (fun j ↦ twoPhaseProposalStep h k (toCoordPairs n s j) (z j).1 (z j).2)

/-- Definitional unfolding of `twoPhaseBlockStep`. -/
theorem twoPhaseBlockStep_def (n : ℕ) (h k : ℝ) :
    twoPhaseBlockStep n h k = fun s z ↦
      fromCoordPairs n (fun j ↦ twoPhaseProposalStep h k (toCoordPairs n s j) (z j).1 (z j).2) := by
  rfl

@[fun_prop]
theorem measurable_twoPhaseBlockStep (n : ℕ) (h k : ℝ) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ) ↦ twoPhaseBlockStep n h k p.1 p.2) := by
  let stepFun : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × ℝ) →
      EuclideanSpace ℝ (Fin 2) := fun q ↦ twoPhaseProposalStep h k q.1 q.2.1 q.2.2
  have hm_step : Measurable stepFun := measurable_twoPhaseProposalStep h k
  have hm_coords : Measurable (fun (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ)) (j : Fin n) ↦
      stepFun (toCoordPairs n p.1 j, p.2 j)) :=
    measurable_pi_iff.mpr fun j ↦
      hm_step.comp (Measurable.prodMk
        ((measurable_pi_apply j).comp ((measurable_toCoordPairs n).comp measurable_fst))
        ((measurable_pi_apply j).comp measurable_snd))
  exact (measurable_fromCoordPairs n).comp hm_coords

/-- Coordinatewise $2n$-dimensional Markov proposal kernel on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, evolving each $(\tau_j, v_j)$ pair
independently via `twoPhaseProposalKernel2D h k`. -/
def twoPhaseProposalKernel (n : ℕ) (h k : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  Kernel.map
    (Kernel.id ×ₖ
      Kernel.const (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (Measure.pi fun _ : Fin n ↦
          (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)))
    (fun p ↦ twoPhaseBlockStep n h k p.1 p.2)

/-- Definitional unfolding of `twoPhaseProposalKernel`. -/
theorem twoPhaseProposalKernel_def (n : ℕ) (h k : ℝ) :
    twoPhaseProposalKernel n h k =
      Kernel.map
        (Kernel.id ×ₖ
          Kernel.const (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
            (Measure.pi fun _ : Fin n ↦
              (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)))
        (fun p ↦ twoPhaseBlockStep n h k p.1 p.2) := by rfl

@[simp, grind =]
theorem twoPhaseProposalKernel_apply (n : ℕ) (h k : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    twoPhaseProposalKernel n h k s =
      (Measure.pi fun _ : Fin n ↦
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)).map
        (twoPhaseBlockStep n h k s) := by
  have hm := measurable_twoPhaseBlockStep n h k
  rw [twoPhaseProposalKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- Factorization of `twoPhaseProposalKernel n h k s` as the pushforward of the independent product
of planar transitions `twoPhaseProposalKernel2D h k (toCoordPairs n s j)` along `fromCoordPairs n`.
-/
theorem twoPhaseProposalKernel_eq_map_pi (n : ℕ) (h k : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    twoPhaseProposalKernel n h k s =
      (Measure.pi fun j : Fin n ↦ twoPhaseProposalKernel2D h k (toCoordPairs n s j)).map
        (fromCoordPairs n) := by
  rw [twoPhaseProposalKernel_apply]
  let stepFun : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × ℝ) →
      EuclideanSpace ℝ (Fin 2) := fun q ↦ twoPhaseProposalStep h k q.1 q.2.1 q.2.2
  have hm_step : Measurable stepFun := measurable_twoPhaseProposalStep h k
  have hstep_j : ∀ j : Fin n, Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      stepFun (toCoordPairs n s j, q)) := fun j ↦
    hm_step.comp measurable_prodMk_left
  have hpi_meas : Measurable (fun (z : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ) (j : Fin n) ↦
      stepFun (toCoordPairs n s j, z j)) :=
    measurable_pi_iff.mpr fun j ↦ (hstep_j j).comp (measurable_pi_apply j)
  have hcomp : twoPhaseBlockStep n h k s =
      fromCoordPairs n ∘ fun z j ↦ stepFun (toCoordPairs n s j, z j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_fromCoordPairs n) hpi_meas,
    Measure.pi_map_pi fun j ↦ (hstep_j j).aemeasurable]
  refine congrArg (fun μ ↦ Measure.map (fromCoordPairs n) (Measure.pi μ)) (funext fun j ↦ ?_)
  exact (twoPhaseProposalKernel2D_apply h k (toCoordPairs n s j)).symm

instance instIsMarkovKernelTwoPhaseProposalKernel (n : ℕ) (h k : ℝ) :
    IsMarkovKernel (twoPhaseProposalKernel n h k) :=
  Kernel.IsMarkovKernel.map _ (measurable_twoPhaseBlockStep n h k)

/-- `twoPhaseProposalKernel n h k` is a Markov kernel for all $n \in \mathbb{N}$ and $h, k \in
\mathbb{R}$. -/
theorem isMarkovKernel_twoPhaseProposalKernel (n : ℕ) (h k : ℝ) :
    IsMarkovKernel (twoPhaseProposalKernel n h k) := inferInstance

private lemma map_fromCoordPairs_pi_stdGaussian (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fromCoordPairs n) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let pairSwapToLp : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.2, q.1]
  have htoLp2 : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
  have htoLp_n : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
  have hpair_meas : Measurable pairSwapToLp :=
    htoLp2.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_snd
      · exact measurable_fst)
  have hG₂_eq : (γ.prod γ).map pairSwapToLp = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    have hcomp : pairSwapToLp =
        WithLp.toLp 2 ∘ (MeasurableEquiv.finTwoArrow.symm ∘ Prod.swap) := by
      ext ⟨a, b⟩ i; fin_cases i <;> rfl
    rw [hcomp, ← Measure.map_map htoLp2
        (MeasurableEquiv.finTwoArrow.symm.measurable.comp measurable_swap),
      ← Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable measurable_swap,
      Measure.prod_swap, (measurePreserving_finTwoArrow γ).symm.map_eq, map_pi_eq_stdGaussian]
  have hpi_G₂ : Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      (Measure.pi fun _ : Fin n ↦ γ.prod γ).map (fun p j ↦ pairSwapToLp (p j)) := by
    rw [Measure.pi_map_pi fun _ ↦ hpair_meas.aemeasurable]
    simp_rw [hG₂_eq]
  have hpi_meas : Measurable (fun (p : Fin n → ℝ × ℝ) (j : Fin n) ↦ pairSwapToLp (p j)) :=
    measurable_pi_iff.mpr fun j ↦ hpair_meas.comp (measurable_pi_apply j)
  rw [hpi_G₂, Measure.map_map (measurable_fromCoordPairs n) hpi_meas]
  have hfactor : fromCoordPairs n ∘ (fun (p : Fin n → ℝ × ℝ) (j : Fin n) ↦ pairSwapToLp (p j)) =
      Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
        MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) := by
    ext p j <;> rfl
  have hprod_map : ((Measure.pi fun _ : Fin n ↦ γ).prod (Measure.pi fun _ : Fin n ↦ γ)).map
      (Prod.map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← Measure.map_prod_map (Measure.pi fun _ : Fin n ↦ γ) (Measure.pi fun _ : Fin n ↦ γ)
      htoLp_n htoLp_n, map_pi_eq_stdGaussian]
  rw [hfactor,
    ← Measure.map_map (htoLp_n.prodMap htoLp_n)
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable,
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ ↦ γ) (fun _ ↦ γ)).map_eq,
    hprod_map]

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of `twoPhaseProposalKernel n h k`
with respect to the $2n$-dimensional standard Gaussian product
`(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))` for all
$k \in [0, 1]$ and $h \in \mathbb{R}$. -/
theorem isReversible_twoPhaseProposalKernel (n : ℕ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    (twoPhaseProposalKernel n h k).IsReversible
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let E_n := EuclideanSpace ℝ (Fin n)
  let G₂ : Measure E₂ := stdGaussian E₂
  let ν₂ : Measure (E₂ × ℝ) := G₂.prod (gaussianReal 0 1)
  let μ_n : Measure (E_n × E_n) := (stdGaussian E_n).prod (stdGaussian E_n)
  let ν_n : Measure (Fin n → E₂ × ℝ) := Measure.pi fun _ : Fin n ↦ ν₂
  let stepPair : E₂ × (E₂ × ℝ) → E₂ × E₂ :=
    fun a ↦ (a.1, twoPhaseProposalStep h k a.1 a.2.1 a.2.2)
  have hstep_meas : Measurable stepPair :=
    measurable_fst.prodMk (measurable_twoPhaseProposalStep h k)
  have h2d_swap : ((G₂.prod ν₂).map stepPair).map Prod.swap = (G₂.prod ν₂).map stepPair := by
    have h2d := isReversible_iff_map_swap_compProd.mp (isReversible_twoPhaseProposalKernel2D hk h)
    rwa [twoPhaseProposalKernel2D_def,
      compProd_map_id_const' G₂ ν₂ (measurable_twoPhaseProposalStep h k)] at h2d
  let M_n : Measure (Fin n → E₂ × E₂) := Measure.pi fun _ : Fin n ↦ (G₂.prod ν₂).map stepPair
  let B : (Fin n → E₂ × E₂) → (E_n × E_n) × (E_n × E_n) :=
    fun w ↦ (fromCoordPairs n (fun j ↦ (w j).1), fromCoordPairs n (fun j ↦ (w j).2))
  have hproj1 : Measurable (fun (w : Fin n → E₂ × E₂) (j : Fin n) ↦ (w j).1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hproj2 : Measurable (fun (w : Fin n → E₂ × E₂) (j : Fin n) ↦ (w j).2) :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hB_meas : Measurable B :=
    ((measurable_fromCoordPairs n).comp hproj1).prodMk ((measurable_fromCoordPairs n).comp hproj2)
  have hcomp_eq : μ_n ⊗ₘ twoPhaseProposalKernel n h k = M_n.map B := by
    rw [twoPhaseProposalKernel_def,
      compProd_map_id_const' μ_n ν_n (measurable_twoPhaseBlockStep n h k)]
    have hμ_prod : μ_n.prod ν_n =
        ((Measure.pi fun _ : Fin n ↦ G₂.prod ν₂).map
          (MeasurableEquiv.arrowProdEquivProdArrow E₂ (E₂ × ℝ) (Fin n))).map
          (Prod.map (fromCoordPairs n) id) := by
      rw [(measurePreserving_arrowProdEquivProdArrow E₂ (E₂ × ℝ) (Fin n)
          (fun _ ↦ G₂) (fun _ ↦ ν₂)).map_eq,
        ← Measure.map_prod_map _ _ (measurable_fromCoordPairs n) measurable_id,
        map_fromCoordPairs_pi_stdGaussian n, Measure.map_id]
    have hM_eq : M_n =
        (Measure.pi fun _ : Fin n ↦ G₂.prod ν₂).map (fun q j ↦ stepPair (q j)) :=
      (Measure.pi_map_pi fun _ ↦ hstep_meas.aemeasurable).symm
    have hstep_pi_meas : Measurable (fun (q : Fin n → E₂ × (E₂ × ℝ)) (j : Fin n) ↦
        stepPair (q j)) :=
      measurable_pi_iff.mpr fun j ↦ hstep_meas.comp (measurable_pi_apply j)
    rw [hμ_prod, hM_eq,
      Measure.map_map (measurable_fst.prodMk (measurable_twoPhaseBlockStep n h k))
        ((measurable_fromCoordPairs n).prodMap measurable_id),
      Measure.map_map ((measurable_fst.prodMk (measurable_twoPhaseBlockStep n h k)).comp
        ((measurable_fromCoordPairs n).prodMap measurable_id))
        (MeasurableEquiv.arrowProdEquivProdArrow E₂ (E₂ × ℝ) (Fin n)).measurable,
      Measure.map_map hB_meas hstep_pi_meas]
    congr 1
    funext q
    change (fromCoordPairs n fun j ↦ (q j).1,
        twoPhaseBlockStep n h k (fromCoordPairs n fun j ↦ (q j).1) (fun j ↦ (q j).2)) =
      (fromCoordPairs n fun j ↦ (q j).1,
        fromCoordPairs n fun j ↦ twoPhaseProposalStep h k (q j).1 (q j).2.1 (q j).2.2)
    simp only [twoPhaseBlockStep, toCoordPairs_fromCoordPairs]
  refine isReversible_of_map_swap_compProd ?_
  rw [hcomp_eq, Measure.map_map measurable_swap hB_meas]
  have hcomm : Prod.swap ∘ B = B ∘ (fun w j ↦ Prod.swap (w j)) := by ext w <;> rfl
  have hswap_pi_meas : Measurable (fun (w : Fin n → E₂ × E₂) (j : Fin n) ↦ Prod.swap (w j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_swap.comp (measurable_pi_apply j)
  have hM_swap : M_n.map (fun w j ↦ Prod.swap (w j)) = M_n := by
    rw [Measure.pi_map_pi fun _ ↦ measurable_swap.aemeasurable]
    simp_rw [h2d_swap]
    rfl
  rw [hcomm, ← Measure.map_map hB_meas hswap_pi_meas, hM_swap]

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the $2n$-dimensional standard Gaussian
product under `twoPhaseProposalKernel n h k` for all $k \in [0, 1]$ and $h \in \mathbb{R}$. -/
theorem invariant_twoPhaseProposalKernel (n : ℕ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    (twoPhaseProposalKernel n h k).Invariant
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
  (isReversible_twoPhaseProposalKernel n hk h).invariant

/-- Modified two-phase radial-angular pCN Metropolis–Hastings transition kernel on
$\mathbb{R}^n \times \mathbb{R}^n$ for potential $\Phi$. -/
def twoPhaseRadialAngularPCNKernel (n : ℕ) (h k : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  acceptRejectKernel (twoPhaseProposalKernel n h k) (gibbsAcceptProb Φ)

/-- Definitional unfolding of `twoPhaseRadialAngularPCNKernel`. -/
theorem twoPhaseRadialAngularPCNKernel_def (n : ℕ) (h k : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    twoPhaseRadialAngularPCNKernel n h k Φ =
      acceptRejectKernel (twoPhaseProposalKernel n h k) (gibbsAcceptProb Φ) := by rfl

/-- `twoPhaseRadialAngularPCNKernel n h k Φ` is a Markov kernel for any measurable potential $\Phi$.
-/
theorem isMarkovKernel_twoPhaseRadialAngularPCNKernel (n : ℕ) (h k : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (twoPhaseRadialAngularPCNKernel n h k Φ) :=
  isMarkovKernel_acceptRejectKernel (twoPhaseProposalKernel n h k)
    (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of the Metropolis–Hastings
accept–reject kernel driven by `twoPhaseProposalKernel n h k` and `gibbsAcceptProb Φ` with respect
to `gibbsPosterior ((stdGaussian ℝ^n).prod (stdGaussian ℝ^n)) Φ` for all $k \in [0, 1]$,
$h \in \mathbb{R}$, and measurable $\Phi$. -/
theorem isReversible_acceptRejectKernel_twoPhaseProposalKernel (n : ℕ) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (twoPhaseProposalKernel n h k) (gibbsAcceptProb Φ)).IsReversible
      (gibbsPosterior
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_twoPhaseProposalKernel n hk h) hΦ

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `gibbsPosterior ((stdGaussian ℝ^n).prod
(stdGaussian ℝ^n)) Φ` under `acceptRejectKernel (twoPhaseProposalKernel n h k) (gibbsAcceptProb Φ)`
for all $k \in [0, 1]$, $h \in \mathbb{R}$, and measurable $\Phi$. -/
theorem invariant_acceptRejectKernel_twoPhaseProposalKernel (n : ℕ) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (twoPhaseProposalKernel n h k) (gibbsAcceptProb Φ)).Invariant
      (gibbsPosterior
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) Φ) :=
  invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_twoPhaseProposalKernel n hk h) hΦ

/-- Detailed balance of `twoPhaseRadialAngularPCNKernel n h k Φ` with respect to its Gibbs
posterior. -/
theorem isReversible_twoPhaseRadialAngularPCNKernel (n : ℕ) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Measurable Φ) :
    (twoPhaseRadialAngularPCNKernel n h k Φ).IsReversible
      (gibbsPosterior
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) Φ) :=
  isReversible_acceptRejectKernel_twoPhaseProposalKernel n hk h hΦ

/-- Stationarity of `gibbsPosterior` under `twoPhaseRadialAngularPCNKernel n h k Φ`. -/
theorem invariant_twoPhaseRadialAngularPCNKernel (n : ℕ) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (h : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Measurable Φ) :
    (twoPhaseRadialAngularPCNKernel n h k Φ).Invariant
      (gibbsPosterior
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) Φ) :=
  invariant_acceptRejectKernel_twoPhaseProposalKernel n hk h hΦ

end Papers.arxiv_2303_16988
