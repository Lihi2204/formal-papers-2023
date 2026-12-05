module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Derivation of the Limit Method with Variable Diffusion (Appendix C)

Formalizes, under standard Lean axioms, Appendix C (`appdx:LMVD`, L985–1056) and Appendix B
item (vi) (`eqn:LMVD_defn`, L961–968) of Dominic Phillips, Charles Matthews, and Benedict
Leimkuhler, *Numerical Methods with Coordinate Transforms for Efficient Brownian Dynamics
Simulations* (`arXiv:2307.02913`):

1. **Generalized Langevin dynamics `eqn:LMVD` and Gibbs stationarity**: force `lmvdForce`,
   generator `lmvdPhaseGenerator`, Fokker–Planck adjoint `lmvdPhaseAdjoint`, canonical density
   `lmvdPhaseGibbsDensity` and measure `lmvdPhaseGibbsMeasure`, pointwise stationarity
   `lmvdPhaseAdjoint_gibbsDensity_eq_zero`, Lebesgue integration-by-parts stationarity
   `integral_lmvdPhaseGenerator_gibbs_eq_zero`, position marginalization, and constant-$B$
   reduction.
2. **A / B / O operator-splitting exact flows**: Picard–Lindelöf well-posedness, Grönwall
   continuity, and constant-$B$ closed form for Piece A (`IsPieceATrajectoryOn`, `phiA`), exact
   kick flow for Piece B (`phiB`), and exact Ornstein–Uhlenbeck Gaussian transition and canonical
   Gaussian invariance for Piece O (`phiO`, `map_phiOMomentum_stdNormal`, `map_phiO_phaseGibbs`).
3. **Splitting composition, high-friction limit $\gamma \to \infty$, and 1D `eqn:LMVD_defn`
   recovery**: composition `lmvdFiniteGammaStep`, pathwise convergence to `lmvdOverdampedStep` as
   $\gamma \to \infty$, and 1D specialization ($\iota = \mathrm{Fin}\,1$, $B(x) = [\sqrt{D(x)}]$,
   $s = \sqrt{2h}$) recovering `lmvdMomentumHat1D` and both $\sqrt{h/2}$ ODE half-steps.

## Main declarations

* `Papers.arxiv_2307_02913.lmvdForce`, `Papers.arxiv_2307_02913.lmvdPhaseGenerator`,
  `Papers.arxiv_2307_02913.lmvdPhaseAdjoint`, `Papers.arxiv_2307_02913.lmvdPhaseGibbsDensity`,
  `Papers.arxiv_2307_02913.lmvdPhaseGibbsMeasure`.
* `Papers.arxiv_2307_02913.lmvdPhaseAdjoint_gibbsDensity_eq_zero`,
  `Papers.arxiv_2307_02913.integral_lmvdPhaseGenerator_gibbs_eq_zero`,
  `Papers.arxiv_2307_02913.map_fst_lmvdPhaseGibbsMeasure`,
  `Papers.arxiv_2307_02913.integral_lmvdPhaseGibbsDensity_momentum`.
* `Papers.arxiv_2307_02913.IsPieceATrajectoryOn`, `Papers.arxiv_2307_02913.phiA`,
  `Papers.arxiv_2307_02913.phiB`, `Papers.arxiv_2307_02913.phiO`,
  `Papers.arxiv_2307_02913.map_phiOMomentum_stdNormal`,
  `Papers.arxiv_2307_02913.map_phiO_phaseGibbs`.
* `Papers.arxiv_2307_02913.lmvdFiniteGammaStep`, `Papers.arxiv_2307_02913.lmvdOverdampedStep`,
  `Papers.arxiv_2307_02913.tendsto_phiO_atTop`,
  `Papers.arxiv_2307_02913.tendsto_lmvdFiniteGammaStep_atTop`,
  `Papers.arxiv_2307_02913.lmvdMomentumHat_fin_one_eq_lmvdMomentumHat1D`.

## Source correspondence

Corresponds to Appendix C (, L985–1056) and Appendix B
(, L961–968) of `arXiv:2307.02913`.

## Formalization Notes

None in Appendix C (`appdx:LMVD`). Pointwise cancellation $\mathcal{L}^*\rho = 0$ holds
algebraically for every $C^1$ matrix field $B$, while positive definiteness of $B(X)$ ensures
non-degenerate position coupling.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped BigOperators NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2307_02913

/-! ### 1. Generalized Langevin Dynamics (`eqn:LMVD`) and Canonical Gibbs Invariance -/

section PhaseGibbsCarriers

variable {ι : Type*} [Fintype ι]

/-- Normalized Gaussian momentum density
$(2\pi\,kT)^{-|\iota|/2}\exp(-\|\mathbf{P}\|^2 / (2\,kT))$ on $\iota \to \mathbb{R}$. -/
noncomputable def lmvdMomentumGibbsDensity (kT : ℝ) (P : ι → ℝ) : ℝ :=
  Real.exp (-(∑ j : ι, (P j) ^ 2) / (2 * kT)) /
    Real.sqrt (2 * Real.pi * kT) ^ Fintype.card ι

@[simp, grind =]
lemma lmvdMomentumGibbsDensity_apply (kT : ℝ) (P : ι → ℝ) :
    lmvdMomentumGibbsDensity kT P =
      Real.exp (-(∑ j : ι, (P j) ^ 2) / (2 * kT)) /
        Real.sqrt (2 * Real.pi * kT) ^ Fintype.card ι := by rfl

private lemma contDiff_lmvdMomentumGibbsDensity (kT : ℝ) :
    ContDiff ℝ ∞ (lmvdMomentumGibbsDensity (ι := ι) kT) := by
  rw [show lmvdMomentumGibbsDensity (ι := ι) kT = fun P ↦
      Real.exp (-(∑ j : ι, (P j) ^ 2) * (2 * kT)⁻¹) *
        (Real.sqrt (2 * Real.pi * kT) ^ Fintype.card ι)⁻¹ from
    funext fun P ↦ by simp [lmvdMomentumGibbsDensity_apply, div_eq_mul_inv]]
  exact (Real.contDiff_exp.comp
    ((ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).pow 2).neg.mul
      contDiff_const)).mul contDiff_const

private lemma differentiableAt_mvGibbsDensity {V : (ι → ℝ) → ℝ} {X : ι → ℝ}
    (hV : DifferentiableAt ℝ V X) (kT : ℝ) :
    DifferentiableAt ℝ (mvGibbsDensity V kT) X := by
  rw [show mvGibbsDensity V kT = fun z ↦
      Real.exp (-(V z * kT⁻¹)) * (MeasureTheory.gibbsPartition volume (1 / kT) V)⁻¹ from
    funext fun z ↦ by simp [mvGibbsDensity_apply, div_eq_mul_inv]]
  exact (Real.differentiable_exp.differentiableAt.comp X
    ((hV.mul_const kT⁻¹).fun_neg)).mul_const _

/-- Canonical phase-space Gibbs density
$\rho(\mathbf{X}, \mathbf{P}) = \rho_{\mathrm{pos}}(\mathbf{X})\,\rho_{\mathrm{mom}}(\mathbf{P})
\propto \exp(-V(\mathbf{X})/kT - \|\mathbf{P}\|^2/(2\,kT))$ from Appendix C (L996–998). -/
noncomputable def lmvdPhaseGibbsDensity (V : (ι → ℝ) → ℝ) (kT : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  mvGibbsDensity V kT p.1 * lmvdMomentumGibbsDensity kT p.2

@[simp, grind =]
lemma lmvdPhaseGibbsDensity_apply (V : (ι → ℝ) → ℝ) (kT : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    lmvdPhaseGibbsDensity V kT p =
      mvGibbsDensity V kT p.1 * lmvdMomentumGibbsDensity kT p.2 := by rfl

/-- Single-exponential Boltzmann form of `lmvdPhaseGibbsDensity` matching
$\exp(-V(\mathbf{X})/kT - \|\mathbf{P}\|^2/(2\,kT))$ normalized by the product partition
constant. -/
theorem lmvdPhaseGibbsDensity_eq_exp_div (V : (ι → ℝ) → ℝ) (kT : ℝ) (X P : ι → ℝ) :
    lmvdPhaseGibbsDensity V kT (X, P) =
      Real.exp (-(V X / kT) - (∑ j : ι, (P j) ^ 2) / (2 * kT)) /
        (MeasureTheory.gibbsPartition volume (1 / kT) V *
          Real.sqrt (2 * Real.pi * kT) ^ Fintype.card ι) := by
  rw [lmvdPhaseGibbsDensity_apply, mvGibbsDensity_apply, lmvdMomentumGibbsDensity_apply,
    div_mul_div_comm, ← Real.exp_add]
  congr 2; ring

/-- Factorization of `lmvdMomentumGibbsDensity kT P` into univariate `gaussianPDFReal` factors
when $kT > 0$. -/
theorem lmvdMomentumGibbsDensity_eq_prod_gaussianPDFReal {kT : ℝ} (hkT : 0 < kT) (P : ι → ℝ) :
    lmvdMomentumGibbsDensity kT P =
      ∏ j : ι, ProbabilityTheory.gaussianPDFReal 0 kT.toNNReal (P j) := by
  rw [lmvdMomentumGibbsDensity_apply]
  have hkT_coe : (kT.toNNReal : ℝ) = kT := Real.coe_toNNReal kT hkT.le
  have hprod : (∏ j : ι, ProbabilityTheory.gaussianPDFReal 0 kT.toNNReal (P j)) =
      (∏ _j : ι, (Real.sqrt (2 * Real.pi * kT))⁻¹) *
        ∏ j : ι, Real.exp (-(P j) ^ 2 / (2 * kT)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def]; simp [hkT_coe]
  rw [hprod, Finset.prod_const, Finset.card_univ, inv_pow, ← Real.exp_sum,
    show (∑ j : ι, -(P j) ^ 2 / (2 * kT)) = -(∑ j : ι, (P j) ^ 2) / (2 * kT) by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    div_eq_mul_inv, mul_comm]

/-- Canonical Gaussian momentum measure $\mathcal{N}(0, kT\,I)$ on $\iota \to \mathbb{R}$. -/
noncomputable def lmvdMomentumGibbsMeasure (kT : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 kT.toNNReal

lemma lmvdMomentumGibbsMeasure_def (kT : ℝ) :
    lmvdMomentumGibbsMeasure (ι := ι) kT =
      Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 kT.toNNReal := by rfl

/-- Canonical Gaussian momentum measure `lmvdMomentumGibbsMeasure kT` is a probability measure. -/
instance instIsProbabilityMeasureLmvdMomentumGibbs (kT : ℝ) :
    IsProbabilityMeasure (lmvdMomentumGibbsMeasure (ι := ι) kT) := by
  rw [lmvdMomentumGibbsMeasure_def]; infer_instance

/-- Canonical phase-space Gibbs measure
$\mu_{\mathrm{Gibbs}}(\mathrm{d}\mathbf{X}, \mathrm{d}\mathbf{P}) =
\mu_{\mathrm{pos}}(\mathrm{d}\mathbf{X}) \otimes \mathcal{N}(0, kT\,I)(\mathrm{d}\mathbf{P})$. -/
noncomputable def lmvdPhaseGibbsMeasure (V : (ι → ℝ) → ℝ) (kT : ℝ) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  (mvGibbsMeasure V kT).prod (lmvdMomentumGibbsMeasure kT)

lemma lmvdPhaseGibbsMeasure_def (V : (ι → ℝ) → ℝ) (kT : ℝ) :
    lmvdPhaseGibbsMeasure V kT =
      (mvGibbsMeasure V kT).prod (lmvdMomentumGibbsMeasure kT) := by rfl

/-- Position marginalization of `lmvdPhaseGibbsMeasure` (L1000–1002): projecting onto `Prod.fst`
recovers `mvGibbsMeasure V kT` identically. -/
theorem map_fst_lmvdPhaseGibbsMeasure (V : (ι → ℝ) → ℝ) (kT : ℝ) :
    Measure.map Prod.fst (lmvdPhaseGibbsMeasure V kT) = mvGibbsMeasure V kT := by
  rw [lmvdPhaseGibbsMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Density-level momentum marginalization (L1000–1002): integrating
`lmvdPhaseGibbsDensity V kT (X, P)` over `P : ι → ℝ` yields `mvGibbsDensity V kT X` ($kT > 0$). -/
theorem integral_lmvdPhaseGibbsDensity_momentum (V : (ι → ℝ) → ℝ) {kT : ℝ} (hkT : 0 < kT)
    (X : ι → ℝ) :
    (∫ P : ι → ℝ, lmvdPhaseGibbsDensity V kT (X, P)) = mvGibbsDensity V kT X := by
  have hv : kT.toNNReal ≠ 0 := fun h0 ↦ hkT.ne' <| by
    simpa [h0] using (Real.coe_toNNReal kT hkT.le).symm
  simp_rw [lmvdPhaseGibbsDensity_apply, lmvdMomentumGibbsDensity_eq_prod_gaussianPDFReal hkT]
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_volume_eq_pow,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv, one_pow, mul_one]

end PhaseGibbsCarriers

section PhaseOperatorsAndStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized variable-diffusion Langevin force
$\mathbf{F}(\mathbf{X}) = -\mathbf{B}(\mathbf{X})^T \nabla V(\mathbf{X}) +
kT\,\mathrm{div}(\mathbf{B}^T)(\mathbf{X})$ from `eqn:LMVD` (L992, L1016). -/
noncomputable def lmvdForce (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ)
    (X : ι → ℝ) : ι → ℝ :=
  -((B X)ᵀ.mulVec (fun i ↦ ProbabilityTheory.coordPartial i V X)) +
    kT • rowMatrixDiv (fun z ↦ (B z)ᵀ) X

lemma lmvdForce_def (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ) (X : ι → ℝ) :
    lmvdForce B V kT X =
      -((B X)ᵀ.mulVec (fun i ↦ ProbabilityTheory.coordPartial i V X)) +
        kT • rowMatrixDiv (fun z ↦ (B z)ᵀ) X := by rfl

@[simp, grind =]
lemma lmvdForce_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ)
    (X : ι → ℝ) (j : ι) :
    lmvdForce B V kT X j =
      -(∑ i : ι, B X i j * ProbabilityTheory.coordPartial i V X) +
        kT * rowMatrixDiv (fun z ↦ (B z)ᵀ) X j := by
  simp [lmvdForce_def, Matrix.mulVec, dotProduct]

/-- Vanishing of the thermal divergence `rowMatrixDiv` for any constant matrix `M₀` (L1026). -/
theorem rowMatrixDiv_const (M₀ : Matrix ι ι ℝ) (X : ι → ℝ) :
    rowMatrixDiv (fun _ ↦ M₀) X = 0 := by ext j; simp [rowMatrixDiv_apply]

/-- Constant-$B$ reduction of `lmvdForce` (L1026): when $B(\mathbf{X}) \equiv B_0$, the thermal
divergence term vanishes and `lmvdForce` reduces to $-B_0^T \nabla V$. -/
theorem lmvdForce_const (B₀ : Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ) (X : ι → ℝ) :
    lmvdForce (fun _ ↦ B₀) V kT X =
      -(B₀ᵀ.mulVec (fun i ↦ ProbabilityTheory.coordPartial i V X)) := by
  rw [lmvdForce_def, rowMatrixDiv_const, smul_zero, add_zero]

/-- Backward Kolmogorov generator $\mathcal{L}$ of the generalized Langevin SDE `eqn:LMVD`
(L990–994) acting on a phase-space observable $\varphi(\mathbf{X}, \mathbf{P})$. -/
noncomputable def lmvdPhaseGenerator (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (γ kT : ℝ) (φ : ((ι → ℝ) × (ι → ℝ)) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  (∑ i : ι, ((B p.1).mulVec p.2 i) *
      ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) +
    (∑ j : ι, (lmvdForce B V kT p.1 j - γ * p.2 j) *
      ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P')) p.2) +
    γ * kT * ∑ j : ι,
      ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P'))) p.2

@[simp, grind =]
lemma lmvdPhaseGenerator_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (γ kT : ℝ)
    (φ : ((ι → ℝ) × (ι → ℝ)) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    lmvdPhaseGenerator B V γ kT φ p =
      (∑ i : ι, ((B p.1).mulVec p.2 i) *
          ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) +
        (∑ j : ι, (lmvdForce B V kT p.1 j - γ * p.2 j) *
          ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P')) p.2) +
        γ * kT * ∑ j : ι,
          ProbabilityTheory.coordPartial j
            (ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P'))) p.2 := by rfl

/-- Formal $L^2(\mathrm{volume} \times \mathrm{volume})$ Fokker–Planck operator $\mathcal{L}^*$
for the generalized Langevin dynamics `eqn:LMVD` (L990–998). -/
noncomputable def lmvdPhaseAdjoint (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (γ kT : ℝ) (ρ : ((ι → ℝ) × (ι → ℝ)) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  -(∑ i : ι, ProbabilityTheory.coordPartial i
      (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) -
    (∑ j : ι, ProbabilityTheory.coordPartial j
      (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) +
    γ * kT * ∑ j : ι,
      ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2

@[simp, grind =]
lemma lmvdPhaseAdjoint_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (γ kT : ℝ)
    (ρ : ((ι → ℝ) × (ι → ℝ)) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    lmvdPhaseAdjoint B V γ kT ρ p =
      -(∑ i : ι, ProbabilityTheory.coordPartial i
          (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) -
        (∑ j : ι, ProbabilityTheory.coordPartial j
          (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) +
        γ * kT * ∑ j : ι,
          ProbabilityTheory.coordPartial j
            (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2 := by rfl

omit [Fintype ι] in
private lemma hasDerivAt_coordPartial_update [Finite ι] (i : ι) {f : (ι → ℝ) → ℝ} {X : ι → ℝ}
    (hf : DifferentiableAt ℝ f X) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update X i t))
      (ProbabilityTheory.coordPartial i f X) (X i) := by
  have := Fintype.ofFinite ι
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  exact (DifferentiableAt.comp (X i) (by simpa only [Function.update_eq_self] using hf)
    (ProbabilityTheory.differentiable_update_coord X i (X i))).hasDerivAt

private lemma coordPartial_mvGibbsDensity (i : ι) {V : (ι → ℝ) → ℝ} {X : ι → ℝ}
    (hV : DifferentiableAt ℝ V X) (kT : ℝ) :
    ProbabilityTheory.coordPartial i (mvGibbsDensity V kT) X =
      -(ProbabilityTheory.coordPartial i V X / kT) * mvGibbsDensity V kT X := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hd := ((((hasDerivAt_coordPartial_update i hV).div_const kT).fun_neg).exp).div_const
    (MeasureTheory.gibbsPartition volume (1 / kT) V)
  simp_rw [mvGibbsDensity_apply]
  rw [hd.deriv, Function.update_eq_self]; ring

private lemma coordPartial_lmvdMomentumGibbsDensity (j : ι) {kT : ℝ} (hkT : kT ≠ 0)
    (P : ι → ℝ) :
    ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) P =
      -(P j / kT) * lmvdMomentumGibbsDensity kT P := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hsum_eq : (fun t : ℝ ↦ ∑ m : ι, (Function.update P j t m) ^ 2) =
      fun t : ℝ ↦ t ^ 2 + ∑ m ∈ Finset.univ.erase j, (P m) ^ 2 := by
    ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self, add_right_inj]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ m : ι, (Function.update P j t m) ^ 2) (2 * P j) (P j) :=
    hsum_eq ▸ (show HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * P j) (P j) by
      simpa using hasDerivAt_pow 2 (P j)).add_const (∑ m ∈ Finset.univ.erase j, (P m) ^ 2)
  have hd := (((hsum_d.fun_neg).div_const (2 * kT)).exp).div_const
    (Real.sqrt (2 * Real.pi * kT) ^ Fintype.card ι)
  simp_rw [lmvdMomentumGibbsDensity_apply]
  rw [hd.deriv, Function.update_eq_self]; field_simp [hkT]

private lemma coordPartial_mulVec_entry (i : ι) {B : (ι → ℝ) → Matrix ι ι ℝ} {X : ι → ℝ}
    (hB : ∀ k l : ι, DifferentiableAt ℝ (fun z ↦ B z k l) X) (P : ι → ℝ) :
    ProbabilityTheory.coordPartial i (fun X' ↦ (B X').mulVec P i) X =
      ∑ j : ι, ProbabilityTheory.coordPartial i (fun X' ↦ B X' i j) X * P j := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update,
    show (fun t : ℝ ↦ (B (Function.update X i t)).mulVec P i) =
      fun t : ℝ ↦ ∑ j : ι, B (Function.update X i t) i j * P j from
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
  exact (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_coordPartial_update i (hB i j)).mul_const _).deriv

omit [DecidableEq ι] in
private lemma differentiableAt_mulVec_entry (i : ι) {B : (ι → ℝ) → Matrix ι ι ℝ} {X : ι → ℝ}
    (hB : ∀ k l : ι, DifferentiableAt ℝ (fun z ↦ B z k l) X) (P : ι → ℝ) :
    DifferentiableAt ℝ (fun X' ↦ (B X').mulVec P i) X := by
  rw [show (fun X' ↦ (B X').mulVec P i) = fun X' ↦ ∑ j : ι, B X' i j * P j from
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hB i j).mul_const (P j)

private lemma coordPartial_posFlux_gibbs (i : ι) {B : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    (kT : ℝ) {X : ι → ℝ} (P : ι → ℝ)
    (hB : ∀ k l : ι, DifferentiableAt ℝ (fun z ↦ B z k l) X) (hV : DifferentiableAt ℝ V X) :
    ProbabilityTheory.coordPartial i
        (fun X' ↦ ((B X').mulVec P i) * lmvdPhaseGibbsDensity V kT (X', P)) X =
      ((∑ j : ι, ProbabilityTheory.coordPartial i (fun X' ↦ B X' i j) X * P j) -
        ((B X).mulVec P i) * (ProbabilityTheory.coordPartial i V X / kT)) *
        lmvdPhaseGibbsDensity V kT (X, P) := by
  have hd_vel := differentiableAt_mulVec_entry i hB P
  rw [show (fun X' ↦ ((B X').mulVec P i) * lmvdPhaseGibbsDensity V kT (X', P)) =
      fun X' ↦ (((B X').mulVec P i) * lmvdMomentumGibbsDensity kT P) * mvGibbsDensity V kT X' from
      funext fun _ ↦ by rw [lmvdPhaseGibbsDensity_apply]; ring,
    ProbabilityTheory.coordPartial_mul i (hd_vel.mul_const _)
      (differentiableAt_mvGibbsDensity hV kT), coordPartial_mvGibbsDensity i hV kT]
  have hc := ProbabilityTheory.coordPartial_mul i hd_vel
    (differentiableAt_const (lmvdMomentumGibbsDensity kT P))
  rw [ProbabilityTheory.coordPartial_const, mul_zero, add_zero,
    coordPartial_mulVec_entry i hB P] at hc
  rw [hc, lmvdPhaseGibbsDensity_apply]; ring

private lemma coordPartial_momDriftFlux_gibbs (j : ι) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (V : (ι → ℝ) → ℝ) (γ kT : ℝ) (X P : ι → ℝ) :
    ProbabilityTheory.coordPartial j
        (fun P' ↦ (lmvdForce B V kT X j - γ * P' j) * lmvdPhaseGibbsDensity V kT (X, P')) P =
      mvGibbsDensity V kT X * ((-γ) * lmvdMomentumGibbsDensity kT P +
        (lmvdForce B V kT X j - γ * P j) *
          ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) P) := by
  have hd_aff : DifferentiableAt ℝ
      (fun P' : ι → ℝ ↦ mvGibbsDensity V kT X * (lmvdForce B V kT X j - γ * P' j)) P :=
    (differentiableAt_const _).mul
      ((differentiableAt_const _).sub ((differentiable_apply j P).const_mul γ))
  rw [show (fun P' ↦ (lmvdForce B V kT X j - γ * P' j) * lmvdPhaseGibbsDensity V kT (X, P')) =
      fun P' ↦ (mvGibbsDensity V kT X * (lmvdForce B V kT X j - γ * P' j)) *
        lmvdMomentumGibbsDensity kT P' from
      funext fun _ ↦ by rw [lmvdPhaseGibbsDensity_apply]; ring,
    ProbabilityTheory.coordPartial_mul j hd_aff
      (((contDiff_lmvdMomentumGibbsDensity kT).differentiable (by simp)) P),
    ProbabilityTheory.coordPartial_eq_deriv_update,
    show (fun t : ℝ ↦ mvGibbsDensity V kT X *
        (lmvdForce B V kT X j - γ * Function.update P j t j)) =
      fun t : ℝ ↦ mvGibbsDensity V kT X * (lmvdForce B V kT X j - γ * t) from
      funext fun _ ↦ by simp,
    (((hasDerivAt_const (P j) (lmvdForce B V kT X j)).fun_sub
      ((hasDerivAt_id' (P j)).const_mul γ)).const_mul (mvGibbsDensity V kT X)).deriv]
  ring

omit [Fintype ι] in
private lemma coordPartial_scalar_eq_fderiv [Finite ι] (i : ι) {f : (ι → ℝ) → ℝ} {X : ι → ℝ}
    (hf : DifferentiableAt ℝ f X) :
    ProbabilityTheory.coordPartial i f X = fderiv ℝ f X (Pi.single i 1) := by
  have := Fintype.ofFinite ι
  rw [ProbabilityTheory.coordPartial_apply, hf.lineDeriv_eq_fderiv]

private lemma contDiff_coordPartial_momGibbs (j : ι) (kT : ℝ) :
    ContDiff ℝ ∞ (ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity (ι := ι) kT)) := by
  have hcd := contDiff_lmvdMomentumGibbsDensity (ι := ι) kT
  rw [show ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity (ι := ι) kT) =
      fun P ↦ fderiv ℝ (lmvdMomentumGibbsDensity kT) P (Pi.single j 1) from
    funext fun P ↦ coordPartial_scalar_eq_fderiv j ((hcd.differentiable (by simp)) P)]
  exact (hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma coordPartial1_mom_gibbs (j : ι) (V : (ι → ℝ) → ℝ) (kT : ℝ) (X P : ι → ℝ) :
    ProbabilityTheory.coordPartial j (fun P' ↦ lmvdPhaseGibbsDensity V kT (X, P')) P =
      mvGibbsDensity V kT X *
        ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) P := by
  simp only [lmvdPhaseGibbsDensity_apply]
  rw [ProbabilityTheory.coordPartial_mul j (differentiableAt_const _)
      (((contDiff_lmvdMomentumGibbsDensity kT).differentiable (by simp)) P),
    ProbabilityTheory.coordPartial_const, zero_mul, zero_add]

private lemma coordPartial2_mom_gibbs (j : ι) (V : (ι → ℝ) → ℝ) (kT : ℝ) (X P : ι → ℝ) :
    ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (fun P' ↦ lmvdPhaseGibbsDensity V kT (X, P'))) P =
      mvGibbsDensity V kT X * ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT)) P := by
  rw [show ProbabilityTheory.coordPartial j (fun P' ↦ lmvdPhaseGibbsDensity V kT (X, P')) =
      fun P' ↦ mvGibbsDensity V kT X *
        ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) P'
    from funext (coordPartial1_mom_gibbs j V kT X),
    ProbabilityTheory.coordPartial_mul j (differentiableAt_const _)
      (((contDiff_coordPartial_momGibbs j kT).differentiable (by simp)) P),
    ProbabilityTheory.coordPartial_const, zero_mul, zero_add]

/-- Pointwise stationary Fokker–Planck equation at $(\mathbf{X}, \mathbf{P})$ assuming only
differentiability of $B$ and $V$ at $\mathbf{X}$ and $kT \neq 0$. -/
theorem lmvdPhaseAdjoint_gibbsDensity_eq_zero_of_differentiableAt
    {B : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ} (γ : ℝ) {kT : ℝ} {X : ι → ℝ} (P : ι → ℝ)
    (hB : ∀ i j : ι, DifferentiableAt ℝ (fun z ↦ B z i j) X)
    (hV : DifferentiableAt ℝ V X) (hkT : kT ≠ 0) :
    lmvdPhaseAdjoint B V γ kT (lmvdPhaseGibbsDensity V kT) (X, P) = 0 := by
  rw [lmvdPhaseAdjoint_apply]
  have hpos_sum : (∑ i : ι, ProbabilityTheory.coordPartial i
        (fun X' ↦ ((B X').mulVec P i) * lmvdPhaseGibbsDensity V kT (X', P)) X) =
      ∑ j : ι, (lmvdForce B V kT X j / kT) * P j * lmvdPhaseGibbsDensity V kT (X, P) := by
    simp_rw [fun i ↦ coordPartial_posFlux_gibbs i kT P hB hV, Matrix.mulVec, dotProduct]
    have hexpand : (∑ i : ι,
        ((∑ j : ι, ProbabilityTheory.coordPartial i (fun X' ↦ B X' i j) X * P j) -
          (∑ j : ι, B X i j * P j) * (ProbabilityTheory.coordPartial i V X / kT)) *
          lmvdPhaseGibbsDensity V kT (X, P)) =
        ∑ i : ι, ∑ j : ι,
          (ProbabilityTheory.coordPartial i (fun X' ↦ B X' i j) X -
            B X i j * (ProbabilityTheory.coordPartial i V X / kT)) * P j *
            lmvdPhaseGibbsDensity V kT (X, P) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp_rw [sub_mul, Finset.sum_mul]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, lmvdForce_apply, rowMatrixDiv_apply,
      Matrix.transpose_apply]
    have hdiv_sum : (∑ i : ι, B X i j * (ProbabilityTheory.coordPartial i V X / kT)) =
        (∑ i : ι, B X i j * ProbabilityTheory.coordPartial i V X) / kT := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
    rw [hdiv_sum]; field_simp [hkT]; ring
  have hcp2 (j : ι) : ProbabilityTheory.coordPartial j
      (ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT)) P =
      (-(1 / kT) + (P j / kT) ^ 2) * lmvdMomentumGibbsDensity kT P := by
    rw [show ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) =
          fun P' ↦ (-(P' j * kT⁻¹)) * lmvdMomentumGibbsDensity kT P' from
          funext fun P' ↦ by rw [coordPartial_lmvdMomentumGibbsDensity j hkT P', div_eq_mul_inv],
      ProbabilityTheory.coordPartial_mul j (((differentiable_apply j P).mul_const kT⁻¹).fun_neg)
        (((contDiff_lmvdMomentumGibbsDensity kT).differentiable (by simp)) P),
      coordPartial_lmvdMomentumGibbsDensity j hkT P,
      ProbabilityTheory.coordPartial_eq_deriv_update,
      show (fun t : ℝ ↦ -(Function.update P j t j * kT⁻¹)) = fun t ↦ -(t * kT⁻¹) from
        funext fun _ ↦ by simp,
      (((hasDerivAt_id' (P j)).mul_const kT⁻¹).fun_neg).deriv]
    field_simp [hkT]
  rw [hpos_sum]
  simp_rw [coordPartial_momDriftFlux_gibbs, coordPartial_lmvdMomentumGibbsDensity _ hkT,
    coordPartial2_mom_gibbs, hcp2, lmvdPhaseGibbsDensity_apply, Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  field_simp [hkT]; ring

/-- Pointwise stationary Fokker–Planck theorem (L995–999): for every $C^1$ matrix field $B$,
$C^1$ potential $V$, friction $\gamma \in \mathbb{R}$, and thermal energy $kT > 0$,
$\mathcal{L}^* \rho_{\mathrm{Gibbs}}(\mathbf{X}, \mathbf{P}) = 0$ identically on phase space. -/
theorem lmvdPhaseAdjoint_gibbsDensity_eq_zero
    {B : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ} (γ : ℝ) {kT : ℝ}
    (hB : ∀ i j : ι, ContDiff ℝ 1 (fun z ↦ B z i j)) (hV : ContDiff ℝ 1 V) (hkT : 0 < kT)
    (p : (ι → ℝ) × (ι → ℝ)) :
    lmvdPhaseAdjoint B V γ kT (lmvdPhaseGibbsDensity V kT) p = 0 :=
  lmvdPhaseAdjoint_gibbsDensity_eq_zero_of_differentiableAt γ p.2
    (fun i j ↦ ((hB i j).differentiable one_ne_zero) p.1)
    ((hV.differentiable one_ne_zero) p.1) hkT.ne'

private lemma continuous_coordPartial_scalar (i : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (ProbabilityTheory.coordPartial i f) := by
  have heq : ProbabilityTheory.coordPartial i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) :=
    funext fun x ↦ coordPartial_scalar_eq_fderiv i ((hf.differentiable one_ne_zero) x)
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrable_vol_of_compact {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {g : E → ℝ} {K : Set E} (hK : IsCompact K) (hg : Continuous g)
    (hsub : ∀ x, x ∉ K → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by by_contra hn; exact hx (hsub x hn))

omit [DecidableEq ι] in
private lemma int_sum_compact (f : ι → ((ι → ℝ) × (ι → ℝ)) → ℝ)
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hf : ∀ i, Continuous (f i))
    (h0 : ∀ i p, p ∉ K → f i p = 0) :
    (∀ i, Integrable (f i) volume) ∧ Integrable (fun p ↦ ∑ i : ι, f i p) volume :=
  ⟨fun i ↦ integrable_vol_of_compact hK (hf i) (h0 i),
   integrable_vol_of_compact hK (by fun_prop)
     fun p hp ↦ Finset.sum_eq_zero fun i _ ↦ h0 i p hp⟩

private lemma integral_add3 {E : Type*} [MeasureSpace E] {f₁ f₂ f₃ : E → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (c : ℝ) :
    (∫ x, f₁ x + f₂ x + c * f₃ x) = (∫ x, f₁ x) + (∫ x, f₂ x) + c * ∫ x, f₃ x := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) := h₁.add h₂
  have h3c : Integrable (fun x ↦ c * f₃ x) := h₃.const_mul c
  rw [integral_add h12 h3c, integral_add h₁ h₂, integral_const_mul]

private lemma integral_neg_sub_add {E : Type*} [MeasureSpace E] {f₁ f₂ f₃ : E → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (c : ℝ) :
    (∫ x, -f₁ x - f₂ x + c * f₃ x) = -(∫ x, f₁ x) - (∫ x, f₂ x) + c * ∫ x, f₃ x := by
  have h1n : Integrable (fun x ↦ -f₁ x) := h₁.neg
  have h12 : Integrable (fun x ↦ -f₁ x - f₂ x) := h1n.sub h₂
  have h3c : Integrable (fun x ↦ c * f₃ x) := h₃.const_mul c
  rw [integral_add h12 h3c, integral_sub h1n h₂, integral_neg, integral_const_mul]

omit [Fintype ι] in
private lemma coordPartial_fst_eq_fderiv [Finite ι] (i : ι) {ψ : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    {p : (ι → ℝ) × (ι → ℝ)} (hψ : DifferentiableAt ℝ ψ p) :
    ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1 =
      fderiv ℝ ψ p (Pi.single i 1, 0) := by
  have := Fintype.ofFinite ι
  rw [ProbabilityTheory.coordPartial_apply, lineDeriv,
    show (fun t : ℝ ↦ ψ (p.1 + t • Pi.single i 1, p.2)) =
      fun t : ℝ ↦ ψ (p + t • (Pi.single i (1 : ℝ), (0 : ι → ℝ))) from
      funext fun _ ↦ congrArg ψ (Prod.ext rfl (by simp)),
    ← lineDeriv, hψ.lineDeriv_eq_fderiv]

private lemma partial_fst_reg (i : ι) {ψ : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hψ : ContDiff ℝ 1 ψ)
    (hψ_zero : ∀ p, p ∉ K → ψ p = 0) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1) ∧
    ∀ p, p ∉ K → ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1 = 0 := by
  have htsub : tsupport ψ ⊆ K :=
    closure_minimal (fun p hp ↦ by by_contra hn; exact hp (hψ_zero p hn)) hK.isClosed
  refine ⟨?_, fun ⟨X, P⟩ hp ↦ ?_⟩
  · rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦
        ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1) =
        fun p ↦ fderiv ℝ ψ p (Pi.single i 1, 0) from
      funext fun p ↦ coordPartial_fst_eq_fderiv i ((hψ.differentiable one_ne_zero) p)]
    exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · rw [ProbabilityTheory.coordPartial_apply]
    have hsl : (fun X' ↦ ψ (X', P)) =ᶠ[𝓝 X] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (htsub hm))
    exact ((show HasLineDerivAt ℝ (0 : (ι → ℝ) → ℝ) 0 X (Pi.single i 1) by
      simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      hsl).lineDeriv

private lemma partial_snd_reg (j : ι) {ψ : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hψ : ContDiff ℝ 1 ψ)
    (hψ_zero : ∀ p, p ∉ K → ψ p = 0) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial j (fun P' ↦ ψ (p.1, P')) p.2) ∧
    ∀ p, p ∉ K → ProbabilityTheory.coordPartial j (fun P' ↦ ψ (p.1, P')) p.2 = 0 := by
  have h := partial_fst_reg j (ψ := ψ ∘ Prod.swap) (hK.image continuous_swap)
    (hψ.comp (contDiff_snd.prodMk contDiff_fst))
    fun ⟨P, X⟩ hP ↦ hψ_zero (X, P) fun hm ↦ hP ⟨(X, P), hm, rfl⟩
  exact ⟨h.1.comp continuous_swap,
    fun ⟨X, P⟩ hP ↦ h.2 (P, X) fun ⟨⟨X', P'⟩, hm, heq⟩ ↦ by
      cases heq; exact hP hm⟩

private lemma integral_prod_ibp_fst (i : ι) {ψ G : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hψ : ContDiff ℝ 1 ψ)
    (hψ_zero : ∀ p, p ∉ K → ψ p = 0) (hG_cont : Continuous G)
    (hG_diff : ∀ P, Differentiable ℝ (fun X' ↦ G (X', P)))
    (hdG_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial i (fun X' ↦ G (X', p.2)) p.1)) :
    (∫ p, ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1 * G p) =
      -(∫ p, ψ p * ProbabilityTheory.coordPartial i (fun X' ↦ G (X', p.2)) p.1) := by
  obtain ⟨hcp_cont, hcp_zero⟩ := partial_fst_reg i hK hψ hψ_zero
  have hK₁ := hK.image continuous_fst
  have hintL : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial i (fun X' ↦ ψ (X', p.2)) p.1 * G p) (volume.prod volume) :=
    integrable_vol_of_compact hK (hcp_cont.mul hG_cont) fun p hp ↦ by simp [hcp_zero p hp]
  have hintR : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ψ p * ProbabilityTheory.coordPartial i (fun X' ↦ G (X', p.2)) p.1) (volume.prod volume) :=
    integrable_vol_of_compact hK (hψ.continuous.mul hdG_cont) fun p hp ↦ by simp [hψ_zero p hp]
  rw [show (volume : Measure ((ι → ℝ) × (ι → ℝ))) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ hintL, MeasureTheory.integral_prod_symm _ hintR,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun P ↦ ProbabilityTheory.integral_coordPartial_mul_eq_neg
    i ((hψ.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const P)))
    (hG_diff P)
    (integrable_vol_of_compact hK₁
      ((hψ.continuous.mul hG_cont).comp (continuous_id.prodMk continuous_const))
      fun X hX ↦ by simp [hψ_zero (X, P) fun hm ↦ hX ⟨(X, P), hm, rfl⟩])
    (integrable_vol_of_compact hK₁
      ((hcp_cont.mul hG_cont).comp (continuous_id.prodMk continuous_const))
      fun X hX ↦ by simp [Function.comp_def, hcp_zero (X, P) fun hm ↦ hX ⟨(X, P), hm, rfl⟩])
    (integrable_vol_of_compact hK₁
      ((hψ.continuous.mul hdG_cont).comp (continuous_id.prodMk continuous_const))
      fun X hX ↦ by simp [hψ_zero (X, P) fun hm ↦ hX ⟨(X, P), hm, rfl⟩]))

private lemma integral_prod_ibp_snd (j : ι) {ψ G : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    {K : Set ((ι → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hψ : ContDiff ℝ 1 ψ)
    (hψ_zero : ∀ p, p ∉ K → ψ p = 0) (hG_cont : Continuous G)
    (hG_diff : ∀ X, Differentiable ℝ (fun P' ↦ G (X, P')))
    (hdG_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial j (fun P' ↦ G (p.1, P')) p.2)) :
    (∫ p, ProbabilityTheory.coordPartial j (fun P' ↦ ψ (p.1, P')) p.2 * G p) =
      -(∫ p, ψ p * ProbabilityTheory.coordPartial j (fun P' ↦ G (p.1, P')) p.2) := by
  have hswap : MeasurePreserving (Prod.swap : ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ))
      volume volume := Measure.measurePreserving_swap
  have heq := integral_prod_ibp_fst j (ψ := ψ ∘ Prod.swap) (G := G ∘ Prod.swap)
    (hK.image continuous_swap) (hψ.comp (contDiff_snd.prodMk contDiff_fst))
    (fun ⟨P, X⟩ hP ↦ hψ_zero (X, P) fun hm ↦ hP ⟨(X, P), hm, rfl⟩)
    (hG_cont.comp continuous_swap) hG_diff (hdG_cont.comp continuous_swap)
  have hL := (hswap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)
    (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial j (fun P' ↦ ψ (p.1, P')) p.2 * G p)).symm
  have hR := (hswap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)
    (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ψ p * ProbabilityTheory.coordPartial j (fun P' ↦ G (p.1, P')) p.2)).symm
  rw [hL, hR]; exact heq

/-- Lebesgue integration-by-parts duality
$\int (\mathcal{L}\varphi)\,\rho = \int \varphi\,(\mathcal{L}^*\rho)$ for every $C^2$
compactly supported phase-space observable $\varphi$ against `lmvdPhaseGibbsDensity V kT`. -/
theorem integral_lmvdPhaseGenerator_mul_gibbsDensity_eq_adjoint
    {B : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ} (γ kT : ℝ)
    (hB : ∀ i j : ι, ContDiff ℝ 1 (fun z ↦ B z i j)) (hV : ContDiff ℝ 1 V)
    {φ : ((ι → ℝ) × (ι → ℝ)) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    (∫ p, lmvdPhaseGenerator B V γ kT φ p * lmvdPhaseGibbsDensity V kT p) =
      ∫ p, φ p * lmvdPhaseAdjoint B V γ kT (lmvdPhaseGibbsDensity V kT) p := by
  let ρ := lmvdPhaseGibbsDensity V kT
  let K : Set ((ι → ℝ) × (ι → ℝ)) := tsupport φ
  have hK : IsCompact K := hsupp
  have hφ_zero : ∀ p, p ∉ K → φ p = 0 := fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hB_c (i j : ι) := (hB i j).continuous
  have hcpB_c (i j : ι) := continuous_coordPartial_scalar i (hB i j)
  have hcpV_c (i : ι) := continuous_coordPartial_scalar i hV
  have hmv_cont : Continuous (mvGibbsDensity V kT) := by
    rw [show mvGibbsDensity V kT = fun z ↦
        Real.exp (-(V z * kT⁻¹)) * (MeasureTheory.gibbsPartition volume (1 / kT) V)⁻¹ from
      funext fun z ↦ by simp [mvGibbsDensity_apply, div_eq_mul_inv]]
    have := hV.continuous; fun_prop
  have hmom_cont := (contDiff_lmvdMomentumGibbsDensity (ι := ι) kT).continuous
  have hρ_cont : Continuous ρ :=
    (hmv_cont.comp continuous_fst).mul (hmom_cont.comp continuous_snd)
  have hF_cont (j : ι) : Continuous (fun X : ι → ℝ ↦ lmvdForce B V kT X j) := by
    rw [show (fun X : ι → ℝ ↦ lmvdForce B V kT X j) = fun X ↦
        -(∑ i : ι, B X i j * ProbabilityTheory.coordPartial i V X) +
          kT * ∑ i : ι, ProbabilityTheory.coordPartial i (fun z ↦ B z i j) X from
      funext fun X ↦ by simp [lmvdForce_apply, rowMatrixDiv_apply]]
    fun_prop
  have hvel_cont (i : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ (B p.1).mulVec p.2 i) := by
    rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦ (B p.1).mulVec p.2 i) =
        fun p ↦ ∑ j : ι, B p.1 i j * p.2 j from
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
    fun_prop
  have hdvelρ_cont (i : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial i (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) := by
    rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦
        ProbabilityTheory.coordPartial i (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) =
        fun p ↦ ((∑ j : ι, ProbabilityTheory.coordPartial i (fun X' ↦ B X' i j) p.1 * p.2 j) -
          ((B p.1).mulVec p.2 i) * (ProbabilityTheory.coordPartial i V p.1 * kT⁻¹)) * ρ p from
      funext fun ⟨X, P⟩ ↦ by
        rw [coordPartial_posFlux_gibbs i kT P (fun k l ↦ ((hB k l).differentiable one_ne_zero) X)
          ((hV.differentiable one_ne_zero) X), div_eq_mul_inv]]
    fun_prop
  have hcp_m1 (j : ι) := (contDiff_coordPartial_momGibbs (ι := ι) j kT).continuous
  have hdmom_drift_cont (j : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial j
        (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) := by
    rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦ ProbabilityTheory.coordPartial j
          (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) =
        fun p ↦ mvGibbsDensity V kT p.1 * ((-γ) * lmvdMomentumGibbsDensity kT p.2 +
          (lmvdForce B V kT p.1 j - γ * p.2 j) *
            ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) p.2) from
      funext fun ⟨X, P⟩ ↦ coordPartial_momDriftFlux_gibbs j B V γ kT X P]
    fun_prop
  have hcp_m2 (j : ι) :=
    continuous_coordPartial_scalar j ((contDiff_coordPartial_momGibbs j kT).of_le (by simp))
  have hdmom_diff_cont (j : ι) : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2) := by
    rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦ ProbabilityTheory.coordPartial j
          (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2) =
        fun p ↦ mvGibbsDensity V kT p.1 * ProbabilityTheory.coordPartial j
          (ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT)) p.2 from
      funext fun ⟨X, P⟩ ↦ coordPartial2_mom_gibbs j V kT X P]
    fun_prop
  let ψP (j : ι) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
    ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P')) p.2
  have hψP_cd1 (j : ι) : ContDiff ℝ 1 (ψP j) := by
    have hφs : ContDiff ℝ 2 (φ ∘ Prod.swap) := hφ.comp (contDiff_snd.prodMk contDiff_fst)
    rw [show ψP j = fun p ↦ fderiv ℝ (φ ∘ Prod.swap) p.swap (Pi.single j 1, 0) from
      funext fun p ↦ coordPartial_fst_eq_fderiv j (ψ := φ ∘ Prod.swap) (p := p.swap)
        ((hφs.differentiable two_ne_zero) p.swap)]
    exact ((hφs.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const
  have hcpX_cont (i : ι) := (partial_fst_reg i hK hφ1 hφ_zero).1
  have hcpX_zero (i : ι) := (partial_fst_reg i hK hφ1 hφ_zero).2
  have hψP_zero (j : ι) := (partial_snd_reg j hK hφ1 hφ_zero).2
  have hcpPP_cont (j : ι) := (partial_snd_reg j hK (hψP_cd1 j) (hψP_zero j)).1
  have hcpPP_zero (j : ι) := (partial_snd_reg j hK (hψP_cd1 j) (hψP_zero j)).2
  have hIBP_X (i : ι) :
      (∫ p, (((B p.1).mulVec p.2 i) *
        ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) * ρ p) =
      -(∫ p, φ p * ProbabilityTheory.coordPartial i
        (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) := by
    rw [show (fun p ↦ (((B p.1).mulVec p.2 i) *
        ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) * ρ p) =
      fun p ↦ ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1 *
        (((B p.1).mulVec p.2 i) * ρ p) from funext fun _ ↦ by ring]
    exact integral_prod_ibp_fst i hK hφ1 hφ_zero ((hvel_cont i).mul hρ_cont)
      (fun P X' ↦ (differentiableAt_mulVec_entry i
        (fun k l ↦ ((hB k l).differentiable one_ne_zero) X') P).fun_mul
          ((differentiableAt_mvGibbsDensity ((hV.differentiable one_ne_zero) X') kT).mul_const
            (lmvdMomentumGibbsDensity kT P)))
      (hdvelρ_cont i)
  have hIBP_P1 (j : ι) :
      (∫ p, ((lmvdForce B V kT p.1 j - γ * p.2 j) * ψP j p) * ρ p) =
      -(∫ p, φ p * ProbabilityTheory.coordPartial j
        (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) := by
    rw [show (fun p ↦ ((lmvdForce B V kT p.1 j - γ * p.2 j) * ψP j p) * ρ p) =
      fun p ↦ ProbabilityTheory.coordPartial j (fun P' ↦ φ (p.1, P')) p.2 *
        ((lmvdForce B V kT p.1 j - γ * p.2 j) * ρ p) from funext fun _ ↦ by dsimp only [ψP]; ring]
    exact integral_prod_ibp_snd j hK hφ1 hφ_zero (by fun_prop)
      (fun X P' ↦ ((differentiableAt_const (lmvdForce B V kT X j)).fun_sub
        ((differentiable_apply j P').const_mul γ)).fun_mul
          ((differentiableAt_const (mvGibbsDensity V kT X)).fun_mul
            (((contDiff_lmvdMomentumGibbsDensity kT).differentiable (by simp)) P')))
      (hdmom_drift_cont j)
  have hIBP_P2 (j : ι) :
      (∫ p, ProbabilityTheory.coordPartial j (fun P' ↦ ψP j (p.1, P')) p.2 * ρ p) =
      ∫ p, φ p * ProbabilityTheory.coordPartial j
        (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2 := by
    have hcpρ_c : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
        ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P')) p.2) := by
      rw [show (fun p : (ι → ℝ) × (ι → ℝ) ↦
          ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P')) p.2) =
          fun p ↦ mvGibbsDensity V kT p.1 *
            ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) p.2 from
        funext fun ⟨X, P⟩ ↦ coordPartial1_mom_gibbs j V kT X P]
      fun_prop
    rw [integral_prod_ibp_snd j hK (hψP_cd1 j) (hψP_zero j) hρ_cont
      (fun X P' ↦ (differentiableAt_const (mvGibbsDensity V kT X)).fun_mul
        (((contDiff_lmvdMomentumGibbsDensity kT).differentiable (by simp)) P')) hcpρ_c,
      integral_prod_ibp_snd j hK hφ1 hφ_zero hcpρ_c
      (fun X P' ↦ by
        simp_rw [show (fun P₀ ↦ ProbabilityTheory.coordPartial j (fun Q ↦ ρ (X, Q)) P₀) =
            fun P₀ ↦ mvGibbsDensity V kT X *
              ProbabilityTheory.coordPartial j (lmvdMomentumGibbsDensity kT) P₀
          from funext (coordPartial1_mom_gibbs j V kT X)]
        exact (differentiableAt_const (mvGibbsDensity V kT X)).fun_mul
          (((contDiff_coordPartial_momGibbs j kT).differentiable (by simp)) P'))
      (hdmom_diff_cont j), neg_neg]
  have hψP_cont (j : ι) := (hψP_cd1 j).continuous
  have hφ_cont := hφ.continuous
  obtain ⟨hint_LX, hsLX⟩ := int_sum_compact (fun i p ↦ (((B p.1).mulVec p.2 i) *
      ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) * ρ p)
    hK (fun _ ↦ by fun_prop) (fun i p hp ↦ by simp [hcpX_zero i p hp])
  obtain ⟨hint_LP1, hsLP1⟩ := int_sum_compact
    (fun j p ↦ ((lmvdForce B V kT p.1 j - γ * p.2 j) * ψP j p) * ρ p)
    hK (fun _ ↦ by fun_prop) (fun j p hp ↦ by simp [ψP, hψP_zero j p hp])
  obtain ⟨hint_LP2, hsLP2⟩ := int_sum_compact
    (fun j p ↦ ProbabilityTheory.coordPartial j (fun P' ↦ ψP j (p.1, P')) p.2 * ρ p)
    hK (fun _ ↦ by fun_prop) (fun j p hp ↦ by simp [hcpPP_zero j p hp])
  obtain ⟨hint_RX, hsRX⟩ := int_sum_compact (fun i p ↦ φ p * ProbabilityTheory.coordPartial i
      (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1)
    hK (fun _ ↦ by fun_prop) (fun _ p hp ↦ by simp [hφ_zero p hp])
  obtain ⟨hint_RP1, hsRP1⟩ := int_sum_compact (fun j p ↦ φ p * ProbabilityTheory.coordPartial j
      (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2)
    hK (fun _ ↦ by fun_prop) (fun _ p hp ↦ by simp [hφ_zero p hp])
  obtain ⟨hint_RP2, hsRP2⟩ := int_sum_compact (fun j p ↦ φ p * ProbabilityTheory.coordPartial j
      (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2)
    hK (fun _ ↦ by fun_prop) (fun _ p hp ↦ by simp [hφ_zero p hp])
  rw [show (fun p ↦ lmvdPhaseGenerator B V γ kT φ p * ρ p) = fun p ↦
        (∑ i : ι, (((B p.1).mulVec p.2 i) *
            ProbabilityTheory.coordPartial i (fun X' ↦ φ (X', p.2)) p.1) * ρ p) +
          (∑ j : ι, ((lmvdForce B V kT p.1 j - γ * p.2 j) * ψP j p) * ρ p) + (γ * kT) *
          ∑ j : ι, ProbabilityTheory.coordPartial j (fun P' ↦ ψP j (p.1, P')) p.2 * ρ p from
      funext fun _ ↦ by simp only [lmvdPhaseGenerator_apply, ψP, add_mul, Finset.sum_mul,
        mul_assoc],
    show (fun p ↦ φ p * lmvdPhaseAdjoint B V γ kT ρ p) = fun p ↦
        -(∑ i : ι, φ p * ProbabilityTheory.coordPartial i
            (fun X' ↦ ((B X').mulVec p.2 i) * ρ (X', p.2)) p.1) -
          (∑ j : ι, φ p * ProbabilityTheory.coordPartial j
            (fun P' ↦ (lmvdForce B V kT p.1 j - γ * P' j) * ρ (p.1, P')) p.2) + (γ * kT) *
          ∑ j : ι, φ p * ProbabilityTheory.coordPartial j
            (ProbabilityTheory.coordPartial j (fun P' ↦ ρ (p.1, P'))) p.2 from funext fun p ↦ by
      rw [lmvdPhaseAdjoint_apply, mul_add, mul_sub, mul_neg, Finset.mul_sum, Finset.mul_sum,
        ← mul_assoc (φ p) (γ * kT), mul_comm (φ p) (γ * kT), mul_assoc (γ * kT), Finset.mul_sum],
    integral_add3 hsLX hsLP1 hsLP2 (γ * kT), integral_neg_sub_add hsRX hsRP1 hsRP2 (γ * kT),
    integral_finsetSum _ fun i _ ↦ hint_LX i, integral_finsetSum _ fun j _ ↦ hint_LP1 j,
    integral_finsetSum _ fun j _ ↦ hint_LP2 j, integral_finsetSum _ fun i _ ↦ hint_RX i,
    integral_finsetSum _ fun j _ ↦ hint_RP1 j, integral_finsetSum _ fun j _ ↦ hint_RP2 j]
  simp_rw [hIBP_X, hIBP_P1, hIBP_P2, Finset.sum_neg_distrib]; ring

/-- Weak / integration-by-parts stationarity of `lmvdPhaseGibbsDensity` (L995–999): for every
$C^1$ matrix field $B$, $C^1$ potential $V$, $\gamma \in \mathbb{R}$, $kT > 0$, and $C^2$
compactly supported test observable $\varphi$,
$\int (\mathcal{L}\varphi)(p)\,\rho_{\mathrm{Gibbs}}(p)\,\mathrm{d}p = 0$. -/
theorem integral_lmvdPhaseGenerator_gibbs_eq_zero
    {B : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ} (γ : ℝ) {kT : ℝ}
    (hB : ∀ i j : ι, ContDiff ℝ 1 (fun z ↦ B z i j)) (hV : ContDiff ℝ 1 V) (hkT : 0 < kT)
    {φ : ((ι → ℝ) × (ι → ℝ)) → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    (∫ p, lmvdPhaseGenerator B V γ kT φ p * lmvdPhaseGibbsDensity V kT p) = 0 := by
  rw [integral_lmvdPhaseGenerator_mul_gibbsDensity_eq_adjoint γ kT hB hV hφ hsupp]
  simp_rw [lmvdPhaseAdjoint_gibbsDensity_eq_zero γ hB hV hkT, mul_zero, integral_zero]

end PhaseOperatorsAndStationarity

/-! ### 2. A / B / O Splitting Exact Flows (L1028–1038) -/

section PieceAFlow

variable {ι : Type*} [Fintype ι]

/-- Autonomous position velocity field $\mathbf{Y} \mapsto \mathbf{B}(\mathbf{Y})\mathbf{P}$ for
Piece A holding momentum $\mathbf{P}$ fixed (L1031–1033). -/
def lmvdPieceAVelocity (B : (ι → ℝ) → Matrix ι ι ℝ) (P Y : ι → ℝ) : ι → ℝ :=
  (B Y).mulVec P

@[simp, grind =]
lemma lmvdPieceAVelocity_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (P Y : ι → ℝ) (i : ι) :
    lmvdPieceAVelocity B P Y i = ∑ j : ι, B Y i j * P j := by rfl

/-- Predicate stating that $\mathbf{Y} : \mathbb{R} \to (\iota \to \mathbb{R})$ solves the Piece-A
autonomous ODE $\mathrm{d}\mathbf{Y}/\mathrm{d}t = \mathbf{B}(\mathbf{Y})\mathbf{P}$ on $[0, s]$
with initial condition $\mathbf{Y}(0) = \mathbf{X}$ (L1031–1033). -/
def IsPieceATrajectoryOn (B : (ι → ℝ) → Matrix ι ι ℝ) (X P : ι → ℝ) (s : ℝ)
    (Y : ℝ → (ι → ℝ)) : Prop :=
  Y 0 = X ∧ ∀ t ∈ Set.Icc 0 s,
    HasDerivWithinAt Y (lmvdPieceAVelocity B P (Y t)) (Set.Icc 0 s) t

@[simp, grind =]
lemma isPieceATrajectoryOn_iff (B : (ι → ℝ) → Matrix ι ι ℝ) (X P : ι → ℝ) (s : ℝ)
    (Y : ℝ → (ι → ℝ)) :
    IsPieceATrajectoryOn B X P s Y ↔
      Y 0 = X ∧ ∀ t ∈ Set.Icc 0 s,
        HasDerivWithinAt Y (lmvdPieceAVelocity B P (Y t)) (Set.Icc 0 s) t := by rfl

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Set.Ico a b)
    (h : HasDerivWithinAt f f' (Set.Icc a b) t) :
    HasDerivWithinAt f f' (Set.Ici t) t :=
  h.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Set.Iio b, isOpen_Iio, ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩

/-- Uniqueness of Piece-A trajectories on $[0, s]$ under Lipschitz continuity of
`lmvdPieceAVelocity B P`. -/
theorem IsPieceATrajectoryOn.eqOn_of_lipschitzWith {B : (ι → ℝ) → Matrix ι ι ℝ} {X P : ι → ℝ}
    {s : ℝ} {K : ℝ≥0} (hLip : LipschitzWith K (lmvdPieceAVelocity B P))
    {Y₁ Y₂ : ℝ → (ι → ℝ)} (hY₁ : IsPieceATrajectoryOn B X P s Y₁)
    (hY₂ : IsPieceATrajectoryOn B X P s Y₂) :
    Set.EqOn Y₁ Y₂ (Set.Icc 0 s) :=
  ODE_solution_unique (fun _ ↦ hLip)
    (fun t ht ↦ (hY₁.2 t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hY₁.2 t (Set.Ico_subset_Icc_self ht)))
    (fun t ht ↦ (hY₂.2 t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hY₂.2 t (Set.Ico_subset_Icc_self ht)))
    (hY₁.1.trans hY₂.1.symm)

private lemma isPicardLindelof_pieceA_closedBall {B : (ι → ℝ) → Matrix ι ι ℝ} {X P : ι → ℝ}
    {s : ℝ} (hs : 0 ≤ s) {a L K : ℝ≥0}
    (hLip : LipschitzOnWith K (lmvdPieceAVelocity B P) (Metric.closedBall X a))
    (hBound : ∀ Y ∈ Metric.closedBall X a, ‖lmvdPieceAVelocity B P Y‖ ≤ L)
    (hTime : (L : ℝ) * s ≤ a) :
    IsPicardLindelof (fun _ : ℝ ↦ lmvdPieceAVelocity B P)
      (⟨0, le_rfl, hs⟩ : Set.Icc 0 s) X a 0 L K where
  lipschitzOnWith _ _ := hLip
  continuousOn _ _ := continuousOn_const
  norm_le _ _ Y hY := hBound Y hY
  mul_max_le := by simp only [sub_zero, max_eq_left hs]; simpa using hTime

/-- Local Picard–Lindelöf existence for Piece A on $[0, s]$ via
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`. -/
theorem exists_isPieceATrajectoryOn_of_closedBall {B : (ι → ℝ) → Matrix ι ι ℝ} {X P : ι → ℝ}
    {s : ℝ} (hs : 0 ≤ s) {a L K : ℝ≥0}
    (hLip : LipschitzOnWith K (lmvdPieceAVelocity B P) (Metric.closedBall X a))
    (hBound : ∀ Y ∈ Metric.closedBall X a, ‖lmvdPieceAVelocity B P Y‖ ≤ L)
    (hTime : (L : ℝ) * s ≤ a) :
    ∃ Y : ℝ → (ι → ℝ), IsPieceATrajectoryOn B X P s Y :=
  IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (isPicardLindelof_pieceA_closedBall hs hLip hBound hTime) (Metric.mem_closedBall_self le_rfl)

/-- Entrywise Lipschitz and bounded matrix field $B$ implies global Lipschitz continuity and norm
boundedness of `lmvdPieceAVelocity B P` for every momentum $P$. -/
theorem lipschitz_and_bound_lmvdPieceAVelocity {B : (ι → ℝ) → Matrix ι ι ℝ} {K_B M_B : ℝ≥0}
    (hLipB : ∀ i j : ι, LipschitzWith K_B (fun Y ↦ B Y i j))
    (hBoundB : ∀ Y : ι → ℝ, ∀ i j : ι, |B Y i j| ≤ M_B) (P : ι → ℝ) :
    LipschitzWith ((Fintype.card ι : ℝ≥0) * K_B * ‖P‖₊) (lmvdPieceAVelocity B P) ∧
      ∀ Y : ι → ℝ, ‖lmvdPieceAVelocity B P Y‖ ≤
        ((Fintype.card ι : ℝ≥0) * M_B * ‖P‖₊ : ℝ≥0) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_
    rw [dist_pi_le_iff (by positivity)]; intro i
    rw [Real.dist_eq, lmvdPieceAVelocity_apply, lmvdPieceAVelocity_apply,
      ← Finset.sum_sub_distrib]
    calc |∑ j : ι, (B Y₁ i j * P j - B Y₂ i j * P j)|
        ≤ ∑ j : ι, |(B Y₁ i j - B Y₂ i j) * P j| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, ((K_B : ℝ) * dist Y₁ Y₂) * ‖P‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, ← Real.dist_eq]
          exact mul_le_mul ((hLipB i j).dist_le_mul Y₁ Y₂)
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm P j)
            (abs_nonneg _) (by positivity)
      _ = ↑((Fintype.card ι : ℝ≥0) * K_B * ‖P‖₊) * dist Y₁ Y₂ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
            NNReal.coe_natCast, coe_nnNorm]; ring
  · intro Y; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    rw [Real.norm_eq_abs, lmvdPieceAVelocity_apply]
    calc |∑ j : ι, B Y i j * P j|
        ≤ ∑ j : ι, |B Y i j| * |P j| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
      _ ≤ ∑ _j : ι, (M_B : ℝ) * ‖P‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul (hBoundB Y i j)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm P j)
          (abs_nonneg _) M_B.coe_nonneg
      _ = ↑((Fintype.card ι : ℝ≥0) * M_B * ‖P‖₊) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
            NNReal.coe_natCast, coe_nnNorm]; ring

/-- Global existence and uniqueness on $[0, s]$ ($0 \le s$) for Piece A when $B$ has Lipschitz and
bounded entries. -/
theorem exists_unique_isPieceATrajectoryOn {B : (ι → ℝ) → Matrix ι ι ℝ} {K_B M_B : ℝ≥0}
    (hLipB : ∀ i j : ι, LipschitzWith K_B (fun Y ↦ B Y i j))
    (hBoundB : ∀ Y : ι → ℝ, ∀ i j : ι, |B Y i j| ≤ M_B)
    (X P : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∃ Y : ℝ → (ι → ℝ), IsPieceATrajectoryOn B X P s Y) ∧
      ∀ Y₁ Y₂ : ℝ → (ι → ℝ), IsPieceATrajectoryOn B X P s Y₁ →
        IsPieceATrajectoryOn B X P s Y₂ → Set.EqOn Y₁ Y₂ (Set.Icc 0 s) := by
  obtain ⟨hLip, hBound⟩ := lipschitz_and_bound_lmvdPieceAVelocity hLipB hBoundB P
  let L : ℝ≥0 := (Fintype.card ι : ℝ≥0) * M_B * ‖P‖₊
  have hTime : (L : ℝ) * s ≤ ↑(L * s.toNNReal) := by
    simp only [L, NNReal.coe_mul, Real.coe_toNNReal s hs, le_rfl]
  exact ⟨exists_isPieceATrajectoryOn_of_closedBall hs hLip.lipschitzOnWith
    (fun Y _ ↦ hBound Y) hTime, fun _ _ h₁ h₂ ↦ h₁.eqOn_of_lipschitzWith hLip h₂⟩

/-- Endpoint position $\mathbf{Y}(s)$ of the Piece-A autonomous ODE flow starting at $\mathbf{X}$
with fixed momentum $\mathbf{P}$ (returning $\mathbf{X}$ if no trajectory exists on $[0, s]$). -/
noncomputable def phiAPos (B : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) (X P : ι → ℝ) : ι → ℝ := by
  classical
  exact if h : ∃ Y : ℝ → (ι → ℝ), IsPieceATrajectoryOn B X P s Y then
    (Classical.choose h) s
  else X

/-- Phase-space Piece-A flow $\phi_s^{\mathrm{A}}(\mathbf{X}, \mathbf{P}) =
(\mathbf{Y}(s), \mathbf{P})$ (L1031–1033). -/
noncomputable def phiA (B : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (phiAPos B s p.1 p.2, p.2)

lemma phiA_def (B : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) :
    phiA B s = fun p ↦ (phiAPos B s p.1 p.2, p.2) := by rfl

/-- Agreement of `phiAPos B s X P` with any trajectory `Y` solving `IsPieceATrajectoryOn` under
Lipschitz `lmvdPieceAVelocity B P` and $0 \le s$. -/
theorem phiAPos_eq_of_isPieceATrajectoryOn {B : (ι → ℝ) → Matrix ι ι ℝ} {X P : ι → ℝ}
    {s : ℝ} (hs : 0 ≤ s) {K : ℝ≥0} (hLip : LipschitzWith K (lmvdPieceAVelocity B P))
    {Y : ℝ → (ι → ℝ)} (hY : IsPieceATrajectoryOn B X P s Y) :
    phiAPos B s X P = Y s := by
  have hex : ∃ Y' : ℝ → (ι → ℝ), IsPieceATrajectoryOn B X P s Y' := ⟨Y, hY⟩
  rw [phiAPos, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).eqOn_of_lipschitzWith hLip hY ⟨hs, le_rfl⟩

/-- Explicit linear Piece-A flow $\phi_s^{\mathrm{A}}(\mathbf{X}, \mathbf{P}) =
(\mathbf{X} + s\,\mathbf{B}_0\mathbf{P}, \mathbf{P})$ when $B \equiv B_0$ is constant. -/
def phiAConst (B₀ : Matrix ι ι ℝ) (s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (p.1 + s • B₀.mulVec p.2, p.2)

@[simp, grind =]
lemma phiAConst_apply (B₀ : Matrix ι ι ℝ) (s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    phiAConst B₀ s p = (p.1 + s • B₀.mulVec p.2, p.2) := by rfl

/-- Exact closed-form evaluation `phiA (fun _ ↦ B₀) s p = phiAConst B₀ s p` for constant $B_0$
and $0 \le s$. -/
theorem phiA_const_eq (B₀ : Matrix ι ι ℝ) {s : ℝ} (hs : 0 ≤ s) (p : (ι → ℝ) × (ι → ℝ)) :
    phiA (fun _ ↦ B₀) s p = phiAConst B₀ s p := by
  rw [phiA_def, phiAConst_apply]; dsimp only; congr 1
  have htraj : IsPieceATrajectoryOn (fun _ ↦ B₀) p.1 p.2 s
      (fun t : ℝ ↦ p.1 + t • B₀.mulVec p.2) := ⟨by simp, fun t _ ↦
    (by simpa using ((hasDerivAt_id t).smul_const (B₀.mulVec p.2)).const_add p.1 :
      HasDerivAt (fun τ : ℝ ↦ p.1 + τ • B₀.mulVec p.2) (B₀.mulVec p.2) t).hasDerivWithinAt⟩
  exact phiAPos_eq_of_isPieceATrajectoryOn hs (LipschitzWith.const _) htraj

/-- Grönwall continuity of `P ↦ phiAPos B s X P` for fixed `X` and $0 \le s$ when $B$ has
Lipschitz and bounded entries. -/
theorem continuous_phiAPos_momentum {B : (ι → ℝ) → Matrix ι ι ℝ} {K_B M_B : ℝ≥0}
    (hLipB : ∀ i j : ι, LipschitzWith K_B (fun Y ↦ B Y i j))
    (hBoundB : ∀ Y : ι → ℝ, ∀ i j : ι, |B Y i j| ≤ M_B)
    (X : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun P : ι → ℝ ↦ phiAPos B s X P) := by
  rw [continuous_iff_continuousAt]; intro P₀
  obtain ⟨hLip₀, _⟩ := lipschitz_and_bound_lmvdPieceAVelocity hLipB hBoundB P₀
  let K₀ : ℝ≥0 := (Fintype.card ι : ℝ≥0) * K_B * ‖P₀‖₊
  obtain ⟨⟨Y₀, hY₀⟩, _⟩ := exists_unique_isPieceATrajectoryOn hLipB hBoundB X P₀ hs
  have hval₀ : phiAPos B s X P₀ = Y₀ s := phiAPos_eq_of_isPieceATrajectoryOn hs hLip₀ hY₀
  have hdiff (P Y : ι → ℝ) : dist (lmvdPieceAVelocity B P Y) (lmvdPieceAVelocity B P₀ Y) ≤
      ((Fintype.card ι : ℝ) * M_B) * dist P P₀ := by
    rw [dist_pi_le_iff (by positivity)]; intro i
    rw [Real.dist_eq, lmvdPieceAVelocity_apply, lmvdPieceAVelocity_apply,
      ← Finset.sum_sub_distrib]
    calc |∑ j : ι, (B Y i j * P j - B Y i j * P₀ j)|
        ≤ ∑ j : ι, |B Y i j| * |P j - P₀ j| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ by rw [← mul_sub, abs_mul])
      _ ≤ ∑ _j : ι, (M_B : ℝ) * dist P P₀ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hBoundB Y i j) (by simpa [Real.dist_eq] using dist_le_pi_dist P P₀ j)
            (abs_nonneg _) M_B.coe_nonneg
      _ = ((Fintype.card ι : ℝ) * M_B) * dist P P₀ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hdist_le (P : ι → ℝ) : dist (phiAPos B s X P) (phiAPos B s X P₀) ≤
      gronwallBound 0 K₀ (((Fintype.card ι : ℝ) * M_B) * dist P P₀ + 0) (s - 0) := by
    obtain ⟨hLipP, _⟩ := lipschitz_and_bound_lmvdPieceAVelocity hLipB hBoundB P
    obtain ⟨⟨Y, hY⟩, _⟩ := exists_unique_isPieceATrajectoryOn hLipB hBoundB X P hs
    rw [phiAPos_eq_of_isPieceATrajectoryOn hs hLipP hY, hval₀]
    exact dist_le_of_approx_trajectories_ODE (fun _ ↦ hLip₀)
      (fun t ht ↦ (hY.2 t ht).continuousWithinAt)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hY.2 t (Set.Ico_subset_Icc_self ht)))
      (fun t _ ↦ hdiff P (Y t)) (fun t ht ↦ (hY₀.2 t ht).continuousWithinAt)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hY₀.2 t (Set.Ico_subset_Icc_self ht)))
      (fun _ _ ↦ by rw [dist_self]) (by rw [hY.1, hY₀.1, dist_self]) s ⟨hs, le_rfl⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  have hgb_c : Continuous
      (fun P : ι → ℝ ↦ gronwallBound 0 K₀ (((Fintype.card ι : ℝ) * M_B) * dist P P₀ + 0)
        (s - 0)) :=
    (gronwallBound_continuous_ε 0 K₀ (s - 0)).comp
      ((continuous_const.mul (continuous_id.dist continuous_const)).add continuous_const)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hgb_c.continuousAt ε hε
  refine ⟨δ, hδ, fun {P} hP ↦ ?_⟩
  have h0 : dist (phiAPos B s X P) (phiAPos B s X P₀) ≤
      gronwallBound 0 K₀ (((Fintype.card ι : ℝ) * M_B) * dist P P₀) s := by
    simpa only [add_zero, sub_zero] using hdist_le P
  have h1 := hclose hP
  simp only [dist_self, mul_zero, add_zero, gronwallBound_ε0_δ0, Real.dist_eq, sub_zero] at h1
  exact h0.trans_lt ((le_abs_self _).trans_lt h1)

end PieceAFlow

section PieceBFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Piece-B momentum kick flow
$\phi_t^{\mathrm{B}}(\mathbf{X}, \mathbf{P}) =
(\mathbf{X}, \mathbf{P} + t\,\mathbf{F}(\mathbf{X}))$ (L1034). -/
noncomputable def phiB (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT t : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (p.1, p.2 + t • lmvdForce B V kT p.1)

@[simp, grind =]
lemma phiB_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT t : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) :
    phiB B V kT t p = (p.1, p.2 + t • lmvdForce B V kT p.1) := by rfl

/-- Explicit expansion of the momentum component of `phiB` matching L1034. -/
theorem phiB_snd_eq (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT t : ℝ) (X P : ι → ℝ) :
    (phiB B V kT t (X, P)).2 =
      P - t • ((B X)ᵀ.mulVec (fun i ↦ ProbabilityTheory.coordPartial i V X)) +
        (t * kT) • rowMatrixDiv (fun z ↦ (B z)ᵀ) X := by
  ext j
  simp only [phiB_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lmvdForce_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  ring

/-- Zero-time identity $\phi_0^{\mathrm{B}}(\mathbf{X}, \mathbf{P}) = (\mathbf{X}, \mathbf{P})$. -/
lemma phiB_zero (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : phiB B V kT 0 p = p := by ext <;> simp

/-- Flow group property $\phi_{t_1 + t_2}^{\mathrm{B}} = \phi_{t_2}^{\mathrm{B}} \circ
\phi_{t_1}^{\mathrm{B}}$. -/
theorem phiB_add (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT t₁ t₂ : ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) :
    phiB B V kT (t₁ + t₂) p = phiB B V kT t₂ (phiB B V kT t₁ p) := by
  ext <;> simp [add_smul, add_assoc]

/-- Exact Piece-B ODE verification: $t \mapsto \phi_t^{\mathrm{B}}(\mathbf{X}, \mathbf{P})$
satisfies $\mathrm{d}\mathbf{X}/\mathrm{d}t = 0$ and
$\mathrm{d}\mathbf{P}/\mathrm{d}t = \mathbf{F}(\mathbf{X})$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_phiB (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (kT : ℝ)
    (X P : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ phiB B V kT τ (X, P)) (0, lmvdForce B V kT X) t := by
  have h2 : HasDerivAt (fun τ : ℝ ↦ P + τ • lmvdForce B V kT X) (lmvdForce B V kT X) t := by
    simpa using ((hasDerivAt_id t).smul_const (lmvdForce B V kT X)).const_add P
  exact (hasDerivAt_const t X).prodMk h2

end PieceBFlow

section PieceOFlow

variable {ι : Type*}

/-- Momentum update of Piece O (L1035):
$e^{-\gamma t}\mathbf{P} + \sqrt{kT\,(1 - e^{-2\gamma t})}\,\mathbf{R}$. -/
noncomputable def phiOMomentum (γ kT t : ℝ) (P R : ι → ℝ) : ι → ℝ :=
  Real.exp (-γ * t) • P + Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) • R

@[simp, grind =]
lemma phiOMomentum_apply (γ kT t : ℝ) (P R : ι → ℝ) (j : ι) :
    phiOMomentum γ kT t P R j =
      Real.exp (-γ * t) * P j + Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) * R j := by rfl

private lemma measurable_phiOMomentum_right (γ kT t : ℝ) (P : ι → ℝ) :
    Measurable (phiOMomentum γ kT t P) :=
  measurable_pi_iff.mpr fun j ↦ by simp only [phiOMomentum_apply]; fun_prop

private lemma measurable_phiOMomentum_pair (γ kT t : ℝ) :
    Measurable (fun qr : (ι → ℝ) × (ι → ℝ) ↦ phiOMomentum γ kT t qr.1 qr.2) :=
  measurable_pi_iff.mpr fun j ↦ by
    simp only [phiOMomentum_apply]
    exact (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))

/-- Exact Piece-O Ornstein–Uhlenbeck phase-space step
$\phi_t^{\mathrm{O}}(\mathbf{X}, \mathbf{P})(\mathbf{R}) =
(\mathbf{X}, e^{-\gamma t}\mathbf{P} + \sqrt{kT\,(1 - e^{-2\gamma t})}\,\mathbf{R})$ (L1035). -/
noncomputable def phiO (γ kT t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (R : ι → ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (p.1, phiOMomentum γ kT t p.2 R)

@[simp, grind =]
lemma phiO_apply (γ kT t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (R : ι → ℝ) :
    phiO γ kT t p R = (p.1, phiOMomentum γ kT t p.2 R) := by rfl

/-- Factored square-root form $\sqrt{kT}\,\sqrt{1 - e^{-2\gamma t}}$ of the Piece-O noise scale
when $kT \ge 0$ (matching L1035). -/
theorem phiOMomentum_eq_mul_sqrt (γ : ℝ) {kT : ℝ} (hkT : 0 ≤ kT) (t : ℝ) (P R : ι → ℝ) :
    phiOMomentum γ kT t P R =
      Real.exp (-γ * t) • P +
        (Real.sqrt kT * Real.sqrt (1 - Real.exp (-(2 * γ * t)))) • R := by
  ext j; simp [phiOMomentum_apply, Real.sqrt_mul hkT]

/-- Standard normal product measure $\mathcal{N}(0, I) = \bigotimes_j \mathcal{N}(0, 1)$
driving Piece O (L1038). -/
noncomputable def stdNormalPiMeasure [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1

lemma stdNormalPiMeasure_def [Fintype ι] :
    stdNormalPiMeasure (ι := ι) =
      Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- Product standard normal measure `stdNormalPiMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStdNormalPi [Fintype ι] :
    IsProbabilityMeasure (stdNormalPiMeasure (ι := ι)) := by
  rw [stdNormalPiMeasure_def]; infer_instance

/-- Nonnegativity of the Ornstein–Uhlenbeck variance $kT\,(1 - e^{-2\gamma t})$ when
$\gamma t \ge 0$ and $kT \ge 0$. -/
lemma ouVariance_nonneg {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT) :
    0 ≤ kT * (1 - Real.exp (-(2 * γ * t))) :=
  mul_nonneg hkT (sub_nonneg.mpr (by rw [Real.exp_le_one_iff]; linarith))

private lemma map_ou1D_stdNormal {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT) (p₀ : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun r : ℝ ↦ Real.exp (-γ * t) * p₀ +
        Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) * r) =
      ProbabilityTheory.gaussianReal (Real.exp (-γ * t) * p₀)
        (kT * (1 - Real.exp (-(2 * γ * t)))).toNNReal := by
  let a := Real.exp (-γ * t); let c := Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t))))
  rw [show (fun r : ℝ ↦ a * p₀ + c * r) = (fun u ↦ a * p₀ + u) ∘ (fun r ↦ c * r) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_add]
  congr 1; · ring
  apply NNReal.eq
  rw [mul_one, NNReal.coe_mk, Real.coe_toNNReal _ (ouVariance_nonneg hγt hkT),
    Real.sq_sqrt (ouVariance_nonneg hγt hkT)]

/-- Exact Gaussian transition law of `phiOMomentum` (L1035–1038): when $\mathbf{R} \sim
\mathcal{N}(0, I)$, $\gamma t \ge 0$, and $kT \ge 0$, the momentum update has product Gaussian law
$\bigotimes_j \mathcal{N}(e^{-\gamma t} P_j, kT\,(1 - e^{-2\gamma t}))$. -/
theorem map_phiOMomentum_stdNormal [Fintype ι] {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT)
    (P : ι → ℝ) :
    (stdNormalPiMeasure (ι := ι)).map (phiOMomentum γ kT t P) =
      Measure.pi fun j : ι ↦
        ProbabilityTheory.gaussianReal (Real.exp (-γ * t) * P j)
          (kT * (1 - Real.exp (-(2 * γ * t)))).toNNReal := by
  have hmp := measurePreserving_pi (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)
    (fun j : ι ↦ ProbabilityTheory.gaussianReal (Real.exp (-γ * t) * P j)
      (kT * (1 - Real.exp (-(2 * γ * t)))).toNNReal)
    fun j ↦ ⟨by fun_prop, map_ou1D_stdNormal hγt hkT (P j)⟩
  rw [stdNormalPiMeasure_def, show phiOMomentum γ kT t P = fun (R : ι → ℝ) (j : ι) ↦
    Real.exp (-γ * t) * P j + Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) * R j from
    funext fun R ↦ funext fun j ↦ phiOMomentum_apply γ kT t P R j]
  exact hmp.map_eq

/-- Phase-space transition law of Piece O (L1035–1038): for fixed $(\mathbf{X}, \mathbf{P})$,
pushing `stdNormalPiMeasure` forward through `phiO γ kT t (X, P)` yields
$\delta_{\mathbf{X}} \otimes \bigotimes_j \mathcal{N}(e^{-\gamma t} P_j,
kT\,(1 - e^{-2\gamma t}))$. -/
theorem map_phiO_stdNormal [Fintype ι] {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT)
    (X P : ι → ℝ) :
    (stdNormalPiMeasure (ι := ι)).map (phiO γ kT t (X, P)) =
      (Measure.dirac X).prod (Measure.pi fun j : ι ↦
        ProbabilityTheory.gaussianReal (Real.exp (-γ * t) * P j)
          (kT * (1 - Real.exp (-(2 * γ * t)))).toNNReal) := by
  rw [show phiO γ kT t (X, P) = Prod.mk X ∘ phiOMomentum γ kT t P from rfl,
    ← Measure.map_map (by fun_prop) (measurable_phiOMomentum_right γ kT t P),
    map_phiOMomentum_stdNormal hγt hkT P, ← Measure.dirac_prod]

private lemma measurePreserving_ou1D {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ Real.exp (-γ * t) * q.1 +
        Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) * q.2)
      ((ProbabilityTheory.gaussianReal 0 kT.toNNReal).prod (ProbabilityTheory.gaussianReal 0 1))
      (ProbabilityTheory.gaussianReal 0 kT.toNNReal) := by
  let μ₁ := ProbabilityTheory.gaussianReal 0 kT.toNNReal
  let ν₁ := ProbabilityTheory.gaussianReal 0 1
  let a := Real.exp (-γ * t); let c := Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t))))
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun q : ℝ × ℝ ↦ a * q.1 + c * q.2) =
      (fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ Prod.map (a * ·) (c * ·) from rfl,
    ← Measure.map_map measurable_add (by fun_prop),
    ← Measure.map_prod_map μ₁ ν₁ (by fun_prop) (by fun_prop),
    ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_const_mul]
  change (ProbabilityTheory.gaussianReal (a * 0)
        (NNReal.mk (a ^ 2) (sq_nonneg a) * kT.toNNReal)) ∗
      (ProbabilityTheory.gaussianReal (c * 0) (NNReal.mk (c ^ 2) (sq_nonneg c) * 1)) = μ₁
  rw [ProbabilityTheory.gaussianReal_conv_gaussianReal]
  congr 1; · ring
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_mul, mul_one, NNReal.coe_mk, NNReal.coe_mk,
    Real.coe_toNNReal kT hkT]
  dsimp only [a, c]
  rw [Real.sq_sqrt (ouVariance_nonneg hγt hkT), sq, ← Real.exp_add]; ring_nf

/-- Invariance of the canonical Gaussian momentum measure $\mathcal{N}(0, kT\,I)$ under Piece O:
if $\mathbf{P} \sim \mathcal{N}(0, kT\,I)$ and $\mathbf{R} \sim \mathcal{N}(0, I)$ are independent
($\gamma t \ge 0$, $kT \ge 0$), then `phiOMomentum γ kT t P R` has law $\mathcal{N}(0, kT\,I)$. -/
theorem map_phiOMomentum_gibbs [Fintype ι] {γ kT t : ℝ} (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT) :
    ((lmvdMomentumGibbsMeasure (ι := ι) kT).prod (stdNormalPiMeasure (ι := ι))).map
        (fun q : (ι → ℝ) × (ι → ℝ) ↦ phiOMomentum γ kT t q.1 q.2) =
      lmvdMomentumGibbsMeasure (ι := ι) kT := by
  let μ₁ := ProbabilityTheory.gaussianReal 0 kT.toNNReal
  let ν₁ := ProbabilityTheory.gaussianReal 0 1
  have hmp_zip : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm
      ((lmvdMomentumGibbsMeasure (ι := ι) kT).prod (stdNormalPiMeasure (ι := ι)))
      (Measure.pi fun _ : ι ↦ μ₁.prod ν₁) := by
    rw [lmvdMomentumGibbsMeasure_def, stdNormalPiMeasure_def]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ μ₁) (fun _ ↦ ν₁)).symm
  have hmp_pi : MeasurePreserving
      (fun (z : ι → ℝ × ℝ) (j : ι) ↦ Real.exp (-γ * t) * (z j).1 +
        Real.sqrt (kT * (1 - Real.exp (-(2 * γ * t)))) * (z j).2)
      (Measure.pi fun _ : ι ↦ μ₁.prod ν₁) (lmvdMomentumGibbsMeasure (ι := ι) kT) := by
    rw [lmvdMomentumGibbsMeasure_def]
    exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_ou1D hγt hkT
  exact (hmp_pi.comp hmp_zip).map_eq

/-- Full phase-space invariance of `lmvdPhaseGibbsMeasure V kT` under Piece O when
$\gamma t \ge 0$ and $kT \ge 0$. -/
theorem map_phiO_phaseGibbs [Fintype ι] (V : (ι → ℝ) → ℝ) {γ kT t : ℝ}
    (hγt : 0 ≤ γ * t) (hkT : 0 ≤ kT) :
    ((lmvdPhaseGibbsMeasure V kT).prod (stdNormalPiMeasure (ι := ι))).map
        (fun q : ((ι → ℝ) × (ι → ℝ)) × (ι → ℝ) ↦ phiO γ kT t q.1 q.2) =
      lmvdPhaseGibbsMeasure V kT := by
  rw [lmvdPhaseGibbsMeasure_def]
  let e := MeasurableEquiv.prodAssoc (α := ι → ℝ) (β := ι → ℝ) (γ := ι → ℝ)
  have hmp_assoc := measurePreserving_prodAssoc (mvGibbsMeasure V kT)
    (lmvdMomentumGibbsMeasure (ι := ι) kT) (stdNormalPiMeasure (ι := ι))
  have hm_ou := measurable_phiOMomentum_pair (ι := ι) γ kT t
  rw [show (fun q : ((ι → ℝ) × (ι → ℝ)) × (ι → ℝ) ↦ phiO γ kT t q.1 q.2) =
      (Prod.map id (fun qr : (ι → ℝ) × (ι → ℝ) ↦ phiOMomentum γ kT t qr.1 qr.2)) ∘ e from rfl,
    ← Measure.map_map (measurable_id.prodMap hm_ou) e.measurable, hmp_assoc.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hm_ou, Measure.map_id,
    map_phiOMomentum_gibbs hγt hkT]

end PieceOFlow

/-! ### 3. Splitting Composition, Overdamped Limit $\gamma \to \infty$, and 1D Recovery -/

section SplittingAndOverdampedLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Impulse momentum $\hat{\mathbf{P}}_n = \mathbf{P}_n + s\,\mathbf{F}(\mathbf{X}_n)$ after the
initial Piece-B step of size $s$. -/
noncomputable def lmvdMomentumHat (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (X P : ι → ℝ) : ι → ℝ :=
  (phiB B V kT s (X, P)).2

@[simp, grind =]
lemma lmvdMomentumHat_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (X P : ι → ℝ) :
    lmvdMomentumHat B V kT s X P = P + s • lmvdForce B V kT X := by rfl

/-- Intermediate position $\hat{\mathbf{X}}_n$ after the first Piece-A half-step of length $s/2$
with momentum $\hat{\mathbf{P}}_n$. -/
noncomputable def lmvdPosHat (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (X P : ι → ℝ) : ι → ℝ :=
  phiAPos B (s / 2) X (lmvdMomentumHat B V kT s X P)

@[simp, grind =]
lemma lmvdPosHat_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (X P : ι → ℝ) :
    lmvdPosHat B V kT s X P = phiAPos B (s / 2) X (lmvdMomentumHat B V kT s X P) := by rfl

/-- One full finite-friction splitting step
$\phi_{s/2}^{\mathrm{A}} \circ \phi_s^{\mathrm{O}} \circ \phi_{s/2}^{\mathrm{A}} \circ
\phi_s^{\mathrm{B}}(\mathbf{X}_n, \mathbf{P}_n)$ driven by normal vector $\mathbf{R}_{n+1}$. -/
noncomputable def lmvdFiniteGammaStep (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (γ kT s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (R : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  phiA B (s / 2) (phiO γ kT s (phiA B (s / 2) (phiB B V kT s p)) R)

@[simp, grind =]
lemma lmvdFiniteGammaStep_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (γ kT s : ℝ) (X P R : ι → ℝ) :
    lmvdFiniteGammaStep B V γ kT s (X, P) R =
      (phiAPos B (s / 2) (lmvdPosHat B V kT s X P)
        (phiOMomentum γ kT s (lmvdMomentumHat B V kT s X P) R),
        phiOMomentum γ kT s (lmvdMomentumHat B V kT s X P) R) := by rfl

/-- Overdamped ($\gamma \to \infty$) splitting step with fresh momentum
$\mathbf{P}_{n+1} = \sqrt{kT}\,\mathbf{R}_{n+1}$ and
$\mathbf{X}_{n+1} = \phi_{s/2}^{\mathrm{A}}(\hat{\mathbf{X}}_n, \mathbf{P}_{n+1})$. -/
noncomputable def lmvdOverdampedStep (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (R : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  phiA B (s / 2) (lmvdPosHat B V kT s p.1 p.2, Real.sqrt kT • R)

@[simp, grind =]
lemma lmvdOverdampedStep_apply (B : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (kT s : ℝ) (X P R : ι → ℝ) :
    lmvdOverdampedStep B V kT s (X, P) R =
      (phiAPos B (s / 2) (lmvdPosHat B V kT s X P) (Real.sqrt kT • R), Real.sqrt kT • R) := by
  rfl

end SplittingAndOverdampedLimit

section OverdampedLimitsPure

variable {ι : Type*}

/-- Exponential damping vanishes in the high-friction limit:
$\lim_{\gamma \to \infty} e^{-\gamma s} = 0$ for every $s > 0$. -/
theorem tendsto_exp_neg_mul_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun γ : ℝ ↦ Real.exp (-γ * s)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun γ : ℝ ↦ -(γ * s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hs)
  exact (Real.tendsto_exp_atBot.comp hlin).congr fun γ ↦ by
    dsimp only [Function.comp_def]; ring_nf

/-- Ornstein–Uhlenbeck noise scale converges to $\sqrt{kT}$ in the high-friction limit:
$\lim_{\gamma \to \infty} \sqrt{kT\,(1 - e^{-2\gamma s})} = \sqrt{kT}$ for $s > 0$. -/
theorem tendsto_ouNoiseScale_atTop {s : ℝ} (hs : 0 < s) (kT : ℝ) :
    Tendsto (fun γ : ℝ ↦ Real.sqrt (kT * (1 - Real.exp (-(2 * γ * s))))) atTop
      (𝓝 (Real.sqrt kT)) := by
  have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-(2 * γ * s))) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * s)).congr fun _ ↦ by ring_nf
  have h2 : Tendsto (fun γ : ℝ ↦ kT * (1 - Real.exp (-(2 * γ * s)))) atTop (𝓝 kT) := by
    simpa using (tendsto_const_nhds (x := kT)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
  exact (Real.continuous_sqrt.tendsto kT).comp h2

/-- Pathwise high-friction limit of `phiO`: for every $s > 0$, initial state
$(\mathbf{X}, \mathbf{P})$, and noise vector $\mathbf{R}$,
$\lim_{\gamma \to \infty} \phi_s^{\mathrm{O}}(\mathbf{X}, \mathbf{P})(\mathbf{R}) =
(\mathbf{X}, \sqrt{kT}\,\mathbf{R})$, forgetting $\mathbf{P}$ completely. -/
theorem tendsto_phiO_atTop {s : ℝ} (hs : 0 < s) (kT : ℝ) (X P R : ι → ℝ) :
    Tendsto (fun γ : ℝ ↦ phiO γ kT s (X, P) R) atTop (𝓝 (X, Real.sqrt kT • R)) := by
  refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds (tendsto_pi_nhds.mpr fun j ↦ ?_)
  simp only [phiOMomentum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Tendsto (fun γ : ℝ ↦ Real.exp (-γ * s) * P j) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hs).mul_const (P j)
  simpa using h1.add ((tendsto_ouNoiseScale_atTop hs kT).mul_const (R j))

end OverdampedLimitsPure

section FullStepOverdampedLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pathwise convergence of the full four-stage operator splitting
$\phi_{s/2}^{\mathrm{A}} \circ \phi_s^{\mathrm{O}} \circ \phi_{s/2}^{\mathrm{A}} \circ
\phi_s^{\mathrm{B}}$ to `lmvdOverdampedStep` as $\gamma \to \infty$ when $B$ has
Lipschitz and bounded entries. -/
theorem tendsto_lmvdFiniteGammaStep_atTop {B : (ι → ℝ) → Matrix ι ι ℝ} {K_B M_B : ℝ≥0}
    (hLipB : ∀ i j : ι, LipschitzWith K_B (fun Y ↦ B Y i j))
    (hBoundB : ∀ Y : ι → ℝ, ∀ i j : ι, |B Y i j| ≤ M_B)
    (V : (ι → ℝ) → ℝ) (kT : ℝ) {s : ℝ} (hs : 0 < s) (X P R : ι → ℝ) :
    Tendsto (fun γ : ℝ ↦ lmvdFiniteGammaStep B V γ kT s (X, P) R) atTop
      (𝓝 (lmvdOverdampedStep B V kT s (X, P) R)) := by
  have hmom : Tendsto
      (fun γ : ℝ ↦ phiOMomentum γ kT s (lmvdMomentumHat B V kT s X P) R) atTop
      (𝓝 (Real.sqrt kT • R)) :=
    (continuous_snd.tendsto _).comp
      (tendsto_phiO_atTop hs kT (lmvdPosHat B V kT s X P) (lmvdMomentumHat B V kT s X P) R)
  have hcontA := continuous_phiAPos_momentum hLipB hBoundB
    (lmvdPosHat B V kT s X P) (s := s / 2) (by positivity)
  simp_rw [lmvdFiniteGammaStep_apply, lmvdOverdampedStep_apply]
  exact Filter.Tendsto.prodMk_nhds (((hcontA.tendsto _).comp hmom).congr fun _ ↦ rfl) hmom

end FullStepOverdampedLimit

section OneDimRecovery

/-- One-dimensional matrix field $B(x) = [\sqrt{D(x_0)}]$ on $\mathrm{Fin}\,1$. -/
noncomputable def lmvdMatrix1D (D : ℝ → ℝ) (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt (D (x 0))

@[simp, grind =]
lemma lmvdMatrix1D_apply (D : ℝ → ℝ) (x : Fin 1 → ℝ) (i j : Fin 1) :
    lmvdMatrix1D D x i j = Real.sqrt (D (x 0)) := by rfl

/-- Half-step identity $s / 2 = \sqrt{h / 2}$ when $s = \sqrt{2h}$ and $h \ge 0$. -/
theorem lmvdHalfStep_eq_sqrt_div_two {h : ℝ} (hh : 0 ≤ h) :
    Real.sqrt (2 * h) / 2 = Real.sqrt (h / 2) := by
  rw [Real.sqrt_div hh, Real.sqrt_mul zero_le_two]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [← mul_div_mul_left (Real.sqrt h) (Real.sqrt 2) hne, Real.mul_self_sqrt zero_le_two]

/-- Exact 1D specialization of `lmvdMomentumHat`: on $\iota = \mathrm{Fin}\,1$ with
$B(x) = [\sqrt{D(x_0)}]$ ($D$ differentiable at $x_0$, $D(x_0) > 0$), $s = \sqrt{2h}$ ($h \ge 0$),
and $P_0 = \sqrt{kT}\,w_0$, the impulse coordinate $\hat{P}_0$ equals
`lmvdMomentumHat1D D (fun u ↦ V (fun _ ↦ u)) kT (X 0) h w₀`. -/
theorem lmvdMomentumHat_fin_one_eq_lmvdMomentumHat1D {D : ℝ → ℝ} (V : (Fin 1 → ℝ) → ℝ)
    (kT : ℝ) (X : Fin 1 → ℝ) {h : ℝ} (w₀ : ℝ)
    (hh : 0 ≤ h) (hD_pos : 0 < D (X 0)) (hD_diff : DifferentiableAt ℝ D (X 0)) :
    lmvdMomentumHat (lmvdMatrix1D D) V kT (Real.sqrt (2 * h)) X
        (fun _ ↦ Real.sqrt kT * w₀) 0 =
      lmvdMomentumHat1D D (fun u ↦ V (fun _ ↦ u)) kT (X 0) h w₀ := by
  have hupd_eq : ∀ u : ℝ, Function.update X 0 u = (fun _ : Fin 1 ↦ u) := fun u ↦ by
    ext k; rw [Subsingleton.elim k 0, Function.update_self]
  have hcpV : ProbabilityTheory.coordPartial 0 V X = deriv (fun u ↦ V (fun _ ↦ u)) (X 0) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]; simp_rw [hupd_eq]
  have hdivB : rowMatrixDiv (fun z ↦ (lmvdMatrix1D D z)ᵀ) X 0 =
      deriv D (X 0) / (2 * Real.sqrt (D (X 0))) := by
    rw [rowMatrixDiv_apply, Fin.sum_univ_one, ProbabilityTheory.coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ (lmvdMatrix1D D (Function.update X 0 t))ᵀ 0 0) =
        (fun z ↦ Real.sqrt z) ∘ D := funext fun _ ↦ by simp
    rw [hfun, ((Real.hasDerivAt_sqrt hD_pos.ne').comp (X 0) hD_diff.hasDerivAt).deriv]; ring
  rw [lmvdMomentumHat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lmvdForce_apply,
    Fin.sum_univ_one, lmvdMatrix1D_apply, hcpV, hdivB, lmvdMomentumHat1D_apply]
  have hmul_sqrt : Real.sqrt (2 * h) * Real.sqrt (D (X 0)) = Real.sqrt (2 * h * D (X 0)) := by
    rw [← Real.sqrt_mul (by positivity)]
  have hdiv_sqrt : Real.sqrt (2 * h) * (deriv D (X 0) / (2 * Real.sqrt (D (X 0)))) =
      Real.sqrt (h / (2 * D (X 0))) * deriv D (X 0) := by
    rw [Real.sqrt_div hh, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hneD : Real.sqrt (D (X 0)) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    calc (Real.sqrt 2 * Real.sqrt h) * (deriv D (X 0) / (2 * Real.sqrt (D (X 0))))
        = (Real.sqrt 2 * Real.sqrt h) *
            (deriv D (X 0) / (Real.sqrt 2 * Real.sqrt 2 * Real.sqrt (D (X 0)))) := by rw [← h2]
      _ = (Real.sqrt h / (Real.sqrt 2 * Real.sqrt (D (X 0)))) * deriv D (X 0) := by
            field_simp [hne2, hneD]
  linear_combination
    -deriv (fun u ↦ V (fun _ ↦ u)) (X 0) * hmul_sqrt + kT * hdiv_sqrt

/-- Exact 1D equivalence for the two Piece-A ODE half-steps: for $s = \sqrt{2h}$ ($h \ge 0$), a
scalar curve $y : \mathbb{R} \to \mathbb{R}$ solves $y(0) = x_0$ and
$\mathrm{d}y/\mathrm{d}t = \sqrt{D(y(t))}\,p$ on $[0, \sqrt{h/2}]$ if and only if
$t \mapsto (\text{fun } \_ \mapsto y(t))$ solves `IsPieceATrajectoryOn` on $[0, s/2]$. -/
theorem isPieceATrajectoryOn_fin_one_iff {D : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (x₀ p : ℝ) (y : ℝ → ℝ) :
    IsPieceATrajectoryOn (lmvdMatrix1D D) (fun _ ↦ x₀) (fun _ ↦ p)
        (Real.sqrt (2 * h) / 2) (fun t _ ↦ y t) ↔
      (y 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 (Real.sqrt (h / 2)),
        HasDerivWithinAt y (Real.sqrt (D (y t)) * p) (Set.Icc 0 (Real.sqrt (h / 2))) t) := by
  rw [isPieceATrajectoryOn_iff, lmvdHalfStep_eq_sqrt_div_two hh]
  refine and_congr ⟨fun h0 ↦ congrFun h0 0, fun h0 ↦ funext fun _ ↦ h0⟩
    (forall₂_congr fun t _ ↦ ?_)
  rw [hasDerivWithinAt_pi]
  exact ⟨fun hd ↦ by simpa [lmvdPieceAVelocity_apply, lmvdMatrix1D_apply] using hd 0,
    fun hd i ↦ by
      rw [Subsingleton.elim i 0]
      simpa [lmvdPieceAVelocity_apply, lmvdMatrix1D_apply] using hd⟩

/-- Second half-step velocity identity: when $kT \ge 0$,
`lmvdPieceAVelocity (lmvdMatrix1D D) (fun _ ↦ Real.sqrt kT * w₁) (fun _ ↦ x) 0` equals
$\sqrt{kT\,D(x)}\,w_1$. -/
theorem lmvdPieceAVelocity_fin_one_fresh_momentum {D : ℝ → ℝ} {kT x : ℝ} (w₁ : ℝ)
    (hkT : 0 ≤ kT) :
    lmvdPieceAVelocity (lmvdMatrix1D D) (fun _ ↦ Real.sqrt kT * w₁) (fun _ ↦ x) 0 =
      Real.sqrt (kT * D x) * w₁ := by
  simp only [lmvdPieceAVelocity_apply, Fin.sum_univ_one, lmvdMatrix1D_apply]
  rw [← mul_assoc, mul_comm (Real.sqrt (D x)) (Real.sqrt kT), ← Real.sqrt_mul hkT]

end OneDimRecovery

end Papers.arxiv_2307_02913
