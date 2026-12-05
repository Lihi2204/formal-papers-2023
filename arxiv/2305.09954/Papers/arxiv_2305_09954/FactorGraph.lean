module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2305_09954.NoiseCorrelation
public import Papers.arxiv_2305_09954.PudGraph
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Hierarchical SBL Posterior Factorization (`arXiv:2305.09954`)

Hierarchical sparse Bayesian learning (SBL) prior marginalization, Table I factor node potentials,
PUD factor-graph vs. exact correlated joint a posteriori factorizations, zero-cross-correlation and
synchronous reductions, asynchronous non-factorization, and concrete witnesses from Zhaoji Zhang,
Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random
Access: Receiver Design with Partially Uni-Directional Message Passing and Interference Suppression
Analysis"*, `arXiv:2305.09954v1` (`WCL.tex`, Sections III-A–B &
III-E, Eqs. (4)–(5), Eq. (7), Table I; CC0 1.0).

## Main declarations

* `cnormalPDF`, `cnormalPDF_def`, `cnormalPDF_eq`, `cnormalPDF_of_nonpos`, `cnormalPDF_pos`,
  `cnormalPDF_nonneg`, `integral_cnormalPDF_eq_one`, `gammaPDFReal`, `gammaPDFReal_def`,
  `gammaPDFReal_eq`: scalar circularly symmetric complex Gaussian and Gamma PDFs.
* `fnLambda`, `fnObs`, `fnPriorH`, `fnPriorGamma`, `pudFacPotential`: Table I
  factor node potentials and mapping from `PudFacNode K M L_p`.
* `jointPosteriorUnnorm`, `jointPosteriorUnnorm_def`, `filterLikelihood_factorization`,
  `jointPosteriorUnnorm_factorization`: PUD factor-graph / collapsed synchronous unnormalized
  posterior using diagonal observation covariance `lam⁻¹ • 1`.
* `trueAntennaLikelihood`, `trueJointPosteriorUnnorm`, `trueJointPosteriorUnnorm_factorization`,
  `trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_zeroCrossCorr`,
  `not_trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_sync`,
  `trueJointPosteriorUnnorm_ne_jointPosteriorUnnorm_of_crossCorr`: exact per-antenna correlated
  likelihood and Eq. (5)(d) hierarchical SBL posterior, zero-cross-correlation
  equality (incl. collapsed `K = 1` synchronous filtering), uncollapsed `K ≥ 2` synchronous
  singularity/inequality, and asynchronous cross-correlation inequality.
* `integral_fnPriorH_mul_fnPriorGamma`, `integral_blockPriorH_mul_fnPriorGamma`,
  `integral_matrixPriorH_mul_priorGamma`, `factorGraph_concrete_witness`: scalar, row-sparse, and
  `K × M` matrix SBL marginalization (Eq. 4 `\label{threelayer}`) and `K = 3, M = 2, L_p = 4`
  concrete witness.
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

/-! ### 1. Scalar Complex Gaussian and Gamma Probability Density Functions -/

/-- Scalar circularly symmetric complex Gaussian probability density function
$\mathcal{CN}(x; \mu, v)$ defined via `TauCeti.Probability.properComplexGaussianPDFReal`
on `Unit → ℂ`. -/
noncomputable def cnormalPDF (μ : ℂ) (v : ℝ) (x : ℂ) : ℝ :=
  TauCeti.Probability.properComplexGaussianPDFReal
    (fun _ : Unit ↦ μ) (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) (fun _ ↦ x)

/-- Definitional unfolding of `cnormalPDF`. -/
theorem cnormalPDF_def (μ : ℂ) (v : ℝ) (x : ℂ) :
    cnormalPDF μ v x = TauCeti.Probability.properComplexGaussianPDFReal
      (fun _ : Unit ↦ μ) (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) (fun _ ↦ x) := rfl

private lemma diagonal_posDef_iff_pos {ι : Type*} [DecidableEq ι] (v : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).PosDef ↔ ∀ i, 0 < v i := by
  rw [Matrix.posDef_diagonal_iff]; exact forall_congr' fun i ↦ by rw [Complex.pos_iff]; simp

private lemma unit_cov_eq_diagonal (v : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) = Matrix.diagonal fun _ : Unit ↦ (v : ℂ) := by ext; simp

private lemma diag_inv_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal fun i ↦ (v i : ℂ))⁻¹ = Matrix.diagonal fun i ↦ (v i : ℂ)⁻¹ := by
  apply Matrix.inv_eq_left_inv; rw [Matrix.diagonal_mul_diagonal]
  ext; simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_ne_zero.mpr (hv _)]

private lemma complex_star_mul_inv_mul_re (z : ℂ) (v : ℝ) :
    (star z * ((v : ℂ)⁻¹ * z)).re = Complex.normSq z / v := by
  have hns : (Complex.normSq z : ℂ) = z * star z := (Complex.mul_conj z).symm
  rw [show star z * ((v : ℂ)⁻¹ * z) = ((Complex.normSq z / v : ℝ) : ℂ) by
    push_cast; rw [hns]; ring, Complex.ofReal_re]

/-- Closed-form formula for the scalar complex Gaussian PDF at positive variance `v`. -/
theorem cnormalPDF_eq {μ : ℂ} {v : ℝ} (hv : 0 < v) (x : ℂ) :
    cnormalPDF μ v x = Real.exp (-Complex.normSq (x - μ) / v) / (Real.pi * v) := by
  have hC : (Matrix.diagonal fun _ : Unit ↦ (v : ℂ)).PosDef :=
    (diagonal_posDef_iff_pos _).mpr fun _ ↦ hv
  rw [cnormalPDF_def, unit_cov_eq_diagonal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC,
    diag_inv_ofReal (fun _ : Unit ↦ v) (fun _ ↦ hv.ne')]
  simp only [Matrix.det_diagonal, Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
    Complex.ofReal_re, dotProduct, Finset.sum_singleton, Pi.sub_apply, Pi.star_apply,
    Matrix.mulVec_diagonal, complex_star_mul_inv_mul_re, Fintype.card_unit, pow_one, neg_div]

/-- The scalar complex Gaussian PDF vanishes for nonpositive variance. -/
@[simp]
theorem cnormalPDF_of_nonpos {μ : ℂ} {v : ℝ} (hv : v ≤ 0) (x : ℂ) : cnormalPDF μ v x = 0 := by
  rw [cnormalPDF_def, unit_cov_eq_diagonal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_not_posDef _ _ (by
      rw [diagonal_posDef_iff_pos]; exact fun h ↦ (not_lt_of_ge hv) (h ()))]

/-- The scalar complex Gaussian PDF is strictly positive at positive variance. -/
theorem cnormalPDF_pos {μ : ℂ} {v : ℝ} (hv : 0 < v) (x : ℂ) : 0 < cnormalPDF μ v x := by
  rw [cnormalPDF_eq hv x]; positivity

/-- The scalar complex Gaussian PDF is everywhere nonnegative. -/
@[simp]
theorem cnormalPDF_nonneg (μ : ℂ) (v : ℝ) (x : ℂ) : 0 ≤ cnormalPDF μ v x :=
  TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _

/-- The scalar complex Gaussian PDF integrates to `1` over `ℂ` at positive variance. -/
@[simp]
theorem integral_cnormalPDF_eq_one {μ : ℂ} {v : ℝ} (hv : 0 < v) :
    ∫ x : ℂ, cnormalPDF μ v x = 1 := by
  have hint : ∫ x : ℂ, cnormalPDF μ v x = ∫ z : Unit → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ μ) (Matrix.diagonal fun _ : Unit ↦ (v : ℂ)) z := by
    simp_rw [cnormalPDF_def, unit_cov_eq_diagonal]
    exact (volume_preserving_funUnique Unit ℂ).symm.integral_comp' _
  rw [hint, TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _
    ((diagonal_posDef_iff_pos _).mpr fun _ ↦ hv)]

/-- Real-valued Gamma probability density function `Gam(x; α, β)` with shape `α` and rate `β`. -/
noncomputable def gammaPDFReal (α β x : ℝ) : ℝ := ProbabilityTheory.gammaPDFReal α β x

/-- Definitional unfolding of `gammaPDFReal`. -/
theorem gammaPDFReal_def (α β x : ℝ) :
    gammaPDFReal α β x = ProbabilityTheory.gammaPDFReal α β x := rfl

/-- Closed-form formula for `gammaPDFReal` on positive arguments. -/
theorem gammaPDFReal_eq {α β x : ℝ} (hx : 0 < x) :
    gammaPDFReal α β x = β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x)) := by
  rw [gammaPDFReal_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]

/-! ### 2. Factor Node Potentials, PUD Joint Posterior, and SBL Marginal Prior -/

/-- Noise-precision factor node potential $f_\lambda(\lambda) = \lambda^{-1}$. -/
noncomputable def fnLambda (lam : ℝ) : ℝ := lam⁻¹

/-- Definitional unfolding of `fnLambda`. -/
theorem fnLambda_def (lam : ℝ) : fnLambda lam = lam⁻¹ := rfl

/-- Observation likelihood factor node potential
$f_{y(l)}^{m,k}(z_l^{m,k}, \lambda_k) = \mathcal{CN}(y_k^m(l); z_l^{m,k}, \lambda_k^{-1})$. -/
noncomputable def fnObs (y z : ℂ) (lam : ℝ) : ℝ := cnormalPDF z lam⁻¹ y

/-- Definitional unfolding of `fnObs`. -/
theorem fnObs_def (y z : ℂ) (lam : ℝ) : fnObs y z lam = cnormalPDF z lam⁻¹ y := rfl

/-- Channel prior factor node potential
$f_h^{m,k}(h_k^m, \gamma_k) = \mathcal{CN}(h_k^m; 0, \gamma_k^{-1})$. -/
noncomputable def fnPriorH (h : ℂ) (gamma : ℝ) : ℝ := cnormalPDF 0 gamma⁻¹ h

/-- Definitional unfolding of `fnPriorH`. -/
theorem fnPriorH_def (h : ℂ) (gamma : ℝ) : fnPriorH h gamma = cnormalPDF 0 gamma⁻¹ h := rfl

/-- Hyperparameter Gamma prior factor node potential
$f_\gamma^k(\gamma_k, \epsilon) = \mathrm{Gam}(\gamma_k; \epsilon, \eta)$. -/
noncomputable def fnPriorGamma (gamma eps eta : ℝ) : ℝ := gammaPDFReal eps eta gamma

/-- Definitional unfolding of `fnPriorGamma`. -/
theorem fnPriorGamma_def (gamma eps eta : ℝ) :
    fnPriorGamma gamma eps eta = gammaPDFReal eps eta gamma := rfl

/-- PUD factor-graph / collapsed synchronous unnormalized joint posterior density
$p(\{\bm{Y}^m\} | \bm{H}, \lambda) p(\bm{H} | \bm{\gamma}) p(\bm{\gamma}) p(\lambda)$ using
isotropic diagonal observation covariance $\lambda^{-1} \bm{I}_{M K L_p}$ across all
`(m, k, l)` (treating matched-filter outputs across users as conditionally independent). -/
noncomputable def jointPosteriorUnnorm {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (lam eps eta : ℝ) : ℝ :=
  lam⁻¹ *
    TauCeti.Probability.properComplexGaussianPDFReal
      (fun p : Fin M × Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar p.2.1 p.2.2 k' * H k' p.1)
      ((lam⁻¹ : ℂ) • (1 : Matrix (Fin M × Fin K × Fin L_p) (Fin M × Fin K × Fin L_p) ℂ))
      (fun p : Fin M × Fin K × Fin L_p ↦ Y p.1 p.2.1 p.2.2) *
    TauCeti.Probability.properComplexGaussianPDFReal
      (fun _ : Fin K × Fin M ↦ (0 : ℂ))
      (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ))
      (fun p : Fin K × Fin M ↦ H p.1 p.2) *
    ∏ k : Fin K, gammaPDFReal eps eta (gamma k)

/-- Definitional unfolding of the PUD factor-graph / synchronous unnormalized posterior
`jointPosteriorUnnorm`. -/
theorem jointPosteriorUnnorm_def {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (lam eps eta : ℝ) :
    jointPosteriorUnnorm Y Pbar H gamma lam eps eta =
      lam⁻¹ * TauCeti.Probability.properComplexGaussianPDFReal
          (fun p : Fin M × Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar p.2.1 p.2.2 k' * H k' p.1)
          ((lam⁻¹ : ℂ) • (1 : Matrix (Fin M × Fin K × Fin L_p) (Fin M × Fin K × Fin L_p) ℂ))
          (fun p : Fin M × Fin K × Fin L_p ↦ Y p.1 p.2.1 p.2.2) *
        TauCeti.Probability.properComplexGaussianPDFReal (fun _ : Fin K × Fin M ↦ (0 : ℂ))
          (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ))
          (fun p : Fin K × Fin M ↦ H p.1 p.2) * ∏ k : Fin K, gammaPDFReal eps eta (gamma k) := rfl

private lemma properComplexGaussianPDFReal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (v : ι → ℝ) (x : ι → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal μ (Matrix.diagonal fun i ↦ (v i : ℂ)) x =
      ∏ i : ι, cnormalPDF (μ i) (v i) (x i) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (v i : ℂ)
  change TauCeti.Probability.properComplexGaussianPDFReal μ C x = _
  by_cases hv : ∀ i, 0 < v i
  · have hC : C.PosDef := (diagonal_posDef_iff_pos v).mpr hv
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef μ x hC,
      show C.det.re = ∏ i : ι, v i by
        change (Matrix.diagonal fun i ↦ (v i : ℂ)).det.re = ∏ i : ι, v i
        rw [Matrix.det_diagonal, show (∏ i : ι, (v i : ℂ)) = ((∏ i : ι, v i : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re],
      show Real.pi ^ Fintype.card ι * (∏ i : ι, v i) = ∏ i : ι, (Real.pi * v i) by
        rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib],
      show (star (x - μ) ⬝ᵥ C⁻¹.mulVec (x - μ)).re =
          ∑ i : ι, Complex.normSq (x i - μ i) / v i by
        rw [show C⁻¹ = Matrix.diagonal fun i ↦ (v i : ℂ)⁻¹ from
          diag_inv_ofReal v (fun i ↦ (hv i).ne')]
        simp only [dotProduct, Pi.sub_apply, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ complex_star_mul_inv_mul_re (x i - μ i) (v i),
      ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [cnormalPDF_eq (hv i) (x i), neg_div]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hv
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_not_posDef μ x (by
      change ¬ (Matrix.diagonal fun i ↦ (v i : ℂ)).PosDef; rw [diagonal_posDef_iff_pos]; exact hv)]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
      (cnormalPDF_of_nonpos (not_lt.mp hi₀) (x i₀))).symm

/-- Per-filter likelihood factorization $p(\bm{y}^m_k \mid \bm{h}^m, \lambda) =
\prod_{l=1}^{L_p} \mathcal{CN}(y^m_k(l); (\bar{\bm{p}}^l_k)^T \bm{h}^m, \lambda^{-1})$
(Eq. 7 of `WCL.tex`, line 200). -/
theorem filterLikelihood_factorization {K L_p : ℕ}
    (y : Fin L_p → ℂ) (Pbar : Fin L_p → Fin K → ℂ) (h : Fin K → ℂ) (lam : ℝ) :
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun l : Fin L_p ↦ ∑ k' : Fin K, Pbar l k' * h k')
        ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)) y =
      ∏ l : Fin L_p, fnObs (y l) (∑ k' : Fin K, Pbar l k' * h k') lam := by
  rw [show ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)) =
      Matrix.diagonal fun _ : Fin L_p ↦ ((lam⁻¹ : ℝ) : ℂ) by
    ext i j; simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply],
    properComplexGaussianPDFReal_diagonal]; rfl

/-- Factorization of the PUD factor-graph / synchronous unnormalized posterior
`jointPosteriorUnnorm` into the product of Table I factor node potentials over antennas, users, and
pilot symbols. -/
theorem jointPosteriorUnnorm_factorization {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (lam eps eta : ℝ) :
    jointPosteriorUnnorm Y Pbar H gamma lam eps eta =
      fnLambda lam *
        (∏ m : Fin M, ∏ k : Fin K, ∏ l : Fin L_p,
          fnObs (Y m k l) (∑ k' : Fin K, Pbar k l k' * H k' m) lam) *
        (∏ k : Fin K, ∏ m : Fin M, fnPriorH (H k m) (gamma k)) *
        (∏ k : Fin K, fnPriorGamma (gamma k) eps eta) := by
  rw [jointPosteriorUnnorm_def,
    show ((lam⁻¹ : ℂ) •
      (1 : Matrix (Fin M × Fin K × Fin L_p) (Fin M × Fin K × Fin L_p) ℂ)) =
      Matrix.diagonal fun _ : Fin M × Fin K × Fin L_p ↦ ((lam⁻¹ : ℝ) : ℂ) by
      ext i j; simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply],
    show (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ)) =
      Matrix.diagonal fun p : Fin K × Fin M ↦ (((gamma p.1)⁻¹ : ℝ) : ℂ) by
      ext i j; simp [Matrix.diagonal_apply],
    properComplexGaussianPDFReal_diagonal, properComplexGaussianPDFReal_diagonal]
  simp only [Fintype.prod_prod_type]; rfl

/-- Multi-antenna row-sparse marginalization of the hierarchical Gaussian–Gamma SBL prior over the
shared user precision `γ > 0` across `M` receive antennas (Eq. 4 of `WCL.tex`), yielding the
heavy-tailed block Student-$t$ marginal prior density. -/
theorem integral_blockPriorH_mul_fnPriorGamma {M : ℕ} (h : Fin M → ℂ) {eps eta : ℝ}
    (heps : 0 < eps) (heta : 0 < eta) :
    ∫ gamma in Set.Ioi (0 : ℝ),
        (∏ m : Fin M, fnPriorH (h m) gamma) * fnPriorGamma gamma eps eta =
      (eta ^ eps * Real.Gamma (eps + M)) / (Real.pi ^ M * Real.Gamma eps) *
        (eta + ∑ m : Fin M, Complex.normSq (h m)) ^ (-(eps + M)) := by
  set S : ℝ := ∑ m : Fin M, Complex.normSq (h m)
  have hcongr : Set.EqOn
      (fun gamma : ℝ ↦ (∏ m : Fin M, fnPriorH (h m) gamma) * fnPriorGamma gamma eps eta)
      (fun gamma : ℝ ↦ (eta ^ eps / (Real.pi ^ M * Real.Gamma eps)) *
        (gamma ^ ((eps + M) - 1) * Real.exp (-((eta + S) * gamma)))) (Set.Ioi 0) := by
    intro gamma hgamma; dsimp only
    have hg : (0 : ℝ) < gamma := hgamma
    have hprod : (∏ m : Fin M, fnPriorH (h m) gamma) =
        (gamma ^ M / Real.pi ^ M) * Real.exp (-(S * gamma)) := by
      simp_rw [show ∀ m : Fin M, fnPriorH (h m) gamma =
          (gamma / Real.pi) * Real.exp (-(Complex.normSq (h m) * gamma)) from fun m ↦ by
        rw [fnPriorH_def, cnormalPDF_eq (inv_pos.mpr hg) (h m)]
        simp only [sub_zero, div_inv_eq_mul]
        have hg0 : gamma ≠ 0 := hg.ne'; have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_div_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
    rw [hprod, fnPriorGamma_def, gammaPDFReal_eq hg,
      show gamma ^ ((eps + (M : ℝ)) - 1) = gamma ^ M * gamma ^ (eps - 1) by
        rw [show (eps + (M : ℝ)) - 1 = (M : ℝ) + (eps - 1) by ring, Real.rpow_add hg,
          Real.rpow_natCast]]
    have hexp : Real.exp (-(S * gamma)) * Real.exp (-(eta * gamma)) =
        Real.exp (-((eta + S) * gamma)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (eta ^ eps / (Real.pi ^ M * Real.Gamma eps)) *
      (gamma ^ M * gamma ^ (eps - 1)) * hexp
  have hb : 0 < eta + S :=
    add_pos_of_pos_of_nonneg heta (Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg (h m))
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (add_pos_of_pos_of_nonneg heps (Nat.cast_nonneg M)) hb,
    one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
  ring

/-- Marginalization of the hierarchical Gaussian–Gamma SBL prior over precision `γ > 0`,
yielding the heavy-tailed Student-$t$ marginal prior density (Eq. 4 of `WCL.tex`). -/
theorem integral_fnPriorH_mul_fnPriorGamma (h : ℂ) {eps eta : ℝ}
    (heps : 0 < eps) (heta : 0 < eta) :
    ∫ gamma in Set.Ioi (0 : ℝ), fnPriorH h gamma * fnPriorGamma gamma eps eta =
      (eta ^ eps * Real.Gamma (eps + 1)) / (Real.pi * Real.Gamma eps) *
        (eta + Complex.normSq h) ^ (-(eps + 1)) := by
  simpa using integral_blockPriorH_mul_fnPriorGamma (M := 1) (fun _ ↦ h) heps heta

/-- Full $K \times M$ matrix hierarchical Gaussian–Gamma SBL prior marginalization across all $K$
users and $M$ receive antennas (Eq. (4) `\label{threelayer}` of `WCL.tex`). -/
theorem integral_matrixPriorH_mul_priorGamma {K M : ℕ} (H : Fin K → Fin M → ℂ)
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    (∏ k : Fin K, ∫ gamma in Set.Ioi (0 : ℝ),
        (∏ m : Fin M, fnPriorH (H k m) gamma) * fnPriorGamma gamma eps eta) =
      ((eta ^ eps * Real.Gamma (eps + M)) / (Real.pi ^ M * Real.Gamma eps)) ^ K *
        ∏ k : Fin K, (eta + ∑ m : Fin M, Complex.normSq (H k m)) ^ (-(eps + M)) := by
  rw [Finset.prod_congr rfl fun k _ ↦ integral_blockPriorH_mul_fnPriorGamma (H k) heps heta,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. PUD Factor Node Potentials and Exact Correlated SBL Posterior -/

/-- Factor-node potential mapping each node of `PudFacNode K M L_p` (`PudGraph.lean`) to its
Table I (`\label{FNMeaning}`, lines 244–255 of `WCL.tex`) potential function. -/
noncomputable def pudFacPotential {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (z : Fin M → Fin K → Fin L_p → ℂ) (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ)
    (lam eps eta : ℝ) : PudFacNode K M L_p → ℝ
  | .fLam => fnLambda lam | .fY m k l => fnObs (Y m k l) (z m k l) lam
  | .fDelta m k l =>
      by classical exact if z m k l = ∑ k' : Fin K, Pbar k l k' * H k' m then 1 else 0
  | .fH m k => fnPriorH (H k m) (gamma k) | .fGamma k => fnPriorGamma (gamma k) eps eta

/-- Definitional unfolding of `pudFacPotential`. -/
theorem pudFacPotential_def {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (z : Fin M → Fin K → Fin L_p → ℂ) (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ)
    (lam eps eta : ℝ) (f : PudFacNode K M L_p) :
    pudFacPotential Y Pbar z H gamma lam eps eta f = match f with
      | .fLam => fnLambda lam | .fY m k l => fnObs (Y m k l) (z m k l) lam
      | .fDelta m k l =>
          by classical exact if z m k l = ∑ k' : Fin K, Pbar k l k' * H k' m then 1 else 0
      | .fH m k => fnPriorH (H k m) (gamma k) | .fGamma k => fnPriorGamma (gamma k) eps eta := by
  cases f <;> rfl

private lemma pudFacEquiv_symm_eq {K M L_p : ℕ} :
    (∀ u : Unit, (pudFacEquiv K M L_p).symm (.inl u) = .fLam) ∧
    (∀ m k l, (pudFacEquiv K M L_p).symm (.inr (.inl (m, k, l))) = .fY m k l) ∧
    (∀ m k l, (pudFacEquiv K M L_p).symm (.inr (.inr (.inl (m, k, l)))) = .fDelta m k l) ∧
    (∀ m k, (pudFacEquiv K M L_p).symm (.inr (.inr (.inr (.inl (m, k))))) = .fH m k) ∧
    (∀ k, (pudFacEquiv K M L_p).symm (.inr (.inr (.inr (.inr k)))) = .fGamma k) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Product of `pudFacPotential` over `PudFacNode K M L_p` on the equality manifold
`z m k l = ∑ k', Pbar k l k' * H k' m` equals `jointPosteriorUnnorm`. -/
theorem prod_pudFacPotential_eq_jointPosteriorUnnorm {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (lam eps eta : ℝ) :
    (∏ f : PudFacNode K M L_p, pudFacPotential Y Pbar
      (fun m k l ↦ ∑ k' : Fin K, Pbar k l k' * H k' m) H gamma lam eps eta f) =
      jointPosteriorUnnorm Y Pbar H gamma lam eps eta := by
  rw [Fintype.prod_equiv (pudFacEquiv K M L_p) _ (fun x ↦ pudFacPotential Y Pbar
      (fun m k l ↦ ∑ k' : Fin K, Pbar k l k' * H k' m) H gamma lam eps eta
      ((pudFacEquiv K M L_p).symm x)) (fun f ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_unique, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [pudFacEquiv_symm_eq.1, pudFacEquiv_symm_eq.2.1, pudFacEquiv_symm_eq.2.2.1,
    pudFacEquiv_symm_eq.2.2.2.1, pudFacEquiv_symm_eq.2.2.2.2, pudFacPotential, ↓reduceIte,
    Finset.prod_const_one, jointPosteriorUnnorm_factorization]
  simp_rw [Fintype.prod_prod_type]
  rw [Finset.prod_comm (f := fun (x : Fin M) (y : Fin K) ↦ fnPriorH (H y x) (gamma y))]
  ring

/-- Exact per-antenna multivariate proper complex Gaussian likelihood
$p(\bm{Y}^m \mid \bm{h}^m, \lambda)$ with correlated noise covariance $\lambda^{-1} \bm{\Sigma}$
(`WCL.tex`, Eq. (5)(d) `\label{APP}` and Section III-B, line 215). -/
noncomputable def trueAntennaLikelihood {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (w : PulseWaveform T_s) (τ : Fin K → ℝ) (lam : ℝ) (m : Fin M) : ℝ :=
  TauCeti.Probability.properComplexGaussianPDFReal
    (fun kl : Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar kl.1 kl.2 k' * H k' m)
    (noiseCovMatrix w τ lam⁻¹) (fun kl : Fin K × Fin L_p ↦ Y m kl.1 kl.2)

/-- Definitional unfolding of `trueAntennaLikelihood`. -/
theorem trueAntennaLikelihood_def {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (w : PulseWaveform T_s) (τ : Fin K → ℝ) (lam : ℝ) (m : Fin M) :
    trueAntennaLikelihood Y Pbar H w τ lam m = TauCeti.Probability.properComplexGaussianPDFReal
      (fun kl : Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar kl.1 kl.2 k' * H k' m)
      (noiseCovMatrix w τ lam⁻¹) (fun kl : Fin K × Fin L_p ↦ Y m kl.1 kl.2) := rfl

/-- Exact hierarchical SBL unnormalized joint posterior density
$p(\lambda) \prod_{m=1}^M p(\bm{Y}^m \mid \bm{h}^m, \lambda) p(\bm{H} \mid \bm{\gamma})
p(\bm{\gamma})$ using `trueAntennaLikelihood` across antennas (Eq. (5)(d) `\label{APP}`). -/
noncomputable def trueJointPosteriorUnnorm {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (lam eps eta : ℝ) : ℝ :=
  lam⁻¹ * (∏ m : Fin M, trueAntennaLikelihood Y Pbar H w τ lam m) *
    TauCeti.Probability.properComplexGaussianPDFReal (fun _ : Fin K × Fin M ↦ (0 : ℂ))
      (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ))
      (fun p : Fin K × Fin M ↦ H p.1 p.2) * ∏ k : Fin K, gammaPDFReal eps eta (gamma k)

/-- Definitional unfolding of `trueJointPosteriorUnnorm`. -/
theorem trueJointPosteriorUnnorm_def {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (lam eps eta : ℝ) :
    trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta =
      lam⁻¹ * (∏ m : Fin M, trueAntennaLikelihood Y Pbar H w τ lam m) *
        TauCeti.Probability.properComplexGaussianPDFReal (fun _ : Fin K × Fin M ↦ (0 : ℂ))
          (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ))
          (fun p : Fin K × Fin M ↦ H p.1 p.2) * ∏ k : Fin K, gammaPDFReal eps eta (gamma k) := rfl

/-- Exact Eq. (5)(d) factorization of `trueJointPosteriorUnnorm`. -/
theorem trueJointPosteriorUnnorm_factorization {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (lam eps eta : ℝ) :
    trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta =
      fnLambda lam * (∏ m : Fin M, trueAntennaLikelihood Y Pbar H w τ lam m) *
        (∏ k : Fin K, ∏ m : Fin M, fnPriorH (H k m) (gamma k)) *
        (∏ k : Fin K, fnPriorGamma (gamma k) eps eta) := by
  rw [trueJointPosteriorUnnorm_def,
    show (Matrix.diagonal fun p : Fin K × Fin M ↦ ((gamma p.1)⁻¹ : ℂ)) =
      Matrix.diagonal fun p : Fin K × Fin M ↦ (((gamma p.1)⁻¹ : ℝ) : ℂ) by
      ext i j; simp [Matrix.diagonal_apply], properComplexGaussianPDFReal_diagonal]
  simp only [Fintype.prod_prod_type]; rfl

private lemma prior_prod_pos {K M : ℕ} (H : Fin K → Fin M → ℂ) {gamma : Fin K → ℝ}
    (hgam : ∀ k, 0 < gamma k) {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    0 < (∏ k : Fin K, ∏ m : Fin M, fnPriorH (H k m) (gamma k)) *
      (∏ k : Fin K, fnPriorGamma (gamma k) eps eta) := by
  refine mul_pos (Finset.prod_pos fun k _ ↦ Finset.prod_pos fun _ _ ↦
    cnormalPDF_pos (inv_pos.mpr (hgam k)) _) (Finset.prod_pos fun k _ ↦ ?_)
  rw [fnPriorGamma_def, gammaPDFReal_eq (hgam k)]
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos heta eps) (Real.Gamma_pos_of_pos heps))
    (Real.rpow_pos_of_pos (hgam k) (eps - 1))) (Real.exp_pos _)

private lemma jointPosteriorUnnorm_pos {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) {gamma : Fin K → ℝ} (hgam : ∀ k, 0 < gamma k)
    {lam eps eta : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (heta : 0 < eta) :
    0 < jointPosteriorUnnorm Y Pbar H gamma lam eps eta := by
  rw [jointPosteriorUnnorm_factorization, mul_assoc (fnLambda lam * _)]
  exact mul_pos (mul_pos (inv_pos.mpr hlam) (Finset.prod_pos fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ cnormalPDF_pos (inv_pos.mpr hlam) _))
    (prior_prod_pos H hgam heps heta)

/-- Equality `trueJointPosteriorUnnorm = jointPosteriorUnnorm` whenever all cross-filter noise
correlation entries vanish (`∀ i j, i.1 ≠ j.1 → noiseCorrEntry w τ i j = 0`), covering both the
collapsed `K = 1` synchronous matched filter (`WCL.tex` Section III-E, line 486) and disjoint
multi-user symbol windows. -/
theorem trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_zeroCrossCorr
    {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (gamma : Fin K → ℝ) (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hzero : ∀ i j : Fin K × Fin L_p, i.1 ≠ j.1 → noiseCorrEntry w τ i j = 0)
    (lam eps eta : ℝ) :
    trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta =
      jointPosteriorUnnorm Y Pbar H gamma lam eps eta := by
  have hcorr : noiseCorrMatrix (L_p := L_p) w τ = 1 := by
    ext ⟨k, l⟩ ⟨k', l'⟩; simp only [noiseCorrMatrix_apply, Matrix.one_apply]
    by_cases hk : k = k'
    · subst hk; rw [noiseCorrEntry_same_filter]; by_cases hl : l = l' <;> simp [hl]
    · simp [hzero (k, l) (k', l') hk, hk]
  have hcov : noiseCovMatrix (L_p := L_p) w τ lam⁻¹ =
      Matrix.diagonal fun _ : Fin K × Fin L_p ↦ ((lam⁻¹ : ℝ) : ℂ) := by
    rw [noiseCovMatrix_def, hcorr]; ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [trueJointPosteriorUnnorm_factorization, jointPosteriorUnnorm_factorization]
  refine congr_arg₂ _ (congr_arg₂ _ (congr_arg₂ _ rfl (Finset.prod_congr rfl fun m _ ↦ ?_)) rfl) rfl
  rw [trueAntennaLikelihood_def, hcov, properComplexGaussianPDFReal_diagonal,
    Fintype.prod_prod_type]
  rfl

/-- Singularity and non-equality in the uncollapsed multi-filter synchronous regime (`2 ≤ K`,
`1 ≤ M`, `1 ≤ L_p`, `∀ k, τ k = τ₀`): cross-filter correlation at the same pilot index equals `1`,
so `noiseCovMatrix` is singular (`¬ PosDef`) and `trueJointPosteriorUnnorm = 0 ≠
jointPosteriorUnnorm`. -/
theorem not_trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_sync
    {K M L_p : ℕ} {T_s : ℝ}
    (Y : Fin M → Fin K → Fin L_p → ℂ) (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (H : Fin K → Fin M → ℂ) (w : PulseWaveform T_s) (τ : Fin K → ℝ) (τ₀ : ℝ)
    (hK : 2 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L_p) (hτ : ∀ k, τ k = τ₀)
    {lam eps eta : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (heta : 0 < eta)
    {gamma : Fin K → ℝ} (hgam : ∀ k, 0 < gamma k) :
    trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta = 0 ∧
      trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta ≠
        jointPosteriorUnnorm Y Pbar H gamma lam eps eta := by
  let k₀ : Fin K := ⟨0, by omega⟩; let k₁ : Fin K := ⟨1, by omega⟩
  let l₀ : Fin L_p := ⟨0, by omega⟩; let m₀ : Fin M := ⟨0, by omega⟩
  have hne : (k₀, l₀) ≠ (k₁, l₀) := fun h ↦ by
    have := congrArg (fun p : Fin K × Fin L_p ↦ (p.1 : ℕ)) h; norm_num [k₀, k₁] at this
  let v : Fin K × Fin L_p → ℂ := fun p ↦
    if p = (k₀, l₀) then 1 else if p = (k₁, l₀) then -1 else 0
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h (k₀, l₀)
  have hmul : noiseCovMatrix (L_p := L_p) w τ lam⁻¹ *ᵥ v = 0 := by
    ext p; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_add (k₀, l₀) (k₁, l₀) hne (fun q _ h01 ↦ by simp [v, h01.1, h01.2])
      (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _))),
      noiseCovMatrix_apply, noiseCovMatrix_apply,
      show noiseCorrEntry w τ p (k₀, l₀) = noiseCorrEntry w τ p (k₁, l₀) by
        rw [show p = (p.1, p.2) from Prod.ext rfl rfl,
          noiseCorrEntry_eq_autocorr, noiseCorrEntry_eq_autocorr, hτ k₀, hτ k₁]]
    simp [v, hne.symm]
  have hnot_pos : ¬ (noiseCovMatrix (L_p := L_p) w τ lam⁻¹).PosDef := fun hpos ↦ by
    have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hv_ne
    rw [hmul, dotProduct_zero] at hlt; exact lt_irrefl (0 : ℂ) hlt
  have hzero : trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta = 0 := by
    rw [trueJointPosteriorUnnorm_def, Finset.prod_eq_zero (Finset.mem_univ m₀)
      (TauCeti.Probability.properComplexGaussianPDFReal_of_not_posDef _ _ hnot_pos),
      mul_zero, zero_mul, zero_mul]
  exact ⟨hzero, hzero ▸ (jointPosteriorUnnorm_pos Y Pbar H hgam hlam heps heta).ne⟩

/-- Non-equality `trueJointPosteriorUnnorm ≠ jointPosteriorUnnorm` at the conditional mean under
positive-definite noise correlation and nonzero cross-filter correlation (`WCL.tex`, Section III-B,
line 215). -/
theorem trueJointPosteriorUnnorm_ne_jointPosteriorUnnorm_of_crossCorr
    {K M L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef)
    (hCross : ∃ i j : Fin K × Fin L_p, i.1 ≠ j.1 ∧ noiseCorrEntry w τ i j ≠ 0)
    (hM : 0 < M) (Pbar : Fin K → Fin L_p → Fin K → ℂ) (H : Fin K → Fin M → ℂ)
    {gamma : Fin K → ℝ} (hgam : ∀ k, 0 < gamma k)
    {lam eps eta : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (heta : 0 < eta) :
    let Y : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦ ∑ k' : Fin K, Pbar k l k' * H k' m
    trueJointPosteriorUnnorm Y Pbar H gamma w τ lam eps eta ≠
      jointPosteriorUnnorm Y Pbar H gamma lam eps eta := by
  intro Y; let m₀ : Fin M := ⟨0, hM⟩
  have hcov : (noiseCovMatrix (L_p := L_p) w τ lam⁻¹).PosDef :=
    noiseCovMatrix_posDef w τ (inv_pos.mpr hlam) hPos
  have hiso : ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast inv_pos.mpr hlam)
  let a₀ : ℝ := trueAntennaLikelihood Y Pbar H w τ lam m₀
  let b₀ : ℝ := ∏ k : Fin K, ∏ l : Fin L_p,
    fnObs (Y m₀ k l) (∑ k' : Fin K, Pbar k l k' * H k' m₀) lam
  have ha_const : ∀ m : Fin M, trueAntennaLikelihood Y Pbar H w τ lam m = a₀ := fun m ↦ by
    dsimp only [a₀, trueAntennaLikelihood]
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hcov,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hcov,
      show (fun kl : Fin K × Fin L_p ↦ Y m kl.1 kl.2) -
        (fun kl : Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar kl.1 kl.2 k' * H k' m) = 0 from by
        ext; simp [Y],
      show (fun kl : Fin K × Fin L_p ↦ Y m₀ kl.1 kl.2) -
        (fun kl : Fin K × Fin L_p ↦ ∑ k' : Fin K, Pbar kl.1 kl.2 k' * H k' m₀) = 0 from by
        ext; simp [Y]]
  have hb_const : ∀ m : Fin M, (∏ k : Fin K, ∏ l : Fin L_p,
      fnObs (Y m k l) (∑ k' : Fin K, Pbar k l k' * H k' m) lam) = b₀ := fun m ↦
    Finset.prod_congr rfl fun k _ ↦ by
      rw [← filterLikelihood_factorization, ← filterLikelihood_factorization,
        TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hiso,
        TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hiso,
        show Y m k - (fun l : Fin L_p ↦ ∑ k' : Fin K, Pbar k l k' * H k' m) =
          0 from by ext; simp [Y],
        show Y m₀ k - (fun l : Fin L_p ↦ ∑ k' : Fin K, Pbar k l k' * H k' m₀) =
          0 from by ext; simp [Y]]
  have hab : a₀ ≠ b₀ := by
    have hnonfac := jointLikelihood_ne_prod_filterLikelihood_of_crossCorr w τ hPos hCross
      Pbar (fun k ↦ H k m₀) hlam
    dsimp only at hnonfac
    simpa only [a₀, b₀, Y, trueAntennaLikelihood, filterLikelihood_factorization] using hnonfac
  rw [trueJointPosteriorUnnorm_factorization, jointPosteriorUnnorm_factorization,
    Finset.prod_congr rfl fun m _ ↦ ha_const m, Finset.prod_congr rfl fun m _ ↦ hb_const m,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro heq
  have heq' : (fnLambda lam * ((∏ k : Fin K, ∏ m : Fin M, fnPriorH (H k m) (gamma k)) *
      (∏ k : Fin K, fnPriorGamma (gamma k) eps eta))) * a₀ ^ M =
      (fnLambda lam * ((∏ k : Fin K, ∏ m : Fin M, fnPriorH (H k m) (gamma k)) *
      (∏ k : Fin K, fnPriorGamma (gamma k) eps eta))) * b₀ ^ M := by
    dsimp only [a₀, b₀, fnLambda] at heq ⊢; linear_combination heq
  exact hab ((pow_left_inj₀ (TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _)
    (Finset.prod_nonneg fun k _ ↦ Finset.prod_nonneg fun l _ ↦ cnormalPDF_nonneg _ _ _) hM.ne').mp
    (mul_left_cancel₀ (mul_pos (inv_pos.mpr hlam) (prior_prod_pos H hgam heps heta)).ne' heq'))

/-- Unconditional non-degenerate concrete witness (`K = 3, M = 2, L_p = 4`) verifying strict
positivity of `jointPosteriorUnnorm`, strict positivity of `trueJointPosteriorUnnorm` and
`trueJointPosteriorUnnorm ≠ jointPosteriorUnnorm` under asynchronous delays `τ = ![0, 1/4, 1/2]`,
`trueJointPosteriorUnnorm = 0 ≠ jointPosteriorUnnorm` for uncollapsed 3-filter synchronous delays
`τSync = fun _ ↦ 0`, and `trueJointPosteriorUnnorm = jointPosteriorUnnorm` (with strict positivity)
for the collapsed 1-filter synchronous model (`K = 1, M = 2, L_p = 4`). -/
theorem factorGraph_concrete_witness :
    let w := rectWaveform 1 one_pos; let τAsy : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    let τSync : Fin 3 → ℝ := fun _ ↦ 0; let Pbar : Fin 3 → Fin 4 → Fin 3 → ℂ := fun _ _ _ ↦ 1
    let H : Fin 3 → Fin 2 → ℂ := fun _ _ ↦ 1
    let Y : Fin 2 → Fin 3 → Fin 4 → ℂ := fun m k l ↦ ∑ k' : Fin 3, Pbar k l k' * H k' m
    let gamma : Fin 3 → ℝ := fun _ ↦ 1; let lam : ℝ := 1; let eps : ℝ := 1; let eta : ℝ := 1
    let τSync1 : Fin 1 → ℝ := fun _ ↦ 0; let Pbar1 : Fin 1 → Fin 4 → Fin 1 → ℂ := fun _ _ _ ↦ 1
    let H1 : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let Y1 : Fin 2 → Fin 1 → Fin 4 → ℂ := fun m k l ↦ ∑ k' : Fin 1, Pbar1 k l k' * H1 k' m
    let gamma1 : Fin 1 → ℝ := fun _ ↦ 1
    0 < jointPosteriorUnnorm Y Pbar H gamma lam eps eta ∧
      0 < trueJointPosteriorUnnorm Y Pbar H gamma w τAsy lam eps eta ∧
      trueJointPosteriorUnnorm Y Pbar H gamma w τAsy lam eps eta ≠
        jointPosteriorUnnorm Y Pbar H gamma lam eps eta ∧
      trueJointPosteriorUnnorm Y Pbar H gamma w τSync lam eps eta = 0 ∧
      trueJointPosteriorUnnorm Y Pbar H gamma w τSync lam eps eta ≠
        jointPosteriorUnnorm Y Pbar H gamma lam eps eta ∧
      0 < trueJointPosteriorUnnorm Y1 Pbar1 H1 gamma1 w τSync1 lam eps eta ∧
      trueJointPosteriorUnnorm Y1 Pbar1 H1 gamma1 w τSync1 lam eps eta =
        jointPosteriorUnnorm Y1 Pbar1 H1 gamma1 lam eps eta := by
  intro w τAsy τSync Pbar H Y gamma lam eps eta τSync1 Pbar1 H1 Y1 gamma1
  have hgam : ∀ k : Fin 3, 0 < gamma k := fun _ ↦ one_pos
  have hmono : StrictMono τAsy := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [τAsy]; norm_num
  have hPosAsy : (noiseCorrMatrixReal (L_p := 4) w τAsy).PosDef :=
    rectWaveform_noiseCorrMatrixReal_posDef one_pos τAsy hmono fun k₁ k₂ ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp [τAsy] <;> norm_num
  have hcross : noiseCorrEntry (L_p := 4) w τAsy (1, 0) (0, 0) ≠ 0 := by
    rw [noiseCorrEntry_cross_filter_same_idx w τAsy hmono.monotone (by decide : (0 : Fin 3) ≤ 1)
      (by simp [τAsy]; norm_num) 0, show τAsy 1 - τAsy 0 = 1 / 4 by simp [τAsy],
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    norm_num
  have hposAsy : 0 < trueJointPosteriorUnnorm Y Pbar H gamma w τAsy lam eps eta := by
    rw [trueJointPosteriorUnnorm_factorization, mul_assoc (fnLambda lam * _)]
    exact mul_pos (mul_pos (inv_pos.mpr one_pos) (Finset.prod_pos fun _ _ ↦
      TauCeti.Probability.properComplexGaussianPDFReal_pos _ _
        (noiseCovMatrix_posDef w τAsy (inv_pos.mpr one_pos) hPosAsy)))
      (prior_prod_pos H hgam one_pos one_pos)
  have hsync3 := not_trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_sync Y Pbar H w τSync 0
    (by decide) (by decide) (by decide) (fun _ ↦ rfl) one_pos one_pos one_pos hgam
  have hsync1 : trueJointPosteriorUnnorm Y1 Pbar1 H1 gamma1 w τSync1 lam eps eta =
      jointPosteriorUnnorm Y1 Pbar1 H1 gamma1 lam eps eta :=
    trueJointPosteriorUnnorm_eq_jointPosteriorUnnorm_of_zeroCrossCorr Y1 Pbar1 H1 gamma1 w τSync1
      (fun i j hij ↦ False.elim (hij (Subsingleton.elim i.1 j.1))) lam eps eta
  refine ⟨jointPosteriorUnnorm_pos Y Pbar H hgam one_pos one_pos one_pos, hposAsy,
    trueJointPosteriorUnnorm_ne_jointPosteriorUnnorm_of_crossCorr w τAsy hPosAsy
      ⟨(1, 0), (0, 0), by decide, hcross⟩ (by decide : 0 < 2) Pbar H hgam one_pos one_pos one_pos,
    hsync3.1, hsync3.2, ?_, hsync1⟩
  rw [hsync1]; exact jointPosteriorUnnorm_pos Y1 Pbar1 H1 (fun _ ↦ one_pos) one_pos one_pos one_pos

end Papers.arxiv_2305_09954
