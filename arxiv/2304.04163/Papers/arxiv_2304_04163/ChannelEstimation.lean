module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v1), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2304_04163.SystemModel
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Off-Grid Sparse HAP-UAV Channel Estimation via Recurrent-OAMP

This module formalizes Section III.A–III.D, Section V.B.1 (the NMSE evaluation metric), and
Appendix A of *Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v1`). It covers:

1. **Off-grid angular domain channel representation** (Section III.A, Eqs. (12)–(13)): the
   off-grid angular offset vector $\Delta\bm{\phi}$, the off-grid steering matrix
   $\bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})$, the sparse angular-domain vector $\bm{x}$,
   and the exact recovery theorem $\bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})\bm{x} = \bm{h}$.
2. **Probabilistic channel model & canonical complex Gaussian bridge** (Section III.B, Eq. (14)):
   the Bernoulli support prior PMF, scalar and isotropic vector complex Gaussian densities bridged
   directly to `TauCeti.Probability.properComplexGaussianPDFReal` and
   `TauCeti.Probability.properComplexGaussianMeasure` (with unit-integral proof), and product
   factorization.
3. **CS measurement model & constructive Appendix A pDFT-RP pilot design** (Section III.C &
   Appendix A, Eqs. (15), (44)–(45)): the compressed sensing measurement matrix
   $\bm{F}(\Delta\bm{\phi}) = \bm{U}_0^{\mathrm{H}}\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}
   \bm{A}(\Delta\bm{\phi})$, row-orthonormal pDFT-RP sensing matrices $\bm{S}\bm{D}\bm{R}$ built
   from a row selector `selectionMatrix`, `Matrix.dftMatrix`, and `Matrix.permutationUnitary`, the
   pilot reconstruction identity under invertible square $\bm{G}_0$, and an all-dimensions
   ($N \ge 2$) rank-1 LoS singularity theorem for `bsHapChannel`.
4. **Recurrent-OAMP (R-OAMP) estimator & NMSE** (Section III.D, Eqs. (18)–(20), Algorithm 1, and
   Section V.B.1 Eq. (43)): Module A matrix-covariance LMMSE filter and trace variance derivation
   for row-orthonormal sensing matrices, extrinsic Gaussian density product factorization, Module B
   Bernoulli-Gaussian Bayes posterior normalizer, mean, and variance derived via
   `properComplexGaussianMeasure` moments (for both `Fin 1` and arbitrary `Fin N`), explicit
   Algorithm 1 initialization, Module B posterior state, inner loop ($I_c^{\max} = 50$), variance
   positivity guards, and the NMSE evaluation metric.

## Source correspondence

* Section III.A, Eqs. (12)–(13) (lines 579–586):
  `Papers.arxiv_2304_04163.offGridOffsetVec`, `Papers.arxiv_2304_04163.offGridSparseVec`,
  `Papers.arxiv_2304_04163.offGridSteeringMatrix`,
  `Papers.arxiv_2304_04163.offGridChannelVec`,
  `Papers.arxiv_2304_04163.exists_offGridChannelVec_eq_hapUavChannel`.
* Section III.B–III.C, Eqs. (14)–(15) (lines 591–616):
  `Papers.arxiv_2304_04163.bernoulliSupportPmf`, `Papers.arxiv_2304_04163.complexGaussianPdf`,
  `Papers.arxiv_2304_04163.vecComplexGaussianPdf`,
  `Papers.arxiv_2304_04163.vecComplexGaussianPdf_eq_properComplexGaussianPDFReal`,
  `Papers.arxiv_2304_04163.measurementMatrix`, `Papers.arxiv_2304_04163.csObservationVec`.
* Appendix A, Eqs. (44)–(45) (lines 1434–1441): `Papers.arxiv_2304_04163.selectionMatrix`,
  `Papers.arxiv_2304_04163.pdftRpMatrix`,
  `Papers.arxiv_2304_04163.pdftRpMatrix_mul_conjTranspose`,
  `Papers.arxiv_2304_04163.pilotConjTranspose`,
  `Papers.arxiv_2304_04163.pilotConjTranspose_mul_eq`,
  `Papers.arxiv_2304_04163.det_bsHapChannel_eq_zero`,
  `Papers.arxiv_2304_04163.det_bsHapChannel_mul_eq_zero`.
* Section III.D, Eqs. (18)–(20) (lines 672–687) & Algorithm 1 (lines 756–779):
  `Papers.arxiv_2304_04163.lmmsePostMean`, `Papers.arxiv_2304_04163.lmmsePostVar`,
  `Papers.arxiv_2304_04163.lmmsePostCov_trace_re`,
  `Papers.arxiv_2304_04163.extrinsicVar_lmmsePostVar`,
  `Papers.arxiv_2304_04163.extrinsicVar_lmmsePostVar_pos`,
  `Papers.arxiv_2304_04163.vecComplexGaussianPdf_eq_extrinsicGaussianScale_mul`,
  `Papers.arxiv_2304_04163.integral_bgMarginalUnnorm_eq_bgPosteriorNorm`,
  `Papers.arxiv_2304_04163.integral_bgPostDensity_eq_bgPostMean_fin`,
  `Papers.arxiv_2304_04163.variance_bgPostDensity_eq_bgPostVar_fin`,
  `Papers.arxiv_2304_04163.roampInitXPriA`, `Papers.arxiv_2304_04163.roampInitVPriA`,
  `Papers.arxiv_2304_04163.roampInitΔφ`, `Papers.arxiv_2304_04163.roampInitΔφ_def`,
  `Papers.arxiv_2304_04163.roampModuleBState`,
  `Papers.arxiv_2304_04163.roampInnerStep`, `Papers.arxiv_2304_04163.roampInnerLoop`,
  `Papers.arxiv_2304_04163.roampInnerStep_snd_pos`,
  `Papers.arxiv_2304_04163.roampDefaultMaxInner`.
* Section V.B.1, Eq. (43) (line 1291): `Papers.arxiv_2304_04163.nmse`,
  `Papers.arxiv_2304_04163.nmse_eq_zero_iff`.

## Formalization Notes

* In Section III.B (line 591), the hidden support vector is typed as
  $\bm{d} = [d_1, \dots, d_M]^{\mathrm{T}} \in \{0, 1\}^N$, mixing the BS antenna count $M$ in the
  subscript with the angular grid size $N$ in the exponent; since $x_n = d_n q_n$ for
  $n \in \{1, \dots, N\}$ (Eq. (14)), $\bm{d}$ has length $N$.
* In Algorithm 1, line 11 (line 773), the multivariate Gaussian posterior estimate is printed as
  $\hat{p}(\bm{x} \mid \bm{y}, \Delta\bm{\phi}^i) =
  \mathcal{CN}(x_n; \bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}}\bm{I})$ with scalar coordinate
  $x_n$ instead of vector $\bm{x}$.
* In Appendix A, Eq. (45) (line 1440), the pilot matrix formula
  $\bm{U}_0^{\mathrm{H}} =
  \bm{S}\bm{D}\bm{R}(\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0}))^{-1}$
  inverts $\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0})$. In Section II.B,
  $\bm{H} \in \mathbb{C}^{N \times M}$ is rectangular with $M = 32, N = 128$ in Section V.A, and
  even when $M = N \ge 2$, the rank-1 LoS BS-HAP matrix `bsHapChannel` has determinant $0$ for
  every $N \ge 2$ (`det_bsHapChannel_mul_eq_zero`). We prove `pilotConjTranspose_mul_eq` under the
  explicit invertibility hypothesis `IsUnit (Hbarᴴ * Θᴴ * A0).det`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder

namespace Papers.arxiv_2304_04163

/-! ### Section III.A: Off-Grid Angular Domain Channel Model -/

/-- Off-grid angular offset vector $\Delta\bm{\phi} \in \mathbb{R}^N$ associated with true path
angles `ω : Fin L → ℝ`, sampling grid angles `ωGrid : Fin N → ℝ`, and an injective grid assignment
`idx : Fin L ↪ Fin N`. -/
@[nolint defsWithUnderscore] def offGridOffsetVec {N L : ℕ} (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ)
    (idx : Fin L ↪ Fin N) : Fin N → ℝ :=
  fun n ↦ ∑ l : Fin L, if n = idx l then ω l - ωGrid (idx l) else 0

/-- Definitional unfolding of `offGridOffsetVec`. -/
theorem offGridOffsetVec_def {N L : ℕ} (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ)
    (idx : Fin L ↪ Fin N) :
    offGridOffsetVec ω ωGrid idx =
      fun n ↦ ∑ l : Fin L, if n = idx l then ω l - ωGrid (idx l) else 0 := by rfl

/-- At the assigned grid index `idx l` of path `l`, the off-grid offset equals
`ω l - ωGrid (idx l)`. -/
@[simp, grind =]
lemma offGridOffsetVec_apply_idx {N L : ℕ} (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ)
    (idx : Fin L ↪ Fin N) (l : Fin L) :
    offGridOffsetVec ω ωGrid idx (idx l) = ω l - ωGrid (idx l) := by
  simp [offGridOffsetVec, idx.injective.eq_iff]

/-- At any grid index outside the range of `idx`, the off-grid offset vanishes. -/
lemma offGridOffsetVec_apply_of_notMem_range {N L : ℕ} (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ)
    (idx : Fin L ↪ Fin N) {n : Fin N} (hn : n ∉ Set.range idx) :
    offGridOffsetVec ω ωGrid idx n = 0 := by
  rw [offGridOffsetVec_def]
  refine Finset.sum_eq_zero (fun l _ ↦ ?_)
  split_ifs with h
  · exact False.elim (hn ⟨l, h.symm⟩)
  · rfl

/-- Sparse angular-domain channel vector $\bm{x} \in \mathbb{C}^N$ placing path gain `β l` at
active grid index `idx l` and `0` at all inactive grid indices. -/ @[nolint defsWithUnderscore]
def offGridSparseVec {N L : ℕ} (β : Fin L → ℂ) (idx : Fin L ↪ Fin N) : Fin N → ℂ :=
  fun n ↦ ∑ l : Fin L, if n = idx l then β l else 0

/-- Definitional unfolding of `offGridSparseVec`. -/
theorem offGridSparseVec_def {N L : ℕ} (β : Fin L → ℂ) (idx : Fin L ↪ Fin N) :
    offGridSparseVec β idx = fun n ↦ ∑ l : Fin L, if n = idx l then β l else 0 := by rfl

/-- At the assigned grid index `idx l` of path `l`, the sparse angular channel vector evaluates
to `β l`. -/
@[simp, grind =]
lemma offGridSparseVec_apply_idx {N L : ℕ} (β : Fin L → ℂ) (idx : Fin L ↪ Fin N) (l : Fin L) :
    offGridSparseVec β idx (idx l) = β l := by
  simp [offGridSparseVec, idx.injective.eq_iff]

/-- At any grid index outside the range of `idx`, the sparse angular channel vector vanishes. -/
lemma offGridSparseVec_apply_of_notMem_range {N L : ℕ} (β : Fin L → ℂ)
    (idx : Fin L ↪ Fin N) {n : Fin N} (hn : n ∉ Set.range idx) :
    offGridSparseVec β idx n = 0 := by
  rw [offGridSparseVec_def]
  refine Finset.sum_eq_zero (fun l _ ↦ ?_)
  split_ifs with h
  · exact False.elim (hn ⟨l, h.symm⟩)
  · rfl

/-- Off-grid array steering matrix
$\bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi}) \in \mathbb{C}^{N \times N}$, whose $n$-th
column is the RIS ULA steering vector at angle $\widehat{\omega}_n + \Delta\phi_n$. -/
@[nolint defsWithUnderscore]
noncomputable def offGridSteeringMatrix {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun m n ↦ ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m

/-- Definitional unfolding of `offGridSteeringMatrix`. -/
theorem offGridSteeringMatrix_def {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ) :
    offGridSteeringMatrix dBarRis ωGrid Δφ =
      fun m n ↦ ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m := by rfl

/-- Entrywise evaluation of `offGridSteeringMatrix`. -/
@[simp, grind =]
lemma offGridSteeringMatrix_apply {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (m n : Fin N) :
    offGridSteeringMatrix dBarRis ωGrid Δφ m n =
      ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m := by rfl

/-- Off-grid angular-domain channel representation
$\bm{\bar{h}} = \bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})\bm{x} \in \mathbb{C}^N$. -/
@[nolint defsWithUnderscore]
noncomputable def offGridChannelVec {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (x : Fin N → ℂ) : Fin N → ℂ :=
  (offGridSteeringMatrix dBarRis ωGrid Δφ).mulVec x

/-- Definitional unfolding of `offGridChannelVec`. -/
theorem offGridChannelVec_def {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (x : Fin N → ℂ) :
    offGridChannelVec dBarRis ωGrid Δφ x =
      (offGridSteeringMatrix dBarRis ωGrid Δφ).mulVec x := by rfl

/-- Componentwise expansion of `offGridChannelVec`. -/
lemma offGridChannelVec_apply {N : ℕ} (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (x : Fin N → ℂ) (m : Fin N) :
    offGridChannelVec dBarRis ωGrid Δφ x m =
      ∑ n : Fin N, ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m * x n := by
  simp [offGridChannelVec, Matrix.mulVec, dotProduct]

/-- Exact reconstruction of the multipath HAP-UAV channel vector `hapUavChannel β dBarRis ω`
via the off-grid offset and sparse angular vectors. -/
theorem offGridChannelVec_offGridOffsetVec_eq_hapUavChannel {N L : ℕ} (β : Fin L → ℂ)
    (dBarRis : ℝ) (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ) (idx : Fin L ↪ Fin N) :
    offGridChannelVec dBarRis ωGrid (offGridOffsetVec ω ωGrid idx) (offGridSparseVec β idx) =
      hapUavChannel β dBarRis ω := by
  ext m
  rw [offGridChannelVec_apply, hapUavChannel_apply]
  simp only [offGridSparseVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  have hsum :
      (∑ n : Fin N, ulaSteeringVec N dBarRis (ωGrid n + offGridOffsetVec ω ωGrid idx n) m *
        (if n = idx l then β l else 0)) =
      ulaSteeringVec N dBarRis (ωGrid (idx l) + offGridOffsetVec ω ωGrid idx (idx l)) m * β l := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, offGridOffsetVec_apply_idx, add_sub_cancel, mul_comm]

/-- For any $L$-path HAP-UAV channel with $L \le N$ (witnessed by `idx : Fin L ↪ Fin N`), there
exist off-grid offsets $\Delta\bm{\phi} \in \mathbb{R}^N$ and a sparse angular vector
$\bm{x} \in \mathbb{C}^N$ supported on `Set.range idx` such that
$\bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})\bm{x} = \bm{h}$. -/
theorem exists_offGridChannelVec_eq_hapUavChannel {N L : ℕ} (β : Fin L → ℂ) (dBarRis : ℝ)
    (ω : Fin L → ℝ) (ωGrid : Fin N → ℝ) (idx : Fin L ↪ Fin N) :
    ∃ (Δφ : Fin N → ℝ) (x : Fin N → ℂ),
      (∀ l : Fin L, Δφ (idx l) = ω l - ωGrid (idx l)) ∧
      (∀ n : Fin N, n ∉ Set.range idx → Δφ n = 0 ∧ x n = 0) ∧
      offGridChannelVec dBarRis ωGrid Δφ x = hapUavChannel β dBarRis ω :=
  ⟨offGridOffsetVec ω ωGrid idx, offGridSparseVec β idx,
    offGridOffsetVec_apply_idx ω ωGrid idx,
    fun _ hn ↦ ⟨offGridOffsetVec_apply_of_notMem_range ω ωGrid idx hn,
      offGridSparseVec_apply_of_notMem_range β idx hn⟩,
    offGridChannelVec_offGridOffsetVec_eq_hapUavChannel β dBarRis ω ωGrid idx⟩

/-! ### Section III.B: Bernoulli-Gaussian Priors & Canonical Proper Complex Gaussian Bridge -/

/-- Bernoulli prior probability mass function $p(d_n) = (1 - \lambda)^{1 - d_n} \lambda^{d_n}$
for a hidden path-support indicator $d_n \in \{0, 1\}$ with sparsity parameter $\lambda$. -/
@[nolint defsWithUnderscore] noncomputable def bernoulliSupportPmf (lam d : ℝ) : ℝ :=
  (1 - lam) ^ (1 - d) * lam ^ d

/-- Definitional unfolding of `bernoulliSupportPmf`. -/
theorem bernoulliSupportPmf_def (lam d : ℝ) :
    bernoulliSupportPmf lam d = (1 - lam) ^ (1 - d) * lam ^ d := by rfl

/-- At $d_n = 0$ (inactive path), the Bernoulli support PMF evaluates to $1 - \lambda$. -/
@[simp, grind =]
theorem bernoulliSupportPmf_zero (lam : ℝ) :
    bernoulliSupportPmf lam 0 = 1 - lam := by
  simp [bernoulliSupportPmf]

/-- At $d_n = 1$ (active path), the Bernoulli support PMF evaluates to $\lambda$. -/
@[simp, grind =]
theorem bernoulliSupportPmf_one (lam : ℝ) :
    bernoulliSupportPmf lam 1 = lam := by
  simp [bernoulliSupportPmf]

/-- The Bernoulli support PMF over $d_n \in \{0, 1\}$ sums to `1`. -/
theorem bernoulliSupportPmf_zero_add_one (lam : ℝ) :
    bernoulliSupportPmf lam 0 + bernoulliSupportPmf lam 1 = 1 := by simp

/-- For $\lambda \in [0, 1]$ and $d_n \in \{0, 1\}$, `bernoulliSupportPmf` is nonnegative. -/
theorem bernoulliSupportPmf_nonneg {lam d : ℝ} (hlam : lam ∈ Set.Icc 0 1)
    (hd : d = 0 ∨ d = 1) :
    0 ≤ bernoulliSupportPmf lam d := by
  rcases hlam with ⟨h0, h1⟩
  rcases hd with rfl | rfl <;> simp <;> linarith

/-- Scalar circularly symmetric complex Gaussian probability density function
$\mathcal{CN}(z; \zeta, \rho) = \frac{1}{\pi \rho} \exp(-|z - \zeta|^2 / \rho)$. -/
@[nolint defsWithUnderscore] noncomputable def complexGaussianPdf (z ζ : ℂ) (ρ : ℝ) : ℝ :=
  (1 / (Real.pi * ρ)) * Real.exp (-‖z - ζ‖ ^ 2 / ρ)

/-- Definitional unfolding of `complexGaussianPdf`. -/
theorem complexGaussianPdf_def (z ζ : ℂ) (ρ : ℝ) :
    complexGaussianPdf z ζ ρ = (1 / (Real.pi * ρ)) * Real.exp (-‖z - ζ‖ ^ 2 / ρ) := by rfl

/-- For strictly positive variance $\rho > 0$, `complexGaussianPdf` is strictly positive. -/
theorem complexGaussianPdf_pos (z ζ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < complexGaussianPdf z ζ ρ := by
  rw [complexGaussianPdf_def]
  positivity

/-- Symmetry of `complexGaussianPdf`: $\mathcal{CN}(z; \zeta, \rho) =
\mathcal{CN}(\zeta; z, \rho)$. -/
theorem complexGaussianPdf_symm (z ζ : ℂ) (ρ : ℝ) :
    complexGaussianPdf z ζ ρ = complexGaussianPdf ζ z ρ := by
  simp only [complexGaussianPdf_def, norm_sub_rev]

/-- Translation invariance of `complexGaussianPdf`: $\mathcal{CN}(0; z - \zeta, \rho) =
\mathcal{CN}(z; \zeta, \rho)$. -/
theorem complexGaussianPdf_zero_sub (z ζ : ℂ) (ρ : ℝ) :
    complexGaussianPdf 0 (z - ζ) ρ = complexGaussianPdf z ζ ρ := by
  simp only [complexGaussianPdf_def, zero_sub, norm_neg]

/-- Measurability of `complexGaussianPdf · ζ ρ`. -/
@[fun_prop]
lemma measurable_complexGaussianPdf (ζ : ℂ) (ρ : ℝ) :
    Measurable (fun z : ℂ ↦ complexGaussianPdf z ζ ρ) := by
  have h : (fun z : ℂ ↦ complexGaussianPdf z ζ ρ) =
      fun z ↦ (1 / (Real.pi * ρ)) * Real.exp (-‖z - ζ‖ ^ 2 / ρ) :=
    funext (fun z ↦ complexGaussianPdf_def z ζ ρ)
  rw [h]
  fun_prop

/-- Vector isotropic circularly symmetric complex Gaussian PDF
$\mathcal{CN}(\bm{x}; \bm{\mu}, v\bm{I}_D) = (\pi v)^{-D} \exp(-\|\bm{x} - \bm{\mu}\|^2 / v)$. -/
@[nolint defsWithUnderscore]
noncomputable def vecComplexGaussianPdf {D : ℕ} (x μ : Fin D → ℂ) (v : ℝ) : ℝ :=
  (1 / (Real.pi * v)) ^ D * Real.exp (-(∑ n : Fin D, ‖x n - μ n‖ ^ 2) / v)

/-- Definitional unfolding of `vecComplexGaussianPdf`. -/
theorem vecComplexGaussianPdf_def {D : ℕ} (x μ : Fin D → ℂ) (v : ℝ) :
    vecComplexGaussianPdf x μ v =
      (1 / (Real.pi * v)) ^ D * Real.exp (-(∑ n : Fin D, ‖x n - μ n‖ ^ 2) / v) := by rfl

/-- For strictly positive variance $v > 0$, `vecComplexGaussianPdf` is strictly positive. -/
theorem vecComplexGaussianPdf_pos {D : ℕ} (x μ : Fin D → ℂ) {v : ℝ} (hv : 0 < v) :
    0 < vecComplexGaussianPdf x μ v := by
  rw [vecComplexGaussianPdf_def]
  positivity

/-- The isotropic vector complex Gaussian density factors as the product of its $D$ scalar
marginals. -/
theorem vecComplexGaussianPdf_eq_prod {D : ℕ} (x μ : Fin D → ℂ) (v : ℝ) :
    vecComplexGaussianPdf x μ v = ∏ n : Fin D, complexGaussianPdf (x n) (μ n) v := by
  rw [vecComplexGaussianPdf_def]
  simp only [complexGaussianPdf_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- For `0 < v`, the isotropic covariance matrix $(v : \mathbb{C}) \cdot \bm{I}_D$ is positive
definite (`Matrix.PosDef`). -/
lemma posDef_ofReal_smul_one (D : ℕ) {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosDef := by
  have hdiag : (v : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
      Matrix.diagonal (fun _ : Fin D ↦ (v : ℂ)) := by
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiag]
  exact Matrix.posDef_diagonal_iff.mpr (fun _ ↦ Complex.pos_iff.mpr ⟨hv, rfl⟩)

/-- Bridge to canonical `TauCeti.Probability.properComplexGaussianPDFReal`: for `0 < v`,
`vecComplexGaussianPdf x μ v` equals `properComplexGaussianPDFReal μ ((v : ℂ) • 1) x`. -/
theorem vecComplexGaussianPdf_eq_properComplexGaussianPDFReal {D : ℕ} (x μ : Fin D → ℂ)
    {v : ℝ} (hv : 0 < v) :
    vecComplexGaussianPdf x μ v =
      properComplexGaussianPDFReal μ ((v : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) x := by
  let C : Matrix (Fin D) (Fin D) ℂ := (v : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)
  have hC : C.PosDef := posDef_ofReal_smul_one D hv
  have hCinv : C⁻¹ = (v⁻¹ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hv.ne', Complex.ofReal_one, one_smul]
  have hCdet : C.det.re = v ^ D := by
    rw [show C = (v : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) from rfl,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hquad : (star (x - μ) ⬝ᵥ C⁻¹ *ᵥ (x - μ)).re = (∑ n : Fin D, ‖x n - μ n‖ ^ 2) / v := by
    rw [hCinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct]
    have hdot : (∑ n : Fin D, star (x - μ) n * (x - μ) n) =
        ((∑ n : Fin D, ‖x n - μ n‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [Pi.star_apply, Pi.sub_apply, Complex.star_def, Complex.conj_mul']
    rw [hdot, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  rw [vecComplexGaussianPdf_def, properComplexGaussianPDFReal_of_posDef μ x hC, hquad, hCdet,
    Fintype.card_fin, div_eq_mul_inv, mul_comm, one_mul, neg_div, mul_inv, mul_pow, inv_pow,
    inv_pow, ← mul_inv, ← div_eq_mul_inv]

/-- For `0 < v`, the vector complex Gaussian density `vecComplexGaussianPdf · μ v` integrates
to `1` over `Fin D → ℂ` via `TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one`. -/
theorem integral_vecComplexGaussianPdf_eq_one {D : ℕ} (μ : Fin D → ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ x : Fin D → ℂ, vecComplexGaussianPdf x μ v = 1 := by
  simp_rw [vecComplexGaussianPdf_eq_properComplexGaussianPDFReal _ μ hv]
  exact integral_properComplexGaussianPDFReal_eq_one μ (posDef_ofReal_smul_one D hv)

/-- Scalar (`D = 1`) specialization of the canonical `properComplexGaussianPDFReal` bridge. -/
theorem complexGaussianPdf_eq_properComplexGaussianPDFReal (z ζ : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussianPdf z ζ v =
      properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ζ)
        ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ z) := by
  rw [← vecComplexGaussianPdf_eq_properComplexGaussianPDFReal (fun _ : Fin 1 ↦ z)
    (fun _ : Fin 1 ↦ ζ) hv, vecComplexGaussianPdf_eq_prod, Fin.prod_univ_one]

/-- Scalar expectation & unit-integral identity under `properComplexGaussianMeasure` on `Fin 1 → ℂ`:
for `0 < v`, `complexGaussianPdf · ζ v` integrates to `1`, has mean `ζ`, and has centered
second moment `v`. -/
theorem integral_complexGaussianPdf_moments (ζ : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ z : ℂ, complexGaussianPdf z ζ v = 1) ∧
    (∫ z : ℂ, complexGaussianPdf z ζ v • z = ζ) ∧
    (∫ z : ℂ, complexGaussianPdf z ζ v * ‖z - ζ‖ ^ 2 = v) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := (v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let m : Fin 1 → ℂ := fun _ ↦ ζ
  have hC : C.PosDef := posDef_ofReal_smul_one 1 hv
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have hpdf : ∀ w : Fin 1 → ℂ,
      complexGaussianPdf (e w) ζ v = properComplexGaussianPDFReal m C w := by
    intro w
    have hw : w = fun _ : Fin 1 ↦ e w := by
      ext i
      rw [Fin.eq_zero i]
      rfl
    conv_rhs => rw [hw]
    exact complexGaussianPdf_eq_properComplexGaussianPDFReal (e w) ζ hv
  have hm_eq : properComplexGaussianMeasure m C =
      volume.withDensity (fun w ↦ ENNReal.ofReal (properComplexGaussianPDFReal m C w)) := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC]
    simp_rw [properComplexGaussianPDF_eq_ofReal]
  have hmeas : AEMeasurable (properComplexGaussianPDFReal m C) volume :=
    (measurable_properComplexGaussianPDFReal m C).aemeasurable
  have hnn : 0 ≤ᵐ[volume] properComplexGaussianPDFReal m C :=
    ae_of_all _ (properComplexGaussianPDFReal_nonneg m C)
  have hint : Integrable (fun w : Fin 1 → ℂ ↦ w 0) (properComplexGaussianMeasure m C) :=
    (memLp_apply_properComplexGaussianMeasure m C 0 1 (by simp)).integrable le_rfl
  refine ⟨?_, ?_, ?_⟩
  · calc
      ∫ z : ℂ, complexGaussianPdf z ζ v = ∫ w : Fin 1 → ℂ, complexGaussianPdf (e w) ζ v :=
          (he.integral_comp' (fun z ↦ complexGaussianPdf z ζ v)).symm
      _ = ∫ w : Fin 1 → ℂ, properComplexGaussianPDFReal m C w := by simp_rw [hpdf]
      _ = 1 := integral_properComplexGaussianPDFReal_eq_one m hC
  · calc
      ∫ z : ℂ, complexGaussianPdf z ζ v • z
        = ∫ w : Fin 1 → ℂ, complexGaussianPdf (e w) ζ v • e w :=
          (he.integral_comp' (fun z ↦ complexGaussianPdf z ζ v • z)).symm
      _ = ∫ w : Fin 1 → ℂ, properComplexGaussianPDFReal m C w • w 0 := by
          simp_rw [hpdf]; rfl
      _ = ∫ w : Fin 1 → ℂ, w 0 ∂(properComplexGaussianMeasure m C) := by
          rw [hm_eq, integral_withDensity_ofReal hmeas hnn]
      _ = ζ := by
          have hid_int : Integrable (fun w : Fin 1 → ℂ ↦ w)
              (properComplexGaussianMeasure m C) :=
            integrable_pi_iff.mpr (fun i ↦
              (memLp_apply_properComplexGaussianMeasure m C i 1 (by simp)).integrable le_rfl)
          have heval : ∫ w : Fin 1 → ℂ, w 0 ∂(properComplexGaussianMeasure m C) =
              (∫ w : Fin 1 → ℂ, w ∂(properComplexGaussianMeasure m C)) 0 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).integral_comp_comm
              hid_int
          rw [heval, integral_id_properComplexGaussianMeasure]
  · calc
      ∫ z : ℂ, complexGaussianPdf z ζ v * ‖z - ζ‖ ^ 2
        = ∫ w : Fin 1 → ℂ, complexGaussianPdf (e w) ζ v * ‖e w - ζ‖ ^ 2 :=
          (he.integral_comp' (fun z ↦ complexGaussianPdf z ζ v * ‖z - ζ‖ ^ 2)).symm
      _ = ∫ w : Fin 1 → ℂ, properComplexGaussianPDFReal m C w • ‖w 0 - m 0‖ ^ 2 := by
          simp_rw [hpdf, smul_eq_mul]
          rfl
      _ = ∫ w : Fin 1 → ℂ, ‖w 0 - m 0‖ ^ 2 ∂(properComplexGaussianMeasure m C) := by
          rw [hm_eq, integral_withDensity_ofReal hmeas hnn]
      _ = (C 0 0).re :=
          integral_norm_sq_sub_eval_properComplexGaussianMeasure m hC.posSemidef 0
      _ = v := by simp [C]

/-! ### Section III.C & Appendix A: CS Measurement, pDFT-RP Pilot Design, and Singularity -/

/-- Compressed sensing measurement matrix
$\bm{F}(\Delta\bm{\phi}) =
\bm{U}_0^{\mathrm{H}} \bm{\bar{H}}^{\mathrm{H}} \bm{\Theta}^{\mathrm{H}} \bm{A}(\Delta\bm{\phi}) \in
\mathbb{C}^{P \times N}$. -/
@[nolint defsWithUnderscore] def measurementMatrix {P M N : ℕ} (U0 : Matrix (Fin M) (Fin P) ℂ)
    (Hbar : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin P) (Fin N) ℂ :=
  U0.conjTranspose * Hbar.conjTranspose * Θ.conjTranspose * A

/-- Definitional unfolding of `measurementMatrix`. -/
theorem measurementMatrix_def {P M N : ℕ} (U0 : Matrix (Fin M) (Fin P) ℂ)
    (Hbar : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    measurementMatrix U0 Hbar Θ A =
      U0.conjTranspose * Hbar.conjTranspose * Θ.conjTranspose * A := by rfl

/-- Factorization of the measurement matrix as $(\bm{\Theta}\bm{\bar{H}}\bm{U}_0)^{\mathrm{H}}
\bm{A}$. -/
theorem measurementMatrix_eq_conjTranspose_mul {P M N : ℕ} (U0 : Matrix (Fin M) (Fin P) ℂ)
    (Hbar : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    measurementMatrix U0 Hbar Θ A = (Θ * Hbar * U0).conjTranspose * A := by
  simp only [measurementMatrix_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Compressed sensing observation vector $\bm{y} = \bm{F}(\Delta\bm{\phi})\bm{x} + \bm{n}_e \in
\mathbb{C}^P$. -/ @[nolint defsWithUnderscore]
def csObservationVec {P N : ℕ} (F : Matrix (Fin P) (Fin N) ℂ) (x : Fin N → ℂ)
    (ne : Fin P → ℂ) : Fin P → ℂ :=
  F.mulVec x + ne

/-- Definitional unfolding of `csObservationVec`. -/
theorem csObservationVec_def {P N : ℕ} (F : Matrix (Fin P) (Fin N) ℂ) (x : Fin N → ℂ)
    (ne : Fin P → ℂ) :
    csObservationVec F x ne = F.mulVec x + ne := by rfl

/-- Row-selection matrix $\bm{S} \in \{0, 1\}^{P \times N}$ determined by an injective row-index
map `sel : Fin P ↪ Fin N` selecting $P$ distinct rows of $\bm{I}_N$ in order. -/
@[nolint defsWithUnderscore]
def selectionMatrix {P N : ℕ} (sel : Fin P ↪ Fin N) : Matrix (Fin P) (Fin N) ℂ :=
  fun p n ↦ if sel p = n then 1 else 0

/-- Definitional unfolding of `selectionMatrix`. -/
theorem selectionMatrix_def {P N : ℕ} (sel : Fin P ↪ Fin N) :
    selectionMatrix sel = fun p n ↦ if sel p = n then 1 else 0 := by rfl

/-- Entrywise evaluation of `selectionMatrix`. -/
@[simp, grind =]
lemma selectionMatrix_apply {P N : ℕ} (sel : Fin P ↪ Fin N) (p : Fin P) (n : Fin N) :
    selectionMatrix sel p n = if sel p = n then 1 else 0 := by rfl

/-- The row-selection matrix $\bm{S}$ satisfies $\bm{S}\bm{S}^{\mathrm{H}} = \bm{I}_P$. -/
theorem selectionMatrix_mul_conjTranspose {P N : ℕ} (sel : Fin P ↪ Fin N) :
    selectionMatrix sel * (selectionMatrix sel).conjTranspose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ n : Fin N,
      selectionMatrix sel i n * (selectionMatrix sel).conjTranspose n j =
        if sel i = n then (if sel j = n then (1 : ℂ) else 0) else 0 := by
    intro n
    simp only [Matrix.conjTranspose_apply, selectionMatrix_apply]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eq_comm,
    sel.injective.eq_iff]

/-- Constructive partial-DFT random-permutation (pDFT-RP) measurement matrix
$\bm{S}\bm{D}\bm{R} \in \mathbb{C}^{P \times N}$ using row selector `selectionMatrix sel`,
unitary DFT matrix `Matrix.dftMatrix N`, and permutation unitary
`Matrix.permutationUnitary perm`. -/
@[nolint defsWithUnderscore] noncomputable def pdftRpMatrix {P N : ℕ} (sel : Fin P ↪ Fin N)
    (perm : Equiv.Perm (Fin N)) : Matrix (Fin P) (Fin N) ℂ :=
  selectionMatrix sel * Matrix.dftMatrix N *
    (Matrix.permutationUnitary (R := ℂ) perm : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `pdftRpMatrix`. -/
theorem pdftRpMatrix_def {P N : ℕ} (sel : Fin P ↪ Fin N) (perm : Equiv.Perm (Fin N)) :
    pdftRpMatrix sel perm =
      selectionMatrix sel * Matrix.dftMatrix N *
        (Matrix.permutationUnitary (R := ℂ) perm : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Row-orthonormality of the pDFT-RP sensing matrix (Appendix A Eq. (44)):
$(\bm{S}\bm{D}\bm{R})(\bm{S}\bm{D}\bm{R})^{\mathrm{H}} = \bm{I}_P$. -/
theorem pdftRpMatrix_mul_conjTranspose {P N : ℕ} [NeZero N] (sel : Fin P ↪ Fin N)
    (perm : Equiv.Perm (Fin N)) :
    pdftRpMatrix sel perm * (pdftRpMatrix sel perm).conjTranspose = 1 := by
  let S := selectionMatrix sel
  let D := Matrix.dftMatrix N
  let R : Matrix (Fin N) (Fin N) ℂ := (Matrix.permutationUnitary (R := ℂ) perm : _)
  have hD : D * D.conjTranspose = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup N))
  have hR : R * R.conjTranspose = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.permutationUnitary (R := ℂ) perm).prop)
  calc
    (S * D * R) * (S * D * R).conjTranspose
      = S * (D * (R * R.conjTranspose) * D.conjTranspose) * S.conjTranspose := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = S * (D * D.conjTranspose) * S.conjTranspose := by rw [hR, Matrix.mul_one]
    _ = S * S.conjTranspose := by rw [hD, Matrix.mul_one]
    _ = 1 := selectionMatrix_mul_conjTranspose sel

/-- Appendix A pDFT-RP pilot conjugate-transpose matrix
$\bm{U}_0^{\mathrm{H}} = \bm{S}\bm{D}\bm{R}\bm{G}_0^{-1} \in \mathbb{C}^{P \times N}$ for
selection matrix $\bm{S}$, DFT matrix $\bm{D}$, permutation matrix $\bm{R}$, and on-grid
channel-steering factor
$\bm{G}_0 = \bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0})$. -/
@[nolint defsWithUnderscore]
noncomputable def pilotConjTranspose {P N : ℕ} (S : Matrix (Fin P) (Fin N) ℂ)
    (D R G0 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin P) (Fin N) ℂ :=
  S * D * R * G0⁻¹

/-- Definitional unfolding of `pilotConjTranspose`. -/
theorem pilotConjTranspose_def {P N : ℕ} (S : Matrix (Fin P) (Fin N) ℂ)
    (D R G0 : Matrix (Fin N) (Fin N) ℂ) :
    pilotConjTranspose S D R G0 = S * D * R * G0⁻¹ := by rfl

/-- Under invertible square $\bm{G}_0 = \bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}
\bm{A}(\bm{0})$, $\bm{U}_0^{\mathrm{H}} = \bm{S}\bm{D}\bm{R}\bm{G}_0^{-1}$ recovers
$\bm{F}(\bm{0}) = \bm{S}\bm{D}\bm{R}$. -/
theorem pilotConjTranspose_mul_eq {P N : ℕ} (S : Matrix (Fin P) (Fin N) ℂ)
    (D R Hbar Θ A0 : Matrix (Fin N) (Fin N) ℂ)
    (hInv : IsUnit (Hbar.conjTranspose * Θ.conjTranspose * A0).det) :
    pilotConjTranspose S D R (Hbar.conjTranspose * Θ.conjTranspose * A0) *
      Hbar.conjTranspose * Θ.conjTranspose * A0 = S * D * R := by
  rw [pilotConjTranspose_def]
  calc
    S * D * R * (Hbar.conjTranspose * Θ.conjTranspose * A0)⁻¹ *
        Hbar.conjTranspose * Θ.conjTranspose * A0 =
      (S * D * R) * ((Hbar.conjTranspose * Θ.conjTranspose * A0)⁻¹ *
        (Hbar.conjTranspose * Θ.conjTranspose * A0)) := by
      simp only [Matrix.mul_assoc]
    _ = (S * D * R) * (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Matrix.nonsing_inv_mul _ hInv]
    _ = S * D * R := Matrix.mul_one _

/-- Constructive pDFT-RP instantiation of `pilotConjTranspose_mul_eq`: recovering `pdftRpMatrix`
satisfying $\bm{F}(\bm{0})\bm{F}(\bm{0})^{\mathrm{H}} = \bm{I}_P$. -/
theorem pilotConjTranspose_mul_eq_pdftRp {P N : ℕ} (sel : Fin P ↪ Fin N)
    (perm : Equiv.Perm (Fin N)) (Hbar Θ A0 : Matrix (Fin N) (Fin N) ℂ)
    (hInv : IsUnit (Hbar.conjTranspose * Θ.conjTranspose * A0).det) :
    pilotConjTranspose (selectionMatrix sel) (Matrix.dftMatrix N)
        (Matrix.permutationUnitary (R := ℂ) perm : Matrix (Fin N) (Fin N) ℂ)
        (Hbar.conjTranspose * Θ.conjTranspose * A0) *
      Hbar.conjTranspose * Θ.conjTranspose * A0 = pdftRpMatrix sel perm :=
  pilotConjTranspose_mul_eq _ _ _ Hbar Θ A0 hInv

/-- For every dimension $N \ge 2$, the rank-1 line-of-sight BS-HAP channel matrix
`bsHapChannel (N := N) (M := N)` has determinant zero. -/
theorem det_bsHapChannel_eq_zero {N : ℕ} (hN : 2 ≤ N) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) :
    (bsHapChannel (N := N) (M := N) α dBarRis dBarBs υRis υBs).det = 0 := by
  let H := bsHapChannel (N := N) (M := N) α dBarRis dBarBs υRis υBs
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [i0, i1] at hval
  let w : Fin N → ℂ := fun j ↦
    (if j = i0 then star (ulaSteeringVec N dBarBs υBs i1) else 0) +
      (if j = i1 then -star (ulaSteeringVec N dBarBs υBs i0) else 0)
  have hw_ne : w ≠ 0 := by
    intro hzero
    have hw1 := congrFun hzero i1
    have hne : i1 ≠ i0 := h01.symm
    simp [w, hne] at hw1
  have hmul : H.mulVec w = 0 := by
    ext r
    simp only [H, Matrix.mulVec, dotProduct, bsHapChannel_apply, w, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    ring
  by_contra hdet
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
  have hw0 : w = 0 := by
    calc
      w = (H⁻¹ * H).mulVec w := by rw [Matrix.nonsing_inv_mul H hunit, Matrix.one_mulVec]
      _ = H⁻¹.mulVec (H.mulVec w) := (Matrix.mulVec_mulVec w H⁻¹ H).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hw_ne hw0

/-- For every $N \ge 2$, the on-grid product
$\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0})$ built from the rank-1 LoS
matrix `bsHapChannel` has determinant zero and is therefore non-invertible. -/
theorem det_bsHapChannel_mul_eq_zero {N : ℕ} (hN : 2 ≤ N) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (Θ A0 : Matrix (Fin N) (Fin N) ℂ) :
    ((bsHapChannel (N := N) (M := N) α dBarRis dBarBs υRis υBs).conjTranspose *
      Θ.conjTranspose * A0).det = 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    det_bsHapChannel_eq_zero hN, star_zero, zero_mul, zero_mul]

/-- Consequently, for every $N \ge 2$, `IsUnit ((bsHapChannelᴴ * Θᴴ * A0).det)` fails. -/
theorem not_isUnit_det_bsHapChannel_mul {N : ℕ} (hN : 2 ≤ N) (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (Θ A0 : Matrix (Fin N) (Fin N) ℂ) :
    ¬ IsUnit ((bsHapChannel (N := N) (M := N) α dBarRis dBarBs υRis υBs).conjTranspose *
      Θ.conjTranspose * A0).det := by
  rw [det_bsHapChannel_mul_eq_zero hN]
  exact not_isUnit_zero

/-! ### Section III.D: Recurrent-OAMP Module A (LMMSE) and Extrinsic Updates -/

/-- R-OAMP Module A linear MMSE (LMMSE) posterior mean estimate
$\bm{x}_A^{\mathrm{post}} = \bm{x}_A^{\mathrm{pri}} +
\frac{v_A^{\mathrm{pri}}}{v_A^{\mathrm{pri}} + \sigma_e^2}
\bm{F}^{\mathrm{H}}(\bm{y} - \bm{F}\bm{x}_A^{\mathrm{pri}})$. -/ @[nolint defsWithUnderscore]
noncomputable def lmmsePostMean {P N : ℕ} (xPri : Fin N → ℂ) (vPri σeSq : ℝ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) : Fin N → ℂ :=
  xPri + ((vPri / (vPri + σeSq) : ℝ) : ℂ) • F.conjTranspose.mulVec (y - F.mulVec xPri)

/-- Definitional unfolding of `lmmsePostMean`. -/
theorem lmmsePostMean_def {P N : ℕ} (xPri : Fin N → ℂ) (vPri σeSq : ℝ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) :
    lmmsePostMean xPri vPri σeSq F y =
      xPri + ((vPri / (vPri + σeSq) : ℝ) : ℂ) • F.conjTranspose.mulVec (y - F.mulVec xPri) := by
  rfl

/-- When $\bm{y} = \bm{F}\bm{x}_A^{\mathrm{pri}}$, the LMMSE posterior mean equals
$\bm{x}_A^{\mathrm{pri}}$. -/
@[simp, grind =]
theorem lmmsePostMean_of_eq {P N : ℕ} (xPri : Fin N → ℂ) (vPri σeSq : ℝ)
    (F : Matrix (Fin P) (Fin N) ℂ) :
    lmmsePostMean xPri vPri σeSq F (F.mulVec xPri) = xPri := by simp [lmmsePostMean]

/-- R-OAMP Module A LMMSE posterior variance
$v_A^{\mathrm{post}} = v_A^{\mathrm{pri}} -
\frac{P}{N} \frac{(v_A^{\mathrm{pri}})^2}{v_A^{\mathrm{pri}} + \sigma_e^2}$. -/
@[nolint defsWithUnderscore] noncomputable def lmmsePostVar (P N : ℕ) (vPri σeSq : ℝ) : ℝ :=
  vPri - ((P : ℝ) / (N : ℝ)) * (vPri ^ 2 / (vPri + σeSq))

/-- Definitional unfolding of `lmmsePostVar`. -/
theorem lmmsePostVar_def (P N : ℕ) (vPri σeSq : ℝ) :
    lmmsePostVar P N vPri σeSq = vPri - ((P : ℝ) / (N : ℝ)) * (vPri ^ 2 / (vPri + σeSq)) := by
  rfl

/-- Innovation covariance inverse identity for any row-orthonormal sensing matrix
$\bm{F}\bm{F}^{\mathrm{H}} = \bm{I}_P$:
$(v^{\mathrm{pri}}\bm{F}\bm{F}^{\mathrm{H}} + \sigma_e^2\bm{I}_P)^{-1} =
(v^{\mathrm{pri}} + \sigma_e^2)^{-1}\bm{I}_P$, reducing the general Kalman gain to
`lmmsePostMean`. -/
theorem lmmseGain_of_mul_conjTranspose_eq_one {P N : ℕ} {F : Matrix (Fin P) (Fin N) ℂ}
    (hF : F * F.conjTranspose = 1) {vPri σeSq : ℝ} (hsum : vPri + σeSq ≠ 0) :
    ((vPri : ℂ) • (F * F.conjTranspose) + (σeSq : ℂ) • (1 : Matrix (Fin P) (Fin P) ℂ))⁻¹ =
      (((vPri + σeSq)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin P) (Fin P) ℂ) := by
  rw [hF, ← add_smul, ← Complex.ofReal_add]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hsum, Complex.ofReal_one, one_smul]

/-- Matrix-trace derivation of `lmmsePostVar` (Eq. (18)): for any row-orthonormal matrix
$\bm{F}\bm{F}^{\mathrm{H}} = \bm{I}_P$ (including `pdftRpMatrix sel perm`) with `0 < N` and
`vPri + σeSq ≠ 0`, the normalized trace of the LMMSE posterior covariance
$v^{\mathrm{pri}}\bm{I}_N -
(v^{\mathrm{pri}})^2 \bm{F}^{\mathrm{H}}(v^{\mathrm{pri}}\bm{F}\bm{F}^{\mathrm{H}} +
\sigma_e^2\bm{I}_P)^{-1}\bm{F}$ equals `lmmsePostVar P N vPri σeSq`. -/
theorem lmmsePostCov_trace_re {P N : ℕ} (hN : 0 < N) {F : Matrix (Fin P) (Fin N) ℂ}
    (hF : F * F.conjTranspose = 1) {vPri σeSq : ℝ} (hsum : vPri + σeSq ≠ 0) :
    let R := (vPri : ℂ) • (F * F.conjTranspose) + (σeSq : ℂ) • (1 : Matrix (Fin P) (Fin P) ℂ)
    let Cpost := (vPri : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      ((vPri ^ 2 : ℝ) : ℂ) • (F.conjTranspose * R⁻¹ * F)
    (1 / (N : ℝ)) * (Matrix.trace Cpost).re = lmmsePostVar P N vPri σeSq := by
  intro R Cpost
  have hR : R⁻¹ = (((vPri + σeSq)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin P) (Fin P) ℂ) :=
    lmmseGain_of_mul_conjTranspose_eq_one hF hsum
  have htrFF : Matrix.trace (F.conjTranspose * F) = (P : ℂ) := by
    rw [Matrix.trace_mul_comm, hF, Matrix.trace_one, Fintype.card_fin]
  have htr : Matrix.trace Cpost =
      ((N : ℂ) * (vPri : ℂ) - ((P : ℂ) * ((vPri ^ 2 / (vPri + σeSq) : ℝ) : ℂ))) := by
    simp only [Cpost, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, htrFF]
    push_cast
    ring
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [htr]
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, lmmsePostVar_def]
  field_simp [hN_ne]

/-- For $P \le N$, $N > 0$, $v_A^{\mathrm{pri}} > 0$, and $\sigma_e^2 > 0$, `lmmsePostVar` is
strictly positive. -/
theorem lmmsePostVar_pos {P N : ℕ} {vPri σeSq : ℝ} (hPN : P ≤ N) (hN : 0 < N)
    (hv : 0 < vPri) (hσ : 0 < σeSq) :
    0 < lmmsePostVar P N vPri σeSq := by
  rw [lmmsePostVar_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hPN_le : (P : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hPN)
  have hfrac_nonneg : 0 ≤ vPri ^ 2 / (vPri + σeSq) := by positivity
  have hmul_le : ((P : ℝ) / (N : ℝ)) * (vPri ^ 2 / (vPri + σeSq)) ≤
      1 * (vPri ^ 2 / (vPri + σeSq)) :=
    mul_le_mul_of_nonneg_right hPN_le hfrac_nonneg
  have hdiff_pos : 0 < vPri - vPri ^ 2 / (vPri + σeSq) := by
    have hsum_pos : 0 < vPri + σeSq := by linarith
    have h_eq : vPri - vPri ^ 2 / (vPri + σeSq) = vPri * σeSq / (vPri + σeSq) := by
      field_simp (discharger := positivity)
      ring
    rw [h_eq]
    positivity
  linarith

/-- For $P > 0$, $N > 0$, $v_A^{\mathrm{pri}} > 0$, and $\sigma_e^2 > 0$, `lmmsePostVar` is
strictly smaller than $v_A^{\mathrm{pri}}$. -/
theorem lmmsePostVar_lt_vPri {P N : ℕ} {vPri σeSq : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hv : 0 < vPri) (hσ : 0 < σeSq) :
    lmmsePostVar P N vPri σeSq < vPri := by
  rw [lmmsePostVar_def]
  have hsub_pos : 0 < ((P : ℝ) / (N : ℝ)) * (vPri ^ 2 / (vPri + σeSq)) := by positivity
  linarith

/-- R-OAMP extrinsic variance update
$v^{\mathrm{ext}} = (1 / v^{\mathrm{post}} - 1 / v^{\mathrm{pri}})^{-1}$. -/
@[nolint defsWithUnderscore] noncomputable def extrinsicVar (vPost vPri : ℝ) : ℝ :=
  (1 / vPost - 1 / vPri)⁻¹

/-- Definitional unfolding of `extrinsicVar`. -/
theorem extrinsicVar_def (vPost vPri : ℝ) :
    extrinsicVar vPost vPri = (1 / vPost - 1 / vPri)⁻¹ := by rfl

/-- Rational form $v^{\mathrm{ext}} = v^{\mathrm{post}} v^{\mathrm{pri}} /
(v^{\mathrm{pri}} - v^{\mathrm{post}})$. -/
theorem extrinsicVar_eq_mul_div_sub {vPost vPri : ℝ} (hPost : vPost ≠ 0) (hPri : vPri ≠ 0) :
    extrinsicVar vPost vPri = vPost * vPri / (vPri - vPost) := by
  have h : 1 / vPost - 1 / vPri = (vPri - vPost) / (vPost * vPri) := by
    rw [div_sub_div _ _ hPost hPri, one_mul, mul_one]
  rw [extrinsicVar_def, h, inv_div]

/-- When $0 < v^{\mathrm{post}} < v^{\mathrm{pri}}$, `extrinsicVar` is strictly positive. -/
theorem extrinsicVar_pos {vPost vPri : ℝ} (hPost : 0 < vPost) (hLt : vPost < vPri) :
    0 < extrinsicVar vPost vPri := by
  rw [extrinsicVar_def, inv_pos, sub_pos]
  exact one_div_lt_one_div_of_lt hPost hLt

/-- Closed-form simplification of Module A's extrinsic variance:
$v_A^{\mathrm{ext}} = \frac{N}{P}(v_A^{\mathrm{pri}} + \sigma_e^2) - v_A^{\mathrm{pri}}$. -/
theorem extrinsicVar_lmmsePostVar {P N : ℕ} {vPri σeSq : ℝ} (hP : 0 < P) (hPN : P ≤ N)
    (hv : 0 < vPri) (hσ : 0 < σeSq) :
    extrinsicVar (lmmsePostVar P N vPri σeSq) vPri =
      ((N : ℝ) / (P : ℝ)) * (vPri + σeSq) - vPri := by
  have hN : 0 < N := lt_of_lt_of_le hP hPN
  have hPost : 0 < lmmsePostVar P N vPri σeSq := lmmsePostVar_pos hPN hN hv hσ
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_pos : 0 < vPri + σeSq := by linarith
  have hsub : vPri - lmmsePostVar P N vPri σeSq =
      ((P : ℝ) / (N : ℝ)) * (vPri ^ 2 / (vPri + σeSq)) := by
    rw [lmmsePostVar_def]
    ring
  rw [extrinsicVar_eq_mul_div_sub hPost.ne' hv.ne', hsub, lmmsePostVar_def]
  field_simp (discharger := positivity)

/-- For $0 < P \le N$, $v_A^{\mathrm{pri}} > 0$, and $\sigma_e^2 > 0$, `lmmsePostVar` is strictly
smaller than $v_A^{\mathrm{pri}}$ and `extrinsicVar` is strictly positive. -/
theorem extrinsicVar_lmmsePostVar_pos {P N : ℕ} {vPri σeSq : ℝ} (hP : 0 < P) (hPN : P ≤ N)
    (hv : 0 < vPri) (hσ : 0 < σeSq) :
    0 < extrinsicVar (lmmsePostVar P N vPri σeSq) vPri :=
  extrinsicVar_pos (lmmsePostVar_pos hPN (lt_of_lt_of_le hP hPN) hv hσ)
    (lmmsePostVar_lt_vPri hP (lt_of_lt_of_le hP hPN) hv hσ)

/-- R-OAMP extrinsic mean vector update
$\bm{x}^{\mathrm{ext}} = v^{\mathrm{ext}}(\bm{x}^{\mathrm{post}} / v^{\mathrm{post}} -
\bm{x}^{\mathrm{pri}} / v^{\mathrm{pri}})$. -/ @[nolint defsWithUnderscore]
noncomputable def extrinsicMean {N : ℕ} (xPost xPri : Fin N → ℂ) (vPost vPri : ℝ) :
    Fin N → ℂ :=
  ((extrinsicVar vPost vPri : ℝ) : ℂ) •
    (((1 / vPost : ℝ) : ℂ) • xPost - ((1 / vPri : ℝ) : ℂ) • xPri)

/-- Definitional unfolding of `extrinsicMean`. -/
theorem extrinsicMean_def {N : ℕ} (xPost xPri : Fin N → ℂ) (vPost vPri : ℝ) :
    extrinsicMean xPost xPri vPost vPri =
      ((extrinsicVar vPost vPri : ℝ) : ℂ) •
        (((1 / vPost : ℝ) : ℂ) • xPost - ((1 / vPri : ℝ) : ℂ) • xPri) := by rfl

/-- Componentwise evaluation of `extrinsicMean`. -/
@[simp, grind =]
lemma extrinsicMean_apply {N : ℕ} (xPost xPri : Fin N → ℂ) (vPost vPri : ℝ) (n : Fin N) :
    extrinsicMean xPost xPri vPost vPri n =
      (extrinsicVar vPost vPri : ℂ) *
        ((1 / vPost : ℂ) * xPost n - (1 / vPri : ℂ) * xPri n) := by
  simp [extrinsicMean]

/-- Scalar completion-of-squares identity for the complex Gaussian exponent under the extrinsic
variance and mean relations. -/
theorem norm_sq_div_extrinsic_identity (z zPost zPri : ℂ) {vPost vPri : ℝ}
    (hPost : vPost ≠ 0) (hPri : vPri ≠ 0) (hSub : vPri - vPost ≠ 0) :
    let vExt := extrinsicVar vPost vPri
    let zExt := (vExt : ℂ) * ((1 / vPost : ℂ) * zPost - (1 / vPri : ℂ) * zPri)
    ‖z - zPost‖ ^ 2 / vPost - ‖zPost‖ ^ 2 / vPost =
      (‖z - zPri‖ ^ 2 / vPri - ‖zPri‖ ^ 2 / vPri) +
        (‖z - zExt‖ ^ 2 / vExt - ‖zExt‖ ^ 2 / vExt) := by
  intro vExt zExt
  have hsq : ∀ a b : ℂ, ‖a - b‖ ^ 2 - ‖b‖ ^ 2 =
      (a.re ^ 2 + a.im ^ 2) - 2 * (a.re * b.re + a.im * b.im) := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  simp only [← sub_div, hsq]
  have hzExt_re : zExt.re = vExt * (1 / vPost * zPost.re - 1 / vPri * zPri.re) := by simp [zExt]
  have hzExt_im : zExt.im = vExt * (1 / vPost * zPost.im - 1 / vPri * zPri.im) := by simp [zExt]
  have hvExt_eq : vExt = vPost * vPri / (vPri - vPost) :=
    extrinsicVar_eq_mul_div_sub hPost hPri
  have hMul : vPost * vPri ≠ 0 := mul_ne_zero hPost hPri
  have hDiv : vPost * vPri / (vPri - vPost) ≠ 0 := div_ne_zero hMul hSub
  rw [hzExt_re, hzExt_im, hvExt_eq]
  field_simp (discharger := assumption)
  ring

/-- Normalization constant $C > 0$ in the Gaussian extrinsic density product identity
$\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{post}}, v^{\mathrm{post}}\bm{I}) =
C\,\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{pri}}, v^{\mathrm{pri}}\bm{I})
\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{ext}}, v^{\mathrm{ext}}\bm{I})$. -/
@[nolint defsWithUnderscore]
noncomputable def extrinsicGaussianScale {N : ℕ} (xPost xPri : Fin N → ℂ)
    (vPost vPri : ℝ) : ℝ :=
  vecComplexGaussianPdf 0 xPost vPost /
    (vecComplexGaussianPdf 0 xPri vPri *
      vecComplexGaussianPdf 0 (extrinsicMean xPost xPri vPost vPri) (extrinsicVar vPost vPri))

/-- Definitional unfolding of `extrinsicGaussianScale`. -/
theorem extrinsicGaussianScale_def {N : ℕ} (xPost xPri : Fin N → ℂ) (vPost vPri : ℝ) :
    extrinsicGaussianScale xPost xPri vPost vPri =
      vecComplexGaussianPdf 0 xPost vPost /
        (vecComplexGaussianPdf 0 xPri vPri *
          vecComplexGaussianPdf 0 (extrinsicMean xPost xPri vPost vPri)
            (extrinsicVar vPost vPri)) := by rfl

/-- For $0 < v^{\mathrm{post}} < v^{\mathrm{pri}}$, `extrinsicGaussianScale` is strictly
positive. -/
theorem extrinsicGaussianScale_pos {N : ℕ} (xPost xPri : Fin N → ℂ) {vPost vPri : ℝ}
    (hPost : 0 < vPost) (hLt : vPost < vPri) :
    0 < extrinsicGaussianScale xPost xPri vPost vPri := by
  rw [extrinsicGaussianScale_def]
  have hPri : 0 < vPri := lt_trans hPost hLt
  have hExt : 0 < extrinsicVar vPost vPri := extrinsicVar_pos hPost hLt
  have h1 : 0 < vecComplexGaussianPdf 0 xPost vPost := vecComplexGaussianPdf_pos 0 xPost hPost
  have h2 : 0 < vecComplexGaussianPdf 0 xPri vPri := vecComplexGaussianPdf_pos 0 xPri hPri
  have h3 : 0 < vecComplexGaussianPdf 0 (extrinsicMean xPost xPri vPost vPri)
      (extrinsicVar vPost vPri) :=
    vecComplexGaussianPdf_pos 0 (extrinsicMean xPost xPri vPost vPri) hExt
  positivity

/-- Exact complex Gaussian extrinsic density product identity (Eq. (19)): for
$0 < v^{\mathrm{post}} < v^{\mathrm{pri}}$,
$\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{post}}, v^{\mathrm{post}}\bm{I}) =
C\,\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{pri}}, v^{\mathrm{pri}}\bm{I})
\mathcal{CN}(\bm{x}; \bm{x}^{\mathrm{ext}}, v^{\mathrm{ext}}\bm{I})$. -/
theorem vecComplexGaussianPdf_eq_extrinsicGaussianScale_mul {N : ℕ}
    (x xPost xPri : Fin N → ℂ) {vPost vPri : ℝ} (hPost : 0 < vPost) (hLt : vPost < vPri) :
    vecComplexGaussianPdf x xPost vPost =
      extrinsicGaussianScale xPost xPri vPost vPri *
        (vecComplexGaussianPdf x xPri vPri *
          vecComplexGaussianPdf x (extrinsicMean xPost xPri vPost vPri)
            (extrinsicVar vPost vPri)) := by
  have hPri : 0 < vPri := lt_trans hPost hLt
  have hSub : vPri - vPost ≠ 0 := (sub_pos.mpr hLt).ne'
  have hExt : 0 < extrinsicVar vPost vPri := extrinsicVar_pos hPost hLt
  rw [extrinsicGaussianScale_def]
  simp only [vecComplexGaussianPdf_def, Pi.zero_apply, zero_sub, norm_neg]
  have h_exp_id :
      -(∑ n : Fin N, ‖x n - xPost n‖ ^ 2) / vPost =
        (-(∑ n : Fin N, ‖xPost n‖ ^ 2) / vPost -
          (-(∑ n : Fin N, ‖xPri n‖ ^ 2) / vPri +
            -(∑ n : Fin N, ‖extrinsicMean xPost xPri vPost vPri n‖ ^ 2) /
              extrinsicVar vPost vPri)) +
        (-(∑ n : Fin N, ‖x n - xPri n‖ ^ 2) / vPri +
          -(∑ n : Fin N, ‖x n - extrinsicMean xPost xPri vPost vPri n‖ ^ 2) /
            extrinsicVar vPost vPri) := by
    have hsum :
        (∑ n : Fin N, (‖x n - xPost n‖ ^ 2 / vPost - ‖xPost n‖ ^ 2 / vPost)) =
          ∑ n : Fin N, ((‖x n - xPri n‖ ^ 2 / vPri - ‖xPri n‖ ^ 2 / vPri) +
            (‖x n - extrinsicMean xPost xPri vPost vPri n‖ ^ 2 / extrinsicVar vPost vPri -
              ‖extrinsicMean xPost xPri vPost vPri n‖ ^ 2 / extrinsicVar vPost vPri)) := by
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      simpa only [extrinsicMean_apply] using
        norm_sq_div_extrinsic_identity (x n) (xPost n) (xPri n) hPost.ne' hPri.ne' hSub
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
    simp only [neg_div]
    linarith [hsum]
  rw [h_exp_id, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add]
  field_simp (discharger := positivity)

/-- Existential form of Eq. (19): there exists $C > 0$ independent of $\bm{x}$ factoring the
posterior Gaussian density into prior times extrinsic densities. -/
theorem exists_pos_vecComplexGaussianPdf_eq_mul {N : ℕ} (xPost xPri : Fin N → ℂ)
    {vPost vPri : ℝ} (hPost : 0 < vPost) (hLt : vPost < vPri) :
    ∃ C > 0, ∀ x : Fin N → ℂ,
      vecComplexGaussianPdf x xPost vPost =
        C * (vecComplexGaussianPdf x xPri vPri *
          vecComplexGaussianPdf x (extrinsicMean xPost xPri vPost vPri)
            (extrinsicVar vPost vPri)) :=
  ⟨extrinsicGaussianScale xPost xPri vPost vPri,
    extrinsicGaussianScale_pos xPost xPri hPost hLt,
    fun x ↦ vecComplexGaussianPdf_eq_extrinsicGaussianScale_mul x xPost xPri hPost hLt⟩

/-! ### Section III.D: Module B Bernoulli-Gaussian Bayes Moments, R-OAMP Loop, and NMSE -/

/-- R-OAMP Module B Bernoulli-Gaussian marginal posterior normalizing denominator
$(1 - \lambda)\mathcal{CN}(0; x_{B,n}^{\mathrm{pri}}, v_B^{\mathrm{pri}}) +
\lambda \mathcal{CN}(0; x_{B,n}^{\mathrm{pri}} - \zeta, v_B^{\mathrm{pri}} + \rho)$. -/
@[nolint defsWithUnderscore]
noncomputable def bgPosteriorNorm (lam : ℝ) (xPri ζ : ℂ) (vPri ρ : ℝ) : ℝ :=
  (1 - lam) * complexGaussianPdf 0 xPri vPri +
    lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ)

/-- Definitional unfolding of `bgPosteriorNorm`. -/
theorem bgPosteriorNorm_def (lam : ℝ) (xPri ζ : ℂ) (vPri ρ : ℝ) :
    bgPosteriorNorm lam xPri ζ vPri ρ =
      (1 - lam) * complexGaussianPdf 0 xPri vPri +
        lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) := by rfl

/-- For $\lambda \in (0, 1)$, $v_B^{\mathrm{pri}} > 0$, and $\rho > 0$, `bgPosteriorNorm` is
strictly positive. -/
theorem bgPosteriorNorm_pos {lam vPri ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hv : 0 < vPri) (hρ : 0 < ρ) (xPri ζ : ℂ) :
    0 < bgPosteriorNorm lam xPri ζ vPri ρ := by
  rw [bgPosteriorNorm_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have h2 : 0 < complexGaussianPdf 0 xPri vPri := complexGaussianPdf_pos 0 xPri hv
  have h3 : 0 < complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) :=
    complexGaussianPdf_pos 0 (xPri - ζ) (by linarith)
  positivity

/-- Posterior active-path probability $\pi_n = P(d_n = 1 \mid x_{B,n}^{\mathrm{pri}})$ in
Module B. -/ @[nolint defsWithUnderscore]
noncomputable def bgActiveProb (lam : ℝ) (xPri ζ : ℂ) (vPri ρ : ℝ) : ℝ :=
  lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) / bgPosteriorNorm lam xPri ζ vPri ρ

/-- Definitional unfolding of `bgActiveProb`. -/
theorem bgActiveProb_def (lam : ℝ) (xPri ζ : ℂ) (vPri ρ : ℝ) :
    bgActiveProb lam xPri ζ vPri ρ =
      lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) / bgPosteriorNorm lam xPri ζ vPri ρ := by
  rfl

/-- For $\lambda \in (0, 1)$, $v_B^{\mathrm{pri}} > 0$, and $\rho > 0$, `bgActiveProb` lies in
$(0, 1)$. -/
theorem bgActiveProb_mem_Ioo {lam vPri ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hv : 0 < vPri) (hρ : 0 < ρ) (xPri ζ : ℂ) :
    bgActiveProb lam xPri ζ vPri ρ ∈ Set.Ioo 0 1 := by
  rw [bgActiveProb_def, bgPosteriorNorm_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hG0 : 0 < complexGaussianPdf 0 xPri vPri := complexGaussianPdf_pos 0 xPri hv
  have hG1 : 0 < complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) :=
    complexGaussianPdf_pos 0 (xPri - ζ) (by linarith)
  have hnum : 0 < lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) := mul_pos hlam0 hG1
  have hden : 0 < (1 - lam) * complexGaussianPdf 0 xPri vPri +
      lam * complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) := by positivity
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith [mul_pos h1 hG0]

/-- Posterior mean
$\frac{\rho x_{B,n}^{\mathrm{pri}} + v_B^{\mathrm{pri}} \zeta}{v_B^{\mathrm{pri}} + \rho}$
of the active Gaussian component ($d_n = 1$) in R-OAMP Module B. -/
@[nolint defsWithUnderscore] noncomputable def bgActiveMean (xPri ζ : ℂ) (vPri ρ : ℝ) : ℂ :=
  ((ρ / (vPri + ρ) : ℝ) : ℂ) * xPri + ((vPri / (vPri + ρ) : ℝ) : ℂ) * ζ

/-- Definitional unfolding of `bgActiveMean`. -/
theorem bgActiveMean_def (xPri ζ : ℂ) (vPri ρ : ℝ) :
    bgActiveMean xPri ζ vPri ρ =
      ((ρ / (vPri + ρ) : ℝ) : ℂ) * xPri + ((vPri / (vPri + ρ) : ℝ) : ℂ) * ζ := by rfl

/-- Exact complex Gaussian product completion-of-squares identity: multiplying likelihood
$\mathcal{CN}(x^{\mathrm{pri}}; q, v^{\mathrm{pri}})$ and prior $\mathcal{CN}(q; \zeta, \rho)$
yields marginal likelihood $\mathcal{CN}(0; x^{\mathrm{pri}} - \zeta, v^{\mathrm{pri}} + \rho)$
times posterior Gaussian $\mathcal{CN}(q; m_{\mathrm{act}}, v_{\mathrm{act}})$. -/
theorem complexGaussianPdf_mul_complexGaussianPdf (xPri q ζ : ℂ) {vPri ρ : ℝ}
    (hv : 0 < vPri) (hρ : 0 < ρ) :
    complexGaussianPdf xPri q vPri * complexGaussianPdf q ζ ρ =
      complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) *
        complexGaussianPdf q (bgActiveMean xPri ζ vPri ρ) (vPri * ρ / (vPri + ρ)) := by
  have hsum : 0 < vPri + ρ := add_pos hv hρ
  have hsum_ne : vPri + ρ ≠ 0 := hsum.ne'
  simp only [complexGaussianPdf_def]
  have hnorm :
      (1 / (Real.pi * vPri)) * (1 / (Real.pi * ρ)) =
        (1 / (Real.pi * (vPri + ρ))) * (1 / (Real.pi * (vPri * ρ / (vPri + ρ)))) := by
    field_simp [Real.pi_ne_zero, hv.ne', hρ.ne', hsum_ne]
  have hexp :
      (-‖xPri - q‖ ^ 2 / vPri) + (-‖q - ζ‖ ^ 2 / ρ) =
        (-‖(0 : ℂ) - (xPri - ζ)‖ ^ 2 / (vPri + ρ)) +
          (-‖q - bgActiveMean xPri ζ vPri ρ‖ ^ 2 / (vPri * ρ / (vPri + ρ))) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [zero_sub, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      bgActiveMean_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hv.ne', hρ.ne', hsum_ne]
    ring
  calc
    (1 / (Real.pi * vPri) * Real.exp (-‖xPri - q‖ ^ 2 / vPri)) *
        (1 / (Real.pi * ρ) * Real.exp (-‖q - ζ‖ ^ 2 / ρ))
      = ((1 / (Real.pi * vPri)) * (1 / (Real.pi * ρ))) *
          Real.exp ((-‖xPri - q‖ ^ 2 / vPri) + (-‖q - ζ‖ ^ 2 / ρ)) := by rw [Real.exp_add]; ring
    _ = ((1 / (Real.pi * (vPri + ρ))) * (1 / (Real.pi * (vPri * ρ / (vPri + ρ))))) *
          Real.exp ((-‖(0 : ℂ) - (xPri - ζ)‖ ^ 2 / (vPri + ρ)) +
            (-‖q - bgActiveMean xPri ζ vPri ρ‖ ^ 2 / (vPri * ρ / (vPri + ρ)))) := by
          rw [hnorm, hexp]
    _ = (1 / (Real.pi * (vPri + ρ)) * Real.exp (-‖(0 : ℂ) - (xPri - ζ)‖ ^ 2 / (vPri + ρ))) *
          (1 / (Real.pi * (vPri * ρ / (vPri + ρ))) *
            Real.exp (-‖q - bgActiveMean xPri ζ vPri ρ‖ ^ 2 / (vPri * ρ / (vPri + ρ)))) := by
          rw [Real.exp_add]; ring

/-- R-OAMP Module B MMSE posterior mean vector $\bm{x}_B^{\mathrm{post}} \in \mathbb{C}^N$. -/
@[nolint defsWithUnderscore]
noncomputable def bgPostMean {N : ℕ} (lam : ℝ) (xPri : Fin N → ℂ) (ζ : ℂ) (vPri ρ : ℝ) :
    Fin N → ℂ :=
  fun n ↦ (bgActiveProb lam (xPri n) ζ vPri ρ : ℂ) * bgActiveMean (xPri n) ζ vPri ρ

/-- Definitional unfolding of `bgPostMean`. -/
theorem bgPostMean_def {N : ℕ} (lam : ℝ) (xPri : Fin N → ℂ) (ζ : ℂ) (vPri ρ : ℝ) :
    bgPostMean lam xPri ζ vPri ρ =
      fun n ↦ (bgActiveProb lam (xPri n) ζ vPri ρ : ℂ) * bgActiveMean (xPri n) ζ vPri ρ := by
  rfl

/-- R-OAMP Module B average posterior variance
$v_B^{\mathrm{post}} = \frac{1}{N} \sum_{n=1}^N \mathrm{Var}(x_n \mid \bm{x}_B^{\mathrm{pri}})$. -/
@[nolint defsWithUnderscore]
noncomputable def bgPostVar {N : ℕ} (lam : ℝ) (xPri : Fin N → ℂ) (ζ : ℂ) (vPri ρ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N,
    bgActiveProb lam (xPri n) ζ vPri ρ *
      (vPri * ρ / (vPri + ρ) +
        (1 - bgActiveProb lam (xPri n) ζ vPri ρ) * ‖bgActiveMean (xPri n) ζ vPri ρ‖ ^ 2)

/-- Definitional unfolding of `bgPostVar`. -/
theorem bgPostVar_def {N : ℕ} (lam : ℝ) (xPri : Fin N → ℂ) (ζ : ℂ) (vPri ρ : ℝ) :
    bgPostVar lam xPri ζ vPri ρ =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        bgActiveProb lam (xPri n) ζ vPri ρ *
          (vPri * ρ / (vPri + ρ) +
            (1 - bgActiveProb lam (xPri n) ζ vPri ρ) *
              ‖bgActiveMean (xPri n) ζ vPri ρ‖ ^ 2) := by rfl

/-- Proof of Algorithm 1 line 8 marginal normalizer: integrating the Bernoulli-Gaussian likelihood
product over $q \in \mathbb{C}$ yields `bgPosteriorNorm`. -/
theorem integral_bgMarginalUnnorm_eq_bgPosteriorNorm (lam : ℝ) (xPri ζ : ℂ)
    {vPri ρ : ℝ} (hv : 0 < vPri) (hρ : 0 < ρ) :
    (1 - lam) * complexGaussianPdf 0 xPri vPri +
        lam * ∫ q : ℂ, complexGaussianPdf xPri q vPri * complexGaussianPdf q ζ ρ =
      bgPosteriorNorm lam xPri ζ vPri ρ := by
  have hv_act : 0 < vPri * ρ / (vPri + ρ) := div_pos (mul_pos hv hρ) (add_pos hv hρ)
  have hm := (integral_complexGaussianPdf_moments (bgActiveMean xPri ζ vPri ρ) hv_act).1
  simp_rw [complexGaussianPdf_mul_complexGaussianPdf xPri _ ζ hv hρ, integral_const_mul, hm,
    mul_one, bgPosteriorNorm_def]

/-- Proof of Algorithm 1 line 8 posterior mean: integrating $q$ against the normalized
Bernoulli-Gaussian posterior yields `bgPostMean`. -/
theorem integral_bgPostDensity_eq_bgPostMean {lam vPri ρ : ℝ} (xPri ζ : ℂ)
    (hv : 0 < vPri) (hρ : 0 < ρ) :
    ((lam / bgPosteriorNorm lam xPri ζ vPri ρ : ℝ) : ℂ) *
        ∫ q : ℂ, (complexGaussianPdf xPri q vPri * complexGaussianPdf q ζ ρ) • q =
      bgPostMean lam (fun _ : Fin 1 ↦ xPri) ζ vPri ρ 0 := by
  have hv_act : 0 < vPri * ρ / (vPri + ρ) := div_pos (mul_pos hv hρ) (add_pos hv hρ)
  have hm := (integral_complexGaussianPdf_moments (bgActiveMean xPri ζ vPri ρ) hv_act).2.1
  have hrew : (fun q : ℂ ↦ (complexGaussianPdf xPri q vPri * complexGaussianPdf q ζ ρ) • q) =
      fun q : ℂ ↦ complexGaussianPdf 0 (xPri - ζ) (vPri + ρ) •
        (complexGaussianPdf q (bgActiveMean xPri ζ vPri ρ) (vPri * ρ / (vPri + ρ)) • q) := by
    ext q
    rw [complexGaussianPdf_mul_complexGaussianPdf xPri q ζ hv hρ, smul_smul]
  rw [hrew, integral_smul, hm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    bgPostMean_def, bgActiveProb_def]
  dsimp only
  congr 2
  ring

/-- Proof of Algorithm 1 line 8 posterior variance: evaluating the centered second moment of the
Bernoulli-Gaussian posterior via `properComplexGaussianMeasure` yields `bgPostVar`. -/
theorem variance_bgPostDensity_eq_bgPostVar (lam : ℝ) (xPri ζ : ℂ)
    {vPri ρ : ℝ} (hv : 0 < vPri) (hρ : 0 < ρ) :
    let π := bgActiveProb lam xPri ζ vPri ρ
    let mAct := bgActiveMean xPri ζ vPri ρ
    let vAct := vPri * ρ / (vPri + ρ)
    let mPost := bgPostMean lam (fun _ : Fin 1 ↦ xPri) ζ vPri ρ 0
    (1 - π) * ‖0 - mPost‖ ^ 2 +
        π * ∫ q : ℂ, complexGaussianPdf q mAct vAct * ‖q - mPost‖ ^ 2 =
      bgPostVar lam (fun _ : Fin 1 ↦ xPri) ζ vPri ρ := by
  intro π mAct vAct mPost
  have hv_act : 0 < vAct := div_pos (mul_pos hv hρ) (add_pos hv hρ)
  let C : Matrix (Fin 1) (Fin 1) ℂ := (vAct : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let mVec : Fin 1 → ℂ := fun _ ↦ mAct
  have hC : C.PosDef := posDef_ofReal_smul_one 1 hv_act
  let μ := properComplexGaussianMeasure mVec C
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have hpdf : ∀ w : Fin 1 → ℂ,
      complexGaussianPdf (e w) mAct vAct = properComplexGaussianPDFReal mVec C w := by
    intro w
    have hw : w = fun _ : Fin 1 ↦ e w := by
      ext i
      rw [Fin.eq_zero i]
      rfl
    conv_rhs => rw [hw]
    exact complexGaussianPdf_eq_properComplexGaussianPDFReal (e w) mAct hv_act
  have hm_eq :
      μ = volume.withDensity (fun w ↦ ENNReal.ofReal (properComplexGaussianPDFReal mVec C w)) := by
    rw [show μ = properComplexGaussianMeasure mVec C from rfl,
      properComplexGaussianMeasure_eq_withDensity mVec hC]
    simp_rw [properComplexGaussianPDF_eq_ofReal]
  have hmeas : AEMeasurable (properComplexGaussianPDFReal mVec C) volume :=
    (measurable_properComplexGaussianPDFReal mVec C).aemeasurable
  have hnn : 0 ≤ᵐ[volume] properComplexGaussianPDFReal mVec C :=
    ae_of_all _ (properComplexGaussianPDFReal_nonneg mVec C)
  have hint_sq : Integrable (fun w : Fin 1 → ℂ ↦ ‖w 0 - mAct‖ ^ 2) μ :=
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure mVec C 0
  have hint_lin : Integrable (fun w : Fin 1 → ℂ ↦ w 0 - mAct) μ :=
    ((memLp_apply_properComplexGaussianMeasure mVec C 0 1 (by simp)).integrable le_rfl).sub
      (integrable_const mAct)
  have hint_cross :
      Integrable (fun w : Fin 1 → ℂ ↦ 2 * (star (mAct - mPost) * (w 0 - mAct)).re) μ :=
    ((hint_lin.const_mul (star (mAct - mPost))).re).const_mul 2
  have h_cross_zero :
      (∫ w : Fin 1 → ℂ, 2 * (star (mAct - mPost) * (w 0 - mAct)).re ∂μ) = 0 := by
    have hlin0 : (∫ w : Fin 1 → ℂ, w 0 - mAct ∂μ) = 0 := by
      have hid_int : Integrable (fun w : Fin 1 → ℂ ↦ w) μ :=
        integrable_pi_iff.mpr (fun i ↦
          (memLp_apply_properComplexGaussianMeasure mVec C i 1 (by simp)).integrable le_rfl)
      have heval : ∫ w : Fin 1 → ℂ, w 0 ∂μ = (∫ w : Fin 1 → ℂ, w ∂μ) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).integral_comp_comm hid_int
      rw [integral_sub ((memLp_apply_properComplexGaussianMeasure mVec C 0 1 (by simp)).integrable
        le_rfl) (integrable_const mAct), heval, integral_id_properComplexGaussianMeasure]
      simp [mVec]
    rw [integral_const_mul, ← RCLike.re_eq_complex_re,
      integral_re (hint_lin.const_mul (star (mAct - mPost))), integral_const_mul, hlin0,
      mul_zero, RCLike.re_eq_complex_re, Complex.zero_re, mul_zero]
  have h_decomp : ∀ q : ℂ, ‖q - mPost‖ ^ 2 =
      ‖q - mAct‖ ^ 2 + 2 * (star (mAct - mPost) * (q - mAct)).re + ‖mAct - mPost‖ ^ 2 := by
    intro q
    have hsum : q - mPost = (q - mAct) + (mAct - mPost) := by ring
    rw [hsum, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add, mul_comm (q - mAct)]
    simp only [Complex.star_def]
    ring
  have h_int_act :
      (∫ q : ℂ, complexGaussianPdf q mAct vAct * ‖q - mPost‖ ^ 2) =
        vAct + ‖mAct - mPost‖ ^ 2 := by
    calc
      ∫ q : ℂ, complexGaussianPdf q mAct vAct * ‖q - mPost‖ ^ 2
        = ∫ w : Fin 1 → ℂ, complexGaussianPdf (e w) mAct vAct * ‖e w - mPost‖ ^ 2 :=
          (he.integral_comp' (fun q ↦ complexGaussianPdf q mAct vAct * ‖q - mPost‖ ^ 2)).symm
      _ = ∫ w : Fin 1 → ℂ, properComplexGaussianPDFReal mVec C w • ‖w 0 - mPost‖ ^ 2 := by
          simp_rw [hpdf, smul_eq_mul]
          rfl
      _ = ∫ w : Fin 1 → ℂ, ‖w 0 - mPost‖ ^ 2 ∂μ := by
          rw [hm_eq, integral_withDensity_ofReal hmeas hnn]
      _ = ∫ w : Fin 1 → ℂ,
            (‖w 0 - mAct‖ ^ 2 + 2 * (star (mAct - mPost) * (w 0 - mAct)).re +
              ‖mAct - mPost‖ ^ 2) ∂μ := by
          refine integral_congr_ae (ae_of_all _ (fun w ↦ h_decomp (w 0)))
      _ = (∫ w : Fin 1 → ℂ, ‖w 0 - mAct‖ ^ 2 +
              2 * (star (mAct - mPost) * (w 0 - mAct)).re ∂μ) +
            (∫ _ : Fin 1 → ℂ, ‖mAct - mPost‖ ^ 2 ∂μ) :=
          integral_add (hint_sq.add hint_cross) (integrable_const _)
      _ = (∫ w : Fin 1 → ℂ, ‖w 0 - mAct‖ ^ 2 ∂μ) +
            (∫ w : Fin 1 → ℂ, 2 * (star (mAct - mPost) * (w 0 - mAct)).re ∂μ) +
            (∫ _ : Fin 1 → ℂ, ‖mAct - mPost‖ ^ 2 ∂μ) := by
          rw [integral_add hint_sq hint_cross]
      _ = (C 0 0).re + 0 + ‖mAct - mPost‖ ^ 2 := by
          rw [integral_norm_sq_sub_eval_properComplexGaussianMeasure mVec hC.posSemidef 0,
            h_cross_zero, integral_const]
          simp [Measure.real, measure_univ]
      _ = vAct + ‖mAct - mPost‖ ^ 2 := by simp [C]
  rw [h_int_act]
  have hm0 : mPost = (π : ℂ) * mAct := by rfl
  have hn1 : ‖0 - mPost‖ ^ 2 = π ^ 2 * ‖mAct‖ ^ 2 := by
    rw [zero_sub, norm_neg, hm0, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn2 : ‖mAct - mPost‖ ^ 2 = (1 - π) ^ 2 * ‖mAct‖ ^ 2 := by
    have hfac : mAct - mPost = ((1 - π : ℝ) : ℂ) * mAct := by
      rw [hm0]
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hn1, hn2, bgPostVar_def, Fin.sum_univ_one]
  dsimp only [π, mAct, vAct]
  norm_num
  ring

/-- Componentwise proof of Algorithm 1 line 8 posterior mean for arbitrary dimension `N`:
integrating $q$ against the $n$-th marginal Bernoulli-Gaussian posterior equals
`bgPostMean lam xPri ζ vPri ρ n`. -/
theorem integral_bgPostDensity_eq_bgPostMean_fin {N : ℕ} {lam vPri ρ : ℝ}
    (xPri : Fin N → ℂ) (ζ : ℂ) (hv : 0 < vPri) (hρ : 0 < ρ) (n : Fin N) :
    ((lam / bgPosteriorNorm lam (xPri n) ζ vPri ρ : ℝ) : ℂ) *
        ∫ q : ℂ, (complexGaussianPdf (xPri n) q vPri * complexGaussianPdf q ζ ρ) • q =
      bgPostMean lam xPri ζ vPri ρ n := by
  simpa [bgPostMean_def] using integral_bgPostDensity_eq_bgPostMean (xPri n) ζ hv hρ

/-- Proof of Algorithm 1 line 8 average posterior variance for arbitrary dimension `N`: averaging
the marginal centered second moments over all $n \in \mathrm{Fin}\,N$ yields `bgPostVar`. -/
theorem variance_bgPostDensity_eq_bgPostVar_fin {N : ℕ} (lam : ℝ) (xPri : Fin N → ℂ)
    (ζ : ℂ) {vPri ρ : ℝ} (hv : 0 < vPri) (hρ : 0 < ρ) :
    (1 / (N : ℝ)) * ∑ n : Fin N,
        (let π := bgActiveProb lam (xPri n) ζ vPri ρ
         let mAct := bgActiveMean (xPri n) ζ vPri ρ
         let vAct := vPri * ρ / (vPri + ρ)
         let mPost := bgPostMean lam xPri ζ vPri ρ n
         (1 - π) * ‖0 - mPost‖ ^ 2 +
           π * ∫ q : ℂ, complexGaussianPdf q mAct vAct * ‖q - mPost‖ ^ 2) =
      bgPostVar lam xPri ζ vPri ρ := by
  rw [bgPostVar_def]
  congr 1
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  have h1 := variance_bgPostDensity_eq_bgPostVar lam (xPri n) ζ hv hρ
  simpa [bgPostMean_def, bgPostVar_def, Fin.sum_univ_one] using h1

/-- For $\lambda \in (0, 1)$, $v_B^{\mathrm{pri}} > 0$, and $\rho > 0$, `bgPostVar` is
nonnegative. -/
theorem bgPostVar_nonneg {N : ℕ} {lam vPri ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hv : 0 < vPri) (hρ : 0 < ρ) (xPri : Fin N → ℂ) (ζ : ℂ) :
    0 ≤ bgPostVar lam xPri ζ vPri ρ := by
  rw [bgPostVar_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ ↦ ?_))
  have hpi := bgActiveProb_mem_Ioo hlam0 hlam1 hv hρ (xPri n) ζ
  rcases hpi with ⟨hpi0, hpi1⟩
  have h1 : 0 ≤ 1 - bgActiveProb lam (xPri n) ζ vPri ρ := by linarith
  positivity

/-- For $N > 0$, $\lambda \in (0, 1)$, $v_B^{\mathrm{pri}} > 0$, and $\rho > 0$, `bgPostVar` is
strictly positive. -/
theorem bgPostVar_pos {N : ℕ} (hN : 0 < N) {lam vPri ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hv : 0 < vPri) (hρ : 0 < ρ) (xPri : Fin N → ℂ) (ζ : ℂ) :
    0 < bgPostVar lam xPri ζ vPri ρ := by
  rw [bgPostVar_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let n0 : Fin N := ⟨0, hN⟩
  refine mul_pos (by positivity) (Finset.sum_pos' (fun n _ ↦ ?_) ⟨n0, Finset.mem_univ n0, ?_⟩)
  · rcases bgActiveProb_mem_Ioo hlam0 hlam1 hv hρ (xPri n) ζ with ⟨_, hpi1⟩
    have h1 : 0 ≤ 1 - bgActiveProb lam (xPri n) ζ vPri ρ := by linarith
    positivity
  · rcases bgActiveProb_mem_Ioo hlam0 hlam1 hv hρ (xPri n0) ζ with ⟨hpi0, hpi1⟩
    have h1 : 0 ≤ 1 - bgActiveProb lam (xPri n0) ζ vPri ρ := by linarith
    have hv_act : 0 < vPri * ρ / (vPri + ρ) := by positivity
    have hterm : 0 ≤ (1 - bgActiveProb lam (xPri n0) ζ vPri ρ) *
        ‖bgActiveMean (xPri n0) ζ vPri ρ‖ ^ 2 := by positivity
    exact mul_pos hpi0 (by linarith)

/-- Default maximum inner R-OAMP iterations $I_c^{\max} = 50$ from Algorithm 1. -/
@[nolint defsWithUnderscore] def roampDefaultMaxInner : ℕ := 50

/-- Definitional unfolding of `roampDefaultMaxInner`. -/
theorem roampDefaultMaxInner_def : roampDefaultMaxInner = 50 := by rfl

/-- Algorithm 1 line 1 initialization $\bm{x}_A^{\mathrm{pri}} = \bm{0}$. -/
@[nolint defsWithUnderscore] def roampInitXPriA (N : ℕ) : Fin N → ℂ := 0

/-- Definitional unfolding of `roampInitXPriA`. -/
theorem roampInitXPriA_def (N : ℕ) : roampInitXPriA N = 0 := by rfl

/-- Algorithm 1 line 1 initialization $v_A^{\mathrm{pri}} = \lambda \rho$. -/
@[nolint defsWithUnderscore] def roampInitVPriA (lam ρ : ℝ) : ℝ := lam * ρ

/-- Definitional unfolding of `roampInitVPriA`. -/
theorem roampInitVPriA_def (lam ρ : ℝ) : roampInitVPriA lam ρ = lam * ρ := by rfl

/-- Positivity of `roampInitVPriA` for $\lambda > 0$ and $\rho > 0$. -/
theorem roampInitVPriA_pos {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) :
    0 < roampInitVPriA lam ρ :=
  mul_pos hlam hρ

/-- Algorithm 1 line 1 initialization $\Delta\bm{\phi} = \bm{0}$. -/
@[nolint defsWithUnderscore] def roampInitΔφ (N : ℕ) : Fin N → ℝ := 0

/-- Definitional unfolding of `roampInitΔφ`. -/
theorem roampInitΔφ_def (N : ℕ) : roampInitΔφ N = 0 := by rfl

/-- Module B posterior state $(\bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}})$ produced by
Algorithm 1 lines 4–8 (and output in line 11). -/
@[nolint defsWithUnderscore] noncomputable def roampModuleBState {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) : (Fin N → ℂ) × ℝ :=
  let xPostA := lmmsePostMean xPriA vPriA σeSq F y
  let vPostA := lmmsePostVar P N vPriA σeSq
  let xPriB := extrinsicMean xPostA xPriA vPostA vPriA
  let vPriB := extrinsicVar vPostA vPriA
  (bgPostMean lam xPriB ζ vPriB ρ, bgPostVar lam xPriB ζ vPriB ρ)

/-- Definitional unfolding of `roampModuleBState`. -/
theorem roampModuleBState_def {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (xPriA : Fin N → ℂ) (vPriA : ℝ) :
    roampModuleBState lam σeSq ρ ζ F y xPriA vPriA =
      (let xPostA := lmmsePostMean xPriA vPriA σeSq F y
       let vPostA := lmmsePostVar P N vPriA σeSq
       let xPriB := extrinsicMean xPostA xPriA vPostA vPriA
       let vPriB := extrinsicVar vPostA vPriA
       (bgPostMean lam xPriB ζ vPriB ρ, bgPostVar lam xPriB ζ vPriB ρ)) := by rfl

/-- Strict positivity of `(roampModuleBState ...).2` when $0 < P \le N$, $\lambda \in (0, 1)$,
$v_A^{\mathrm{pri}} > 0$, $\sigma_e^2 > 0$, and $\rho > 0$. -/
theorem roampModuleBState_snd_pos {P N : ℕ} (hP : 0 < P) (hPN : P ≤ N) {lam σeSq ρ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hσ : 0 < σeSq) (hρ : 0 < ρ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (xPriA : Fin N → ℂ) {vPriA : ℝ}
    (hv : 0 < vPriA) :
    0 < (roampModuleBState lam σeSq ρ ζ F y xPriA vPriA).2 := by
  rw [roampModuleBState_def]
  exact bgPostVar_pos (lt_of_lt_of_le hP hPN) hlam0 hlam1
    (extrinsicVar_lmmsePostVar_pos hP hPN hv hσ) hρ _ ζ

/-- One inner R-OAMP cycle combining Module A (LMMSE + extrinsic message) and Module B
(Bernoulli-Gaussian MMSE + extrinsic message back to Module A) as specified in Algorithm 1. -/
@[nolint defsWithUnderscore] noncomputable def roampInnerStep {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) : (Fin N → ℂ) × ℝ :=
  let xPostA := lmmsePostMean xPriA vPriA σeSq F y
  let vPostA := lmmsePostVar P N vPriA σeSq
  let xPriB := extrinsicMean xPostA xPriA vPostA vPriA
  let vPriB := extrinsicVar vPostA vPriA
  let xPostB := bgPostMean lam xPriB ζ vPriB ρ
  let vPostB := bgPostVar lam xPriB ζ vPriB ρ
  (extrinsicMean xPostB xPriB vPostB vPriB, extrinsicVar vPostB vPriB)

/-- Definitional unfolding of `roampInnerStep`. -/
theorem roampInnerStep_def {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) :
    roampInnerStep lam σeSq ρ ζ F y xPriA vPriA =
      (let xPostA := lmmsePostMean xPriA vPriA σeSq F y
       let vPostA := lmmsePostVar P N vPriA σeSq
       let xPriB := extrinsicMean xPostA xPriA vPostA vPriA
       let vPriB := extrinsicVar vPostA vPriA
       let xPostB := bgPostMean lam xPriB ζ vPriB ρ
       let vPostB := bgPostVar lam xPriB ζ vPriB ρ
       (extrinsicMean xPostB xPriB vPostB vPriB, extrinsicVar vPostB vPriB)) := by rfl

/-- Iterated Algorithm 1 inner R-OAMP loop (`nIter` steps, lines 3–10). -/
@[nolint defsWithUnderscore] noncomputable def roampInnerLoop {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (nIter : ℕ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) : (Fin N → ℂ) × ℝ :=
  (fun s ↦ roampInnerStep lam σeSq ρ ζ F y s.1 s.2)^[nIter] (xPriA, vPriA)

/-- Definitional unfolding of `roampInnerLoop`. -/
theorem roampInnerLoop_def {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (nIter : ℕ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) :
    roampInnerLoop lam σeSq ρ ζ F y nIter xPriA vPriA =
      (fun s ↦ roampInnerStep lam σeSq ρ ζ F y s.1 s.2)^[nIter] (xPriA, vPriA) := by rfl

/-- Zero iterations of `roampInnerLoop` leave `(xPriA, vPriA)` unchanged. -/
theorem roampInnerLoop_zero {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (xPriA : Fin N → ℂ) (vPriA : ℝ) :
    roampInnerLoop lam σeSq ρ ζ F y 0 xPriA vPriA = (xPriA, vPriA) := by rfl

/-- Successor step identity for `roampInnerLoop`. -/
theorem roampInnerLoop_succ {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (nIter : ℕ)
    (xPriA : Fin N → ℂ) (vPriA : ℝ) :
    roampInnerLoop lam σeSq ρ ζ F y (nIter + 1) xPriA vPriA =
      let prev := roampInnerLoop lam σeSq ρ ζ F y nIter xPriA vPriA
      roampInnerStep lam σeSq ρ ζ F y prev.1 prev.2 := by
  simp [roampInnerLoop_def, Function.iterate_succ_apply']

/-- Positivity guard for `roampInnerStep`'s output extrinsic variance $v_B^{\mathrm{ext}}$ under
$0 < P \le N$, $\lambda \in (0, 1)$, positive inputs, and Module B contraction
$v_B^{\mathrm{post}} < v_B^{\mathrm{pri}}$. -/
theorem roampInnerStep_snd_pos {P N : ℕ} (hP : 0 < P) (hPN : P ≤ N) {lam σeSq ρ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hσ : 0 < σeSq) (hρ : 0 < ρ) (ζ : ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (y : Fin P → ℂ) (s : (Fin N → ℂ) × ℝ) (hvPos : 0 < s.2)
    (hvBLt :
      let vPostA := lmmsePostVar P N s.2 σeSq
      let xPriB := extrinsicMean (lmmsePostMean s.1 s.2 σeSq F y) s.1 vPostA s.2
      let vPriB := extrinsicVar vPostA s.2
      bgPostVar lam xPriB ζ vPriB ρ < vPriB) :
    0 < (roampInnerStep lam σeSq ρ ζ F y s.1 s.2).2 := by
  have hN : 0 < N := lt_of_lt_of_le hP hPN
  have hvPriB : 0 < extrinsicVar (lmmsePostVar P N s.2 σeSq) s.2 :=
    extrinsicVar_lmmsePostVar_pos hP hPN hvPos hσ
  have hvPostB : 0 < bgPostVar lam
      (extrinsicMean (lmmsePostMean s.1 s.2 σeSq F y) s.1 (lmmsePostVar P N s.2 σeSq) s.2)
      ζ (extrinsicVar (lmmsePostVar P N s.2 σeSq) s.2) ρ :=
    bgPostVar_pos hN hlam0 hlam1 hvPriB hρ _ ζ
  exact extrinsicVar_pos hvPostB hvBLt

/-- Normalized mean square error (NMSE)
$\mathrm{NMSE}(\hat{\bm{h}}) = \|\hat{\bm{h}} - \bm{h}\|^2 / \|\bm{h}\|^2$ (Eq. (43)). -/
@[nolint defsWithUnderscore] noncomputable def nmse {N : ℕ} (hHat h : Fin N → ℂ) : ℝ :=
  (∑ n : Fin N, ‖hHat n - h n‖ ^ 2) / (∑ n : Fin N, ‖h n‖ ^ 2)

/-- Definitional unfolding of `nmse`. -/
theorem nmse_def {N : ℕ} (hHat h : Fin N → ℂ) :
    nmse hHat h = (∑ n : Fin N, ‖hHat n - h n‖ ^ 2) / (∑ n : Fin N, ‖h n‖ ^ 2) := by rfl

/-- The NMSE metric is nonnegative for all channel vectors. -/
theorem nmse_nonneg {N : ℕ} (hHat h : Fin N → ℂ) : 0 ≤ nmse hHat h := by
  rw [nmse_def]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- The NMSE of an exact channel estimate $\hat{\bm{h}} = \bm{h}$ is zero. -/
@[simp, grind =]
theorem nmse_self {N : ℕ} (h : Fin N → ℂ) : nmse h h = 0 := by simp [nmse]

/-- For a non-zero true channel vector $\bm{h} \neq \bm{0}$, the NMSE vanishes if and only if
$\hat{\bm{h}} = \bm{h}$. -/
theorem nmse_eq_zero_iff {N : ℕ} {hHat h : Fin N → ℂ} (hh : ∃ n : Fin N, h n ≠ 0) :
    nmse hHat h = 0 ↔ hHat = h := by
  constructor
  · intro hzero
    rw [nmse_def] at hzero
    rcases hh with ⟨n0, hn0⟩
    have hden_pos : 0 < ∑ n : Fin N, ‖h n‖ ^ 2 := by
      refine Finset.sum_pos' (fun n _ ↦ sq_nonneg ‖h n‖) ⟨n0, Finset.mem_univ n0, ?_⟩
      exact sq_pos_of_pos (norm_pos_iff.mpr hn0)
    have hnum_zero : (∑ n : Fin N, ‖hHat n - h n‖ ^ 2) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden_pos.ne'
    have hall : ∀ n ∈ Finset.univ, ‖hHat n - h n‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg _)).mp hnum_zero
    ext n
    have hn := sq_eq_zero_iff.mp (hall n (Finset.mem_univ n))
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · rintro rfl
    exact nmse_self hHat

end Papers.arxiv_2304_04163
end
