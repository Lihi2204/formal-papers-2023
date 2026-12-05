module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Miura, Toshiki Shibahara, Masanobu
   Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida, "On R\'{e}nyi Differential Privacy in
   Statistics-Based Synthetic Data Generation", arXiv:2303.17849 (v1),
   https://arxiv.org/abs/2303.17849v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Rényi Differential Privacy in Statistics-Based Synthetic Data Generation

Domain objects, empirical statistics, dataset classes, adjacency relations, Gaussian synthetic
data mechanisms, and privacy bound formulas from Miura et al. (`arXiv:2303.17849v1`) over
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`main.tex:172-366`).

- `Notations` (`main.tex:172-179`): `IsNormalizedRecord`, `IsNormalizedDataset`.
- `Neighboring datasets` (`main.tex:184-190`): `UnboundedAddAdj`, `unboundedAddAdj_snoc`,
  `unboundedAddAdj_bounded_bridge`.
- `Synthetic Data Generation` (`main.tex:244-267`, `pic:gen-algo`): `sampleMean`, `sampleCov`,
  `clipToCube`, `syntheticGaussian`, `syntheticMechanism`, `syntheticMechanismK`,
  `syntheticMechanismN`.
- `sec:main` & `prop:rdp-dp` (`main.tex:229-366`): `InSigmaClass`, `tauParam`, `epsAlpha1`,
  `epsAlpha2`, `epsUnbounded`, `cParam`, `corBoundSet`, `corBound`, `rdpToDpEps`, `UnboundedCond`.

## Formalization Notes

None in this definitions module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Papers.arxiv_2303_17849

/-! ### Records and Normalized Datasets -/

section RecordsAndDatasets

/-- A normalized $d$-dimensional data record $x \in [-1, 1]^d$ in Euclidean space. -/
def IsNormalizedRecord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, x j ∈ Set.Icc (-1 : ℝ) 1
/-- Definitional unfolding for `IsNormalizedRecord`. -/
theorem isNormalizedRecord_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsNormalizedRecord x = ∀ j : Fin d, x j ∈ Set.Icc (-1 : ℝ) 1 := by rfl
/-- Equivalence characterization for `IsNormalizedRecord`. -/
@[grind =] theorem isNormalizedRecord_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsNormalizedRecord x ↔ ∀ j : Fin d, x j ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
/-- Lower coordinate bound `-1 ≤ x j` for a normalized record. -/
theorem IsNormalizedRecord.neg_one_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsNormalizedRecord x) (j : Fin d) : (-1 : ℝ) ≤ x j := (hx j).1
/-- Upper coordinate bound `x j ≤ 1` for a normalized record. -/
theorem IsNormalizedRecord.le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsNormalizedRecord x) (j : Fin d) : x j ≤ 1 := (hx j).2
/-- Absolute coordinate bound `|x j| ≤ 1` for a normalized record. -/
theorem IsNormalizedRecord.abs_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsNormalizedRecord x) (j : Fin d) : |x j| ≤ 1 :=
  abs_le.mpr ⟨hx.neg_one_le j, hx.le_one j⟩

/-- A normalized dataset of $n$ records in $[-1, 1]^d$. -/
def IsNormalizedDataset {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, IsNormalizedRecord (D i)
/-- Definitional unfolding for `IsNormalizedDataset`. -/
theorem isNormalizedDataset_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedDataset D = ∀ i : Fin n, IsNormalizedRecord (D i) := by rfl
/-- Equivalence characterization for `IsNormalizedDataset`. -/
@[simp, grind =] theorem isNormalizedDataset_iff {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedDataset D ↔ ∀ i : Fin n, IsNormalizedRecord (D i) := Iff.rfl
/-- Coordinate projection of `IsNormalizedDataset`. -/
theorem IsNormalizedDataset.apply {d n : ℕ} {D : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD : IsNormalizedDataset D) (i : Fin n) : IsNormalizedRecord (D i) := hD i

/-- Any two normalized records in $[-1, 1]^d$ satisfy `‖u - v‖ ^ 2 ≤ 4 * d`. -/
theorem norm_sq_sub_le_four_mul_dim {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : IsNormalizedRecord u) (hv : IsNormalizedRecord v) : ‖u - v‖ ^ 2 ≤ 4 * (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin d, ‖(u - v).ofLp j‖ ^ 2 ≤ (4 : ℝ) := fun j ↦ by
    have h1 := hu.neg_one_le j; have h2 := hu.le_one j
    have h3 := hv.neg_one_le j; have h4 := hv.le_one j
    change |u j - v j| ^ 2 ≤ 4; rw [sq_abs]; nlinarith
  calc ∑ j : Fin d, ‖(u - v).ofLp j‖ ^ 2
      ≤ ∑ _j : Fin d, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 4 * (d : ℝ) := by simp [mul_comm]

/-- Any two normalized records in $[-1, 1]^d$ have Euclidean distance at most $2 \sqrt{d}$. -/
theorem norm_sub_le_two_sqrt_dim {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : IsNormalizedRecord u) (hv : IsNormalizedRecord v) : ‖u - v‖ ≤ 2 * Real.sqrt d := by
  have hsq : ‖u - v‖ ^ 2 ≤ (2 * Real.sqrt d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; linarith [norm_sq_sub_le_four_mul_dim hu hv]
  nlinarith [norm_nonneg (u - v), Real.sqrt_nonneg d]

end RecordsAndDatasets

/-! ### Sample Mean and Covariance Matrix -/

section SampleMeanAndCovariance

/-- Empirical mean vector $\mu = \frac{1}{n} \sum_{i=1}^n x_i$ of a dataset $D$. -/
noncomputable def sampleMean {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ i : Fin n, D i
/-- Definitional unfolding for `sampleMean`. -/
theorem sampleMean_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean D = ((n : ℝ)⁻¹) • ∑ i : Fin n, D i := by rfl
/-- Coordinate evaluation of `sampleMean`. -/
@[simp, grind =] theorem sampleMean_apply {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    sampleMean D j = (n : ℝ)⁻¹ * ∑ i : Fin n, D i j := by
  rw [sampleMean_def, PiLp.smul_apply, smul_eq_mul]
  congr 1; change (WithLp.ofLp (∑ i : Fin n, D i)) j = ∑ i : Fin n, (D i).ofLp j
  simp [Finset.sum_apply]

/-- For a nonempty normalized dataset, the empirical mean vector lies in $[-1, 1]^d$. -/
theorem isNormalizedRecord_sampleMean {d n : ℕ} (hn : 0 < n)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : IsNormalizedDataset D) :
    IsNormalizedRecord (sampleMean D) := fun j ↦ by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : -(n : ℝ) ≤ ∑ i : Fin n, D i j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hD.apply i).neg_one_le j
  have hhi : ∑ i : Fin n, D i j ≤ n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hD.apply i).le_one j
  rw [sampleMean_apply]
  exact ⟨by nlinarith [inv_mul_cancel₀ hn_pos.ne', inv_nonneg.mpr hn_pos.le],
    by nlinarith [inv_mul_cancel₀ hn_pos.ne', inv_nonneg.mpr hn_pos.le]⟩

/-- Distance squared from a normalized record to the empirical mean is at most $4 d$. -/
theorem norm_sq_sub_sampleMean_le_four_mul_dim {d n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : IsNormalizedDataset D) :
    ‖x - sampleMean D‖ ^ 2 ≤ 4 * (d : ℝ) :=
  norm_sq_sub_le_four_mul_dim hx (isNormalizedRecord_sampleMean hn hD)

/-- Distance from a normalized record to the empirical mean is at most $2 \sqrt{d}$. -/
theorem norm_sub_sampleMean_le_two_sqrt_dim {d n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : IsNormalizedDataset D) :
    ‖x - sampleMean D‖ ≤ 2 * Real.sqrt d :=
  norm_sub_le_two_sqrt_dim hx (isNormalizedRecord_sampleMean hn hD)

/-- Empirical covariance matrix $\Sigma = \frac{1}{n} \sum_{i=1}^n x_i x_i^\top - \mu \mu^\top$.
-/
noncomputable def sampleCov {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (D i).ofLp (D i).ofLp) -
    Matrix.vecMulVec (sampleMean D).ofLp (sampleMean D).ofLp
/-- Definitional unfolding for `sampleCov`. -/
theorem sampleCov_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleCov D = ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (D i).ofLp (D i).ofLp) -
      Matrix.vecMulVec (sampleMean D).ofLp (sampleMean D).ofLp := by rfl
/-- Entrywise evaluation of `sampleCov`. -/
@[simp, grind =] theorem sampleCov_apply {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    sampleCov D j k =
      (n : ℝ)⁻¹ * (∑ i : Fin n, D i j * D i k) - sampleMean D j * sampleMean D k := by
  simp [sampleCov_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- Centered representation $\Sigma = \frac{1}{n} \sum_{i=1}^n (x_i - \mu)(x_i - \mu)^\top$. -/
theorem sampleCov_eq_centered {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleCov D = (n : ℝ)⁻¹ •
      ∑ i : Fin n, Matrix.vecMulVec (D i - sampleMean D).ofLp (D i - sampleMean D).ofLp := by
  ext j k
  simp only [sampleCov_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  cases n with
  | zero => simp
  | succ m =>
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj : ∑ i : Fin (m + 1), D i j = ((m + 1 : ℕ) : ℝ) * sampleMean D j := by
      rw [sampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    have hk : ∑ i : Fin (m + 1), D i k = ((m + 1 : ℕ) : ℝ) * sampleMean D k := by
      rw [sampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    have hexp : ∀ i : Fin (m + 1), (D i - sampleMean D).ofLp j * (D i - sampleMean D).ofLp k =
        D i j * D i k - D i j * sampleMean D k - sampleMean D j * D i k +
          sampleMean D j * sampleMean D k :=
      fun i ↦ by change (D i j - sampleMean D j) * (D i k - sampleMean D k) = _; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hj, hk]; field_simp; ring

/-- The empirical covariance matrix is positive semidefinite. -/
theorem sampleCov_posSemidef {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCov D).PosSemidef := by
  rw [sampleCov_eq_centered]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D i - sampleMean D).ofLp
/-- The empirical covariance matrix is Hermitian. -/
theorem sampleCov_isHermitian {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCov D).IsHermitian := (sampleCov_posSemidef D).isHermitian
/-- The empirical covariance matrix is symmetric. -/
theorem sampleCov_isSymm {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCov D).IsSymm := Matrix.isHermitian_iff_isSymm.mp (sampleCov_isHermitian D)

/-- Quadratic form of the empirical covariance matrix. -/
theorem dotProduct_sampleCov {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (z.ofLp ⬝ᵥ (D i - sampleMean D).ofLp) ^ 2 := by
  rw [sampleCov_eq_centered, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
    sq]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    ring

end SampleMeanAndCovariance

/-! ### Dataset Class $\mathcal{D}_\sigma$, $\tau$, and Hypercube Witnesses -/

section SigmaClass

/-- The dataset class $\mathcal{D}_\sigma$ of normalized datasets whose empirical covariance
quadratic form is bounded below by $\sigma$ on the unit sphere. -/
def InSigmaClass (d n : ℕ) (σ : ℝ) (D : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNormalizedDataset D ∧
    ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 → σ ≤ z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp)
/-- Definitional unfolding for `InSigmaClass`. -/
theorem inSigmaClass_def (d n : ℕ) (σ : ℝ) (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    InSigmaClass d n σ D = (IsNormalizedDataset D ∧
      ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 → σ ≤ z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp)) := by rfl
/-- Equivalence characterization for `InSigmaClass`. -/
@[grind =] theorem inSigmaClass_iff (d n : ℕ) (σ : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    InSigmaClass d n σ D ↔ IsNormalizedDataset D ∧
      ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 → σ ≤ z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) := Iff.rfl
/-- Normalization projection from `InSigmaClass`. -/
theorem InSigmaClass.isNormalizedDataset {d n : ℕ} {σ : ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D) :
    IsNormalizedDataset D := hD.1
/-- Unit-sphere spectral bound projection from `InSigmaClass`. -/
theorem InSigmaClass.norm_eq_one_le {d n : ℕ} {σ : ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1) :
    σ ≤ z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) := hD.2 z hz

/-- When $\sigma > 0$, any dataset in $\mathcal{D}_\sigma$ has positive-definite covariance. -/
theorem InSigmaClass.posDef {d n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D) :
    (sampleCov D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (sampleCov_isHermitian D) fun x hx ↦ ?_
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_ne)
  let z : EuclideanSpace ℝ (Fin d) := (‖y‖⁻¹) • y
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hy_ne
  have hquad := hD.norm_eq_one_le hz
  have hsc : z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) =
      (‖y‖ ^ 2)⁻¹ * (x ⬝ᵥ (sampleCov D *ᵥ x)) := by
    have hz_of : z.ofLp = (‖y‖⁻¹) • x := rfl
    rw [hz_of, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsc] at hquad
  have heq : (‖y‖ ^ 2)⁻¹ * (x ⬝ᵥ (sampleCov D *ᵥ x)) * ‖y‖ ^ 2 = x ⬝ᵥ (sampleCov D *ᵥ x) := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hquad hpos.le
  rw [heq] at hmul
  exact (mul_pos hσ hpos).trans_le hmul

/-- When $d > 0$, $\sigma \le \lambda_{\min}(\Sigma_D)$ for any $D \in \mathcal{D}_\sigma$. -/
theorem InSigmaClass.sigma_le_minEigenvalue {d n : ℕ} [NeZero d] {σ : ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D) :
    σ ≤ (sampleCov_isHermitian D).minEigenvalue := by
  classical
  have hHerm := sampleCov_isHermitian D
  obtain ⟨i₀, hi₀⟩ := hHerm.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hHerm.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one i₀
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hv_norm, one_pow]
  have hquad : v.ofLp ⬝ᵥ (sampleCov D *ᵥ v.ofLp) = hHerm.minEigenvalue := by
    rw [hHerm.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, hi₀]
  simpa only [hquad] using hD.norm_eq_one_le hv_norm

/-- When $d > 0$, every dataset in $\mathcal{D}_\sigma$ forces $\sigma \le 1$. -/
theorem InSigmaClass.sigma_le_one {d n : ℕ} (hd : 0 < d) {σ : ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D) : σ ≤ 1 := by
  classical
  let j₀ : Fin d := ⟨0, hd⟩
  let z : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ 1
  have hz : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [z, EuclideanSpace.single]
    nlinarith [norm_nonneg z]
  have hquad := hD.norm_eq_one_le hz
  have hz_dot : z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) = sampleCov D j₀ j₀ := by
    simp [z, EuclideanSpace.single, dotProduct, Matrix.mulVec]
  rw [hz_dot, sampleCov_apply] at hquad
  have hdiag : (n : ℝ)⁻¹ * ∑ i : Fin n, D i j₀ * D i j₀ ≤ 1 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsum : ∑ i : Fin (m + 1), D i j₀ * D i j₀ ≤ ((m + 1 : ℕ) : ℝ) := by
        calc ∑ i : Fin (m + 1), D i j₀ * D i j₀
            ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              nlinarith [(hD.isNormalizedDataset.apply i).neg_one_le j₀,
                (hD.isNormalizedDataset.apply i).le_one j₀]
          _ = ((m + 1 : ℕ) : ℝ) := by simp
      nlinarith [inv_mul_cancel₀ hm.ne', inv_nonneg.mpr hm.le]
  linarith [mul_self_nonneg (sampleMean D j₀)]

/-- The parameter $\tau = 4 d / \sigma$. -/
noncomputable def tauParam (d : ℕ) (σ : ℝ) : ℝ := 4 * (d : ℝ) / σ
/-- Definitional unfolding for `tauParam`. -/
theorem tauParam_def (d : ℕ) (σ : ℝ) : tauParam d σ = 4 * (d : ℝ) / σ := by rfl
/-- Positivity of $\tau$ when $d > 0$ and $\sigma > 0$. -/
theorem tauParam_pos {d : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) : 0 < tauParam d σ := by
  rw [tauParam_def]; positivity
/-- Lower bound $4 d \le \tau$ when $0 < \sigma \le 1$. -/
theorem four_le_tauParam (d : ℕ) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) :
    4 * (d : ℝ) ≤ tauParam d σ := by
  rw [tauParam_def, le_div_iff₀ hσ₀]; exact mul_le_of_le_one_right (by positivity) hσ₁

private def flipCoordEquiv {d : ℕ} (j : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun b := Function.update b j (!b j)
  invFun b := Function.update b j (!b j)
  left_inv b := by ext k; by_cases hk : k = j <;> simp [hk]
  right_inv b := by ext k; by_cases hk : k = j <;> simp [hk]

private lemma sum_rademacher_coord {d : ℕ} (j : Fin d) :
    ∑ b : Fin d → Bool, (if b j then (1 : ℝ) else -1) = 0 := by
  classical
  have hinv := Fintype.sum_equiv (flipCoordEquiv j)
    (fun b ↦ if b j then (1 : ℝ) else -1) (fun b ↦ -(if b j then (1 : ℝ) else -1))
    fun b ↦ by dsimp [flipCoordEquiv]; simp; cases b j <;> norm_num
  simp only [Finset.sum_neg_distrib] at hinv; linarith

private lemma sum_rademacher_prod {d : ℕ} (j k : Fin d) :
    ∑ b : Fin d → Bool, (if b j then (1 : ℝ) else -1) * (if b k then (1 : ℝ) else -1) =
      if j = k then ((2 ^ d : ℕ) : ℝ) else 0 := by
  classical
  by_cases hjk : j = k
  · subst hjk
    have hterm : ∀ b : Fin d → Bool,
        (if b j then (1 : ℝ) else -1) * (if b j then (1 : ℝ) else -1) = 1 :=
      fun b ↦ by cases b j <;> norm_num
    simp [hterm]
  · simp only [hjk, ↓reduceIte]
    have hinv := Fintype.sum_equiv (flipCoordEquiv j)
      (fun b ↦ (if b j then (1 : ℝ) else -1) * (if b k then (1 : ℝ) else -1))
      (fun b ↦ -((if b j then (1 : ℝ) else -1) * (if b k then (1 : ℝ) else -1)))
      fun b ↦ by
        dsimp [flipCoordEquiv]; simp [Ne.symm hjk]; cases b j <;> cases b k <;> norm_num
    simp only [Finset.sum_neg_distrib] at hinv; linarith

private lemma inSigmaClass_of_sampleCov_one {d n : ℕ} {σ : ℝ} (hσ : σ ≤ 1)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : IsNormalizedDataset D)
    (hcov : sampleCov D = 1) : InSigmaClass d n σ D := by
  refine ⟨hnorm, fun z hz ↦ ?_⟩; rw [hcov, Matrix.one_mulVec]
  have hnsq : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [← hnsq, hz, one_pow]; exact hσ

/-- Non-vacuity witness for `InSigmaClass`: the $2^d$-point Rademacher hypercube dataset has
mean $0$, covariance $I_d$, and belongs to $\mathcal{D}_\sigma$ for all $\sigma \le 1$. -/
theorem exists_inSigmaClass (d : ℕ) {σ : ℝ} (hσ : σ ≤ 1) :
    ∃ D : Fin (2 ^ d) → EuclideanSpace ℝ (Fin d),
      InSigmaClass d (2 ^ d) σ D ∧ sampleMean D = 0 ∧ sampleCov D = 1 := by
  classical
  let e : Fin (2 ^ d) ≃ (Fin d → Bool) :=
    (finCongr (by simp)).trans (Fintype.equivFin (Fin d → Bool)).symm
  let D : Fin (2 ^ d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 fun j ↦ if (e i) j then (1 : ℝ) else -1
  have hnorm : IsNormalizedDataset D := fun i j ↦ by
    change (if (e i) j then (1 : ℝ) else -1) ∈ _; split_ifs <;> norm_num
  have hmean : sampleMean D = 0 := by
    ext j; rw [sampleMean_apply, PiLp.zero_apply]
    have heq := Fintype.sum_equiv e (fun i : Fin (2 ^ d) ↦ D i j)
      (fun b : Fin d → Bool ↦ if b j then (1 : ℝ) else -1) fun _ ↦ rfl
    rw [heq, sum_rademacher_coord, mul_zero]
  have hcov : sampleCov D = 1 := by
    ext j k; rw [sampleCov_apply, hmean, PiLp.zero_apply, zero_mul, sub_zero]
    have heq := Fintype.sum_equiv e (fun i : Fin (2 ^ d) ↦ D i j * D i k)
      (fun b : Fin d → Bool ↦ (if b j then (1 : ℝ) else -1) * (if b k then (1 : ℝ) else -1))
      fun _ ↦ rfl
    rw [heq, sum_rademacher_prod]
    have hpos : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, Matrix.one_apply_eq]; exact inv_mul_cancel₀ hpos
    · simp [hjk]
  exact ⟨D, inSigmaClass_of_sampleCov_one hσ hnorm hcov, hmean, hcov⟩

/-- Repeated hypercube witness of size $m \cdot 2^d$ ($m > 0$) for `InSigmaClass`. -/
theorem exists_inSigmaClass_mul (d : ℕ) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≤ 1) :
    ∃ D : Fin (m * 2 ^ d) → EuclideanSpace ℝ (Fin d),
      InSigmaClass d (m * 2 ^ d) σ D ∧ sampleMean D = 0 ∧ sampleCov D = 1 := by
  obtain ⟨D₀, hD₀, hmean₀, hcov₀⟩ := exists_inSigmaClass d hσ
  let D : Fin (m * 2 ^ d) → EuclideanSpace ℝ (Fin d) :=
    fun idx ↦ D₀ (finProdFinEquiv.symm idx).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hsum_eq : ∀ f : Fin (2 ^ d) → ℝ,
      ∑ idx : Fin (m * 2 ^ d), f (finProdFinEquiv.symm idx).2 =
        (m : ℝ) * ∑ i : Fin (2 ^ d), f i := fun f ↦ by
    have he := Fintype.sum_equiv finProdFinEquiv.symm
      (fun idx ↦ f (finProdFinEquiv.symm idx).2) (fun p : Fin m × Fin (2 ^ d) ↦ f p.2)
      fun _ ↦ rfl
    rw [he, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmean : sampleMean D = 0 := by
    ext j; rw [sampleMean_apply, PiLp.zero_apply]
    change ((m * 2 ^ d : ℕ) : ℝ)⁻¹ *
      ∑ idx : Fin (m * 2 ^ d), D₀ (finProdFinEquiv.symm idx).2 j = 0
    have h0 : ∑ i : Fin (2 ^ d), D₀ i j = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hmean₀) j
      rw [sampleMean_apply, PiLp.zero_apply, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero h2d_pos.ne')
    rw [hsum_eq (fun i ↦ D₀ i j), h0, mul_zero, mul_zero]
  have hcov : sampleCov D = 1 := by
    ext j k; rw [sampleCov_apply, hmean, PiLp.zero_apply, zero_mul, sub_zero]
    change ((m * 2 ^ d : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (m * 2 ^ d),
        D₀ (finProdFinEquiv.symm idx).2 j * D₀ (finProdFinEquiv.symm idx).2 k =
      (1 : Matrix (Fin d) (Fin d) ℝ) j k
    have hcov_jk : ((2 ^ d : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ d), D₀ i j * D₀ i k =
        (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
      simpa only [sampleCov_apply, hmean₀, PiLp.zero_apply, zero_mul, sub_zero] using
        congrFun (congrFun hcov₀ j) k
    rw [hsum_eq (fun i ↦ D₀ i j * D₀ i k), ← hcov_jk, Nat.cast_mul, mul_inv]; field_simp
  exact ⟨D, inSigmaClass_of_sampleCov_one hσ
    (fun idx ↦ hD₀.isNormalizedDataset.apply _) hcov, hmean, hcov⟩

end SigmaClass

/-! ### Neighboring Datasets (Unbounded and Bounded Bridge) -/

section NeighboringDatasets

/-- Unbounded addition-adjacency between $D_1$ of size $n$ and $D_2$ of size $n + 1$. -/
def UnboundedAddAdj {Z : Type*} {n : ℕ} (D₁ : Fin n → Z) (D₂ : Fin (n + 1) → Z) : Prop :=
  ∃ (x : Z) (e : Fin (n + 1) ≃ Option (Fin n)),
    ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁
/-- Definitional unfolding for `UnboundedAddAdj`. -/
theorem unboundedAddAdj_def {Z : Type*} {n : ℕ} (D₁ : Fin n → Z) (D₂ : Fin (n + 1) → Z) :
    UnboundedAddAdj D₁ D₂ = (∃ (x : Z) (e : Fin (n + 1) ≃ Option (Fin n)),
      ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) := by rfl
/-- Equivalence characterization for `UnboundedAddAdj`. -/
@[grind =] theorem unboundedAddAdj_iff {Z : Type*} {n : ℕ} (D₁ : Fin n → Z)
    (D₂ : Fin (n + 1) → Z) :
    UnboundedAddAdj D₁ D₂ ↔ ∃ (x : Z) (e : Fin (n + 1) ≃ Option (Fin n)),
      ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁ := Iff.rfl

private def finLastOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun o := Option.elim o (Fin.last n) Fin.castSucc
  left_inv j := Fin.lastCases (by simp) (fun _ ↦ by simp) j
  right_inv o := by cases o <;> simp

/-- Appending a record via `Fin.snoc` satisfies `UnboundedAddAdj`. -/
theorem unboundedAddAdj_snoc {Z : Type*} {n : ℕ} (D₁ : Fin n → Z) (x : Z) :
    UnboundedAddAdj D₁ (Fin.snoc D₁ x) :=
  ⟨x, finLastOptionEquiv n, Fin.lastCases (by simp [finLastOptionEquiv])
    (fun _ ↦ by simp [finLastOptionEquiv])⟩

private lemma unboundedAddAdj_snoc_of_adjacent {Z : Type*} {n : ℕ} {D₁ D₂ : Fin n → Z}
    {i₀ : Fin n} (hEq : ∀ i : Fin n, i ≠ i₀ → D₁ i = D₂ i) :
    UnboundedAddAdj D₂ (Fin.snoc D₁ (D₂ i₀)) := by
  classical
  let e : Fin (n + 1) ≃ Option (Fin n) :=
    (Equiv.swap i₀.castSucc (Fin.last n)).trans (finLastOptionEquiv n)
  refine ⟨D₁ i₀, e, Fin.lastCases ?_ fun k ↦ ?_⟩
  · simp [e, Equiv.swap_apply_right, finLastOptionEquiv]
  · by_cases hk : k = i₀
    · subst hk; simp [e, Equiv.swap_apply_left, finLastOptionEquiv]
    · have hsw := Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hk (Fin.castSucc_injective n h)) (Fin.castSucc_ne_last k)
      simp [e, hsw, finLastOptionEquiv, hEq k hk]

/-- Any two boundedly adjacent datasets of size $n$ admit a common $(n + 1)$-extension. -/
theorem unboundedAddAdj_bounded_bridge {Z : Type*} {n : ℕ} {D₁ D₂ : Fin n → Z}
    (hAdj : InformationTheory.AdjacentDatasets D₁ D₂) :
    ∃ D₃ : Fin (n + 1) → Z, UnboundedAddAdj D₁ D₃ ∧ UnboundedAddAdj D₂ D₃ := by
  obtain ⟨i₀, hEq⟩ := (InformationTheory.adjacentDatasets_iff D₁ D₂).mp hAdj
  exact ⟨Fin.snoc D₁ (D₂ i₀), unboundedAddAdj_snoc D₁ (D₂ i₀),
    unboundedAddAdj_snoc_of_adjacent hEq⟩

/-- Normalized version of `unboundedAddAdj_bounded_bridge`. -/
theorem unboundedAddAdj_bounded_bridge_normalized {d n : ℕ}
    {D₁ D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : IsNormalizedDataset D₁) (hD₂ : IsNormalizedDataset D₂)
    (hAdj : InformationTheory.AdjacentDatasets D₁ D₂) :
    ∃ D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
      IsNormalizedDataset D₃ ∧ UnboundedAddAdj D₁ D₃ ∧ UnboundedAddAdj D₂ D₃ := by
  obtain ⟨i₀, hEq⟩ := (InformationTheory.adjacentDatasets_iff D₁ D₂).mp hAdj
  refine ⟨Fin.snoc D₁ (D₂ i₀), Fin.lastCases (by simpa using hD₂.apply i₀)
    (fun i ↦ by simpa using hD₁.apply i), unboundedAddAdj_snoc D₁ (D₂ i₀),
    unboundedAddAdj_snoc_of_adjacent hEq⟩

end NeighboringDatasets

/-! ### Synthetic Data Generation Mechanisms $\mathcal{M}_G$ and $\mathcal{M}_G^n$ -/

section Mechanisms

/-- Coordinate-wise clipping onto the hypercube $[-1, 1]^d$. -/
noncomputable def clipToCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ max (-1 : ℝ) (min 1 (x j))
/-- Definitional unfolding for `clipToCube`. -/
theorem clipToCube_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    clipToCube x = WithLp.toLp 2 fun j ↦ max (-1 : ℝ) (min 1 (x j)) := by rfl
/-- Coordinate evaluation of `clipToCube`. -/
@[simp, grind =] theorem clipToCube_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    clipToCube x j = max (-1 : ℝ) (min 1 (x j)) := by rfl
/-- Continuity of `clipToCube`. -/
theorem continuous_clipToCube {d : ℕ} : Continuous (clipToCube (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi_iff.mpr fun j ↦
    continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j))
/-- Measurability of `clipToCube`. -/
theorem measurable_clipToCube {d : ℕ} : Measurable (clipToCube (d := d)) :=
  continuous_clipToCube.measurable
/-- Every image of `clipToCube` is a normalized record in $[-1, 1]^d$. -/
theorem isNormalizedRecord_clipToCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsNormalizedRecord (clipToCube x) := fun j ↦ by
  rw [clipToCube_apply]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The unclipped multivariate Gaussian distribution $\mathcal{N}(\mu_D, \Sigma_D)$. -/
noncomputable def syntheticGaussian {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian (sampleMean D) (sampleCov D)
/-- Definitional unfolding for `syntheticGaussian`. -/
theorem syntheticGaussian_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    syntheticGaussian D =
      ProbabilityTheory.multivariateGaussian (sampleMean D) (sampleCov D) := by rfl
/-- `syntheticGaussian D` is a probability measure. -/
instance isProbabilityMeasure_syntheticGaussian {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (syntheticGaussian D) := by
  rw [syntheticGaussian_def]; infer_instance

/-- The single-record synthetic data generation mechanism $\mathcal{M}_G(D)$. -/
noncomputable def syntheticMechanism {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) := (syntheticGaussian D).map clipToCube
/-- Definitional unfolding for `syntheticMechanism`. -/
theorem syntheticMechanism_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    syntheticMechanism D = (syntheticGaussian D).map clipToCube := by rfl
/-- `syntheticMechanism D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanism {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (syntheticMechanism D) := by
  rw [syntheticMechanism_def]; infer_instance

/-- The $k$-record product mechanism outputting $k$ i.i.d. records from $\mathcal{M}_G(D)$. -/
noncomputable def syntheticMechanismK {d n : ℕ} (k : ℕ)
    (D : Fin n → EuclideanSpace ℝ (Fin d)) : Measure (Fin k → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin k ↦ syntheticMechanism D
/-- Definitional unfolding for `syntheticMechanismK`. -/
theorem syntheticMechanismK_def {d n : ℕ} (k : ℕ) (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    syntheticMechanismK k D = Measure.pi fun _ : Fin k ↦ syntheticMechanism D := by rfl
/-- `syntheticMechanismK k D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismK {d n : ℕ} (k : ℕ)
    (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (syntheticMechanismK k D) := by
  rw [syntheticMechanismK_def]; infer_instance

/-- The $n$-record product mechanism $\mathcal{M}_G^n(D)$ outputting $n$ synthetic records. -/
noncomputable def syntheticMechanismN {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  syntheticMechanismK n D
/-- Definitional unfolding for `syntheticMechanismN`. -/
theorem syntheticMechanismN_def {d n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d)) :
    syntheticMechanismN D = syntheticMechanismK n D := by rfl
/-- `syntheticMechanismN D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismN {d n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (syntheticMechanismN D) := by
  rw [syntheticMechanismN_def]; infer_instance

end Mechanisms

/-! ### Privacy Bound Functions and Admissibility Conditions -/

section PrivacyBounds

/-- The record-addition Rényi divergence bound $\varepsilon_{\alpha 1}(d, \sigma, \alpha, n)$. -/
noncomputable def epsAlpha1 (d : ℕ) (σ α : ℝ) (n : ℕ) : ℝ :=
  let τ := tauParam d σ
  α / 2 * (τ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α))) +
    α * (d : ℝ) / (2 * (α - 1)) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) -
    (d : ℝ) / (2 * (α - 1)) * Real.log (1 - α / ((n : ℝ) + 1)) -
    1 / (2 * (α - 1)) * Real.log (min 1
      ((1 + α * ((n : ℝ) * τ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
        (1 + τ / ((n : ℝ) + 1)) ^ α))
/-- Definitional unfolding for `epsAlpha1`. -/
theorem epsAlpha1_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    epsAlpha1 d σ α n = let τ := tauParam d σ
      α / 2 * (τ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α))) +
        α * (d : ℝ) / (2 * (α - 1)) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) -
        (d : ℝ) / (2 * (α - 1)) * Real.log (1 - α / ((n : ℝ) + 1)) -
        1 / (2 * (α - 1)) * Real.log (min 1
          ((1 + α * ((n : ℝ) * τ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
            (1 + τ / ((n : ℝ) + 1)) ^ α)) := by rfl

/-- The record-removal Rényi divergence bound $\varepsilon_{\alpha 2}(d, \sigma, \alpha, n)$. -/
noncomputable def epsAlpha2 (d : ℕ) (σ α : ℝ) (n : ℕ) : ℝ :=
  let τ := tauParam d σ
  α / 2 * (τ / ((n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * τ)) +
    α * (d : ℝ) / (2 * (α - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
    (d : ℝ) / (2 * (α - 1)) * Real.log (1 + α / (n : ℝ)) -
    1 / (2 * (α - 1)) * Real.log (min 1
      ((1 - α * ((n : ℝ) + 1) * τ / (((n : ℝ) + α) * (n : ℝ))) / (1 - τ / (n : ℝ)) ^ α))
/-- Definitional unfolding for `epsAlpha2`. -/
theorem epsAlpha2_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    epsAlpha2 d σ α n = let τ := tauParam d σ
      α / 2 * (τ / ((n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * τ)) +
        α * (d : ℝ) / (2 * (α - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
        (d : ℝ) / (2 * (α - 1)) * Real.log (1 + α / (n : ℝ)) -
        1 / (2 * (α - 1)) * Real.log (min 1
          ((1 - α * ((n : ℝ) + 1) * τ / (((n : ℝ) + α) * (n : ℝ))) /
            (1 - τ / (n : ℝ)) ^ α)) := by rfl

/-- The unbounded-condition RDP bound $\varepsilon_\alpha = \max\{\varepsilon_{\alpha 1},
\varepsilon_{\alpha 2}\}$. -/
noncomputable def epsUnbounded (d : ℕ) (σ α : ℝ) (n : ℕ) : ℝ :=
  max (epsAlpha1 d σ α n) (epsAlpha2 d σ α n)
/-- Definitional unfolding for `epsUnbounded`. -/
theorem epsUnbounded_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    epsUnbounded d σ α n = max (epsAlpha1 d σ α n) (epsAlpha2 d σ α n) := by rfl

/-- The upper order threshold $c = \min\{n + 1, n^2 / (\tau (n + 1) - n)\}$. -/
noncomputable def cParam (d : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  min ((n : ℝ) + 1) ((n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)))
/-- Definitional unfolding for `cParam`. -/
theorem cParam_def (d : ℕ) (σ : ℝ) (n : ℕ) :
    cParam d σ n =
      min ((n : ℝ) + 1) ((n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ))) := by rfl

/-- The feasible set of bounded-condition weak-triangle RDP bounds over $p$. -/
def corBoundSet (d : ℕ) (σ α : ℝ) (n : ℕ) : Set ℝ :=
  {v : ℝ | ∃ p : ℝ,
    (cParam d σ n - 1) / (cParam d σ n - α) < p ∧ p < cParam d σ n / α ∧
      v = (α - 1 / p) / (α - 1) * epsUnbounded d σ (p * α) n +
        epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1)}
/-- Definitional unfolding for `corBoundSet`. -/
theorem corBoundSet_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    corBoundSet d σ α n = {v : ℝ | ∃ p : ℝ,
      (cParam d σ n - 1) / (cParam d σ n - α) < p ∧ p < cParam d σ n / α ∧
        v = (α - 1 / p) / (α - 1) * epsUnbounded d σ (p * α) n +
          epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1)} := by rfl

/-- The bounded-condition RDP bound $\inf_{(c - 1)/(c - \alpha) < p < c / \alpha} (\cdots)$. -/
noncomputable def corBound (d : ℕ) (σ α : ℝ) (n : ℕ) : ℝ := sInf (corBoundSet d σ α n)
/-- Definitional unfolding for `corBound`. -/
theorem corBound_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    corBound d σ α n = sInf (corBoundSet d σ α n) := by rfl

/-- Conversion from $(\alpha, \varepsilon)$-RDP to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP. -/
noncomputable def rdpToDpEps (α ε δ : ℝ) : ℝ := ε + Real.log (1 / δ) / (α - 1)
/-- Definitional unfolding for `rdpToDpEps`. -/
theorem rdpToDpEps_def (α ε δ : ℝ) :
    rdpToDpEps α ε δ = ε + Real.log (1 / δ) / (α - 1) := by rfl

/-- Admissibility hypotheses for the unbounded RDP bound. -/
def UnboundedCond (d : ℕ) (σ α : ℝ) (n : ℕ) : Prop :=
  (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ ∧ 1 < α ∧ α < cParam d σ n
/-- Definitional unfolding for `UnboundedCond`. -/
theorem unboundedCond_def (d : ℕ) (σ α : ℝ) (n : ℕ) :
    UnboundedCond d σ α n =
      ((n : ℝ) / ((n : ℝ) + 1) < tauParam d σ ∧ 1 < α ∧ α < cParam d σ n) := by rfl
/-- Equivalence characterization for `UnboundedCond`. -/
@[grind =] theorem unboundedCond_iff (d : ℕ) (σ α : ℝ) (n : ℕ) :
    UnboundedCond d σ α n ↔
      (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ ∧ 1 < α ∧ α < cParam d σ n := Iff.rfl
/-- Projection $\frac{n}{n+1} < \tau$ from `UnboundedCond`. -/
theorem UnboundedCond.tau_gt {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ := h.1
/-- Projection $1 < \alpha$ from `UnboundedCond`. -/
theorem UnboundedCond.one_lt_alpha {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) : 1 < α :=
  h.2.1
/-- Projection $\alpha < c$ from `UnboundedCond`. -/
theorem UnboundedCond.lt_cParam {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    α < cParam d σ n := h.2.2

/-- `UnboundedCond` forces $n > 0$. -/
theorem UnboundedCond.pos_n {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) : 0 < n := by
  by_contra hn; obtain rfl := Nat.eq_zero_of_not_pos hn
  have hc : cParam d σ 0 = 0 := by rw [cParam_def]; simp
  linarith [h.lt_cParam, h.one_lt_alpha, hc]
/-- `UnboundedCond` forces $\tau > 0$. -/
theorem UnboundedCond.tau_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < tauParam d σ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n; exact lt_trans (by positivity) h.tau_gt
/-- `UnboundedCond` forces $d > 0$. -/
theorem UnboundedCond.pos_d {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) : 0 < d := by
  by_contra hd; obtain rfl := Nat.eq_zero_of_not_pos hd
  linarith [h.tau_pos, show tauParam 0 σ = 0 by rw [tauParam_def]; simp]
/-- `UnboundedCond` forces $\sigma > 0$. -/
theorem UnboundedCond.pos_sigma {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) : 0 < σ := by
  by_contra hσ
  linarith [h.tau_pos, show tauParam d σ ≤ 0 by
    rw [tauParam_def]; exact div_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hσ)]
/-- `UnboundedCond` forces $\tau (n + 1) - n > 0$. -/
theorem UnboundedCond.tau_mul_add_one_sub_pos {d n : ℕ} {σ α : ℝ}
    (h : UnboundedCond d σ α n) : 0 < tauParam d σ * ((n : ℝ) + 1) - (n : ℝ) := by
  linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp h.tau_gt]
/-- `UnboundedCond` forces $\alpha < n + 1$. -/
theorem UnboundedCond.alpha_lt_add_one {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    α < (n : ℝ) + 1 := h.lt_cParam.trans_le (by rw [cParam_def]; exact min_le_left _ _)
/-- `UnboundedCond` forces $n + 1 - \alpha > 0$. -/
theorem UnboundedCond.add_one_sub_alpha_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < (n : ℝ) + 1 - α := sub_pos.mpr h.alpha_lt_add_one
/-- `UnboundedCond` forces $1 - \alpha / (n + 1) > 0$. -/
theorem UnboundedCond.one_sub_alpha_div_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < 1 - α / ((n : ℝ) + 1) := by
  rw [sub_pos, div_lt_one (by positivity)]; exact h.alpha_lt_add_one
/-- `UnboundedCond` forces $n (n + \alpha) - \alpha (n + 1) \tau > 0$. -/
theorem UnboundedCond.denom2_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < (n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ := by
  have hlt := (cParam_def d σ n ▸ h.lt_cParam).trans_le (min_le_right _ _)
  linarith [(lt_div_iff₀ h.tau_mul_add_one_sub_pos).mp hlt]
/-- `UnboundedCond` forces $\tau < n$. -/
theorem UnboundedCond.tau_lt_n {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    tauParam d σ < (n : ℝ) := by
  have hlt := (cParam_def d σ n ▸ h.lt_cParam).trans_le (min_le_right _ _)
  have h2 := (lt_div_iff₀ h.tau_mul_add_one_sub_pos).mp (h.one_lt_alpha.trans hlt)
  exact lt_of_mul_lt_mul_right (by linarith : tauParam d σ * ((n : ℝ) + 1) < (n : ℝ) * (n + 1))
    (by positivity)
/-- `UnboundedCond` forces $1 - \tau / n > 0$. -/
theorem UnboundedCond.one_sub_tau_div_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < 1 - tauParam d σ / (n : ℝ) := by
  rw [sub_pos, div_lt_one (Nat.cast_pos.mpr h.pos_n)]; exact h.tau_lt_n
/-- `UnboundedCond` forces $1 - \alpha (n + 1) \tau / ((n + \alpha) n) > 0$. -/
theorem UnboundedCond.one_sub_num2_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < 1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hα : 0 < α := zero_lt_one.trans h.one_lt_alpha
  rw [sub_pos, div_lt_one (by positivity)]; linarith [h.denom2_pos]

end PrivacyBounds

end Papers.arxiv_2303_17849
