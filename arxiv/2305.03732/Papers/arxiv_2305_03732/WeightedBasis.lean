module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732,
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03732.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Finite-Element Basis Optimization, Spectral Equivalence, and Taylor Calculus

Formalization of Section 4.1.1 (`First vector`), Section 4.1.3,
and Section 4.2 of `arXiv:2305.03732v1`.

## Main declarations

- `Papers.arxiv_2305_03732.residualCov_isSymm`,
  `Papers.arxiv_2305_03732.residualCov_posSemidef`, and
  `Papers.arxiv_2305_03732.one_sub_rankOneProj_idempotent`: symmetry, positive
  semidefiniteness, and idempotency of $\tilde{\bm{\Sigma}}(\bm{b})$.
- `Papers.arxiv_2305_03732.sum_weighted_expected_sq_error`: distribution-free second-order
  expectation identity $\sum_j w_j \mathbb{E}[(Y_j - (\bm{b}\bm{b}^T Y)_j)^2] =
  \mathrm{tr}(\mathrm{diag}(w)\,\tilde{\bm{\Sigma}}(\bm{b}))$.
- `Papers.arxiv_2305_03732.trace_diagonal_mul_residualCov_eq`,
  `Papers.arxiv_2305_03732.unweighted_pca_first_vector_optimal`,
  `Papers.arxiv_2305_03732.exists_max_eigenvector_minimizes_unweighted_risk`, and
  `Papers.arxiv_2305_03732.isEigenvector_of_minimizes_unweighted_risk`: trace simplification and
  spectral equivalence of the equal-weights first-vector problem with the leading eigenvector of
  $\bm{\Sigma}$.
- `Papers.arxiv_2305_03732.not_convexOn_weightedRiskObj`,
  `Papers.arxiv_2305_03732.hasGradientAt_weightedRiskObj`,
  `Papers.arxiv_2305_03732.hasFDerivAt_weightedRiskGrad_apply`,
  `Papers.arxiv_2305_03732.weightedRiskObj_taylor_zero`, and
  `Papers.arxiv_2305_03732.exists_steepest_descent_hessian_zero`: non-convexity of $R(\bm{b})$,
  exact gradient and Hessian on `EuclideanSpace ℝ V`, second-order Taylor expansion at $\bm{0}$,
  and steepest-descent initialization via the leading eigenvector of $\bm{W}\bm{\Sigma} +
  \bm{\Sigma}\bm{W}$.
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix MeasureTheory

section ResidualCovariance

variable {V : Type*}

/-- `rankOneProj b` is always symmetric. -/
theorem rankOneProj_isSymm (b : V → ℝ) :
    (rankOneProj b).IsSymm := by
  ext i j
  simp [rankOneProj_apply, mul_comm]

/-- Matrix product identity `(b bᵀ) * (b bᵀ) = (b ⬝ᵥ b) • (b bᵀ)`. -/
theorem rankOneProj_mul_rankOneProj [Fintype V] (b : V → ℝ) :
    rankOneProj b * rankOneProj b = (b ⬝ᵥ b) • rankOneProj b := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ k : V, b i * b k * (b k * b j)
    _ = (∑ k : V, b k * b k) * (b i * b j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

variable [Fintype V] [DecidableEq V]

/-- If `S` is symmetric, the residual covariance `Σ̃(b)` is symmetric. -/
theorem residualCov_isSymm {S : Matrix V V ℝ} (hS : S.IsSymm) (b : V → ℝ) :
    (residualCov S b).IsSymm := by
  have hP : (1 - rankOneProj b : Matrix V V ℝ).IsSymm :=
    Matrix.isSymm_one.sub (rankOneProj_isSymm b)
  rw [residualCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hP.eq, hS.eq, Matrix.mul_assoc]

/-- If `S` is positive semidefinite, the residual covariance `Σ̃(b)` is positive semidefinite. -/
theorem residualCov_posSemidef {S : Matrix V V ℝ} (hS : S.PosSemidef) (b : V → ℝ) :
    (residualCov S b).PosSemidef := by
  have hP : (1 - rankOneProj b : Matrix V V ℝ)ᴴ = 1 - rankOneProj b := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_one.sub (rankOneProj_isSymm b)
  have h := hS.mul_mul_conjTranspose_same (1 - rankOneProj b)
  rwa [hP, ← residualCov_def] at h

/-- For any unit vector `b` (`b ⬝ᵥ b = 1`), `I - b bᵀ` is idempotent. -/
theorem one_sub_rankOneProj_idempotent {b : V → ℝ} (hb : b ⬝ᵥ b = 1) :
    (1 - rankOneProj b) * (1 - rankOneProj b) = 1 - rankOneProj b := by
  calc (1 - rankOneProj b) * (1 - rankOneProj b)
    _ = 1 - rankOneProj b - rankOneProj b + rankOneProj b * rankOneProj b := by
      noncomm_ring
    _ = 1 - rankOneProj b := by
      rw [rankOneProj_mul_rankOneProj, hb, one_smul]
      abel

end ResidualCovariance

section SecondOrderExpectation

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ p ∈ s, Integrable (f p) μ) :
    Integrable (fun ω ↦ ∑ p ∈ s, f p ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ p ∈ s, Integrable (f p) μ) :
    ∫ ω, ∑ p ∈ s, f p ω ∂μ = ∑ p ∈ s, ∫ ω, f p ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ p ∈ s, Integrable (f p) μ := fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int (integrable_finset_sum_fun s hs_int), ih hs_int]

/-- Entrywise second-moment identity for projected residuals: if `Y : Ω → V → ℝ` has
second-moment matrix `S i j = ∫ ω, Y ω i * Y ω j ∂μ`, then
`∫ ω, ((I - b bᵀ) *ᵥ Y ω) i * ((I - b bᵀ) *ᵥ Y ω) j ∂μ = Σ̃(b) i j`,
holding for any second-order random vector without requiring Gaussianity. -/
theorem integral_residual_mul_residual {μ : Measure Ω} {Y : Ω → V → ℝ}
    {S : Matrix V V ℝ} (hInt : ∀ p q : V, Integrable (fun ω ↦ Y ω p * Y ω q) μ)
    (hCov : ∀ p q : V, ∫ ω, Y ω p * Y ω q ∂μ = S p q) (b : V → ℝ) (i j : V) :
    ∫ ω, (((1 - rankOneProj b) *ᵥ Y ω) i) * (((1 - rankOneProj b) *ᵥ Y ω) j) ∂μ =
      residualCov S b i j := by
  set P : Matrix V V ℝ := 1 - rankOneProj b
  have hexp : ∀ ω : Ω, (P *ᵥ Y ω) i * (P *ᵥ Y ω) j =
      ∑ p : V, ∑ q : V, (P i p * P j q) * (Y ω p * Y ω q) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hexp]
  have h1 : ∀ p : V, Integrable (fun ω ↦ ∑ q : V, (P i p * P j q) * (Y ω p * Y ω q)) μ :=
    fun p ↦ integrable_finset_sum_fun Finset.univ fun q _ ↦ (hInt p q).const_mul _
  rw [integral_finset_sum_fun Finset.univ fun p _ ↦ h1 p]
  have h2 : ∀ p : V, (∫ ω, ∑ q : V, (P i p * P j q) * (Y ω p * Y ω q) ∂μ) =
      ∑ q : V, (P i p * P j q) * S p q := by
    intro p
    rw [integral_finset_sum_fun Finset.univ fun q _ ↦ (hInt p q).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, hCov p q]
  simp_rw [h2]
  have hPsymm : (1 - rankOneProj b).IsSymm := Matrix.isSymm_one.sub (rankOneProj_isSymm b)
  simp only [residualCov_def, P, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hPsymm.apply j p]
  ring

/-- Weighted expected componentwise squared compression error equals `tr(diagonal w * Σ̃(b))`
for any second-order random vector `Y` with covariance matrix `S`. -/
theorem sum_weighted_expected_sq_error {μ : Measure Ω} {Y : Ω → V → ℝ}
    {S : Matrix V V ℝ} (hInt : ∀ p q : V, Integrable (fun ω ↦ Y ω p * Y ω q) μ)
    (hCov : ∀ p q : V, ∫ ω, Y ω p * Y ω q ∂μ = S p q) (w b : V → ℝ) :
    ∑ j : V, w j * ∫ ω, (Y ω j - (rankOneProj b *ᵥ Y ω) j) ^ 2 ∂μ =
      (Matrix.diagonal w * residualCov S b).trace := by
  have hres : ∀ ω (j : V), Y ω j - (rankOneProj b *ᵥ Y ω) j =
      ((1 - rankOneProj b) *ᵥ Y ω) j := by
    intro ω j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  simp_rw [hres, sq, integral_residual_mul_residual hInt hCov b]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]

end SecondOrderExpectation

section SimplifiedObjective

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma diagonal_mul_apply (w : V → ℝ) (M : Matrix V V ℝ) (i j : V) :
    (Matrix.diagonal w * M) i j = w i * M i j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

omit [DecidableEq V] in
private lemma euclid_inner_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_sum_smul_orthonormal
    {e : V → V → ℝ} (hon : ∀ i j : V, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (a b : V → ℝ) :
    (∑ i : V, a i • e i) ⬝ᵥ (∑ j : V, b j • e j) = ∑ i : V, a i * b i := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hon,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq V] in
/-- Shared spectral Rayleigh-quotient helper: any real symmetric matrix `A` on a nonempty finite
index type admits a unit eigenvector `u` achieving the maximum eigenvalue `μ`, and every unit
vector achieving Rayleigh quotient `≥ μ` is a `μ`-eigenvector of `A`. -/
private lemma exists_max_eigenpair_symm [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∃ (u : V → ℝ) (μ : ℝ),
      u ⬝ᵥ u = 1 ∧
      A *ᵥ u = μ • u ∧
      (∀ v : V → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (A *ᵥ v) ≤ μ) ∧
      (∀ v : V → ℝ, v ⬝ᵥ v = 1 → μ ≤ v ⬝ᵥ (A *ᵥ v) → A *ᵥ v = μ • v) := by
  classical
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let B := hAh.eigenvectorBasis
  let lam := hAh.eigenvalues
  let e : V → (V → ℝ) := fun i ↦ (B i).ofLp
  let c : (V → ℝ) → V → ℝ := fun v i ↦ inner ℝ (B i) (WithLp.toLp 2 v)
  have hon : ∀ i j : V, e i ⬝ᵥ e j = if i = j then 1 else 0 := fun i j ↦ by
    rw [← euclid_inner_eq_dotProduct]; exact B.inner_eq_ite i j
  have hAe : ∀ i : V, A *ᵥ e i = lam i • e i := hAh.mulVec_eigenvectorBasis
  have hv_exp : ∀ v : V → ℝ, v = ∑ i : V, c v i • e i := fun v ↦ by
    dsimp only [c, e]
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using
      (congrArg WithLp.ofLp (B.sum_repr' (WithLp.toLp 2 v))).symm
  have hv_norm : ∀ v : V → ℝ, v ⬝ᵥ v = ∑ i : V, c v i * c v i := fun v ↦ by
    conv_lhs => rw [hv_exp v]
    exact dotProduct_sum_smul_orthonormal hon _ _
  have hAv_exp : ∀ v : V → ℝ, A *ᵥ v = ∑ i : V, (c v i * lam i) • e i := fun v ↦ by
    conv_lhs => rw [hv_exp v]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hAe, smul_smul]
  have hvAv : ∀ v : V → ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ i : V, lam i * (c v i * c v i) := fun v ↦ by
    rw [hAv_exp v]
    conv_lhs => arg 1; rw [hv_exp v]
    rw [dotProduct_sum_smul_orthonormal hon]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  refine ⟨e i₀, lam i₀, ?_, hAe i₀, ?_, ?_⟩
  · simpa using hon i₀ i₀
  · intro v hv
    rw [hvAv v]
    calc ∑ i : V, lam i * (c v i * c v i)
      _ ≤ ∑ i : V, lam i₀ * (c v i * c v i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (mul_self_nonneg (c v i))
      _ = lam i₀ * ∑ i : V, c v i * c v i := (Finset.mul_sum _ _ _).symm
      _ = lam i₀ := by rw [← hv_norm v, hv, mul_one]
  · intro v hv hge
    have hnonneg : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ (lam i₀ - lam i) * (c v i * c v i) :=
      fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hi₀ i (Finset.mem_univ i))) (mul_self_nonneg (c v i))
    have hsum_le : ∑ i : V, (lam i₀ - lam i) * (c v i * c v i) ≤ 0 := by
      have hexp : ∑ i : V, (lam i₀ - lam i) * (c v i * c v i) =
          lam i₀ * (∑ i : V, c v i * c v i) - ∑ i : V, lam i * (c v i * c v i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, ← hv_norm v, hv, mul_one, ← hvAv v]
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (le_antisymm hsum_le (Finset.sum_nonneg hnonneg))
    rw [hAv_exp v]
    have hcoeff : ∀ i : V, (c v i * lam i) • e i = lam i₀ • (c v i • e i) := fun i ↦ by
      rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hlam | hci
      · rw [show lam i = lam i₀ by linarith, smul_smul, mul_comm]
      · simp [mul_self_eq_zero.mp hci]
    simp_rw [hcoeff, ← Finset.smul_sum, ← hv_exp v]

/-- Exact trace-simplification identity: for every symmetric matrix `S` and every vector `b`,
`tr(diagonal w * Σ̃(b)) = R(b)`. -/
theorem trace_diagonal_mul_residualCov_eq (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm)
    (b : V → ℝ) :
    (Matrix.diagonal w * residualCov S b).trace = weightedRiskObj w S b := by
  let W : Matrix V V ℝ := Matrix.diagonal w
  let P : Matrix V V ℝ := rankOneProj b
  have hmat : W * residualCov S b = W * S - W * (P * S) - W * (S * P) + W * (P * S * P) := by
    rw [residualCov_def]
    noncomm_ring
  have ht1 : (W * (P * S)).trace = b ⬝ᵥ ((W * S) *ᵥ b) := by
    dsimp only [W, P]
    simp only [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec]
    simp_rw [diagonal_mul_apply]
    simp only [Matrix.mul_apply, rankOneProj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.apply i j]
    ring
  have ht2 : (W * (S * P)).trace = b ⬝ᵥ ((W * S) *ᵥ b) := by
    dsimp only [W, P]
    simp only [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec]
    simp_rw [diagonal_mul_apply]
    simp only [Matrix.mul_apply, rankOneProj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have ht3 : (W * (P * S * P)).trace = (b ⬝ᵥ (W *ᵥ b)) * (b ⬝ᵥ (S *ᵥ b)) := by
    have hbw : b ⬝ᵥ (W *ᵥ b) = ∑ i : V, w i * b i * b i := by
      simp only [W, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hbs : b ⬝ᵥ (S *ᵥ b) = ∑ j : V, ∑ k : V, b j * S j k * b k := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : (b ⬝ᵥ (W *ᵥ b)) * (b ⬝ᵥ (S *ᵥ b)) =
        ∑ i : V, ∑ j : V, ∑ k : V, w i * b i * b i * (b j * S j k * b k) := by
      rw [hbw, hbs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [hrhs]
    dsimp only [W, P]
    simp only [Matrix.trace, Matrix.diag]
    simp_rw [diagonal_mul_apply]
    simp only [Matrix.mul_apply, rankOneProj_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [show Matrix.diagonal w * residualCov S b = W * residualCov S b from rfl, hmat,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2, ht3, weightedRiskObj_def]
  ring

/-- The weighted risk objective is invariant under sign flip: `R(-b) = R(b)`. -/
@[simp]
theorem weightedRiskObj_neg (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) :
    weightedRiskObj w S (-b) = weightedRiskObj w S b := by
  simp [weightedRiskObj_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

/-- At the origin `b = 0`, `R(0) = tr(diagonal w * S)`. -/
@[simp]
theorem weightedRiskObj_zero (w : V → ℝ) (S : Matrix V V ℝ) :
    weightedRiskObj w S 0 = (Matrix.diagonal w * S).trace := by
  simp [weightedRiskObj_def]

/-- For non-negative weights `w` and positive semidefinite `S`, `R(b) ≥ 0` everywhere. -/
theorem weightedRiskObj_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Matrix V V ℝ}
    (hS : S.PosSemidef) (b : V → ℝ) :
    0 ≤ weightedRiskObj w S b := by
  rw [← trace_diagonal_mul_residualCov_eq w (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian) b]
  have hdiag : ∀ i : V, 0 ≤ (residualCov S b) i i :=
    fun i ↦ (residualCov_posSemidef hS b).diag_nonneg
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hdiag i)

/-- Under uniform weights `w = fun _ ↦ c` and unit norm `b ⬝ᵥ b = 1`, `R(b)` reduces to
`c * (tr(S) - bᵀ S b)`. -/
theorem weightedRiskObj_const_weights (c : ℝ) (S : Matrix V V ℝ) {b : V → ℝ}
    (hb : b ⬝ᵥ b = 1) :
    weightedRiskObj (fun _ ↦ c) S b = c * (S.trace - b ⬝ᵥ (S *ᵥ b)) := by
  have hdiag : Matrix.diagonal (fun _ : V ↦ c) = c • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [weightedRiskObj_def, hdiag, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hb]
  ring

/-- Equal-weights PCA optimality: for symmetric `S`, if unit vector `u` achieves the
Rayleigh quotient upper bound `∀ v, v ⬝ᵥ v = 1 → v ⬝ᵥ (S *ᵥ v) ≤ u ⬝ᵥ (S *ᵥ u)`, then `u`
minimizes the unweighted compression objective `tr(Σ̃(b))` over all unit vectors `b`. -/
theorem unweighted_pca_first_vector_optimal {S : Matrix V V ℝ} (hS : S.IsSymm)
    {u : V → ℝ} (hu : u ⬝ᵥ u = 1)
    (hmax : ∀ v : V → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (S *ᵥ v) ≤ u ⬝ᵥ (S *ᵥ u))
    {b : V → ℝ} (hb : b ⬝ᵥ b = 1) :
    (residualCov S u).trace ≤ (residualCov S b).trace := by
  have h1 : (residualCov S u).trace =
      (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * residualCov S u).trace := by
    simp [Matrix.diagonal_one]
  have h2 : (residualCov S b).trace =
      (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * residualCov S b).trace := by
    simp [Matrix.diagonal_one]
  rw [h1, h2, trace_diagonal_mul_residualCov_eq _ hS u,
    trace_diagonal_mul_residualCov_eq _ hS b,
    weightedRiskObj_const_weights 1 S hu, weightedRiskObj_const_weights 1 S hb]
  have hle := hmax b hb
  linarith

/-- Spectral existence for the equal-weights first-vector problem: every symmetric matrix `S` on
a nonempty finite index type has a unit eigenvector `u` with maximum eigenvalue `μ` minimizing
`tr(Σ̃(b))` over all unit vectors `b`. -/
theorem exists_max_eigenvector_minimizes_unweighted_risk [Nonempty V]
    {S : Matrix V V ℝ} (hS : S.IsSymm) :
    ∃ (u : V → ℝ) (μ : ℝ),
      u ⬝ᵥ u = 1 ∧
      S *ᵥ u = μ • u ∧
      (∀ v : V → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (S *ᵥ v) ≤ μ) ∧
      (∀ b : V → ℝ, b ⬝ᵥ b = 1 → (residualCov S u).trace ≤ (residualCov S b).trace) := by
  obtain ⟨u, μ, hu, hSu, hmax, _⟩ := exists_max_eigenpair_symm hS
  have hray : u ⬝ᵥ (S *ᵥ u) = μ := by
    rw [hSu, dotProduct_smul, hu, smul_eq_mul, mul_one]
  refine ⟨u, μ, hu, hSu, hmax, fun b hb ↦ ?_⟩
  exact unweighted_pca_first_vector_optimal hS hu (fun v hv ↦ hray ▸ hmax v hv) hb

/-- Converse spectral characterization for the equal-weights first-vector problem: any unit
vector `u` minimizing `tr(Σ̃(b))` over unit vectors is an eigenvector of `S` achieving the
maximum Rayleigh quotient. -/
theorem isEigenvector_of_minimizes_unweighted_risk [Nonempty V]
    {S : Matrix V V ℝ} (hS : S.IsSymm) {u : V → ℝ} (hu : u ⬝ᵥ u = 1)
    (hmin : ∀ b : V → ℝ, b ⬝ᵥ b = 1 → (residualCov S u).trace ≤ (residualCov S b).trace) :
    S *ᵥ u = (u ⬝ᵥ (S *ᵥ u)) • u ∧
      ∀ v : V → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (S *ᵥ v) ≤ u ⬝ᵥ (S *ᵥ u) := by
  have hmax : ∀ v : V → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (S *ᵥ v) ≤ u ⬝ᵥ (S *ᵥ u) := by
    intro v hv
    have h1 : (residualCov S u).trace =
        (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * residualCov S u).trace := by
      simp [Matrix.diagonal_one]
    have h2 : (residualCov S v).trace =
        (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * residualCov S v).trace := by
      simp [Matrix.diagonal_one]
    have htr_le := hmin v hv
    rw [h1, h2, trace_diagonal_mul_residualCov_eq _ hS u,
      trace_diagonal_mul_residualCov_eq _ hS v,
      weightedRiskObj_const_weights 1 S hu, weightedRiskObj_const_weights 1 S hv] at htr_le
    linarith
  obtain ⟨v₀, μ, hv₀, hSv₀, _, heig⟩ := exists_max_eigenpair_symm hS
  have hle : μ ≤ u ⬝ᵥ (S *ᵥ u) := by
    have hray₀ : v₀ ⬝ᵥ (S *ᵥ v₀) = μ := by
      rw [hSv₀, dotProduct_smul, hv₀, smul_eq_mul, mul_one]
    exact hray₀ ▸ hmax v₀ hv₀
  have hSu : S *ᵥ u = μ • u := heig u hu hle
  have hrayu : u ⬝ᵥ (S *ᵥ u) = μ := by
    rw [hSu, dotProduct_smul, hu, smul_eq_mul, mul_one]
  exact ⟨hrayu ▸ hSu, hmax⟩

end SimplifiedObjective

section CalculusAndTaylor

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSymm_diag_mul_add_mul_diag (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) :
    (Matrix.diagonal w * S + S * Matrix.diagonal w).IsSymm := by
  have hW : (Matrix.diagonal w).IsSymm := Matrix.isSymm_diagonal w
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    hS.eq, hW.eq, add_comm]

/-- Non-convexity of the unconstrained weighted risk objective `R(b)` on `V → ℝ` whenever
`S` is positive definite and `w` has at least one strictly positive entry. -/
theorem not_convexOn_weightedRiskObj {w : V → ℝ}
    (hw_pos : ∃ i, 0 < w i) {S : Matrix V V ℝ} (hS : S.PosDef) :
    ¬ ConvexOn ℝ Set.univ (fun b : V → ℝ ↦ weightedRiskObj w S b) := by
  intro hconv
  obtain ⟨i, hwi⟩ := hw_pos
  let e : V → ℝ := Pi.single i (1 : ℝ)
  have he : weightedRiskObj w S e = weightedRiskObj w S 0 - w i * S i i := by
    rw [weightedRiskObj_def, weightedRiskObj_zero]
    have hq1 : e ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ e) = w i * S i i := by
      simp only [e, dotProduct, Matrix.mulVec, diagonal_mul_apply, Pi.single_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hq2 : e ⬝ᵥ (Matrix.diagonal w *ᵥ e) = w i := by
      simp only [e, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hq3 : e ⬝ᵥ (S *ᵥ e) = S i i := by
      simp only [e, dotProduct, Matrix.mulVec, Pi.single_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hq1, hq2, hq3]
    ring
  have hpos : 0 < w i * S i i := mul_pos hwi hS.diag_pos
  have hneg : weightedRiskObj w S (-e) = weightedRiskObj w S e := weightedRiskObj_neg w S e
  have hle := (convexOn_iff_forall_pos.mp hconv).2 (Set.mem_univ e) (Set.mem_univ (-e))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hmid, hneg] at hle
  simp only [smul_eq_mul] at hle
  linarith

/-- The Hessian matrix `H_R(b)` is symmetric whenever `S` is symmetric. -/
theorem weightedRiskHess_isSymm (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) (b : V → ℝ) :
    (weightedRiskHess w S b).IsSymm := by
  let W : Matrix V V ℝ := Matrix.diagonal w
  let P : Matrix V V ℝ := rankOneProj b
  have hW : W.IsSymm := Matrix.isSymm_diagonal w
  have hP : P.IsSymm := rankOneProj_isSymm b
  have h1 : (W * S + S * W).IsSymm := isSymm_diag_mul_add_mul_diag w hS
  have h2 : (W * P * S + S * P * W).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, hS.eq, hP.eq, hW.eq, Matrix.mul_assoc,
      Matrix.mul_assoc, add_comm]
  have hform : weightedRiskHess w S b =
      (-2 : ℝ) • (W * S + S * W) + (2 * (b ⬝ᵥ (S *ᵥ b))) • W +
        (2 * (b ⬝ᵥ (W *ᵥ b))) • S + (4 : ℝ) • (W * P * S + S * P * W) := by
    dsimp only [W, P]
    rw [weightedRiskHess_def, add_assoc _ ((4 : ℝ) • _) ((4 : ℝ) • _), ← smul_add]
  rw [hform]
  exact (((h1.smul _).add (hW.smul _)).add (hS.smul _)).add (h2.smul _)

private noncomputable def euclidCoordCLM (i : V) : EuclideanSpace ℝ V →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : V ↦ ℝ) i

omit [Fintype V] [DecidableEq V] in
@[simp]
private lemma euclidCoordCLM_apply (i : V) (x : EuclideanSpace ℝ V) :
    euclidCoordCLM i x = x.ofLp i :=
  rfl

omit [DecidableEq V] in
private lemma hasFDerivAt_symQuad_dual {A : Matrix V V ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ V) :
    HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        (WithLp.toLp 2 ((2 : ℝ) • (A *ᵥ b.ofLp)))) b := by
  have hsum : (fun x : EuclideanSpace ℝ V ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) =
      fun x ↦ ∑ i : V, ∑ j : V, A i j * (euclidCoordCLM i x * euclidCoordCLM j x) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, euclidCoordCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  have hd : HasFDerivAt
      (fun x : EuclideanSpace ℝ V ↦
        ∑ i : V, ∑ j : V, A i j * (euclidCoordCLM i x * euclidCoordCLM j x))
      (∑ i : V, ∑ j : V,
        A i j • (euclidCoordCLM i b • euclidCoordCLM j +
          euclidCoordCLM j b • euclidCoordCLM i)) b := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact ((euclidCoordCLM i).hasFDerivAt.mul (euclidCoordCLM j).hasFDerivAt).const_mul (A i j)
  convert hd using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply, smul_apply,
    add_apply, euclidCoordCLM_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hswap : (∑ i : V, ∑ j : V, A i j * (b.ofLp i * v.ofLp j)) =
      ∑ i : V, ∑ j : V, A i j * (b.ofLp j * v.ofLp i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]
  simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact Fréchet derivative of `R` on `EuclideanSpace ℝ V` at every point `b`. -/
theorem hasFDerivAt_weightedRiskObj (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm)
    (b : EuclideanSpace ℝ V) :
    HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ weightedRiskObj w S x.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        (WithLp.toLp 2 (weightedRiskGrad w S b.ofLp))) b := by
  have hW : (Matrix.diagonal w).IsSymm := Matrix.isSymm_diagonal w
  let M : Matrix V V ℝ := Matrix.diagonal w * S + S * Matrix.diagonal w
  have hM : M.IsSymm := isSymm_diag_mul_add_mul_diag w hS
  have hmid : ∀ x : V → ℝ, x ⬝ᵥ (M *ᵥ x) = 2 * (x ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ x)) := by
    intro x
    have h2 : x ⬝ᵥ ((S * Matrix.diagonal w) *ᵥ x) = x ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ x) := by
      have htr : (Matrix.diagonal w * S)ᵀ = S * Matrix.diagonal w := by
        rw [Matrix.transpose_mul, hW.eq, hS.eq]
      rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    simp only [M, Matrix.add_mulVec, dotProduct_add, h2]
    ring
  have hfun : (fun x : EuclideanSpace ℝ V ↦ weightedRiskObj w S x.ofLp) =
      fun x : EuclideanSpace ℝ V ↦
        (Matrix.diagonal w * S).trace - x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) +
          (x.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ x.ofLp)) * (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) := by
    ext x
    rw [weightedRiskObj_def, hmid]
  rw [hfun]
  have hd0 : HasFDerivAt (fun _ : EuclideanSpace ℝ V ↦ (Matrix.diagonal w * S).trace) 0 b :=
    hasFDerivAt_const (𝕜 := ℝ) ((Matrix.diagonal w * S).trace) b
  have hd1 := hasFDerivAt_symQuad_dual hM b
  have hd2 := hasFDerivAt_symQuad_dual hW b
  have hd3 := hasFDerivAt_symQuad_dual hS b
  convert (hd0.sub hd1).add (hd2.mul hd3) using 1
  ext v
  simp only [add_apply, neg_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, weightedRiskGrad_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, M, zero_sub,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← add_assoc,
    add_right_comm
      (∑ x : V, v.ofLp x * (-2 * ((Matrix.diagonal w * S + S * Matrix.diagonal w) *ᵥ b.ofLp) x))]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
  · refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Exact gradient of `R` on `EuclideanSpace ℝ V`: `∇R(b) = weightedRiskGrad w S b`. -/
theorem hasGradientAt_weightedRiskObj (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm)
    (b : EuclideanSpace ℝ V) :
    HasGradientAt (fun x : EuclideanSpace ℝ V ↦ weightedRiskObj w S x.ofLp)
      (WithLp.toLp 2 (weightedRiskGrad w S b.ofLp)) b := by
  have h := (hasFDerivAt_weightedRiskObj w hS b).hasGradientAt
  simpa using h

/-- Directional derivative (Jacobian-vector product) of `∇R` equals `H_R(b) *ᵥ v` in each
coordinate `i : V`. -/
theorem hasFDerivAt_weightedRiskGrad_apply (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm)
    (b : EuclideanSpace ℝ V) (i : V) :
    HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ weightedRiskGrad w S x.ofLp i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
        ((Matrix.toLin' (weightedRiskHess w S b.ofLp)).toContinuousLinearMap.comp
          (EuclideanSpace.equiv V ℝ).toContinuousLinearMap)) b := by
  have hW : (Matrix.diagonal w).IsSymm := Matrix.isSymm_diagonal w
  let M : Matrix V V ℝ := Matrix.diagonal w * S + S * Matrix.diagonal w
  let proj_i : (V → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  let mkCLM : Matrix V V ℝ → EuclideanSpace ℝ V →L[ℝ] ℝ := fun A ↦
    proj_i.comp ((Matrix.toLin' A).toContinuousLinearMap.comp
      (EuclideanSpace.equiv V ℝ).toContinuousLinearMap)
  have hd_M : HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ (M *ᵥ x.ofLp) i) (mkCLM M) b :=
    (mkCLM M).hasFDerivAt
  have hd_W : HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ (Matrix.diagonal w *ᵥ x.ofLp) i)
      (mkCLM (Matrix.diagonal w)) b :=
    (mkCLM (Matrix.diagonal w)).hasFDerivAt
  have hd_S : HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ (S *ᵥ x.ofLp) i) (mkCLM S) b :=
    (mkCLM S).hasFDerivAt
  have hqS := hasFDerivAt_symQuad_dual hS b
  have hqW := hasFDerivAt_symQuad_dual hW b
  have hfun : (fun x : EuclideanSpace ℝ V ↦ weightedRiskGrad w S x.ofLp i) =
      fun x : EuclideanSpace ℝ V ↦
        (-2 : ℝ) * (M *ᵥ x.ofLp) i +
          ((2 : ℝ) * (x.ofLp ⬝ᵥ (S *ᵥ x.ofLp))) * (Matrix.diagonal w *ᵥ x.ofLp) i +
          ((2 : ℝ) * (x.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ x.ofLp))) * (S *ᵥ x.ofLp) i := by
    ext x
    simp [weightedRiskGrad_def, M]
  rw [hfun]
  convert ((hd_M.const_mul (-2)).add ((hqS.const_mul 2).mul hd_W)).add
    ((hqW.const_mul 2).mul hd_S) using 1
  ext v
  have hv : (EuclideanSpace.equiv V ℝ).toContinuousLinearMap v = v.ofLp := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    hv, Matrix.toLin'_apply, proj_i, mkCLM, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Pi.smul_apply, RCLike.inner_apply, conj_trivial]
  have hdotS : (∑ x : V, v.ofLp x * (2 * (S *ᵥ b.ofLp) x)) =
      2 * (b.ofLp ⬝ᵥ (S *ᵥ v.ofLp)) := by
    have hsym : (b.ofLp ⬝ᵥ (S *ᵥ v.ofLp)) = v.ofLp ⬝ᵥ (S *ᵥ b.ofLp) := by
      rw [dotProduct_comm, ← hS.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hS.eq]
    rw [hsym]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdotW : (∑ x : V, v.ofLp x * (2 * (Matrix.diagonal w *ᵥ b.ofLp) x)) =
      2 * (b.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp)) := by
    have hsym : (b.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp)) =
        v.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ b.ofLp) := by
      rw [dotProduct_comm, ← hW.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hW.eq]
    rw [hsym]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcross1 : (((Matrix.diagonal w * rankOneProj b.ofLp) * S) *ᵥ v.ofLp) i =
      (b.ofLp ⬝ᵥ (S *ᵥ v.ofLp)) * (Matrix.diagonal w *ᵥ b.ofLp) i := by
    rw [Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      rankOneProj_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcross2 : (((S * rankOneProj b.ofLp) * Matrix.diagonal w) *ᵥ v.ofLp) i =
      (b.ofLp ⬝ᵥ (Matrix.diagonal w *ᵥ v.ofLp)) * (S *ᵥ b.ofLp) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      rankOneProj_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    trans (if j ∈ Finset.univ then b.ofLp j * (w j * v.ofLp j) * (S i k * b.ofLp k) else (0 : ℝ))
    · exact Finset.sum_ite_eq Finset.univ j
        (fun x ↦ b.ofLp j * (w j * v.ofLp x) * (S i k * b.ofLp k))
    · simp only [Finset.mem_univ, ↓reduceIte]
      ring
  rw [hdotS, hdotW]
  simp only [weightedRiskHess_def, M, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hcross1, hcross2]
  ring

/-- The gradient of `R` vanishes at the origin: `∇R(0) = 0`. -/
@[simp]
theorem weightedRiskGrad_zero (w : V → ℝ) (S : Matrix V V ℝ) :
    weightedRiskGrad w S 0 = 0 := by
  ext i
  simp [weightedRiskGrad_def]

/-- At the origin `b = 0`, the Hessian equals `H_R(0) = -2(W S + S W)`. -/
@[simp]
theorem weightedRiskHess_zero (w : V → ℝ) (S : Matrix V V ℝ) :
    weightedRiskHess w S 0 = (-2 : ℝ) • (Matrix.diagonal w * S + S * Matrix.diagonal w) := by
  simp only [weightedRiskHess_def, rankOneProj_def, Matrix.vecMulVec_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_dotProduct, mul_zero, zero_smul]

/-- Exact Taylor expansion of `R(b)` at the origin:
`R(b) = R(0) + (1/2) bᵀ H_R(0) b + (bᵀ W b)(bᵀ S b)` (zero linear and cubic terms). -/
theorem weightedRiskObj_taylor_zero (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm)
    (b : V → ℝ) :
    weightedRiskObj w S b =
      weightedRiskObj w S 0 + (1 / 2 : ℝ) * (b ⬝ᵥ (weightedRiskHess w S 0 *ᵥ b)) +
        (b ⬝ᵥ (Matrix.diagonal w *ᵥ b)) * (b ⬝ᵥ (S *ᵥ b)) := by
  rw [weightedRiskObj_def, weightedRiskObj_zero, weightedRiskHess_zero,
    Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have h2 : b ⬝ᵥ ((S * Matrix.diagonal w) *ᵥ b) = b ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ b) := by
    have hW : (Matrix.diagonal w).IsSymm := Matrix.isSymm_diagonal w
    have htr : (Matrix.diagonal w * S)ᵀ = S * Matrix.diagonal w := by
      rw [Matrix.transpose_mul, hW.eq, hS.eq]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [h2]
  simp only [smul_eq_mul]
  ring

/-- Eigenvalue sign correspondence at `b = 0`: `v` is an eigenvector of `H_R(0)` with eigenvalue
`-2μ` if and only if `v` is an eigenvector of `W S + S W` with eigenvalue `μ`. -/
theorem weightedRiskHess_zero_mulVec_iff (w : V → ℝ) (S : Matrix V V ℝ) (v : V → ℝ) (μ : ℝ) :
    weightedRiskHess w S 0 *ᵥ v = (-2 * μ) • v ↔
      (Matrix.diagonal w * S + S * Matrix.diagonal w) *ᵥ v = μ • v := by
  rw [weightedRiskHess_zero, Matrix.smul_mulVec]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- Steepest-descent direction of the rank-2 Taylor approximation at `0`: for any symmetric `S`
on a nonempty finite index type, the unit eigenvector `v` corresponding to the largest eigenvalue
`μ` of `W S + S W` has eigenvalue `-2μ` for `H_R(0)` and minimizes `(1/2) bᵀ H_R(0) b` over all
unit vectors `b`. -/
theorem exists_steepest_descent_hessian_zero [Nonempty V]
    (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) :
    ∃ (v : V → ℝ) (μ : ℝ),
      v ⬝ᵥ v = 1 ∧
      (Matrix.diagonal w * S + S * Matrix.diagonal w) *ᵥ v = μ • v ∧
      weightedRiskHess w S 0 *ᵥ v = (-2 * μ) • v ∧
      ∀ b : V → ℝ, b ⬝ᵥ b = 1 →
        (1 / 2 : ℝ) * (v ⬝ᵥ (weightedRiskHess w S 0 *ᵥ v)) ≤
          (1 / 2 : ℝ) * (b ⬝ᵥ (weightedRiskHess w S 0 *ᵥ b)) := by
  let M : Matrix V V ℝ := Matrix.diagonal w * S + S * Matrix.diagonal w
  obtain ⟨v, μ, hv, hMv, hmax, _⟩ :=
    exists_max_eigenpair_symm (isSymm_diag_mul_add_mul_diag w hS)
  refine ⟨v, μ, hv, hMv, (weightedRiskHess_zero_mulVec_iff w S v μ).mpr hMv, fun b hb ↦ ?_⟩
  have hquad : ∀ x : V → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ (weightedRiskHess w S 0 *ᵥ x)) = -(x ⬝ᵥ (M *ᵥ x)) := by
    intro x
    rw [weightedRiskHess_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [hquad v, hquad b, hMv, dotProduct_smul, hv, smul_eq_mul, mul_one]
  exact neg_le_neg (hmax b hb)

end CalculusAndTaylor

end Papers.arxiv_2305_03732
