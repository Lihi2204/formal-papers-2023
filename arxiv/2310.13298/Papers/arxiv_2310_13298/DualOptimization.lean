module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v1), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2310_13298.BeamformingDesign

/-!
# Lagrangian Duality Beamforming Optimization and Downlink Power Scaling

This module formalizes the Lagrangian dual beamforming optimization method of Section VI under
standard Lean axioms. It develops the rank-one Hermitian outer product
$\mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$, the dual covariance matrix $\boldsymbol{\Sigma}_k$,
positive definiteness and invertibility, the Hermitian quadratic form
$\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_k^{-1} \mathbf{h}_k$, the Sherman-Morrison
fixed-point characterization of the iterative dual update, the normalized dual beamformer
$\tilde{\mathbf{w}}_k$ achieving target dual SINR $\omega_k$ at a fixed point, and the downlink
power scaling $\mathbf{w}_k = \sqrt{\tilde{p}_k} \tilde{\mathbf{w}}_k$.

## Main declarations

* `Papers.«arxiv-2310.13298».rankOneHermitian`,
  `Papers.«arxiv-2310.13298».rankOneHermitian_posSemidef`,
  `Papers.«arxiv-2310.13298».dotProduct_mulVec_rankOneHermitian`: rank-one Hermitian outer
  product $\mathbf{v} \mathbf{v}^{\mathrm{H}}$ and its quadratic form
  $|\langle \mathbf{v}, \mathbf{x} \rangle|^2$.
* `Papers.«arxiv-2310.13298».dualCovarianceMatrix`,
  `Papers.«arxiv-2310.13298».dualCovarianceMatrix_insert`,
  `Papers.«arxiv-2310.13298».dualCovarianceMatrix_posDef`,
  `Papers.«arxiv-2310.13298».dualCovarianceMatrix_isHermitian`,
  `Papers.«arxiv-2310.13298».dualCovarianceMatrix_isUnit`,
  `Papers.«arxiv-2310.13298».dualCovarianceMatrix_inv_posDef`: dual covariance matrix
  $\boldsymbol{\Sigma}_k = \mathbf{I}_L +
  \sum_{j \in \mathcal{T}} \lambda_j \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$.
* `Papers.«arxiv-2310.13298».dualQuadraticForm`,
  `Papers.«arxiv-2310.13298».dualQuadraticForm_complex_eq`,
  `Papers.«arxiv-2310.13298».dualQuadraticForm_nonneg`,
  `Papers.«arxiv-2310.13298».dualQuadraticForm_pos`: real-valued Hermitian quadratic form
  $\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_k^{-1} \mathbf{h}_k$.
* `Papers.«arxiv-2310.13298».dualLambdaUpdate`, `Papers.«arxiv-2310.13298».dualLambdaUpdate_nonneg`,
  `Papers.«arxiv-2310.13298».dualLambdaUpdate_pos`,
  `Papers.«arxiv-2310.13298».shermanMorrison_inv_mulVec`,
  `Papers.«arxiv-2310.13298».dualQuadraticForm_insert_eq`,
  `Papers.«arxiv-2310.13298».dualLambdaUpdate_fixedPoint_iff`: fixed-point update equation and
  Sherman-Morrison equivalence $\lambda_k[i+1] = \lambda_k[i] \iff
  \lambda_k \mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{k \setminus \{k\}}^{-1} \mathbf{h}_k
  = \omega_k$.
* `Papers.«arxiv-2310.13298».normalizedBeamformer`,
  `Papers.«arxiv-2310.13298».normalizedBeamformer_norm_eq_one`,
  `Papers.«arxiv-2310.13298».dualSinr`,
  `Papers.«arxiv-2310.13298».normalizedBeamformer_dualSinr_eq_of_fixedPoint`: normalized beamformer
  $\tilde{\mathbf{w}}_k$ and dual SINR attainment at fixed points.
* `Papers.«arxiv-2310.13298».scaledBeamformer`,
  `Papers.«arxiv-2310.13298».norm_sq_scaledBeamformer`,
  `Papers.«arxiv-2310.13298».totalBeamformerPower_scaled`,
  `Papers.«arxiv-2310.13298».sinr_scaledBeamformer_eq_of_powerBalance`,
  `Papers.«arxiv-2310.13298».weightedRate_scaledBeamformer_eq_of_powerBalance`: downlink power
  scaling $\mathbf{w}_k = \sqrt{\tilde{p}_k} \tilde{\mathbf{w}}_k$, total transmit power, and
  target SINR / weighted rate recovery.

## Source correspondence

* Section VI (lines 635–645), eq. (20) (`\label{eq: lambda final}`): `rankOneHermitian`,
  `dualCovarianceMatrix`, `dualQuadraticForm`, `dualLambdaUpdate`, `shermanMorrison_inv_mulVec`,
  `dualQuadraticForm_insert_eq`, `dualLambdaUpdate_fixedPoint_iff`.
* Section VI (lines 647–648): `normalizedBeamformer`, `dualSinr`,
  `normalizedBeamformer_dualSinr_eq_of_fixedPoint`, `scaledBeamformer`, `norm_sq_scaledBeamformer`,
  `totalBeamformerPower_scaled`, `sinr_scaledBeamformer_eq_of_powerBalance`,
  `weightedRate_scaledBeamformer_eq_of_powerBalance`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

open scoped ComplexOrder Matrix

/-! ### Rank-One Hermitian Bridge and Dual Covariance Matrix -/

/-- Rank-one Hermitian outer product $\mathbf{v} \mathbf{v}^{\mathrm{H}}$ associated with a
complex vector $\mathbf{v} \in \mathbb{C}^L$. -/
noncomputable def rankOneHermitian {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec v.ofLp (star v.ofLp)

/-- Definitional unfolding of `rankOneHermitian`. -/
lemma rankOneHermitian_def {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    rankOneHermitian v = Matrix.vecMulVec v.ofLp (star v.ofLp) := rfl

/-- The rank-one outer product $\mathbf{v} \mathbf{v}^{\mathrm{H}}$ is positive semidefinite. -/
lemma rankOneHermitian_posSemidef {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    (rankOneHermitian v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- Quadratic form evaluation of the rank-one matrix:
$\mathbf{x}^{\mathrm{H}} (\mathbf{v} \mathbf{v}^{\mathrm{H}}) \mathbf{x} =
|\langle \mathbf{v}, \mathbf{x} \rangle|^2$. -/
lemma dotProduct_mulVec_rankOneHermitian {L : ℕ} (v x : EuclideanSpace ℂ (Fin L)) :
    star x.ofLp ⬝ᵥ (rankOneHermitian v *ᵥ x.ofLp) = (‖inner ℂ v x‖ ^ 2 : ℂ) := by
  rw [rankOneHermitian_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
    smul_eq_mul]
  have h1 : star v.ofLp ⬝ᵥ x.ofLp = inner ℂ v x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : star x.ofLp ⬝ᵥ v.ofLp = (starRingEnd ℂ) (inner ℂ v x) := by
    rw [inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Dual covariance matrix $\boldsymbol{\Sigma} = \mathbf{I}_L + \sum_{j \in \mathcal{T}}
\lambda_j \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$ formed from dual variables $\lambda_j$ and
channel vectors $\mathbf{h}_j$. -/
noncomputable def dualCovarianceMatrix {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  1 + ∑ j ∈ T, (lam j : ℝ) • rankOneHermitian (h j)

/-- Definitional unfolding of `dualCovarianceMatrix`. -/
lemma dualCovarianceMatrix_def {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) :
    dualCovarianceMatrix T h lam = 1 + ∑ j ∈ T, (lam j : ℝ) • rankOneHermitian (h j) := rfl

/-- Rank-one update decomposition of the dual covariance matrix upon inserting
$k \notin \mathcal{G}$: $\boldsymbol{\Sigma}_{\mathcal{G} \cup \{k\}} =
\boldsymbol{\Sigma}_{\mathcal{G}} + \lambda_k \mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}$. -/
lemma dualCovarianceMatrix_insert {L : ℕ} {User : Type*} [DecidableEq User]
    {G : Finset User} {k : User} (hk : k ∉ G) (h : User → EuclideanSpace ℂ (Fin L))
    (lam : User → ℝ) :
    dualCovarianceMatrix (insert k G) h lam =
      dualCovarianceMatrix G h lam + (lam k : ℝ) • rankOneHermitian (h k) := by
  simp only [dualCovarianceMatrix_def, Finset.sum_insert hk]
  rw [add_comm ((lam k : ℝ) • rankOneHermitian (h k)), ← add_assoc]

/-- For non-negative dual variables ($\lambda_j \ge 0$ for $j \in \mathcal{T}$), the dual
covariance matrix $\boldsymbol{\Sigma}$ is positive definite. -/
theorem dualCovarianceMatrix_posDef {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j) :
    (dualCovarianceMatrix T h lam).PosDef := by
  rw [dualCovarianceMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum T fun j hj ↦ (rankOneHermitian_posSemidef (h j)).smul (hlam j hj))

/-- The dual covariance matrix $\boldsymbol{\Sigma}$ is always Hermitian for real multipliers. -/
lemma dualCovarianceMatrix_isHermitian {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) :
    (dualCovarianceMatrix T h lam).IsHermitian := by
  rw [dualCovarianceMatrix_def]
  exact Matrix.isHermitian_one.add
    (isSelfAdjoint_sum T fun j _ ↦
      (rankOneHermitian_posSemidef (h j)).isHermitian.smul (IsSelfAdjoint.all (lam j)))

/-- For non-negative dual variables on $\mathcal{T}$, the dual covariance matrix
$\boldsymbol{\Sigma}$ is invertible. -/
lemma dualCovarianceMatrix_isUnit {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j) :
    IsUnit (dualCovarianceMatrix T h lam) :=
  (dualCovarianceMatrix_posDef T h hlam).isUnit

/-- For non-negative dual variables on $\mathcal{T}$, the inverse dual covariance matrix
$\boldsymbol{\Sigma}^{-1}$ is positive definite. -/
lemma dualCovarianceMatrix_inv_posDef {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j) :
    (dualCovarianceMatrix T h lam)⁻¹.PosDef :=
  (dualCovarianceMatrix_posDef T h hlam).inv

/-! ### Dual Quadratic Form $\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_k^{-1} \mathbf{h}_k$ -/

/-- Real-valued dual quadratic form
$\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{\mathcal{T}}^{-1} \mathbf{h}_k$. -/
noncomputable def dualQuadraticForm {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User) : ℝ :=
  Complex.re (star (h k).ofLp ⬝ᵥ (dualCovarianceMatrix T h lam)⁻¹ *ᵥ (h k).ofLp)

/-- Definitional unfolding of `dualQuadraticForm`. -/
lemma dualQuadraticForm_def {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User) :
    dualQuadraticForm T h lam k =
      Complex.re (star (h k).ofLp ⬝ᵥ (dualCovarianceMatrix T h lam)⁻¹ *ᵥ (h k).ofLp) := rfl

/-- Because $\boldsymbol{\Sigma}_{\mathcal{T}}^{-1}$ is Hermitian, the complex quadratic form
$\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{\mathcal{T}}^{-1} \mathbf{h}_k$ equals the cast
of its real value `dualQuadraticForm`. -/
lemma dualQuadraticForm_complex_eq {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j)
    (k : User) :
    star (h k).ofLp ⬝ᵥ (dualCovarianceMatrix T h lam)⁻¹ *ᵥ (h k).ofLp =
      (dualQuadraticForm T h lam k : ℂ) := by
  have hstar :=
    (dualCovarianceMatrix_inv_posDef T h hlam).isHermitian.star_dotProduct_mulVec_comm
      (h k).ofLp (h k).ofLp
  rw [dualQuadraticForm_def]
  exact (Complex.conj_eq_iff_re.mp hstar).symm

/-- For non-negative dual variables on $\mathcal{T}$, the dual quadratic form is non-negative. -/
lemma dualQuadraticForm_nonneg {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j)
    (k : User) :
    0 ≤ dualQuadraticForm T h lam k :=
  (dualCovarianceMatrix_inv_posDef T h hlam).posSemidef.re_dotProduct_nonneg (h k).ofLp

private lemma ofLp_ne_zero_of_ne_zero {L : ℕ} {v : EuclideanSpace ℂ (Fin L)} (hv : v ≠ 0) :
    v.ofLp ≠ 0 := by
  intro hzero
  exact hv ((WithLp.ofLp_eq_zero 2).mp hzero)

/-- For non-negative dual variables on $\mathcal{T}$ and a non-zero channel $\mathbf{h}_k \ne 0$,
the dual quadratic form $\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{\mathcal{T}}^{-1}
\mathbf{h}_k$ is strictly positive. -/
theorem dualQuadraticForm_pos {L : ℕ} {User : Type*} (T : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} (hlam : ∀ j ∈ T, 0 ≤ lam j)
    {k : User} (hk : h k ≠ 0) :
    0 < dualQuadraticForm T h lam k := by
  rw [dualQuadraticForm_def]
  exact (dualCovarianceMatrix_inv_posDef T h hlam).re_dotProduct_pos (ofLp_ne_zero_of_ne_zero hk)

/-! ### Iterative Dual Update and Sherman-Morrison Fixed-Point Identity -/

/-- Iterative fixed-point update for the dual variable $\lambda_k$:
$\lambda_k[i+1] = \frac{\omega_k}{\omega_k + 1}
\left(\mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{k,i}^{-1} \mathbf{h}_k\right)^{-1}$
with $\boldsymbol{\Sigma}_{k,i} = \mathbf{I}_L + \sum_{j \in \mathcal{G} \cup \{k\}}
\lambda_j \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$. -/
noncomputable def dualLambdaUpdate {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User)
    (ω : ℝ) : ℝ :=
  (ω / (ω + 1)) * (dualQuadraticForm (insert k G) h lam k)⁻¹

/-- Definitional unfolding of `dualLambdaUpdate`. -/
lemma dualLambdaUpdate_def {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User)
    (ω : ℝ) :
    dualLambdaUpdate G h lam k ω =
      (ω / (ω + 1)) * (dualQuadraticForm (insert k G) h lam k)⁻¹ := rfl

/-- The dual update `dualLambdaUpdate` preserves non-negativity when $\omega \ge 0$ and
$\lambda_j \ge 0$ for all $j \in \mathcal{G} \cup \{k\}$. -/
lemma dualLambdaUpdate_nonneg {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} {k : User}
    (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ dualLambdaUpdate G h lam k ω := by
  rw [dualLambdaUpdate_def]
  exact mul_nonneg (div_nonneg hω (by linarith))
    (inv_nonneg.mpr (dualQuadraticForm_nonneg (insert k G) h hlam k))

/-- When $\omega > 0$, $\mathbf{h}_k \ne 0$, and $\lambda_j \ge 0$ on $\mathcal{G} \cup \{k\}$,
the updated dual multiplier `dualLambdaUpdate` is strictly positive. -/
lemma dualLambdaUpdate_pos {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} {k : User}
    (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk : h k ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    0 < dualLambdaUpdate G h lam k ω := by
  rw [dualLambdaUpdate_def]
  exact mul_pos (div_pos hω (by linarith))
    (inv_pos.mpr (dualQuadraticForm_pos (insert k G) h hlam hk))

/-- Sherman-Morrison rank-one inverse identities for $\boldsymbol{\Sigma}_k =
\boldsymbol{\Sigma}_{\mathcal{G}} + \lambda_k \mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}$ when
$k \notin \mathcal{G}$ and $\lambda_j \ge 0$:
$\boldsymbol{\Sigma}_k (\boldsymbol{\Sigma}_{\mathcal{G}}^{-1} \mathbf{h}_k) =
(1 + \lambda_k s) \mathbf{h}_k$ and $\boldsymbol{\Sigma}_k^{-1} \mathbf{h}_k
= (1 + \lambda_k s)^{-1} \boldsymbol{\Sigma}_{\mathcal{G}}^{-1} \mathbf{h}_k$. -/
theorem shermanMorrison_inv_mulVec {L : ℕ} {User : Type*} [DecidableEq User]
    {G : Finset User} {k : User} (hk : k ∉ G) (h : User → EuclideanSpace ℂ (Fin L))
    {lam : User → ℝ} (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) :
    (dualCovarianceMatrix (insert k G) h lam) *ᵥ
        ((dualCovarianceMatrix G h lam)⁻¹ *ᵥ (h k).ofLp) =
      ((1 + lam k * dualQuadraticForm G h lam k : ℝ) : ℂ) • (h k).ofLp ∧
    (dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp =
      (((1 + lam k * dualQuadraticForm G h lam k)⁻¹ : ℝ) : ℂ) •
        ((dualCovarianceMatrix G h lam)⁻¹ *ᵥ (h k).ofLp) := by
  set M := dualCovarianceMatrix (insert k G) h lam
  set A := dualCovarianceMatrix G h lam
  set sA := dualQuadraticForm G h lam k
  have hlam_k : 0 ≤ lam k := hlam k (Finset.mem_insert_self k G)
  have hlam_G : ∀ j ∈ G, 0 ≤ lam j := fun j hj ↦ hlam j (Finset.mem_insert_of_mem hj)
  let _ := (dualCovarianceMatrix_isUnit G h hlam_G).invertible
  let _ := (dualCovarianceMatrix_isUnit (insert k G) h hlam).invertible
  have hmul : M *ᵥ (A⁻¹ *ᵥ (h k).ofLp) = ((1 + lam k * sA : ℝ) : ℂ) • (h k).ofLp := by
    rw [show M = A + (lam k : ℝ) • rankOneHermitian (h k) from
      dualCovarianceMatrix_insert hk h lam]
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible A, Matrix.one_mulVec,
      Matrix.smul_mulVec, rankOneHermitian_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      dualQuadraticForm_complex_eq G h hlam_G k]
    ext i
    simp [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  refine ⟨hmul, ?_⟩
  have hden_pos : 0 < 1 + lam k * sA := by
    nlinarith [dualQuadraticForm_nonneg G h hlam_G k]
  have hinv_eq : ((1 + lam k * sA : ℝ) : ℂ) • (M⁻¹ *ᵥ (h k).ofLp) = A⁻¹ *ᵥ (h k).ofLp := by
    rw [← Matrix.mulVec_smul, ← hmul, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible M,
      Matrix.one_mulVec]
  rw [← hinv_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hden_pos.ne',
    Complex.ofReal_one, one_smul]

/-- Sherman-Morrison formula for `dualQuadraticForm` upon inserting $k \notin \mathcal{G}$:
$s_{\mathcal{G} \cup \{k\}} = s_{\mathcal{G}} / (1 + \lambda_k s_{\mathcal{G}})$. -/
theorem dualQuadraticForm_insert_eq {L : ℕ} {User : Type*} [DecidableEq User]
    {G : Finset User} {k : User} (hk : k ∉ G) (h : User → EuclideanSpace ℂ (Fin L))
    {lam : User → ℝ} (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) :
    dualQuadraticForm (insert k G) h lam k =
      dualQuadraticForm G h lam k / (1 + lam k * dualQuadraticForm G h lam k) := by
  have hsm := (shermanMorrison_inv_mulVec hk h hlam).2
  rw [dualQuadraticForm_def, hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← dualQuadraticForm_def, inv_mul_eq_div]

/-- Fixed-point equivalence for the dual multiplier iteration: when $k \notin \mathcal{G}$,
$\omega_k \ge 0$, $\lambda_j \ge 0$, and $\mathbf{h}_k \ne 0$, $\lambda_k[i+1] = \lambda_k[i]$
iff $\lambda_k \mathbf{h}_k^{\mathrm{H}} \boldsymbol{\Sigma}_{\mathcal{G}}^{-1} \mathbf{h}_k =
\omega_k$. -/
theorem dualLambdaUpdate_fixedPoint_iff {L : ℕ} {User : Type*} [DecidableEq User]
    {G : Finset User} {k : User} (hk : k ∉ G) (h : User → EuclideanSpace ℂ (Fin L))
    {lam : User → ℝ} (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk0 : h k ≠ 0) {ω : ℝ}
    (hω : 0 ≤ ω) :
    dualLambdaUpdate G h lam k ω = lam k ↔ lam k * dualQuadraticForm G h lam k = ω := by
  have hlam_G : ∀ j ∈ G, 0 ≤ lam j := fun j hj ↦ hlam j (Finset.mem_insert_of_mem hj)
  have hsA_ne : dualQuadraticForm G h lam k ≠ 0 := (dualQuadraticForm_pos G h hlam_G hk0).ne'
  have hω1_ne : ω + 1 ≠ 0 := by linarith
  rw [dualLambdaUpdate_def, dualQuadraticForm_insert_eq hk h hlam, inv_div]
  constructor
  · intro heq
    have hmul := congrArg (· * ((ω + 1) * dualQuadraticForm G h lam k)) heq
    field_simp at hmul
    nlinarith
  · intro heq
    field_simp
    nlinarith

/-! ### Normalized Beamformer, Dual SINR, and Downlink Power Scaling -/

/-- Normalized dual beamforming vector
$\tilde{\mathbf{w}}_k = \frac{\tilde{\boldsymbol{\Sigma}}_k^{-1} \mathbf{h}_k}
{\|\tilde{\boldsymbol{\Sigma}}_k^{-1} \mathbf{h}_k\|}$. -/
noncomputable def normalizedBeamformer {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User) :
    EuclideanSpace ℂ (Fin L) :=
  let v : EuclideanSpace ℂ (Fin L) :=
    WithLp.toLp 2 ((dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp)
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `normalizedBeamformer`. -/
lemma normalizedBeamformer_def {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User) :
    normalizedBeamformer G h lam k =
      let v : EuclideanSpace ℂ (Fin L) :=
        WithLp.toLp 2 ((dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp)
      ‖v‖⁻¹ • v := rfl

private lemma normalizedPreBeamformer_ne_zero {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} {k : User}
    (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk : h k ≠ 0) :
    WithLp.toLp 2 ((dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp) ≠ 0 := by
  intro hzero
  have hinj := (dualCovarianceMatrix_inv_posDef (insert k G) h hlam).mulVec_injective
  exact ofLp_ne_zero_of_ne_zero hk
    (hinj (((WithLp.toLp_eq_zero 2).mp hzero).trans (Matrix.mulVec_zero _).symm))

/-- The normalized beamformer $\tilde{\mathbf{w}}_k$ has unit Euclidean norm whenever
$\lambda_j \ge 0$ on $\mathcal{G} \cup \{k\}$ and $\mathbf{h}_k \ne 0$. -/
theorem normalizedBeamformer_norm_eq_one {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} {k : User}
    (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk : h k ≠ 0) :
    ‖normalizedBeamformer G h lam k‖ = 1 := by
  rw [normalizedBeamformer_def]; dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalizedPreBeamformer_ne_zero G h hlam hk))]

/-- Dual uplink SINR $\frac{\lambda_k |\langle \mathbf{h}_k, \mathbf{w} \rangle|^2}
{\sum_{j \in \mathcal{G}} \lambda_j |\langle \mathbf{h}_j, \mathbf{w} \rangle|^2 +
\|\mathbf{w}\|^2}$ for user $k$ with beamformer $\mathbf{w}$ and multipliers $\lambda$. -/
noncomputable def dualSinr {L : ℕ} {User : Type*} (G : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User)
    (w : EuclideanSpace ℂ (Fin L)) : ℝ :=
  lam k * ‖inner ℂ (h k) w‖ ^ 2 / ((∑ j ∈ G, lam j * ‖inner ℂ (h j) w‖ ^ 2) + ‖w‖ ^ 2)

/-- Definitional unfolding of `dualSinr`. -/
lemma dualSinr_def {L : ℕ} {User : Type*} (G : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User)
    (w : EuclideanSpace ℂ (Fin L)) :
    dualSinr G h lam k w =
      lam k * ‖inner ℂ (h k) w‖ ^ 2 / ((∑ j ∈ G, lam j * ‖inner ℂ (h j) w‖ ^ 2) + ‖w‖ ^ 2) :=
  rfl

private lemma dualSinr_smul_real {L : ℕ} {User : Type*} (G : Finset User)
    (h : User → EuclideanSpace ℂ (Fin L)) (lam : User → ℝ) (k : User) {r : ℝ} (hr : r ≠ 0)
    (w : EuclideanSpace ℂ (Fin L)) :
    dualSinr G h lam k (r • w) = dualSinr G h lam k w := by
  have hinner : ∀ j, ‖inner ℂ (h j) (r • w)‖ ^ 2 = r ^ 2 * ‖inner ℂ (h j) w‖ ^ 2 := by
    intro j
    rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hnorm : ‖r • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [dualSinr_def, dualSinr_def, hinner k, hnorm]
  have hsum :
      ∑ j ∈ G, lam j * ‖inner ℂ (h j) (r • w)‖ ^ 2 =
        r ^ 2 * ∑ j ∈ G, lam j * ‖inner ℂ (h j) w‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner j]
    ring
  rw [hsum, ← mul_add, mul_left_comm (lam k) (r ^ 2)]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr)

/-- At a fixed point of the dual iteration, the normalized beamformer $\tilde{\mathbf{w}}_k$
achieves exact dual SINR equal to the target $\omega_k$. -/
theorem normalizedBeamformer_dualSinr_eq_of_fixedPoint {L : ℕ} {User : Type*} [DecidableEq User]
    {G : Finset User} {k : User} (hk : k ∉ G) (h : User → EuclideanSpace ℂ (Fin L))
    {lam : User → ℝ} (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk0 : h k ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (hfp : dualLambdaUpdate G h lam k ω = lam k) :
    dualSinr G h lam k (normalizedBeamformer G h lam k) = ω := by
  set M := dualCovarianceMatrix (insert k G) h lam
  set v : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (M⁻¹ *ᵥ (h k).ofLp)
  have hv_ne : v ≠ 0 := normalizedPreBeamformer_ne_zero G h hlam hk0
  rw [normalizedBeamformer_def]
  dsimp only
  rw [dualSinr_smul_real G h lam k (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)) v]
  set sM := dualQuadraticForm (insert k G) h lam k
  have hsM_pos : 0 < sM := dualQuadraticForm_pos (insert k G) h hlam hk0
  have hv_ofLp : v.ofLp = M⁻¹ *ᵥ (h k).ofLp := rfl
  let _ := (dualCovarianceMatrix_isUnit (insert k G) h hlam).invertible
  have hinner_hk : inner ℂ (h k) v = (sM : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hv_ofLp]
    exact dualQuadraticForm_complex_eq (insert k G) h hlam k
  have hnorm_hk : ‖inner ℂ (h k) v‖ ^ 2 = sM ^ 2 := by
    rw [hinner_hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hway1 :
      Complex.re (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) =
        ‖v‖ ^ 2 + ∑ j ∈ insert k G, lam j * ‖inner ℂ (h j) v‖ ^ 2 := by
    dsimp only [M]
    rw [dualCovarianceMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      Complex.add_re]
    have hfirst : Complex.re (star v.ofLp ⬝ᵥ v.ofLp) = ‖v‖ ^ 2 := by
      rw [show star v.ofLp ⬝ᵥ v.ofLp = inner ℂ v v from
        (dotProduct_comm _ _).trans (EuclideanSpace.inner_eq_star_dotProduct v v).symm]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    have hsum_vec :
        (∑ j ∈ insert k G, (lam j : ℝ) • rankOneHermitian (h j)) *ᵥ v.ofLp =
          ∑ j ∈ insert k G, (lam j : ℝ) • (rankOneHermitian (h j) *ᵥ v.ofLp) := by
      change (Matrix.mulVec.addMonoidHomLeft v.ofLp)
        (∑ j ∈ insert k G, (lam j : ℝ) • rankOneHermitian (h j)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mulVec (lam j) _ v.ofLp
    rw [hfirst, hsum_vec, dotProduct_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, Complex.real_smul, dotProduct_mulVec_rankOneHermitian,
      Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hway2 : Complex.re (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) = sM := by
    rw [hv_ofLp, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible M, Matrix.one_mulVec]
    have hvh : star v.ofLp ⬝ᵥ (h k).ofLp = inner ℂ v (h k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hv_ofLp]
    rw [hvh, ← inner_conj_symm v (h k), hinner_hk, Complex.conj_ofReal, Complex.ofReal_re]
  have hcomb := hway1.symm.trans hway2
  rw [Finset.sum_insert hk, hnorm_hk] at hcomb
  have hlam_sM : lam k * sM = ω / (ω + 1) := by
    rw [← hfp, dualLambdaUpdate_def, mul_assoc, inv_mul_cancel₀ hsM_pos.ne', mul_one]
  have hnum : lam k * ‖inner ℂ (h k) v‖ ^ 2 = (ω / (ω + 1)) * sM := by
    rw [hnorm_hk, pow_two, ← mul_assoc, hlam_sM]
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hden :
      (∑ j ∈ G, lam j * ‖inner ℂ (h j) v‖ ^ 2) + ‖v‖ ^ 2 = (1 / (ω + 1)) * sM := by
    have hsub : (∑ j ∈ G, lam j * ‖inner ℂ (h j) v‖ ^ 2) + ‖v‖ ^ 2 = sM - lam k * sM ^ 2 := by
      linarith
    rw [hsub, pow_two, ← mul_assoc, hlam_sM]
    field_simp
    ring
  rw [dualSinr_def, hnum, hden]
  have hsM_ne : sM ≠ 0 := hsM_pos.ne'
  field_simp

/-- Downlink power-scaled beamformer $\mathbf{w}_k = \sqrt{\tilde{p}_k} \tilde{\mathbf{w}}_k$. -/
noncomputable def scaledBeamformer {L : ℕ} (p : ℝ) (wTilde : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin L) :=
  ((Real.sqrt p : ℝ) : ℂ) • wTilde

/-- Definitional unfolding of `scaledBeamformer`. -/
lemma scaledBeamformer_def {L : ℕ} (p : ℝ) (wTilde : EuclideanSpace ℂ (Fin L)) :
    scaledBeamformer p wTilde = ((Real.sqrt p : ℝ) : ℂ) • wTilde := rfl

/-- When $p \ge 0$ and $\|\tilde{\mathbf{w}}\| = 1$, the squared norm of
$\sqrt{p}\tilde{\mathbf{w}}$ equals the allocated power $p$. -/
lemma norm_sq_scaledBeamformer {L : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {wTilde : EuclideanSpace ℂ (Fin L)} (hw : ‖wTilde‖ = 1) :
    ‖scaledBeamformer p wTilde‖ ^ 2 = p := by
  rw [scaledBeamformer_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p),
    hw, mul_one, Real.sq_sqrt hp]

/-- Total downlink transmit power of scaled unit-norm beamformers over $\mathcal{T}$ equals
$\sum_{k \in \mathcal{T}} \tilde{p}_k$. -/
theorem totalBeamformerPower_scaled {L : ℕ} {User : Type*} (T : Finset User)
    (p : User → ℝ) (wTilde : User → EuclideanSpace ℂ (Fin L))
    (hpw : ∀ k ∈ T, 0 ≤ p k ∧ ‖wTilde k‖ = 1) :
    totalBeamformerPower T (fun k ↦ scaledBeamformer (p k) (wTilde k)) = ∑ k ∈ T, p k := by
  rw [totalBeamformerPower_def]
  exact Finset.sum_congr rfl fun k hk ↦ norm_sq_scaledBeamformer (hpw k hk).1 (hpw k hk).2

private lemma norm_sq_inner_scaledBeamformer {L : ℕ} (h : EuclideanSpace ℂ (Fin L))
    {p : ℝ} (hp : 0 ≤ p) (wTilde : EuclideanSpace ℂ (Fin L)) :
    ‖inner ℂ h (scaledBeamformer p wTilde)‖ ^ 2 = p * ‖inner ℂ h wTilde‖ ^ 2 := by
  rw [scaledBeamformer_def, inner_smul_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp]

/-- Downlink SINR target recovery: if non-negative powers $\tilde{p}_j$ satisfy the linear balance
$\tilde{p}_k |\langle \mathbf{h}_k, \tilde{\mathbf{w}}_k \rangle|^2 = \omega (\sum_{j \in
\mathcal{G}} \tilde{p}_j |\langle \mathbf{h}_k, \tilde{\mathbf{w}}_j \rangle|^2 + N_0)$ with
$N_0 > 0$, then the scaled beamformers achieve exact SINR $\Gamma_k = \omega$. -/
theorem sinr_scaledBeamformer_eq_of_powerBalance {L : ℕ} {User : Type*}
    (h : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) (N₀ : ℝ) (hN₀ : 0 < N₀)
    (p : User → ℝ) (wTilde : User → EuclideanSpace ℂ (Fin L)) {k : User} (hpk : 0 ≤ p k)
    (hpG : ∀ j ∈ G, 0 ≤ p j) {ω : ℝ}
    (hbal : p k * ‖inner ℂ (h k) (wTilde k)‖ ^ 2 =
      ω * ((∑ j ∈ G, p j * ‖inner ℂ (h k) (wTilde j)‖ ^ 2) + N₀)) :
    sinr (h k) (fun j ↦ scaledBeamformer (p j) (wTilde j)) G N₀ k = ω := by
  rw [sinr_def, norm_sq_inner_scaledBeamformer (h k) hpk (wTilde k)]
  have hsum :
      ∑ j ∈ G, ‖inner ℂ (h k) (scaledBeamformer (p j) (wTilde j))‖ ^ 2 =
        ∑ j ∈ G, p j * ‖inner ℂ (h k) (wTilde j)‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ norm_sq_inner_scaledBeamformer (h k) (hpG j hj) (wTilde j)
  have hden_pos : 0 < (∑ j ∈ G, p j * ‖inner ℂ (h k) (wTilde j)‖ ^ 2) + N₀ :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hpG j hj) (sq_nonneg _)) hN₀
  rw [hsum, hbal, mul_div_cancel_right₀ _ hden_pos.ne']

/-- Exact weighted rate recovery: when $\omega = 2^{R_{\mathrm{e}} / \mu_k} - 1$ with $\mu_k > 0$,
the scaled beamformers under linear power balance achieve $\mu_k R_k = R_{\mathrm{e}}$. -/
theorem weightedRate_scaledBeamformer_eq_of_powerBalance {L : ℕ} {User : Type*}
    (h : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) (N₀ : ℝ) (hN₀ : 0 < N₀)
    (p : User → ℝ) (wTilde : User → EuclideanSpace ℂ (Fin L)) (μ : User → ℕ)
    {k : User} (hpk : 0 ≤ p k) (hpG : ∀ j ∈ G, 0 ≤ p j) (hμ : 0 < μ k) {R_e ω : ℝ}
    (hω : ω = sinrTarget R_e (μ k))
    (hbal : p k * ‖inner ℂ (h k) (wTilde k)‖ ^ 2 =
      ω * ((∑ j ∈ G, p j * ‖inner ℂ (h k) (wTilde j)‖ ^ 2) + N₀)) :
    (μ k : ℝ) * userRate (sinr (h k) (fun j ↦ scaledBeamformer (p j) (wTilde j)) G N₀ k) =
      R_e := by
  rw [sinr_scaledBeamformer_eq_of_powerBalance h G N₀ hN₀ p wTilde hpk hpG hbal, hω,
    userRate_def, sinrTarget_def, add_comm 1, sub_add_cancel,
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact mul_div_cancel₀ R_e (Nat.cast_ne_zero.mpr hμ.ne')

end Papers.arxiv_2310_13298

end
