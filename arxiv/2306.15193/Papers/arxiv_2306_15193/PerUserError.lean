module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_15193.HybridAmpDecoder
public import Papers.arxiv_2306_15193.ReplicaSymmetryDet
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Decoupled AWGN Channel, Bayes MMSE Denoiser, and Per-User Error Probability

Formalizes the effective decoupled Gaussian vector channel, the Bayesian MMSE posterior denoiser,
its quadratic-form softmax representation, Bayes posterior orthogonality and MMSE optimality,
zero measure of MAP decision ties, permutation equivariance under replica-symmetric error
covariances, the multi-subblock MAP per-user error probability formula, the exact pairwise Gaussian
threshold, and an intended-domain witness from Section IV.B, Proposition 2, and Appendix C of
Jiang and Wang (`arXiv:2306.15193v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_15193.decoupledGaussianChannel`,
  `Papers.arxiv_2306_15193.map_decoupledGaussianChannel_properComplexGaussianMeasure`,
  `Papers.arxiv_2306_15193.hasLaw_decoupledGaussianChannel`: decoupled AWGN vector channel and
  its proper complex Gaussian pushforward law.
- `Papers.arxiv_2306_15193.mmseDenoiser`, `Papers.arxiv_2306_15193.mmseDenoiser_eq_softmax`:
  Bayesian MMSE denoiser and its simplex and quadratic-form softmax representations.
- `Papers.arxiv_2306_15193.bayes_posterior_orthogonality_vec`,
  `Papers.arxiv_2306_15193.mmseCrossMomentMatrix`, `Papers.arxiv_2306_15193.mmseErrorMatrix`,
  `Papers.arxiv_2306_15193.mmseErrorMatrix_orthogonality_eq`,
  `Papers.arxiv_2306_15193.mmseDenoiser_minimizes_mse`: Bayes orthogonality, error covariance
  identity, and Euclidean MMSE optimality.
- `Papers.arxiv_2306_15193.mmseDenoiserGiven`,
  `Papers.arxiv_2306_15193.decoupledPerUserErrorProb`,
  `Papers.arxiv_2306_15193.proposition2_perUserErrorProb_eq`,
  `Papers.arxiv_2306_15193.mmseDenoiserGiven_gt_iff_symmetric`,
  `Papers.arxiv_2306_15193.intendedDomain_proposition2_witness`: zero measure of MAP ties,
  codeword permutation invariance, multi-subblock MAP error formula, pairwise threshold, and
  intended-domain witness.

## Source correspondence

- `\label{rmod}` (Eq. 16) and `\label{eta}` (Eq. 17): `decoupledGaussianChannel`, `mmseDenoiser`,
  `mmseDenoiser_eq_softmax`.
- `\label{exp_pe}` (Eq. 18, Proposition 2): `mmseDenoiserGiven`, `subblockMapStrictErrorSet`,
  `subblockHardThresholdErrorSet`, `measure_mmseDenoiser_tie_eq_zero`,
  `mmseDenoiserGiven_errorProb_perm_eq`, `decoupledPerUserErrorProb`,
  `proposition2_perUserErrorProb_eq`, `mmseDenoiserGiven_gt_iff_symmetric`,
  `intendedDomain_proposition2_witness`.
- Appendix C (Eq. 45) and `\label{SE}` (Eq. 46): `bayes_posterior_orthogonality_vec`,
  `mmseCrossMomentMatrix`, `mmseErrorMatrix`, `mmseErrorMatrix_orthogonality_eq`,
  `mmseDenoiser_minimizes_mse`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexOrder Matrix MatrixOrder ENNReal NNReal Matrix.Norms.Elementwise

namespace Papers.arxiv_2306_15193

private abbrev stdCGauss (N : ℕ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
private abbrev oneHotC (N : ℕ) (i : Fin N) : Fin N → ℂ := fun k ↦ (oneHotCodeword N i k : ℂ)

section DecoupledChannelAndDenoiser

/-- Decoupled complex AWGN vector channel
$\mathbf{r} = \mathbf{x} + \mathbf{z}\boldsymbol{\Sigma}^{1/2}$. -/
def decoupledGaussianChannel {N : ℕ} (x : Fin N → ℝ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℂ) : Fin N → ℂ :=
  fun j ↦ (x j : ℂ) + ∑ k : Fin N, (CFC.sqrt SigmaMat j k : ℂ) * z k

/-- Definitional unfolding of `decoupledGaussianChannel`. -/
theorem decoupledGaussianChannel_def {N : ℕ} (x : Fin N → ℝ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    decoupledGaussianChannel x SigmaMat =
      fun z j ↦ (x j : ℂ) + ∑ k : Fin N, (CFC.sqrt SigmaMat j k : ℂ) * z k := by rfl

/-- Coordinate evaluation of `decoupledGaussianChannel`. -/
@[simp, grind =] theorem decoupledGaussianChannel_apply {N : ℕ} (x : Fin N → ℝ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) (j : Fin N) :
    decoupledGaussianChannel x SigmaMat z j =
      (x j : ℂ) + ∑ k : Fin N, (CFC.sqrt SigmaMat j k : ℂ) * z k := by rfl

private lemma decoupledGaussianChannel_eq_mulVec_add {N : ℕ} (x : Fin N → ℝ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) : decoupledGaussianChannel x SigmaMat z =
      (CFC.sqrt SigmaMat).map Complex.ofReal *ᵥ z + fun j ↦ (x j : ℂ) := by
  ext j; simp [decoupledGaussianChannel_apply, Matrix.mulVec, dotProduct, add_comm]
private lemma continuous_decoupledGaussianChannel {N : ℕ} (x : Fin N → ℝ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) : Continuous (decoupledGaussianChannel x SigmaMat) := by
  rw [decoupledGaussianChannel_def]; fun_prop

/-- Pushing forward $\mathcal{N}_{\mathbb{C}}(0, \mathbf{I}_N)$ through `decoupledGaussianChannel`
with $\boldsymbol{\Sigma} \succeq 0$ yields
$\mathcal{N}_{\mathbb{C}}(\mathbf{x}, \boldsymbol{\Sigma})$. -/
theorem map_decoupledGaussianChannel_properComplexGaussianMeasure {N : ℕ} (x : Fin N → ℝ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosSemidef) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).map
      (decoupledGaussianChannel x SigmaMat) =
      properComplexGaussianMeasure (fun j ↦ (x j : ℂ)) (SigmaMat.map Complex.ofReal) := by
  let L : Matrix (Fin N) (Fin N) ℂ := (CFC.sqrt SigmaMat).map Complex.ofReal
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = SigmaMat.map Complex.ofReal := by
    rw [Matrix.mul_one, show Lᴴ = ((CFC.sqrt SigmaMat)ᵀ).map Complex.ofReal by
      ext i j; simp [L, Matrix.conjTranspose_apply, Matrix.transpose_apply],
      show L * ((CFC.sqrt SigmaMat)ᵀ).map Complex.ofReal =
        (CFC.sqrt SigmaMat * (CFC.sqrt SigmaMat)ᵀ).map Complex.ofReal by
          ext i j; simp [L, Matrix.mul_apply],
      hSigma.sqrt_mul_transpose_sqrt]
  rw [funext (decoupledGaussianChannel_eq_mulVec_add x SigmaMat)]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ)
    Matrix.PosDef.one.posSemidef L (fun j ↦ (x j : ℂ))
  rw [hcov] at haff; simpa only [Matrix.mulVec_zero, zero_add] using haff

/-- Law of `decoupledGaussianChannel x SigmaMat (Z ω)` under
$Z \sim \mathcal{N}_{\mathbb{C}}(0, \mathbf{I}_N)$. -/
theorem hasLaw_decoupledGaussianChannel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (x : Fin N → ℝ) {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosSemidef)
    {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P) :
    HasLaw (fun ω ↦ decoupledGaussianChannel x SigmaMat (Z ω))
      (properComplexGaussianMeasure (fun j ↦ (x j : ℂ)) (SigmaMat.map Complex.ofReal)) P := by
  have hc := continuous_decoupledGaussianChannel x SigmaMat
  refine ⟨hc.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change Measure.map (decoupledGaussianChannel x SigmaMat ∘ Z) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable hZ.aemeasurable, hZ.map_eq,
    map_decoupledGaussianChannel_properComplexGaussianMeasure x hSigma]

/-- Bayesian posterior MMSE denoiser $\boldsymbol{\eta}(\mathbf{r}, \boldsymbol{\Sigma})$ under the
uniform one-hot codeword prior on $\mathrm{Fin}\,N$ and proper complex Gaussian likelihood. -/
def mmseDenoiser {N : ℕ} (r : Fin N → ℂ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  let num := fun i : Fin N ↦
    (N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal) (oneHotC N i)
  fun i ↦ num i / ∑ j : Fin N, num j

/-- Definitional unfolding of `mmseDenoiser`. -/
theorem mmseDenoiser_def {N : ℕ} (r : Fin N → ℂ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    mmseDenoiser r SigmaMat =
      (let num := fun i : Fin N ↦ (N : ℝ)⁻¹ * properComplexGaussianPDFReal r
        (SigmaMat.map Complex.ofReal) (fun k ↦ (oneHotCodeword N i k : ℂ))
      fun i ↦ num i / ∑ j, num j) := by rfl

/-- Coordinate evaluation of `mmseDenoiser`. -/
@[simp, grind =] theorem mmseDenoiser_apply {N : ℕ} (r : Fin N → ℂ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : mmseDenoiser r SigmaMat i =
      ((N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal)
        (fun k ↦ (oneHotCodeword N i k : ℂ))) / ∑ j : Fin N, (N : ℝ)⁻¹ *
        properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal)
          (fun k ↦ (oneHotCodeword N j k : ℂ)) := by rfl

/-- Vector posterior-mean representation of `mmseDenoiser` over the one-hot codebook. -/
theorem mmseDenoiser_eq_posteriorMean {N : ℕ} (r : Fin N → ℂ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    ((∑ j : Fin N, (N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal)
      (fun k ↦ (oneHotCodeword N j k : ℂ)))⁻¹) • (∑ j : Fin N, ((N : ℝ)⁻¹ *
        properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal)
          (fun k ↦ (oneHotCodeword N j k : ℂ))) • oneHotCodeword N j) =
      mmseDenoiser r SigmaMat := by
  ext i; simp only [mmseDenoiser_apply, Pi.smul_apply, Finset.sum_apply, oneHotCodeword_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    div_eq_inv_mul]

private lemma re_dotProduct_map_ofReal_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℂ) :
    (star z ⬝ᵥ (A.map Complex.ofReal) *ᵥ z).re = (Complex.re ∘ z) ⬝ᵥ A *ᵥ (Complex.re ∘ z) +
      (Complex.im ∘ z) ⬝ᵥ A *ᵥ (Complex.im ∘ z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
    Function.comp_apply, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma posDef_map_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  have hsymm : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have hherm : (A.map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]; exact congrArg Complex.ofReal (congr_fun (congr_fun hsymm i) j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz ↦ Complex.pos_iff.mpr ⟨?_, ?_⟩
  · rw [re_dotProduct_map_ofReal_mulVec]
    by_cases hre : Complex.re ∘ z = 0
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (hA.dotProduct_mulVec_pos fun him ↦ hz (funext fun i ↦
          Complex.ext (congr_fun hre i) (congr_fun him i)))
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hre)
        (hA.posSemidef.dotProduct_mulVec_nonneg _)
  · symm
    have hsum : (star z ⬝ᵥ (A.map Complex.ofReal) *ᵥ z).im =
        (∑ i, ∑ j, A i j * ((z i).re * (z j).im)) - ∑ i, ∑ j, A i j * ((z i).im * (z j).re) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, sub_eq_zero]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hji : A j i = A i j := congr_fun (congr_fun hsymm i) j; rw [hji]; ring
private lemma inv_map_ofReal_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  apply Matrix.inv_eq_left_inv
  rw [show A⁻¹.map Complex.ofReal * A.map Complex.ofReal = (A⁻¹ * A).map Complex.ofReal by
    ext i j; simp [Matrix.mul_apply],
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Every coordinate of `mmseDenoiser` is nonnegative. -/
theorem mmseDenoiser_nonneg {N : ℕ} (r : Fin N → ℂ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) : 0 ≤ mmseDenoiser r SigmaMat i := by
  rw [mmseDenoiser_apply]
  exact div_nonneg (mul_nonneg (by positivity) (properComplexGaussianPDFReal_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (properComplexGaussianPDFReal_nonneg _ _ _))

/-- Every coordinate of `mmseDenoiser` is strictly positive when $0 < N$ and
$\boldsymbol{\Sigma} \succ 0$. -/
theorem mmseDenoiser_pos {N : ℕ} (hN : 0 < N) (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (i : Fin N) :
    0 < mmseDenoiser r SigmaMat i := by
  rw [mmseDenoiser_apply]
  have ht : ∀ j, 0 < (N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal)
      (oneHotC N j) := fun _ ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (properComplexGaussianPDFReal_pos _ _ (posDef_map_ofReal hSigma))
  exact div_pos (ht i) (Finset.sum_pos (fun j _ ↦ ht j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- The coordinates of `mmseDenoiser` sum to $1$ when $0 < N$ and $\boldsymbol{\Sigma} \succ 0$. -/
theorem sum_mmseDenoiser_eq_one {N : ℕ} (hN : 0 < N) (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    ∑ i : Fin N, mmseDenoiser r SigmaMat i = 1 := by
  let num := fun j ↦
    (N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal) (oneHotC N j)
  have hden : 0 < ∑ j, num j := Finset.sum_pos
    (fun _ _ ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
      (properComplexGaussianPDFReal_pos _ _ (posDef_map_ofReal hSigma)))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp_rw [mmseDenoiser_apply]; change (∑ i, num i / ∑ j, num j) = 1
  rw [← Finset.sum_div, div_self hden.ne']

/-- Every coordinate of `mmseDenoiser` lies in $(0, 1)$ when $2 \le N$ and
$\boldsymbol{\Sigma} \succ 0$. -/
theorem mmseDenoiser_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (i : Fin N) :
    mmseDenoiser r SigmaMat i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hNpos : 0 < N := by omega
  let j : Fin N := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; by_cases hi0 : i.1 = 0 <;> simp [j, hi0] at hv; omega
  have hsum := sum_mmseDenoiser_eq_one hNpos r hSigma
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)] at hsum
  have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, mmseDenoiser r SigmaMat k :=
    Finset.sum_nonneg fun k _ ↦ mmseDenoiser_nonneg r SigmaMat k
  exact ⟨mmseDenoiser_pos hNpos r hSigma i, by linarith [mmseDenoiser_pos hNpos r hSigma j]⟩

/-- Quadratic-form softmax representation of `mmseDenoiser` for $\boldsymbol{\Sigma} \succ 0$. -/
theorem mmseDenoiser_eq_softmax {N : ℕ} (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (i : Fin N) :
    mmseDenoiser r SigmaMat i =
      Real.exp (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) i - SigmaMat⁻¹ i i) /
        ∑ j : Fin N, Real.exp (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j - SigmaMat⁻¹ j j) := by
  let C : Matrix (Fin N) (Fin N) ℂ := SigmaMat.map Complex.ofReal
  have hC : C.PosDef := posDef_map_ofReal hSigma
  have hAs : (SigmaMat⁻¹)ᵀ = SigmaMat⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hSigma.inv.isHermitian.eq]
  have hquad : ∀ j : Fin N, -(star (oneHotC N j - r) ⬝ᵥ C⁻¹ *ᵥ (oneHotC N j - r)).re =
      -(star r ⬝ᵥ C⁻¹ *ᵥ r).re +
        (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j - SigmaMat⁻¹ j j) := fun j ↦ by
    rw [inv_map_ofReal_of_posDef hSigma, re_dotProduct_map_ofReal_mulVec,
      re_dotProduct_map_ofReal_mulVec,
      show Complex.re ∘ (oneHotC N j - r) = oneHotCodeword N j - (Complex.re ∘ r) by ext k; simp,
      show Complex.im ∘ (oneHotC N j - r) = -(Complex.im ∘ r) by ext k; simp,
      Matrix.mulVec_neg, neg_dotProduct_neg, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    have hs : oneHotCodeword N j ⬝ᵥ SigmaMat⁻¹ *ᵥ oneHotCodeword N j = SigmaMat⁻¹ j j := by
      simp [dotProduct, Matrix.mulVec, oneHotCodeword_apply]
    have hl : oneHotCodeword N j ⬝ᵥ SigmaMat⁻¹ *ᵥ (Complex.re ∘ r) =
        (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j := by simp [dotProduct, oneHotCodeword_apply]
    have hr : (Complex.re ∘ r) ⬝ᵥ SigmaMat⁻¹ *ᵥ oneHotCodeword N j =
        (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j := by
      rw [Matrix.dotProduct_mulVec, ← hAs, Matrix.vecMul_transpose, hAs, dotProduct_comm, hl]
    rw [hs, hl, hr]; ring
  let K0 : ℝ := (N : ℝ)⁻¹ * (Real.exp (-(star r ⬝ᵥ C⁻¹ *ᵥ r).re) / (Real.pi ^ N * C.det.re))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hdet : 0 < C.det.re := (Complex.pos_iff.mp hC.det_pos).1
  have hK0 : 0 < K0 := by positivity
  have hnum : ∀ j, (N : ℝ)⁻¹ * properComplexGaussianPDFReal r C (oneHotC N j) =
      K0 * Real.exp (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j - SigmaMat⁻¹ j j) := fun j ↦ by
    rw [properComplexGaussianPDFReal_of_posDef r _ hC, Fintype.card_fin, hquad j, Real.exp_add]
    dsimp only [K0]; ring
  rw [mmseDenoiser_apply]
  change ((N : ℝ)⁻¹ * properComplexGaussianPDFReal r C (oneHotC N i)) /
    (∑ j, (N : ℝ)⁻¹ * properComplexGaussianPDFReal r C (oneHotC N j)) = _
  simp_rw [hnum, ← Finset.mul_sum]; exact mul_div_mul_left _ _ hK0.ne'

end DecoupledChannelAndDenoiser

section BayesOrthogonalityAndMmseOptimality

/-- Elementwise extended seminormed additive commutative monoid structure on matrices. -/
local instance instESeminormedAddCommMonoidMatrix {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α) Matrix.seminormedAddCommGroup

private abbrev chOut {N : ℕ} (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (z : Fin N → ℂ) :=
  decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z
private abbrev ηOut {N : ℕ} (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (z : Fin N → ℂ) :=
  mmseDenoiser (chOut SigmaMat i z) SigmaMat

private lemma integral_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P) ∧ Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) with ⟨hsum, hint⟩
    have ha_int := hf a (Finset.mem_insert_self a s)
    exact ⟨by simp only [Finset.sum_insert ha]; rw [integral_add ha_int hint, hsum],
      by simp only [Finset.sum_insert ha]; exact ha_int.add hint⟩

private lemma integrable_and_integral_matrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {F : Ω → Matrix (Fin N) (Fin N) ℝ} (hF : ∀ j k, Integrable (fun ω ↦ F ω j k) P) :
    Integrable F P ∧ ∀ j k, (∫ ω, F ω ∂P) j k = ∫ ω, F ω j k ∂P := by
  let EMat (a b : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun j k ↦ if b = k then (if a = j then 1 else 0) else 0
  have hdec : F = fun ω ↦ ∑ a, ∑ b, F ω a b • EMat a b := by
    ext ω j k; simp [EMat, Matrix.sum_apply, mul_ite]
  have hrow : ∀ a, (∫ ω, ∑ b, F ω a b • EMat a b ∂P = ∑ b, (∫ ω, F ω a b ∂P) • EMat a b) ∧
      Integrable (fun ω ↦ ∑ b, F ω a b • EMat a b) P := fun a ↦ by
    rcases integral_finset_sum_aux P Finset.univ (fun b ω ↦ F ω a b • EMat a b)
      (fun b _ ↦ (hF a b).smul_const _) with ⟨hs, hi⟩
    exact ⟨hs.trans (Finset.sum_congr rfl fun _ _ ↦ integral_smul_const _ _), hi⟩
  rcases integral_finset_sum_aux P Finset.univ (fun a ω ↦ ∑ b, F ω a b • EMat a b)
    (fun a _ ↦ (hrow a).2) with ⟨hout, hint⟩
  refine ⟨hdec ▸ hint, fun j k ↦ ?_⟩
  rw [congrArg (fun G ↦ (∫ ω, G ω ∂P) j k) hdec, hout]; simp_rw [fun a ↦ (hrow a).1]
  simp [EMat, Matrix.sum_apply, mul_ite]

private lemma integrable_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) {Bu Bv : ℝ}
    (hBu : ∀ ω, |u ω| ≤ Bu) (hBv : ∀ ω, |v ω| ≤ Bv) : Integrable (fun ω ↦ u ω * v ω) P :=
  Integrable.of_bound (hu.mul hv).aestronglyMeasurable (max Bu 0 * max Bv 0)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hBu ω).trans (le_max_left _ _)) ((hBv ω).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _))

private lemma integrable_vecMulVec_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {u v : Ω → Fin N → ℝ} (hu : ∀ j, Measurable fun ω ↦ u ω j)
    (hv : ∀ k, Measurable fun ω ↦ v ω k) {Bu Bv : ℝ} (hBu : ∀ ω j, |u ω j| ≤ Bu)
    (hBv : ∀ ω k, |v ω k| ≤ Bv) : Integrable (fun ω ↦ vecMulVec (u ω) (v ω)) P ∧
      ∀ j k, (∫ ω, vecMulVec (u ω) (v ω) ∂P) j k = ∫ ω, u ω j * v ω k ∂P :=
  integrable_and_integral_matrix fun j k ↦ by
    simpa only [vecMulVec_apply] using
      integrable_mul_of_bdd (hu j) (hv k) (fun ω ↦ hBu ω j) (fun ω ↦ hBv ω k)

/-- Symmetry of `properComplexGaussianPDFReal` between the mean $\mathbf{m}$ and $\mathbf{z}$. -/
theorem properComplexGaussianPDFReal_symm_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m z : ι → ℂ) (C : Matrix ι ι ℂ) :
    properComplexGaussianPDFReal m C z = properComplexGaussianPDFReal z C m := by
  by_cases hC : C.PosDef
  · rw [properComplexGaussianPDFReal_of_posDef m z hC,
      properComplexGaussianPDFReal_of_posDef z m hC,
      show m - z = -(z - m) by abel, star_neg, Matrix.mulVec_neg, neg_dotProduct_neg]
  · rw [properComplexGaussianPDFReal_of_not_posDef m z hC,
      properComplexGaussianPDFReal_of_not_posDef z m hC]

private lemma continuous_mmseDenoiser_of_posDef {N : ℕ} {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : SigmaMat.PosDef) : Continuous (fun r : Fin N → ℂ ↦ mmseDenoiser r SigmaMat) := by
  refine continuous_pi fun i ↦ ?_; rw [funext fun r ↦ mmseDenoiser_eq_softmax r hSigma i]
  have hl : ∀ j, Continuous (fun r : Fin N → ℂ ↦ (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]; fun_prop
  exact Continuous.div
    (Real.continuous_exp.comp ((continuous_const.mul (hl i)).sub continuous_const))
    (by fun_prop) fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'
private lemma abs_mmseDenoiser_le_one {N : ℕ} (r : Fin N → ℂ) {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : SigmaMat.PosDef) (j : Fin N) : |mmseDenoiser r SigmaMat j| ≤ 1 := by
  rw [abs_of_nonneg (mmseDenoiser_nonneg r SigmaMat j), ← sum_mmseDenoiser_eq_one j.pos r hSigma]
  exact Finset.single_le_sum (fun k _ ↦ mmseDenoiser_nonneg r SigmaMat k) (Finset.mem_univ j)
private lemma abs_oneHotCodeword_le_one {N : ℕ} (i j : Fin N) : |oneHotCodeword N i j| ≤ 1 := by
  rw [oneHotCodeword_apply]; split_ifs <;> norm_num
private lemma ηOut_meas {N : ℕ} {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef)
    (i j : Fin N) : Measurable (fun z ↦ ηOut SigmaMat i z j) :=
  ((continuous_apply j).comp ((continuous_mmseDenoiser_of_posDef hSigma).comp
    (continuous_decoupledGaussianChannel _ _))).measurable
private lemma integral_channel_real_eq_volume {N : ℕ} (i : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) {f : (Fin N → ℂ) → ℝ}
    (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ r, |f r| ≤ B) :
    (∫ z, f (chOut SigmaMat i z) ∂(stdCGauss N)) =
      (∫ r, properComplexGaussianPDFReal (oneHotC N i) (SigmaMat.map Complex.ofReal) r * f r) ∧
    Integrable (fun r ↦ properComplexGaussianPDFReal (oneHotC N i)
      (SigmaMat.map Complex.ofReal) r * f r) volume := by
  let C := SigmaMat.map Complex.ofReal
  have hC : C.PosDef := posDef_map_ofReal hSigma
  refine ⟨?_, ((integrable_properComplexGaussianPDFReal (oneHotC N i) C).const_mul (max B 0)).mono'
    ((measurable_properComplexGaussianPDFReal (oneHotC N i) C).mul hf_m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (properComplexGaussianPDFReal_nonneg _ C r),
        mul_comm]
      exact mul_le_mul_of_nonneg_right ((hf_b r).trans (le_max_left _ _))
        (properComplexGaussianPDFReal_nonneg _ C r))⟩
  rw [← integral_map (continuous_decoupledGaussianChannel _ _).aemeasurable
      hf_m.aestronglyMeasurable,
    map_decoupledGaussianChannel_properComplexGaussianMeasure _ hSigma.posSemidef,
    properComplexGaussianMeasure_eq_withDensity (oneHotC N i) hC,
    integral_withDensity_eq_integral_toReal_smul (measurable_properComplexGaussianPDF _ C)
      (Filter.Eventually.of_forall fun r ↦ (properComplexGaussianPDF_ne_top _ C r).lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [toReal_properComplexGaussianPDF, smul_eq_mul]; rfl)

/-- Pointwise Bayes joint-density factorization over the uniform one-hot prior. -/
theorem bayes_joint_density_factorization {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (r : Fin N → ℂ)
    (v : Fin N → ℝ) :
    (∑ i : Fin N, ((N : ℝ)⁻¹ * properComplexGaussianPDFReal
      (fun k ↦ (oneHotCodeword N i k : ℂ)) (SigmaMat.map Complex.ofReal) r) •
        vecMulVec (oneHotCodeword N i) v) =
      ∑ i : Fin N, ((N : ℝ)⁻¹ * properComplexGaussianPDFReal
        (fun k ↦ (oneHotCodeword N i k : ℂ)) (SigmaMat.map Complex.ofReal) r) •
          vecMulVec (mmseDenoiser r SigmaMat) v := by
  let w := fun i ↦
    (N : ℝ)⁻¹ * properComplexGaussianPDFReal r (SigmaMat.map Complex.ofReal) (oneHotC N i)
  have hden : 0 < ∑ i, w i := Finset.sum_pos (fun _ _ ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (properComplexGaussianPDFReal_pos _ _ (posDef_map_ofReal hSigma))) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  ext j m; simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp_rw [show ∀ i, (N : ℝ)⁻¹ * properComplexGaussianPDFReal (oneHotC N i)
    (SigmaMat.map Complex.ofReal) r = w i from fun i ↦ by
      dsimp [w]; rw [properComplexGaussianPDFReal_symm_mean]]
  rw [show ∑ i, w i * (oneHotCodeword N i j * v m) = w j * v m by
      simp [oneHotCodeword_apply, ite_mul, mul_ite],
    show ∑ i, w i * (mmseDenoiser r SigmaMat j * v m) =
      (∑ i, w i) * mmseDenoiser r SigmaMat j * v m by rw [← Finset.sum_mul, mul_assoc],
    mmseDenoiser_apply]
  change w j * v m = (∑ i, w i) * (w j / ∑ i, w i) * v m; rw [mul_div_cancel₀ _ hden.ne']

/-- Bayes posterior orthogonality identity $\mathbb{E}[\mathbf{x}\,g(\mathbf{r})^T] =
\mathbb{E}[\boldsymbol{\eta}(\mathbf{r}, \boldsymbol{\Sigma})\,g(\mathbf{r})^T]$ for any bounded
measurable estimator $g : \mathbb{C}^N \to \mathbb{R}^N$. -/
theorem bayes_posterior_orthogonality_vec {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef)
    (g : (Fin N → ℂ) → (Fin N → ℝ)) (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ r, ‖g r‖ ≤ B) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec (oneHotCodeword N i)
        (g (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec
        (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
        (g (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  obtain ⟨B, hB⟩ := hg_bdd; let Bg : ℝ := max B 0
  have hg_c : ∀ m, Measurable (fun r ↦ g r m) ∧ ∀ r, |g r m| ≤ Bg := fun m ↦
    ⟨(measurable_pi_apply m).comp hg_meas, fun r ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (g r) m).trans ((hB r).trans (le_max_left _ _))⟩
  have hch : ∀ i, Measurable (chOut SigmaMat i) := fun _ ↦
    (continuous_decoupledGaussianChannel _ _).measurable
  have hside : ∀ u : Fin N → (Fin N → ℂ) → Fin N → ℝ, (∀ i j, Measurable fun r ↦ u i r j) →
      (∀ i r j, |u i r j| ≤ 1) → ∀ j m, ((N : ℝ)⁻¹ • ∑ i, ∫ z, vecMulVec (u i (chOut SigmaMat i z))
        (g (chOut SigmaMat i z)) ∂(stdCGauss N)) j m = ∫ r, ∑ i, (N : ℝ)⁻¹ *
          (properComplexGaussianPDFReal (oneHotC N i) (SigmaMat.map Complex.ofReal) r *
            (u i r j * g r m)) := fun u hu_m hu_b j m ↦ by
    have happ : ∀ i, (∫ z, vecMulVec (u i (chOut SigmaMat i z)) (g (chOut SigmaMat i z))
        ∂(stdCGauss N)) j m =
        ∫ z, u i (chOut SigmaMat i z) j * g (chOut SigmaMat i z) m ∂(stdCGauss N) :=
      fun i ↦ (integrable_vecMulVec_of_bdd (fun j ↦ (hu_m i j).comp (hch i))
        (fun m ↦ (hg_c m).1.comp (hch i)) (fun z j ↦ hu_b i _ j) (fun z m ↦ (hg_c m).2 _)).2 j m
    have hvol : ∀ i, (∫ z, u i (chOut SigmaMat i z) j * g (chOut SigmaMat i z) m ∂(stdCGauss N)) =
        (∫ r, properComplexGaussianPDFReal (oneHotC N i) (SigmaMat.map Complex.ofReal) r *
          (u i r j * g r m)) ∧ Integrable (fun r ↦ properComplexGaussianPDFReal (oneHotC N i)
          (SigmaMat.map Complex.ofReal) r * (u i r j * g r m)) volume := fun i ↦
      integral_channel_real_eq_volume i hSigma ((hu_m i j).mul (hg_c m).1) (B := Bg) fun r ↦ by
        rw [Pi.mul_apply, abs_mul]; nlinarith [hu_b i r j, (hg_c m).2 r, abs_nonneg (g r m)]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ (happ i).trans (hvol i).1, Finset.mul_sum]
    simp_rw [← integral_const_mul]
    exact (integral_finset_sum_aux volume Finset.univ _ fun i _ ↦ (hvol i).2.const_mul _).1.symm
  ext j m; rw [hside (fun i _ ↦ oneHotCodeword N i) (fun _ _ ↦ measurable_const)
      (fun i _ j ↦ abs_oneHotCodeword_le_one i j) j m,
    hside (fun _ r ↦ mmseDenoiser r SigmaMat)
      (fun _ j ↦ ((continuous_apply j).comp (continuous_mmseDenoiser_of_posDef hSigma)).measurable)
      (fun _ r j ↦ abs_mmseDenoiser_le_one r hSigma j) j m]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc] using
      congr_fun (congr_fun (bayes_joint_density_factorization hN hSigma r (g r)) j) m)

/-- Fixed-point cross-moment matrix
$\mathbf{M}^\star = \mathbb{E}[\mathbf{x}^T\boldsymbol{\eta}(\mathbf{r}, \boldsymbol{\Sigma})]$. -/
def mmseCrossMomentMatrix (N : ℕ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec (oneHotCodeword N i)
    (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
    ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `mmseCrossMomentMatrix`. -/
theorem mmseCrossMomentMatrix_def (N : ℕ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    mmseCrossMomentMatrix N SigmaMat = (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec (oneHotCodeword N i)
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

/-- Decoupled MMSE error covariance matrix $\mathbf{E}^\star =
\mathbb{E}[(\mathbf{x} - \boldsymbol{\eta}(\mathbf{r}, \boldsymbol{\Sigma}))^T
(\mathbf{x} - \boldsymbol{\eta}(\mathbf{r}, \boldsymbol{\Sigma}))]$. -/
def mmseErrorMatrix (N : ℕ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec
    (oneHotCodeword N i -
      mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
    (oneHotCodeword N i -
      mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
    ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `mmseErrorMatrix`. -/
theorem mmseErrorMatrix_def (N : ℕ) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    mmseErrorMatrix N SigmaMat = (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec
      (oneHotCodeword N i -
        mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
      (oneHotCodeword N i -
        mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

private lemma norm_mmseDenoiser_le_one {N : ℕ} (r : Fin N → ℂ) {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : SigmaMat.PosDef) : ‖mmseDenoiser r SigmaMat‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    rw [Real.norm_eq_abs]; exact abs_mmseDenoiser_le_one r hSigma j

/-- `mmseCrossMomentMatrix` equals the second-moment Gram matrix of `mmseDenoiser`. -/
theorem mmseCrossMomentMatrix_eq_denoiser_gram {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    mmseCrossMomentMatrix N SigmaMat = (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ z, vecMulVec
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat)
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rw [mmseCrossMomentMatrix_def]
  exact bayes_posterior_orthogonality_vec hN hSigma (fun r ↦ mmseDenoiser r SigmaMat)
    (continuous_mmseDenoiser_of_posDef hSigma).measurable
    ⟨1, fun r ↦ norm_mmseDenoiser_le_one r hSigma⟩

/-- Symmetry of `mmseCrossMomentMatrix` when $0 < N$ and $\boldsymbol{\Sigma} \succ 0$. -/
theorem mmseCrossMomentMatrix_transpose {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    (mmseCrossMomentMatrix N SigmaMat)ᵀ = mmseCrossMomentMatrix N SigmaMat := by
  rw [mmseCrossMomentMatrix_eq_denoiser_gram hN hSigma]
  have happ : ∀ i j k, (∫ z, vecMulVec (ηOut SigmaMat i z) (ηOut SigmaMat i z) ∂(stdCGauss N)) j k =
      ∫ z, ηOut SigmaMat i z j * ηOut SigmaMat i z k ∂(stdCGauss N) := fun i ↦
    (integrable_vecMulVec_of_bdd (ηOut_meas hSigma i) (ηOut_meas hSigma i)
      (fun _ j ↦ abs_mmseDenoiser_le_one _ hSigma j)
      (fun _ k ↦ abs_mmseDenoiser_le_one _ hSigma k)).2
  ext j k; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [happ i k j, happ i j k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Positive semidefiniteness of `mmseErrorMatrix` for $\boldsymbol{\Sigma} \succ 0$. -/
theorem mmseErrorMatrix_posSemidef {N : ℕ} {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : SigmaMat.PosDef) : (mmseErrorMatrix N SigmaMat).PosSemidef := by
  rw [mmseErrorMatrix_def]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (by positivity)
  let err : (Fin N → ℂ) → Fin N → ℝ := fun z ↦ oneHotCodeword N i - ηOut SigmaMat i z
  have hm : ∀ j, Measurable fun z ↦ err z j := fun j ↦ measurable_const.sub (ηOut_meas hSigma i j)
  have hb : ∀ z j, |err z j| ≤ 2 := fun z j ↦ (abs_sub _ _).trans
    (by linarith [abs_oneHotCodeword_le_one i j,
      abs_mmseDenoiser_le_one (chOut SigmaMat i z) hSigma j])
  have happ := (integrable_vecMulVec_of_bdd (P := stdCGauss N) hm hm hb hb).2
  have hherm : (∫ z, vecMulVec (err z) (err z) ∂(stdCGauss N)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext j k
    rw [Matrix.transpose_apply, happ k j, happ j k]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have hint : ∀ j k, Integrable (fun z ↦ v j * v k * (err z j * err z k)) (stdCGauss N) := fun j k ↦
    (integrable_mul_of_bdd (hm j) (hm k) (fun z ↦ hb z j) (fun z ↦ hb z k)).const_mul _
  have hlhs : star v ⬝ᵥ (∫ z, vecMulVec (err z) (err z) ∂(stdCGauss N)) *ᵥ v =
      ∑ j, ∑ k, ∫ z, v j * v k * (err z j * err z k) ∂(stdCGauss N) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [happ j k, mul_comm (_ : ℝ) (v k), ← mul_assoc, ← integral_const_mul]
  rw [hlhs]
  simp_rw [fun j ↦ (integral_finset_sum_aux (stdCGauss N) Finset.univ _
    fun k _ ↦ hint j k).1.symm]
  rw [← (integral_finset_sum_aux (stdCGauss N) Finset.univ _ fun j _ ↦
    (integral_finset_sum_aux (stdCGauss N) Finset.univ _ fun k _ ↦ hint j k).2).1]
  refine integral_nonneg fun z ↦ ?_
  convert sq_nonneg (v ⬝ᵥ err z) using 1
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bayes error-covariance orthogonality identity
$\mathbf{E}^\star = N^{-1}\mathbf{I}_N - \mathbf{M}^\star$. -/
theorem mmseErrorMatrix_orthogonality_eq {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    mmseErrorMatrix N SigmaMat =
      (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - mmseCrossMomentMatrix N SigmaMat := by
  let hx_m : ∀ i j, Measurable (fun _ : Fin N → ℂ ↦ oneHotCodeword N i j) :=
    fun _ _ ↦ measurable_const
  let hx_b : ∀ i (_ : Fin N → ℂ) j, |oneHotCodeword N i j| ≤ 1 :=
    fun i _ j ↦ abs_oneHotCodeword_le_one i j
  let hη_b : ∀ i z j, |ηOut SigmaMat i z j| ≤ 1 := fun _ _ j ↦ abs_mmseDenoiser_le_one _ hSigma j
  have hint_xx : ∀ i, Integrable
    (fun _ : Fin N → ℂ ↦ vecMulVec (oneHotCodeword N i) (oneHotCodeword N i))
    (stdCGauss N) := fun _ ↦ integrable_const _
  have h_xη := fun i ↦
    integrable_vecMulVec_of_bdd (P := stdCGauss N) (hx_m i) (ηOut_meas hSigma i) (hx_b i) (hη_b i)
  have h_ηx := fun i ↦
    integrable_vecMulVec_of_bdd (P := stdCGauss N) (ηOut_meas hSigma i) (hx_m i) (hη_b i) (hx_b i)
  have h_ηη := fun i ↦ integrable_vecMulVec_of_bdd (P := stdCGauss N)
    (ηOut_meas hSigma i) (ηOut_meas hSigma i) (hη_b i) (hη_b i)
  have hsplit : mmseErrorMatrix N SigmaMat =
      ((N : ℝ)⁻¹ • ∑ i, vecMulVec (oneHotCodeword N i) (oneHotCodeword N i)) -
        mmseCrossMomentMatrix N SigmaMat -
        ((N : ℝ)⁻¹ • ∑ i, ∫ z, vecMulVec (ηOut SigmaMat i z) (oneHotCodeword N i) ∂(stdCGauss N)) +
        ((N : ℝ)⁻¹ • ∑ i,
          ∫ z, vecMulVec (ηOut SigmaMat i z) (ηOut SigmaMat i z) ∂(stdCGauss N)) := by
    rw [mmseErrorMatrix_def, mmseCrossMomentMatrix_def]
    change (N : ℝ)⁻¹ • (∑ i, ∫ z, vecMulVec (oneHotCodeword N i - ηOut SigmaMat i z)
      (oneHotCodeword N i - ηOut SigmaMat i z) ∂(stdCGauss N)) = _
    have hint : ∀ i, (∫ z, vecMulVec (oneHotCodeword N i - ηOut SigmaMat i z)
        (oneHotCodeword N i - ηOut SigmaMat i z) ∂(stdCGauss N)) =
        vecMulVec (oneHotCodeword N i) (oneHotCodeword N i) -
          (∫ z, vecMulVec (oneHotCodeword N i) (ηOut SigmaMat i z) ∂(stdCGauss N)) -
          (∫ z, vecMulVec (ηOut SigmaMat i z) (oneHotCodeword N i) ∂(stdCGauss N)) +
          (∫ z, vecMulVec (ηOut SigmaMat i z) (ηOut SigmaMat i z) ∂(stdCGauss N)) := fun i ↦ by
      simp_rw [show ∀ z, vecMulVec (oneHotCodeword N i - ηOut SigmaMat i z)
        (oneHotCodeword N i - ηOut SigmaMat i z) =
          vecMulVec (oneHotCodeword N i) (oneHotCodeword N i) -
            vecMulVec (oneHotCodeword N i) (ηOut SigmaMat i z) -
            vecMulVec (ηOut SigmaMat i z) (oneHotCodeword N i) +
            vecMulVec (ηOut SigmaMat i z) (ηOut SigmaMat i z) from fun _ ↦ by
              ext j k
              simp only [vecMulVec_apply, Pi.sub_apply, Matrix.add_apply, Matrix.sub_apply]; ring]
      have h12 : Integrable (fun z ↦ vecMulVec (oneHotCodeword N i) (oneHotCodeword N i) -
          vecMulVec (oneHotCodeword N i) (ηOut SigmaMat i z)) (stdCGauss N) :=
        (hint_xx i).sub (h_xη i).1
      have h123 : Integrable (fun z ↦ vecMulVec (oneHotCodeword N i) (oneHotCodeword N i) -
          vecMulVec (oneHotCodeword N i) (ηOut SigmaMat i z) -
          vecMulVec (ηOut SigmaMat i z) (oneHotCodeword N i)) (stdCGauss N) := h12.sub (h_ηx i).1
      rw [integral_add h123 (h_ηη i).1, integral_sub h12 (h_ηx i).1,
        integral_sub (hint_xx i) (h_xη i).1, integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ hint i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  have htr : ((N : ℝ)⁻¹ •
      ∑ i, ∫ z, vecMulVec (ηOut SigmaMat i z) (oneHotCodeword N i) ∂(stdCGauss N)) =
      (mmseCrossMomentMatrix N SigmaMat)ᵀ := by
    rw [mmseCrossMomentMatrix_def]; ext j k
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(h_ηx i).2 j k, (h_xη i).2 k j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hsplit, secondMoment_oneHotCodeword, htr, mmseCrossMomentMatrix_transpose hN hSigma,
    ← mmseCrossMomentMatrix_eq_denoiser_gram hN hSigma]; abel

private lemma trace_sum_integral_vecMulVec {N : ℕ} {u v : Fin N → (Fin N → ℂ) → Fin N → ℝ}
    (hu_m : ∀ i k, Measurable fun z ↦ u i z k) (hv_m : ∀ i k, Measurable fun z ↦ v i z k)
    {Bu Bv : ℝ} (hu_b : ∀ i z k, |u i z k| ≤ Bu) (hv_b : ∀ i z k, |v i z k| ≤ Bv) :
    ((N : ℝ)⁻¹ • ∑ i, ∫ z, vecMulVec (u i z) (v i z) ∂(stdCGauss N)).trace =
      (N : ℝ)⁻¹ * ∑ i, ∫ z, (∑ k, u i z k * v i z k) ∂(stdCGauss N) ∧
    ∀ i, Integrable (fun z ↦ ∑ k, u i z k * v i z k) (stdCGauss N) := by
  have hsum : ∀ i, (∫ z, ∑ k, u i z k * v i z k ∂(stdCGauss N) =
      ∑ k, ∫ z, u i z k * v i z k ∂(stdCGauss N)) ∧
      Integrable (fun z ↦ ∑ k, u i z k * v i z k) (stdCGauss N) := fun i ↦
    integral_finset_sum_aux (stdCGauss N) Finset.univ (fun k z ↦ u i z k * v i z k) fun k _ ↦
      integrable_mul_of_bdd (hu_m i k) (hv_m i k) (fun z ↦ hu_b i z k) (fun z ↦ hv_b i z k)
  refine ⟨?_, fun i ↦ (hsum i).2⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun k _ ↦
    (integrable_vecMulVec_of_bdd (hu_m i) (hv_m i) (hu_b i) (hv_b i)).2 k k).trans (hsum i).1.symm

/-- Minimum mean-square error optimality of `mmseDenoiser` over bounded measurable estimators. -/
theorem mmseDenoiser_minimizes_mse {N : ℕ} (hN : 0 < N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef)
    (g : (Fin N → ℂ) → (Fin N → ℝ)) (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ r, ‖g r‖ ≤ B) :
    let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
    let mseG := (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, (∑ k : Fin N,
      (oneHotCodeword N i k -
        g (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) k) ^ 2) ∂μ
    let diffSq := (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, (∑ k : Fin N,
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) SigmaMat k -
        g (decoupledGaussianChannel (oneHotCodeword N i) SigmaMat z) k) ^ 2) ∂μ
    mseG = (mmseErrorMatrix N SigmaMat).trace + diffSq ∧
      (mmseErrorMatrix N SigmaMat).trace ≤ mseG := by
  intro μ mseG diffSq; obtain ⟨B, hB⟩ := hg_bdd
  let h : (Fin N → ℂ) → (Fin N → ℝ) := fun r ↦ mmseDenoiser r SigmaMat - g r
  have hh_meas : Measurable h := (continuous_mmseDenoiser_of_posDef hSigma).measurable.sub hg_meas
  let Bh : ℝ := 1 + max B 0
  have hBh : ∀ r, ‖h r‖ ≤ Bh := fun r ↦ (norm_sub_le _ _).trans
    (add_le_add (norm_mmseDenoiser_le_one r hSigma) ((hB r).trans (le_max_left _ _)))
  have hBh_c : ∀ r k, |h r k| ≤ Bh := fun r k ↦ by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (h r) k).trans (hBh r)
  let err : Fin N → (Fin N → ℂ) → Fin N → ℝ := fun i z ↦ oneHotCodeword N i - ηOut SigmaMat i z
  have herr_m : ∀ i k, Measurable fun z ↦ err i z k :=
    fun i k ↦ measurable_const.sub (ηOut_meas hSigma i k)
  have herr_b : ∀ i z k, |err i z k| ≤ 2 := fun i z k ↦ (abs_sub _ _).trans
    (by linarith [abs_oneHotCodeword_le_one i k,
      abs_mmseDenoiser_le_one (chOut SigmaMat i z) hSigma k])
  have hh_m : ∀ i k, Measurable fun z ↦ h (chOut SigmaMat i z) k := fun i k ↦
    ((measurable_pi_apply k).comp hh_meas).comp (continuous_decoupledGaussianChannel _ _).measurable
  have hL := trace_sum_integral_vecMulVec (u := fun i _ ↦ oneHotCodeword N i)
    (v := fun i z ↦ h (chOut SigmaMat i z)) (fun _ _ ↦ measurable_const) hh_m
    (fun i _ k ↦ abs_oneHotCodeword_le_one i k) (fun i z k ↦ hBh_c _ k)
  have hR := trace_sum_integral_vecMulVec (u := ηOut SigmaMat)
    (v := fun i z ↦ h (chOut SigmaMat i z)) (ηOut_meas hSigma) hh_m
    (fun _ _ k ↦ abs_mmseDenoiser_le_one _ hSigma k) (fun _ _ k ↦ hBh_c _ k)
  have hE := trace_sum_integral_vecMulVec herr_m herr_m herr_b herr_b
  have hH := trace_sum_integral_vecMulVec (u := fun i z ↦ h (chOut SigmaMat i z))
    (v := fun i z ↦ h (chOut SigmaMat i z)) hh_m hh_m
    (fun _ _ k ↦ hBh_c _ k) (fun _ _ k ↦ hBh_c _ k)
  have horth :=
    congrArg Matrix.trace (bayes_posterior_orthogonality_vec hN hSigma h hh_meas ⟨Bh, hBh⟩)
  have hpt_sub : ∀ i z, (∑ k, err i z k * h (chOut SigmaMat i z) k) =
      (∑ k, oneHotCodeword N i k * h (chOut SigmaMat i z) k) -
        ∑ k, ηOut SigmaMat i z k * h (chOut SigmaMat i z) k := fun _ _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [err]; ring
  have hcross : (N : ℝ)⁻¹ * ∑ i, ∫ z, (∑ k, err i z k * h (chOut SigmaMat i z) k) ∂μ = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by simp_rw [hpt_sub i]; exact integral_sub (hL.2 i) (hR.2 i),
      Finset.sum_sub_distrib, mul_sub]
    change ((N : ℝ)⁻¹ * ∑ i,
        ∫ z, (∑ k, oneHotCodeword N i k * h (chOut SigmaMat i z) k) ∂(stdCGauss N)) -
      ((N : ℝ)⁻¹ * ∑ i,
        ∫ z, (∑ k, ηOut SigmaMat i z k * h (chOut SigmaMat i z) k) ∂(stdCGauss N)) = 0
    rw [← hL.1, ← hR.1]; exact sub_eq_zero.mpr horth
  have hpyth : mseG = (mmseErrorMatrix N SigmaMat).trace + diffSq := by
    rw [mmseErrorMatrix_def,
      show ((N : ℝ)⁻¹ • ∑ i, ∫ z, vecMulVec (err i z) (err i z) ∂(stdCGauss N)).trace =
        (N : ℝ)⁻¹ * ∑ i, ∫ z, (∑ k, (err i z k) ^ 2) ∂μ by simpa only [sq] using hE.1]
    have hp : ∀ i z, (∑ k, (oneHotCodeword N i k - g (chOut SigmaMat i z) k) ^ 2) =
        (∑ k, err i z k * err i z k) + 2 * (∑ k, err i z k * h (chOut SigmaMat i z) k) +
          (∑ k, h (chOut SigmaMat i z) k * h (chOut SigmaMat i z) k) := fun _ _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [err, h]; ring
    have hint_p : ∀ i, Integrable (fun z ↦ ∑ k, err i z k * h (chOut SigmaMat i z) k) μ := fun i ↦
      ((hL.2 i).sub (hR.2 i)).congr (Filter.Eventually.of_forall fun z ↦ (hpt_sub i z).symm)
    change (N : ℝ)⁻¹ * ∑ i, ∫ z, (∑ k, (oneHotCodeword N i k - g (chOut SigmaMat i z) k) ^ 2) ∂μ =
      (N : ℝ)⁻¹ * ∑ i, (∫ z, (∑ k, (err i z k) ^ 2) ∂μ) +
        (N : ℝ)⁻¹ * ∑ i, ∫ z, (∑ k, (h (chOut SigmaMat i z) k) ^ 2) ∂μ
    simp_rw [hp, sq]
    have hsum_i : ∀ i, (∫ z, ((∑ k, err i z k * err i z k) +
        2 * (∑ k, err i z k * h (chOut SigmaMat i z) k) +
        (∑ k, h (chOut SigmaMat i z) k * h (chOut SigmaMat i z) k)) ∂μ) =
        (∫ z, (∑ k, err i z k * err i z k) ∂μ) +
          2 * (∫ z, (∑ k, err i z k * h (chOut SigmaMat i z) k) ∂μ) +
          (∫ z, (∑ k, h (chOut SigmaMat i z) k * h (chOut SigmaMat i z) k) ∂μ) := fun i ↦ by
      have h12 : Integrable (fun z ↦ (∑ k, err i z k * err i z k) +
          2 * (∑ k, err i z k * h (chOut SigmaMat i z) k)) μ :=
        (hE.2 i).add ((hint_p i).const_mul 2)
      rw [integral_add h12 (hH.2 i), integral_add (hE.2 i) ((hint_p i).const_mul 2),
        integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hsum_i i]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [hcross]
  have hnn : 0 ≤ diffSq := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨hpyth, by linarith⟩

end BayesOrthogonalityAndMmseOptimality

section MapErrorAndProposition2

/-- Conditional posterior denoiser coordinate $\eta_{i|j}(\mathbf{r}, \boldsymbol{\Sigma})$. -/
def mmseDenoiserGiven (N : ℕ) (i j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℂ) : ℝ :=
  mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat i

/-- Definitional unfolding of `mmseDenoiserGiven`. -/
theorem mmseDenoiserGiven_def (N : ℕ) (i j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    mmseDenoiserGiven N i j SigmaMat = fun z ↦
      mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat i := by rfl

/-- Evaluation of `mmseDenoiserGiven`. -/
@[simp, grind =] theorem mmseDenoiserGiven_apply (N : ℕ) (i j : Fin N)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) : mmseDenoiserGiven N i j SigmaMat z =
      mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat i := by rfl

/-- Strict single-subblock MAP error event given true codeword index $j$. -/
def subblockMapStrictErrorSet (N : ℕ) (j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N → ℂ) :=
  {z | ∃ i : Fin N, i ≠ j ∧ mmseDenoiserGiven N i j SigmaMat z > mmseDenoiserGiven N j j SigmaMat z}

/-- Definitional unfolding of `subblockMapStrictErrorSet`. -/
theorem subblockMapStrictErrorSet_def (N : ℕ) (j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    subblockMapStrictErrorSet N j SigmaMat = {z | ∃ i : Fin N, i ≠ j ∧
      mmseDenoiserGiven N i j SigmaMat z > mmseDenoiserGiven N j j SigmaMat z} := by rfl

/-- Membership characterization for `subblockMapStrictErrorSet`. -/
@[simp, grind =] theorem mem_subblockMapStrictErrorSet {N : ℕ} {j : Fin N}
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℂ} :
    z ∈ subblockMapStrictErrorSet N j SigmaMat ↔ ∃ i : Fin N, i ≠ j ∧
      mmseDenoiserGiven N i j SigmaMat z > mmseDenoiserGiven N j j SigmaMat z := Iff.rfl

/-- Single-subblock MAP hard-thresholding error event given true codeword index $j$. -/
def subblockHardThresholdErrorSet (N : ℕ) (j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N → ℂ) :=
  {z | hardThresholdMap (Matrix.of fun (_ : Fin 1) k ↦
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat k : ℂ))
    (fun _ ↦ 1) ≠ oneHotMatrix 1 N (fun _ ↦ j) (fun _ ↦ 1)}

/-- Definitional unfolding of `subblockHardThresholdErrorSet`. -/
theorem subblockHardThresholdErrorSet_def (N : ℕ) (j : Fin N)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    subblockHardThresholdErrorSet N j SigmaMat =
      {z | hardThresholdMap (Matrix.of fun (_ : Fin 1) k ↦
        (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat k : ℂ))
          (fun _ ↦ 1) ≠ oneHotMatrix 1 N (fun _ ↦ j) (fun _ ↦ 1)} := by rfl

/-- Membership characterization for `subblockHardThresholdErrorSet`. -/
@[simp, grind =] theorem mem_subblockHardThresholdErrorSet {N : ℕ} {j : Fin N}
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℂ} :
    z ∈ subblockHardThresholdErrorSet N j SigmaMat ↔ hardThresholdMap (Matrix.of fun (_ : Fin 1) k ↦
      (mmseDenoiser (decoupledGaussianChannel (oneHotCodeword N j) SigmaMat z) SigmaMat k : ℂ))
        (fun _ ↦ 1) ≠ oneHotMatrix 1 N (fun _ ↦ j) (fun _ ↦ 1) := Iff.rfl

private def subblockMapWeakErrorSet (N : ℕ) (j : Fin N) (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N → ℂ) :=
  {z | ∃ i : Fin N, i ≠ j ∧ mmseDenoiserGiven N j j SigmaMat z ≤ mmseDenoiserGiven N i j SigmaMat z}
private lemma continuous_mmseDenoiserGiven {N : ℕ} (i j : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    Continuous (mmseDenoiserGiven N i j SigmaMat) := by
  rw [mmseDenoiserGiven_def]
  exact ((continuous_apply i).comp (continuous_mmseDenoiser_of_posDef hSigma)).comp
    (continuous_decoupledGaussianChannel _ _)
private lemma isOpen_subblockMapStrictErrorSet {N : ℕ} (j : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    IsOpen (subblockMapStrictErrorSet N j SigmaMat) := by
  rw [show subblockMapStrictErrorSet N j SigmaMat = ⋃ i ∈ Finset.univ.erase j,
      {z | mmseDenoiserGiven N j j SigmaMat z < mmseDenoiserGiven N i j SigmaMat z} from
    Set.ext fun _ ↦ ⟨fun ⟨i, h1, h2⟩ ↦
        Set.mem_biUnion (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩) h2,
      fun h ↦ let ⟨i, hi, h2⟩ := Set.mem_iUnion₂.mp h; ⟨i, (Finset.mem_erase.mp hi).1, h2⟩⟩]
  exact isOpen_biUnion fun i _ ↦ isOpen_lt (continuous_mmseDenoiserGiven j j hSigma)
    (continuous_mmseDenoiserGiven i j hSigma)
private lemma isClosed_subblockMapWeakErrorSet {N : ℕ} (j : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    IsClosed (subblockMapWeakErrorSet N j SigmaMat) := by
  rw [show subblockMapWeakErrorSet N j SigmaMat = ⋃ i ∈ Finset.univ.erase j,
      {z | mmseDenoiserGiven N j j SigmaMat z ≤ mmseDenoiserGiven N i j SigmaMat z} from
    Set.ext fun _ ↦ ⟨fun ⟨i, h1, h2⟩ ↦
        Set.mem_biUnion (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩) h2,
      fun h ↦ let ⟨i, hi, h2⟩ := Set.mem_iUnion₂.mp h; ⟨i, (Finset.mem_erase.mp hi).1, h2⟩⟩]
  exact (Finset.univ.erase j).finite_toSet.isClosed_biUnion fun i _ ↦
    isClosed_le (continuous_mmseDenoiserGiven j j hSigma) (continuous_mmseDenoiserGiven i j hSigma)
private lemma re_decoupledGaussianChannel {N : ℕ} (x : Fin N → ℝ)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) :
    Complex.re ∘ decoupledGaussianChannel x SigmaMat z =
      x + CFC.sqrt SigmaMat *ᵥ (Complex.re ∘ z) := by
  ext m; simp [decoupledGaussianChannel_apply, Matrix.mulVec, dotProduct]
private lemma mmseDenoiser_eq_iff_exponent {N : ℕ} (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (i j : Fin N) :
    mmseDenoiser r SigmaMat i = mmseDenoiser r SigmaMat j ↔
      2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) i - SigmaMat⁻¹ i i =
        2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j - SigmaMat⁻¹ j j := by
  rw [mmseDenoiser_eq_softmax r hSigma i, mmseDenoiser_eq_softmax r hSigma j,
    div_left_inj₀ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne',
    Real.exp_injective.eq_iff]
private lemma mmseDenoiser_lt_iff_exponent {N : ℕ} (r : Fin N → ℂ)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) (i j : Fin N) :
    mmseDenoiser r SigmaMat j < mmseDenoiser r SigmaMat i ↔
      2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) j - SigmaMat⁻¹ j j <
        2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ r)) i - SigmaMat⁻¹ i i := by
  rw [mmseDenoiser_eq_softmax r hSigma i, mmseDenoiser_eq_softmax r hSigma j,
    div_lt_div_iff_of_pos_right (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩),
    Real.exp_lt_exp]

/-- Posterior ties $\eta_{i|k}(\mathbf{r}, \boldsymbol{\Sigma}) =
\eta_{j|k}(\mathbf{r}, \boldsymbol{\Sigma})$ for $i \neq j$ and $\boldsymbol{\Sigma} \succ 0$ have
measure zero under $\mathcal{N}_{\mathbb{C}}(0, \mathbf{I}_N)$. -/
theorem measure_mmseDenoiser_tie_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) (k : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
      {z | mmseDenoiserGiven N i k SigmaMat z = mmseDenoiserGiven N j k SigmaMat z} = 0 := by
  let eDiff : Fin N → ℝ := oneHotCodeword N i - oneHotCodeword N j
  have heDiff : eDiff ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 i; simp [eDiff, oneHotCodeword_apply, hij] at h
  let M : Matrix (Fin N) (Fin N) ℝ := SigmaMat⁻¹ * CFC.sqrt SigmaMat
  let v : Fin N → ℝ := Mᵀ *ᵥ eDiff
  have hv_ne : v ≠ 0 := fun hv0 ↦ heDiff <| by
    have hnn : 0 ≤ SigmaMat := Matrix.nonneg_iff_posSemidef.mpr hSigma.posSemidef
    have hMS : M * CFC.sqrt SigmaMat = 1 := by
      dsimp [M]; rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self SigmaMat,
        Matrix.nonsing_inv_mul SigmaMat (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')]
    calc eDiff = (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ eDiff := by simp
      _ = (M * CFC.sqrt SigmaMat)ᵀ *ᵥ eDiff := by rw [hMS]
      _ = (CFC.sqrt SigmaMat)ᵀ *ᵥ v := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv_ne
  have hv_pos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun m _ ↦ mul_self_nonneg (v m))
    ⟨m₀, Finset.mem_univ m₀, mul_self_pos.mpr hm₀⟩
  let q : Fin N → ℂ := fun m ↦ (v m : ℂ)
  let φ : (Fin N → ℂ) → ℝ := fun z ↦ (star q ⬝ᵥ z).re
  let c : ℝ := ((SigmaMat⁻¹ i i - SigmaMat⁻¹ j j) -
    2 * ((SigmaMat⁻¹ *ᵥ oneHotCodeword N k) i - (SigmaMat⁻¹ *ᵥ oneHotCodeword N k) j)) / 2
  have hset : {z | mmseDenoiserGiven N i k SigmaMat z = mmseDenoiserGiven N j k SigmaMat z} =
      φ ⁻¹' {c} := by
    ext z; change mmseDenoiserGiven N i k SigmaMat z = mmseDenoiserGiven N j k SigmaMat z ↔ φ z = c
    rw [mmseDenoiserGiven_apply, mmseDenoiserGiven_apply, mmseDenoiser_eq_iff_exponent _ hSigma,
      re_decoupledGaussianChannel, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply,
      show φ z = v ⬝ᵥ (Complex.re ∘ z) by simp [φ, q, dotProduct]]
    have hlin : (SigmaMat⁻¹ *ᵥ (CFC.sqrt SigmaMat *ᵥ (Complex.re ∘ z))) i -
        (SigmaMat⁻¹ *ᵥ (CFC.sqrt SigmaMat *ᵥ (Complex.re ∘ z))) j = v ⬝ᵥ (Complex.re ∘ z) := by
      rw [Matrix.mulVec_mulVec]; change (M *ᵥ (Complex.re ∘ z)) i - (M *ᵥ (Complex.re ∘ z)) j = _
      have he : eDiff ⬝ᵥ (M *ᵥ (Complex.re ∘ z)) =
          (M *ᵥ (Complex.re ∘ z)) i - (M *ᵥ (Complex.re ∘ z)) j := by
        dsimp only [eDiff]; rw [sub_dotProduct]; simp [dotProduct, oneHotCodeword_apply]
      rw [← he, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    constructor <;> intro h <;> (dsimp [c] at *; linarith)
  rw [hset, ← Measure.map_apply (by dsimp [φ, dotProduct]; fun_prop) (measurableSet_singleton c),
    map_re_dotProduct_properComplexGaussianMeasure 0 q Matrix.PosDef.one.posSemidef]
  have hvar_ne : ((star q ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ q).re / 2).toNNReal ≠ 0 := by
    rw [show (star q ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ q).re / 2 = (v ⬝ᵥ v) / 2 by
      congr 1; simp [q, dotProduct, Complex.mul_re]]
    exact (Real.toNNReal_pos.mpr (half_pos hv_pos)).ne'
  let _ := nullSingletonClass_gaussianReal (μ := (star q ⬝ᵥ (0 : Fin N → ℂ)).re) hvar_ne
  exact measure_singleton c

private lemma subblockMap_inclusions {N : ℕ} (hN : 0 < N) (j : Fin N)
    (SigmaMat : Matrix (Fin N) (Fin N) ℝ) :
    subblockMapStrictErrorSet N j SigmaMat ⊆ subblockHardThresholdErrorSet N j SigmaMat ∧
      subblockHardThresholdErrorSet N j SigmaMat ⊆ subblockMapWeakErrorSet N j SigmaMat := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨i, _, hgt⟩ := mem_subblockMapStrictErrorSet.mp hz
    let xHat : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ k ↦ (ηOut SigmaMat j z k : ℂ)
    obtain ⟨wHat, hwHat, hmax⟩ := hardThresholdMap_eq_oneHotMatrix hN xHat (fun _ ↦ 1)
    rw [mem_subblockHardThresholdErrorSet]; change hardThresholdMap xHat (fun _ ↦ 1) ≠ _
    rw [hwHat]; intro heq; have hent := congr_fun (congr_fun heq 0) (wHat 0)
    simp only [oneHotMatrix_apply, ↓reduceIte] at hent
    have hw : wHat 0 = j := by by_contra hne; simp [hne] at hent
    have hle := hmax 0 i; simp only [xHat, Matrix.of_apply, Complex.ofReal_re, hw] at hle
    exact not_lt_of_ge hle hgt
  · let xHat : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ k ↦ (ηOut SigmaMat j z k : ℂ)
    obtain ⟨wHat, hwHat, hmax⟩ := hardThresholdMap_eq_oneHotMatrix hN xHat (fun _ ↦ 1)
    exact ⟨wHat 0, fun hw ↦ hz (by
        change hardThresholdMap xHat (fun _ ↦ 1) = _; rw [hwHat]; congr 1; ext r
        rw [Subsingleton.elim r 0, hw]),
      by simpa only [xHat, Matrix.of_apply, Complex.ofReal_re,
        mmseDenoiserGiven_apply] using hmax 0 j⟩
private lemma measure_subblockMapWeak_eq_strict {N : ℕ} (j : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    stdCGauss N (subblockMapWeakErrorSet N j SigmaMat) =
      stdCGauss N (subblockMapStrictErrorSet N j SigmaMat) := by
  refine le_antisymm ?_ (measure_mono fun _ ⟨i, hij, hgt⟩ ↦ ⟨i, hij, hgt.le⟩)
  let T : Set (Fin N → ℂ) := ⋃ i ∈ Finset.univ.erase j,
    {z | mmseDenoiserGiven N i j SigmaMat z = mmseDenoiserGiven N j j SigmaMat z}
  have hsub : subblockMapWeakErrorSet N j SigmaMat ⊆ subblockMapStrictErrorSet N j SigmaMat ∪ T :=
    fun _ ⟨i, hij, hle⟩ ↦ (lt_or_eq_of_le hle).imp (⟨i, hij, ·⟩) fun heq ↦
      Set.mem_biUnion (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) heq.symm
  have hnull : stdCGauss N T = 0 :=
    (measure_biUnion_null_iff (Finset.univ.erase j).countable_toSet).mpr
      fun i hi ↦ measure_mmseDenoiser_tie_eq_zero (Finset.mem_erase.mp hi).1 j hSigma
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))

/-- Because posterior ties have measure zero, the single-subblock `hardThresholdMap` error
probability equals the strict MAP error probability and its Gaussian indicator integral. -/
theorem probReal_subblockHardThresholdError_eq_strict {N : ℕ} (hN : 0 < N) (j : Fin N)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ} (hSigma : SigmaMat.PosDef) :
    let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
    μ.real (subblockHardThresholdErrorSet N j SigmaMat) =
      μ.real (subblockMapStrictErrorSet N j SigmaMat) ∧
    μ.real (subblockHardThresholdErrorSet N j SigmaMat) =
      ∫ z, (subblockMapStrictErrorSet N j SigmaMat).indicator (fun _ ↦ (1 : ℝ)) z ∂μ := by
  intro μ; rcases subblockMap_inclusions hN j SigmaMat with ⟨h1, h2⟩
  have hr : μ.real (subblockHardThresholdErrorSet N j SigmaMat) =
      μ.real (subblockMapStrictErrorSet N j SigmaMat) := congrArg ENNReal.toReal <|
    le_antisymm ((measure_mono h2).trans (measure_subblockMapWeak_eq_strict j hSigma).le)
      (measure_mono h1)
  exact ⟨hr, hr.trans
    (integral_indicator_one (isOpen_subblockMapStrictErrorSet j hSigma).measurableSet).symm⟩

private lemma quad_smul_one_add_smul_allOnes {N : ℕ} (u w : ℝ) (x : Fin N → ℝ) :
    star x ⬝ᵥ (u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ) *ᵥ x =
      u * (∑ k : Fin N, x k ^ 2) + w * (∑ k : Fin N, x k) ^ 2 := by
  let s : ℝ := ∑ k : Fin N, x k
  have ha : ∀ k : Fin N, x k * ∑ m, ((u * if k = m then 1 else 0) + w * 1) * x m =
      u * x k ^ 2 + (w * s) * x k := fun k ↦ by
    simp only [mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; dsimp [s]; ring
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ ha k, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  dsimp [s]; ring

/-- Positive-definiteness criterion for $u\mathbf{I}_N + w\boldsymbol{\amalg}_N$. -/
theorem posDef_smul_one_add_smul_allOnes {N : ℕ} (hN : 0 < N) {u w : ℝ}
    (hu : 0 < u) (huw : 0 < u + (N : ℝ) * w) :
    (u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ).PosDef := by
  have hherm : (u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s : ℝ := ∑ k : Fin N, x k
  have h2 : ∑ k : Fin N, (x k - s / N) ^ 2 = (∑ k : Fin N, x k ^ 2) - s ^ 2 / N := by
    simp_rw [show ∀ k, (x k - s / N) ^ 2 = x k ^ 2 - (2 * s / N) * x k + (s / N) ^ 2
        from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ k, x k ^ 2) - (2 * s / N) * s + (N : ℝ) * (s / N) ^ 2 = _; field_simp; ring
  have hquad : star x ⬝ᵥ (u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ) *ᵥ x =
      u * (∑ k, (x k - s / N) ^ 2) + (u + (N : ℝ) * w) * (s ^ 2 / N) := by
    rw [quad_smul_one_add_smul_allOnes]; change u * (∑ k, x k ^ 2) + w * s ^ 2 = _
    rw [h2]; field_simp; ring
  rw [hquad]; by_cases hs : s = 0
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
    rw [show (u + (N : ℝ) * w) * (s ^ 2 / N) = 0 by simp [hs], add_zero]
    exact mul_pos hu (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, by simp [hs, sq_pos_of_ne_zero hk₀]⟩)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_pos huw (div_pos (sq_pos_of_ne_zero hs) hNp))

private lemma replicaSymm_sqrt_and_inv {N : ℕ} (hN : 0 < N) {u w : ℝ} (hu : 0 < u)
    {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma_eq : SigmaMat = u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ)
    (hSigma : SigmaMat.PosDef) :
    let P : Matrix (Fin N) (Fin N) ℝ := (N : ℝ)⁻¹ • allOnesMatrix N ℝ
    let Q : Matrix (Fin N) (Fin N) ℝ := 1 - P
    0 < u + (N : ℝ) * w ∧ CFC.sqrt SigmaMat = Real.sqrt u • Q + Real.sqrt (u + (N : ℝ) * w) • P ∧
      SigmaMat⁻¹ = u⁻¹ • Q + (u + (N : ℝ) * w)⁻¹ • P ∧
      SigmaMat⁻¹ * CFC.sqrt SigmaMat =
        (Real.sqrt u)⁻¹ • Q + (Real.sqrt (u + (N : ℝ) * w))⁻¹ • P := by
  intro P Q
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have huw : 0 < u + (N : ℝ) * w := by
    have hpos := hSigma.dotProduct_mulVec_pos (x := fun _ ↦ 1)
      (fun h0 ↦ by simpa using congr_fun h0 ⟨0, hN⟩)
    rw [hSigma_eq, quad_smul_one_add_smul_allOnes] at hpos
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hpos
    rw [show u * (N : ℝ) + w * (N : ℝ) ^ 2 = (N : ℝ) * (u + (N : ℝ) * w) by ring] at hpos
    exact (mul_pos_iff_of_pos_left hNp).mp hpos
  have hPP : P * P = P := by
    dsimp [P]; rw [smul_mul_smul_comm, allOnesMatrix_mul_allOnesMatrix, smul_smul, mul_assoc,
      inv_mul_cancel₀ hNp.ne', mul_one]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPP]
  have hmul : ∀ a₁ a₂ b₁ b₂ : ℝ,
      (a₁ • Q + a₂ • P) * (b₁ • Q + b₂ • P) = (a₁ * b₁) • Q + (a₂ * b₂) • P :=
    fun _ _ _ _ ↦ by rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, hQQ, hQP, hPQ, hPP, smul_zero,
      smul_zero, add_zero, zero_add]
  have hSig : SigmaMat = u • Q + (u + (N : ℝ) * w) • P := by
    ext a b; simp only [hSigma_eq, Q, P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul]; field_simp; ring
  let S := Real.sqrt u • Q + Real.sqrt (u + (N : ℝ) * w) • P
  have hS_pd : S.PosDef := by
    rw [show S = Real.sqrt u • 1 + ((Real.sqrt (u + (N : ℝ) * w) - Real.sqrt u) * (N : ℝ)⁻¹) •
      allOnesMatrix N ℝ by ext a b; by_cases hab : a = b <;> simp [S, Q, P, hab] <;> ring]
    refine posDef_smul_one_add_smul_allOnes hN (Real.sqrt_pos.mpr hu) ?_
    rw [show Real.sqrt u + (N : ℝ) * ((Real.sqrt (u + (N : ℝ) * w) - Real.sqrt u) * (N : ℝ)⁻¹) =
      Real.sqrt (u + (N : ℝ) * w) by field_simp; ring]; exact Real.sqrt_pos.mpr huw
  have hsqrt : CFC.sqrt SigmaMat = S := (CFC.sqrt_eq_iff SigmaMat S
    (Matrix.nonneg_iff_posSemidef.mpr hSigma.posSemidef)
    (Matrix.nonneg_iff_posSemidef.mpr hS_pd.posSemidef)).mpr <| by
      dsimp [S]; rw [hmul, Real.mul_self_sqrt hu.le, Real.mul_self_sqrt huw.le, ← hSig]
  let T := u⁻¹ • Q + (u + (N : ℝ) * w)⁻¹ • P
  have hInv : SigmaMat⁻¹ = T := Matrix.inv_eq_left_inv <| by
    rw [hSig]; dsimp [T]
    rw [hmul, inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ huw.ne', one_smul, one_smul]; simp [Q]
  have hinv_sqrt : ∀ {c : ℝ} (hc : 0 < c), c⁻¹ * Real.sqrt c = (Real.sqrt c)⁻¹ := fun {c} hc ↦ by
    have hs := Real.sqrt_pos.mpr hc
    apply mul_left_cancel₀ hs.ne'
    rw [mul_inv_cancel₀ hs.ne', ← mul_assoc, mul_comm (Real.sqrt c), mul_assoc,
      Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  exact ⟨huw, hsqrt, hInv, by
    rw [hInv, hsqrt]; dsimp [T, S]; rw [hmul, hinv_sqrt hu, hinv_sqrt huw]⟩

/-- Under a replica-symmetric covariance
$\boldsymbol{\Sigma} = u\mathbf{I}_N + w\boldsymbol{\amalg}_N \succ 0$, the single-subblock MAP
error probability is independent of the true codeword index $j$. -/
theorem mmseDenoiserGiven_errorProb_perm_eq {N : ℕ} {u w : ℝ} {SigmaMat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma_eq : SigmaMat = u • (1 : Matrix (Fin N) (Fin N) ℝ) + w • allOnesMatrix N ℝ)
    (hSigma : SigmaMat.PosDef) (j j₀ : Fin N) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
        (subblockMapStrictErrorSet N j SigmaMat) =
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
        (subblockMapStrictErrorSet N j₀ SigmaMat) ∧
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)).real
        (subblockMapStrictErrorSet N j SigmaMat) =
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)).real
        (subblockMapStrictErrorSet N j₀ SigmaMat) := by
  by_cases hjj : j = j₀
  · subst hjj; exact ⟨rfl, rfl⟩
  · let d : Fin N → ℝ := oneHotCodeword N j - oneHotCodeword N j₀
    have hpos_d := hSigma.dotProduct_mulVec_pos (x := d) (fun h0 ↦ by
      have h := congr_fun h0 j; simp [d, oneHotCodeword_apply, hjj] at h)
    rw [hSigma_eq, quad_smul_one_add_smul_allOnes,
      show ∑ k, d k = 0 by simp [d, oneHotCodeword_apply, Finset.sum_sub_distrib]] at hpos_d
    have hd_sq : 0 < ∑ k : Fin N, d k ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ j, by simp [d, oneHotCodeword_apply, hjj]⟩
    have hu : 0 < u := by nlinarith
    rcases replicaSymm_sqrt_and_inv j.pos hu hSigma_eq hSigma with ⟨_, hsqrt, hInv, _⟩
    let π : Fin N ≃ Fin N := Equiv.swap j j₀
    have hSe : ∀ a b, CFC.sqrt SigmaMat (π a) (π b) = CFC.sqrt SigmaMat a b := fun a b ↦ by
      rw [hsqrt]; simp [Matrix.one_apply, π.injective.eq_iff]
    have hIe : ∀ a b, SigmaMat⁻¹ (π a) (π b) = SigmaMat⁻¹ a b := fun a b ↦ by
      rw [hInv]; simp [Matrix.one_apply, π.injective.eq_iff]
    have hj0 : π j = j₀ := Equiv.swap_apply_left j j₀
    have hch : ∀ z a, chOut SigmaMat j₀ (z ∘ π) (π a) = chOut SigmaMat j z a := fun z a ↦ by
      simp only [chOut, decoupledGaussianChannel_apply, oneHotCodeword_apply, Function.comp_apply]
      have hjs : π a = j₀ ↔ a = j := by rw [← hj0, π.injective.eq_iff]
      congr 1; · simp only [hjs]
      · rw [← Equiv.sum_comp π (fun k ↦ (CFC.sqrt SigmaMat (π a) k : ℂ) * z (π k))]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hSe a b]; simp only [π, Equiv.swap_apply_self]
    have hη : ∀ z m, mmseDenoiserGiven N (π m) j₀ SigmaMat (z ∘ π) =
        mmseDenoiserGiven N m j SigmaMat z := fun z m ↦ by
      rw [mmseDenoiserGiven_apply, mmseDenoiserGiven_apply, mmseDenoiser_eq_softmax _ hSigma,
        mmseDenoiser_eq_softmax _ hSigma]
      have hexp : ∀ b, Real.exp
          (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ chOut SigmaMat j₀ (z ∘ π))) (π b) -
            SigmaMat⁻¹ (π b) (π b)) =
          Real.exp (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ chOut SigmaMat j z)) b -
            SigmaMat⁻¹ b b) := fun b ↦ by
        have hmv : (SigmaMat⁻¹ *ᵥ (Complex.re ∘ chOut SigmaMat j₀ (z ∘ π))) (π b) =
            (SigmaMat⁻¹ *ᵥ (Complex.re ∘ chOut SigmaMat j z)) b := by
          simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
          rw [← Equiv.sum_comp π (fun c ↦ SigmaMat⁻¹ (π b) c * (chOut SigmaMat j₀ (z ∘ π) c).re)]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hIe b c, hch z c]
        rw [hmv, hIe b b]
      rw [hexp m, ← Equiv.sum_comp π (fun k ↦ Real.exp
        (2 * (SigmaMat⁻¹ *ᵥ (Complex.re ∘ chOut SigmaMat j₀ (z ∘ π))) k - SigmaMat⁻¹ k k))]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ hexp b
    have hpre : (fun z : Fin N → ℂ ↦ z ∘ π) ⁻¹' subblockMapStrictErrorSet N j₀ SigmaMat =
        subblockMapStrictErrorSet N j SigmaMat := by
      ext z; simp only [Set.mem_preimage, mem_subblockMapStrictErrorSet]
      refine ⟨fun ⟨i', hi', hgt⟩ ↦ ⟨π i', fun h ↦ hi' (by
        simpa only [π, Equiv.swap_apply_self, Equiv.swap_apply_left] using congrArg π h), ?_⟩,
        fun ⟨i, hi, hgt⟩ ↦ ⟨π i, fun h ↦ hi (π.injective (h.trans hj0.symm)), ?_⟩⟩
      · have h1 := hη z (π i'); have h2 := hη z j
        simp only [π, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1 h2; linarith
      · have h1 := hη z i; have h2 := hη z j; rw [hj0] at h2; linarith
    have hm : stdCGauss N (subblockMapStrictErrorSet N j SigmaMat) =
        stdCGauss N (subblockMapStrictErrorSet N j₀ SigmaMat) := by
      rw [← hpre, ← Measure.map_apply (by fun_prop)
          (isOpen_subblockMapStrictErrorSet j₀ hSigma).measurableSet,
        map_comp_properComplexGaussianMeasure 0 Matrix.PosDef.one.posSemidef π]
      congr 2; ext a b; simp [Matrix.one_apply, π.injective.eq_iff]
    exact ⟨hm, congrArg ENNReal.toReal hm⟩

/-- Uniform discrete probability measure $N^{-1}\sum_{j=0}^{N-1} \delta_j$ on $\mathrm{Fin}\,N$. -/
def uniformCodewordMeasure (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j

/-- Definitional unfolding of `uniformCodewordMeasure`. -/
theorem uniformCodewordMeasure_def (N : ℕ) :
    uniformCodewordMeasure N = (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j := by rfl

/-- Product probability measure on $K$-user, $J_{\mathrm{sub}}$-subblock decoupled trajectories. -/
def decoupledTrajectoryMeasure (K Jsub N : ℕ) : Measure (Fin K → Fin Jsub → Fin N × (Fin N → ℂ)) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ (uniformCodewordMeasure N).prod (stdCGauss N)

/-- Definitional unfolding of `decoupledTrajectoryMeasure`. -/
theorem decoupledTrajectoryMeasure_def (K Jsub N : ℕ) :
    decoupledTrajectoryMeasure K Jsub N = Measure.pi fun _ ↦ Measure.pi fun _ ↦
      (uniformCodewordMeasure N).prod
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

/-- Multi-subblock MAP per-user error probability across $J_{\mathrm{sub}}$ sub-blocks. -/
def decoupledPerUserErrorProb (L Jsub : ℕ) (SigmaMat : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) : ℝ :=
  1 - (1 - ∫ z : Fin (2 ^ L) → ℂ,
    (subblockMapStrictErrorSet (2 ^ L) 0 SigmaMat).indicator (fun _ ↦ (1 : ℝ)) z
    ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ))) ^ Jsub

/-- Definitional unfolding of `decoupledPerUserErrorProb`. -/
theorem decoupledPerUserErrorProb_def (L Jsub : ℕ)
    (SigmaMat : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) :
    decoupledPerUserErrorProb L Jsub SigmaMat = 1 - (1 - ∫ z : Fin (2 ^ L) → ℂ,
      (subblockMapStrictErrorSet (2 ^ L) 0 SigmaMat).indicator (fun _ ↦ (1 : ℝ)) z
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ))) ^ Jsub := by rfl

private lemma lintegral_uniformCodewordMeasure {N : ℕ} (f : Fin N → ℝ≥0∞) :
    ∫⁻ j, f j ∂(uniformCodewordMeasure N) = (N : ℝ≥0∞)⁻¹ * ∑ j : Fin N, f j := by
  rw [uniformCodewordMeasure_def, lintegral_smul_measure, ← Measure.sum_fintype,
    lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ lintegral_dirac j f
private lemma isProbabilityMeasure_uniformCodewordMeasure {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (uniformCodewordMeasure N) := ⟨by
  rw [← lintegral_one, lintegral_uniformCodewordMeasure]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)⟩
private lemma isProbabilityMeasure_decoupledTrajectoryMeasure {K Jsub N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (decoupledTrajectoryMeasure K Jsub N) := by
  let _ := isProbabilityMeasure_uniformCodewordMeasure hN
  let μSub := (uniformCodewordMeasure N).prod (stdCGauss N)
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin Jsub ↦ μSub) :=
    ⟨by rw [Measure.pi_univ]; simp⟩
  exact ⟨by rw [decoupledTrajectoryMeasure_def, Measure.pi_univ]; simp [μSub]⟩
private lemma hardThresholdMap_row_eq_single {K N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin K) (Fin N) ℂ) (k : Fin K) : hardThresholdMap A (fun _ ↦ 1) k =
      hardThresholdMap (Matrix.of fun (_ : Fin 1) i ↦ A k i) (fun _ ↦ 1) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  ext j; simp only [hardThresholdMap_def, oneHotMatrix_apply]; rfl

/-- Multi-subblock MAP per-user error probability over the decoupled Gaussian model with
replica-symmetric error covariance
$\boldsymbol{\Sigma} = \sigma^2 \mathbf{I}_{2^L} + \alpha^{-1}\mathbf{E}^\star \succ 0$. -/
theorem proposition2_perUserErrorProb_eq {L Jsub K : ℕ} (hK : 0 < K)
    {σSq α dStar b : ℝ} {SigmaMat : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hSigma_eq : SigmaMat = σSq • 1 + α⁻¹ • symmetricErrorMatrix (2 ^ L) dStar b)
    (hSigma : SigmaMat.PosDef) :
    let P := decoupledTrajectoryMeasure K Jsub (2 ^ L)
    let X := fun (ω : Fin K → Fin Jsub → Fin (2 ^ L) × (Fin (2 ^ L) → ℂ)) (l : Fin Jsub) ↦
      oneHotMatrix K (2 ^ L) (fun k ↦ (ω k l).1) (fun _ ↦ 1)
    let XBar := fun (ω : Fin K → Fin Jsub → Fin (2 ^ L) × (Fin (2 ^ L) → ℂ)) (l : Fin Jsub) ↦
      hardThresholdMap
        (Matrix.of fun k i ↦ (mmseDenoiserGiven (2 ^ L) i (ω k l).1 SigmaMat (ω k l).2 : ℂ))
        (fun _ ↦ 1)
    (∀ k : Fin K, P.real {ω | ∃ l : Fin Jsub, X ω l k ≠ XBar ω l k} =
      decoupledPerUserErrorProb L Jsub SigmaMat) ∧
    (∫ ω, empiricalPerUserErrorProb (X ω) (XBar ω) ∂P) =
      decoupledPerUserErrorProb L Jsub SigmaMat := by
  intro P X XBar; let N := 2 ^ L; have hN : 0 < N := Nat.two_pow_pos L
  let _ := isProbabilityMeasure_uniformCodewordMeasure hN
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_decoupledTrajectoryMeasure hN
  let μ := stdCGauss N; let q₀ : ℝ≥0∞ := 1 - μ (subblockMapStrictErrorSet N 0 SigmaMat)
  have hSig : SigmaMat = (σSq + α⁻¹ * dStar) • 1 + (α⁻¹ * b) • allOnesMatrix N ℝ := by
    rw [hSigma_eq, symmetricErrorMatrix_def, smul_add, smul_smul, smul_smul, ← add_assoc,
      ← add_smul]
  have hcyl : ∀ (k : Fin K) (S : Fin N → Set (Fin N → ℂ)), (∀ j, MeasurableSet (S j)) →
      (∀ j, μ (S j) = μ (subblockMapStrictErrorSet N 0 SigmaMat)) →
      MeasurableSet {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) | ∀ l, (ω k l).2 ∉ S (ω k l).1} ∧
        P {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) | ∀ l, (ω k l).2 ∉ S (ω k l).1}ᶜ =
          1 - q₀ ^ Jsub := by
    intro k S hSm hSq; let B := {p : Fin N × (Fin N → ℂ) | p.2 ∉ S p.1}
    have hBm : MeasurableSet B := by
      rw [show B = ⋃ j, ({j} : Set (Fin N)) ×ˢ (S j)ᶜ by ext ⟨j, z⟩; simp [B]]
      exact MeasurableSet.iUnion fun j ↦ (MeasurableSet.singleton j).prod (hSm j).compl
    have hBq : ((uniformCodewordMeasure N).prod μ) B = q₀ := by
      rw [Measure.prod_apply hBm,
        show (fun j ↦ μ (Prod.mk j ⁻¹' B)) = fun _ ↦ q₀ from funext fun j ↦ by
          change μ (S j)ᶜ = q₀; rw [prob_compl_eq_one_sub (hSm j), hSq j],
        lintegral_uniformCodewordMeasure]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul]
    have hset : {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) | ∀ l, (ω k l).2 ∉ S (ω k l).1} =
        Set.univ.pi fun k' : Fin K ↦
          if k' = k then Set.univ.pi (fun _ : Fin Jsub ↦ B) else Set.univ := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_univ_pi]
      refine ⟨fun h k' ↦ by split_ifs with hk' <;> simp [hk', B, h], fun h l ↦ ?_⟩
      have hk := h k; simp only [↓reduceIte, Set.mem_univ_pi] at hk; exact hk l
    have hm : MeasurableSet
        {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) | ∀ l, (ω k l).2 ∉ S (ω k l).1} := by
      rw [hset]; refine MeasurableSet.univ_pi fun k' ↦ ?_
      split_ifs; · exact MeasurableSet.univ_pi fun _ ↦ hBm
      · exact MeasurableSet.univ
    refine ⟨hm, ?_⟩; rw [prob_compl_eq_one_sub hm]; congr 1
    change (decoupledTrajectoryMeasure K Jsub N) _ = _
    rw [decoupledTrajectoryMeasure_def, hset, Measure.pi_pi, Finset.prod_eq_single k]
    · simp only [↓reduceIte, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact congrArg (· ^ Jsub) hBq
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hrow : ∀ ω k l, X ω l k ≠ XBar ω l k ↔
      (ω k l).2 ∈ subblockHardThresholdErrorSet N (ω k l).1 SigmaMat := fun ω k l ↦ by
    rw [mem_subblockHardThresholdErrorSet, ne_eq, ne_eq]; apply not_iff_not.mpr
    have hr := hardThresholdMap_row_eq_single hN
      (Matrix.of fun k' i ↦ (mmseDenoiserGiven N i (ω k' l).1 SigmaMat (ω k' l).2 : ℂ)) k
    have hx : oneHotMatrix K N (fun k' ↦ (ω k' l).1) (fun _ ↦ 1) k =
        oneHotMatrix 1 N (fun _ ↦ (ω k l).1) (fun _ ↦ 1) 0 := by ext c; simp [oneHotMatrix_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by dsimp only [X, XBar]; rw [hx, hr, ← congr_fun h 0]; rfl⟩
    ext r c; rw [Subsingleton.elim r 0]
    have h0 : XBar ω l k = X ω l k := h.symm; dsimp only [X, XBar] at h0
    simpa only [Matrix.of_apply, mmseDenoiserGiven_apply] using
      congr_fun ((hr.symm.trans h0).trans hx) c
  have hq0 : (1 - q₀ ^ Jsub).toReal = decoupledPerUserErrorProb L Jsub SigmaMat := by
    have hle1 : μ (subblockMapStrictErrorSet N 0 SigmaMat) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le tsub_le_self) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
      ENNReal.toReal_one, decoupledPerUserErrorProb_def]
    change 1 - (1 - (μ (subblockMapStrictErrorSet N 0 SigmaMat)).toReal) ^ Jsub =
      1 - (1 - ∫ z, (subblockMapStrictErrorSet N 0 SigmaMat).indicator 1 z ∂μ) ^ Jsub
    rw [integral_indicator_one (isOpen_subblockMapStrictErrorSet 0 hSigma).measurableSet,
      measureReal_def]
  have huser : ∀ k : Fin K, P {ω | ∃ l : Fin Jsub, X ω l k ≠ XBar ω l k} = 1 - q₀ ^ Jsub ∧
      Integrable (fun ω ↦ if ∃ l : Fin Jsub, X ω l k ≠ XBar ω l k then (1 : ℝ) else 0) P ∧
      (∫ ω, (if ∃ l : Fin Jsub, X ω l k ≠ XBar ω l k then (1 : ℝ) else 0) ∂P) =
        decoupledPerUserErrorProb L Jsub SigmaMat := fun k ↦ by
    rcases hcyl k (fun j ↦ subblockMapStrictErrorSet N j SigmaMat)
      (fun j ↦ (isOpen_subblockMapStrictErrorSet j hSigma).measurableSet)
      (fun j ↦ (mmseDenoiserGiven_errorProb_perm_eq hSig hSigma j 0).1) with ⟨hm1, hpc1⟩
    rcases hcyl k (fun j ↦ subblockMapWeakErrorSet N j SigmaMat)
      (fun j ↦ (isClosed_subblockMapWeakErrorSet j hSigma).measurableSet)
      (fun j ↦ (measure_subblockMapWeak_eq_strict j hSigma).trans
        (mmseDenoiserGiven_errorProb_perm_eq hSig hSigma j 0).1) with ⟨_, hpc2⟩
    let G₁ := {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) |
      ∀ l, (ω k l).2 ∉ subblockMapStrictErrorSet N (ω k l).1 SigmaMat}
    let G₂ := {ω : Fin K → Fin Jsub → Fin N × (Fin N → ℂ) |
      ∀ l, (ω k l).2 ∉ subblockMapWeakErrorSet N (ω k l).1 SigmaMat}
    have hinc1 : G₁ᶜ ⊆ {ω | ∃ l, X ω l k ≠ XBar ω l k} := fun ω hω ↦ by
      simp only [G₁, Set.mem_compl_iff, Set.mem_ofPred, not_forall, not_not] at hω
      obtain ⟨l, hl⟩ := hω
      exact ⟨l, (hrow ω k l).mpr ((subblockMap_inclusions hN _ SigmaMat).1 hl)⟩
    have hinc2 : {ω | ∃ l, X ω l k ≠ XBar ω l k} ⊆ G₂ᶜ := fun ω ⟨l, hl⟩ hG2 ↦
      hG2 l ((subblockMap_inclusions hN _ SigmaMat).2 ((hrow ω k l).mp hl))
    have hdiff : P (G₂ᶜ \ G₁ᶜ) = 0 := by
      rw [measure_sdiff (hinc1.trans hinc2) hm1.compl.nullMeasurableSet (measure_ne_top P _),
        hpc2, hpc1, tsub_self]
    have hae : (fun ω ↦ if ∃ l, X ω l k ≠ XBar ω l k then (1 : ℝ) else 0) =ᶠ[ae P]
        G₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      refine Filter.eventually_iff_exists_mem.mpr ⟨(G₂ᶜ \ G₁ᶜ)ᶜ,
        mem_ae_iff.mpr (by simpa using hdiff), fun ω hω ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hω
      by_cases hE : ∃ l, X ω l k ≠ XBar ω l k
      · have hG1 : ω ∈ G₁ᶜ := hω (hinc2 hE); simp only [hE, ↓reduceIte, Set.indicator_of_mem hG1]
      · have hnG1 : ω ∉ G₁ᶜ := fun h1 ↦ hE (hinc1 h1)
        simp only [hE, ↓reduceIte, Set.indicator_of_notMem hnG1]
    have hind1 : (∫ ω, G₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = P.real G₁ᶜ :=
      integral_indicator_one hm1.compl
    refine ⟨le_antisymm ((measure_mono hinc2).trans hpc2.le)
        (hpc1.symm.le.trans (measure_mono hinc1)),
      ((integrable_const (1 : ℝ)).indicator hm1.compl).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, hind1, measureReal_def, hpc1, hq0]
  refine ⟨fun k ↦ by rw [measureReal_def, (huser k).1, hq0], ?_⟩
  classical
  simp_rw [show ∀ ω, empiricalPerUserErrorProb (X ω) (XBar ω) = (K : ℝ)⁻¹ * ∑ k : Fin K,
    if ∃ l, X ω l k ≠ XBar ω l k then (1 : ℝ) else 0
    from fun _ ↦ by rw [empiricalPerUserErrorProb_def]]
  rw [integral_const_mul, (integral_finset_sum_aux P Finset.univ _ fun k _ ↦ (huser k).2.1).1]
  have hKn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp_rw [fun k ↦ (huser k).2.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hKn, one_mul]

/-- Exact pairwise Gaussian decision threshold under replica-symmetric covariance
$\boldsymbol{\Sigma} = u\mathbf{I}_{2^L} + w\boldsymbol{\amalg}_{2^L} \succ 0$ with $u > 0$. -/
theorem mmseDenoiserGiven_gt_iff_symmetric {L : ℕ} {u w : ℝ} (hu : 0 < u)
    {SigmaMat : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ}
    (hSigma_eq : SigmaMat = u • 1 + w • allOnesMatrix (2 ^ L) ℝ)
    (hSigma : SigmaMat.PosDef) {i : Fin (2 ^ L)} (hi : i ≠ 0) (z : Fin (2 ^ L) → ℂ) :
    mmseDenoiserGiven (2 ^ L) i 0 SigmaMat z > mmseDenoiserGiven (2 ^ L) 0 0 SigmaMat z ↔
      (z i).re - (z 0).re > (Real.sqrt u)⁻¹ := by
  let N := 2 ^ L
  rcases replicaSymm_sqrt_and_inv (Nat.two_pow_pos L) hu hSigma_eq hSigma with ⟨_, _, hInv, hIS⟩
  let P : Matrix (Fin N) (Fin N) ℝ := (N : ℝ)⁻¹ • allOnesMatrix N ℝ
  let Q : Matrix (Fin N) (Fin N) ℝ := 1 - P
  have hd : ∀ (c₁ c₂ : ℝ) (v : Fin N → ℝ), ((c₁ • Q + c₂ • P) *ᵥ v) i -
      ((c₁ • Q + c₂ • P) *ᵥ v) 0 = c₁ * (v i - v 0) := fun c₁ c₂ v ↦ by
    have hPv : ∀ a, (P *ᵥ v) a = (N : ℝ)⁻¹ * ∑ m, v m := fun _ ↦ by
      simp [P, Matrix.mulVec, dotProduct, ← Finset.mul_sum]
    have hQv : ∀ a, (Q *ᵥ v) a = v a - (P *ᵥ v) a := fun _ ↦ by simp [Q, Matrix.sub_mulVec]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hQv, hPv]; ring
  have hT_diag : SigmaMat⁻¹ i i = SigmaMat⁻¹ 0 0 := by rw [hInv]; simp
  have he_d : (SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) i -
      (SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) 0 = -u⁻¹ := by
    rw [hInv, hd]; simp [oneHotCodeword_apply, hi]
  have hz_d : ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) i -
      ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) 0 =
      (Real.sqrt u)⁻¹ * ((z i).re - (z 0).re) := by
    rw [hIS]; exact hd _ _ _
  rw [gt_iff_lt, mmseDenoiserGiven_apply, mmseDenoiserGiven_apply,
    mmseDenoiser_lt_iff_exponent _ hSigma, re_decoupledGaussianChannel, Matrix.mulVec_add,
    Pi.add_apply, Pi.add_apply, Matrix.mulVec_mulVec]
  have hlin : (2 * ((SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) 0 +
        ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) 0) - SigmaMat⁻¹ 0 0 <
      2 * ((SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) i +
        ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) i) - SigmaMat⁻¹ i i) ↔
      0 < -u⁻¹ + (Real.sqrt u)⁻¹ * ((z i).re - (z 0).re) := by
    rw [hT_diag]; constructor <;> intro h <;> linarith [he_d, hz_d]
  change (2 * ((SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) 0 +
      ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) 0) - SigmaMat⁻¹ 0 0 <
    2 * ((SigmaMat⁻¹ *ᵥ oneHotCodeword N 0) i +
      ((SigmaMat⁻¹ * CFC.sqrt SigmaMat) *ᵥ (Complex.re ∘ z)) i) - SigmaMat⁻¹ i i) ↔ _
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  rw [hlin, show u⁻¹ = (Real.sqrt u)⁻¹ * (Real.sqrt u)⁻¹ by
    conv_lhs => rw [← Real.mul_self_sqrt hu.le, mul_inv], gt_iff_lt]
  refine ⟨fun h ↦ ?_, fun h ↦ by linarith [mul_pos (inv_pos.mpr hsu) (sub_pos.mpr h)]⟩
  have hm := mul_lt_mul_of_pos_left h hsu
  rw [mul_zero, mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hsu.ne', ← mul_assoc,
    mul_inv_cancel₀ hsu.ne', one_mul] at hm; linarith

private lemma properComplexGaussianMeasure_pos_of_isOpen_nonempty {N : ℕ}
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) : 0 < stdCGauss N U := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := Matrix.PosDef.one
  change 0 < (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) U
  rw [properComplexGaussianMeasure_eq_withDensity 0 h1, withDensity_apply _ hU.measurableSet,
    setLIntegral_pos_iff (measurable_properComplexGaussianPDF 0 1),
    show Function.support (properComplexGaussianPDF 0 (1 : Matrix (Fin N) (Fin N) ℂ)) = Set.univ by
      ext z; simp [(properComplexGaussianPDF_pos 0 z h1).ne'], Set.univ_inter]
  exact pos_iff_ne_zero.mpr (hU.measure_ne_zero volume hne)

/-- Non-degenerate intended-domain witness in the concrete massive MIMO URA system regime
($K = 500$, $M = 90$, $\alpha = 90/500$, $L = 2$, $J - 1 = 42$, $\sigma^2 = 1/100$,
$d^\star = 1/10$, $b^\star = -d^\star / 4$), certifying $\boldsymbol{\Sigma} \succ 0$, the
multi-subblock MAP error identities, and $P_e \in (0, 1)$. -/
theorem intendedDomain_proposition2_witness :
    let α : ℝ := 90 / 500; let σSq : ℝ := 1 / 100
    let dStar : ℝ := 1 / 10; let bStar : ℝ := -(dStar / 4)
    let SigmaMat : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
      σSq • 1 + α⁻¹ • symmetricErrorMatrix (2 ^ 2) dStar bStar
    let P := decoupledTrajectoryMeasure 500 42 (2 ^ 2)
    let X := fun (ω : Fin 500 → Fin 42 → Fin (2 ^ 2) × (Fin (2 ^ 2) → ℂ)) (l : Fin 42) ↦
      oneHotMatrix 500 (2 ^ 2) (fun k ↦ (ω k l).1) (fun _ ↦ 1)
    let XBar := fun (ω : Fin 500 → Fin 42 → Fin (2 ^ 2) × (Fin (2 ^ 2) → ℂ)) (l : Fin 42) ↦
      hardThresholdMap
        (Matrix.of fun k i ↦ (mmseDenoiserGiven (2 ^ 2) i (ω k l).1 SigmaMat (ω k l).2 : ℂ))
        (fun _ ↦ 1)
    SigmaMat.PosDef ∧ (∀ k : Fin 500, P.real {ω | ∃ l : Fin 42, X ω l k ≠ XBar ω l k} =
      decoupledPerUserErrorProb 2 42 SigmaMat) ∧
      (∫ ω, empiricalPerUserErrorProb (X ω) (XBar ω) ∂P) = decoupledPerUserErrorProb 2 42 SigmaMat ∧
      decoupledPerUserErrorProb 2 42 SigmaMat ∈ Set.Ioo (0 : ℝ) 1 := by
  intro α σSq dStar bStar SigmaMat P X XBar
  let u : ℝ := σSq + α⁻¹ * dStar; let w : ℝ := α⁻¹ * bStar
  have hu : 0 < u := by norm_num [u, σSq, α, dStar]
  have huw : 0 < u + ((2 ^ 2 : ℕ) : ℝ) * w := by norm_num [u, w, σSq, α, dStar, bStar]
  have hSig : SigmaMat = u • 1 + w • allOnesMatrix (2 ^ 2) ℝ := by
    dsimp [SigmaMat, u, w]
    rw [symmetricErrorMatrix_def, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  have hSigma : SigmaMat.PosDef := by
    rw [hSig]; exact posDef_smul_one_add_smul_allOnes (by norm_num) hu huw
  rcases proposition2_perUserErrorProb_eq (L := 2) (Jsub := 42) (K := 500)
    (by norm_num) rfl hSigma with ⟨h1, h2⟩
  refine ⟨hSigma, h1, h2, ?_⟩
  let μ := stdCGauss (2 ^ 2); let S₀ := subblockMapStrictErrorSet (2 ^ 2) 0 SigmaMat
  have hp0_pos : 0 < μ.real S₀ := by
    let z₀ : Fin (2 ^ 2) → ℂ := fun i ↦ if i = 1 then (((Real.sqrt u)⁻¹ + 1 : ℝ) : ℂ) else 0
    have hne : S₀.Nonempty := ⟨z₀, (1 : Fin 4), by decide, by
      rw [mmseDenoiserGiven_gt_iff_symmetric hu hSig hSigma (by decide : (1 : Fin 4) ≠ 0) z₀]
      simp [z₀]⟩
    rw [measureReal_def]; exact ENNReal.toReal_pos
      (properComplexGaussianMeasure_pos_of_isOpen_nonempty
        (isOpen_subblockMapStrictErrorSet 0 hSigma) hne).ne'
      (measure_ne_top μ S₀)
  have hp0_lt1 : μ.real S₀ < 1 := by
    let V : Set (Fin (2 ^ 2) → ℂ) := {z | ∀ i : Fin (2 ^ 2), i ≠ 0 → (z i).re - (z 0).re < 0}
    have hVo : IsOpen V := by
      rw [show V = ⋂ i ∈ Finset.univ.erase (0 : Fin (2 ^ 2)),
          {z : Fin (2 ^ 2) → ℂ | (z i).re - (z 0).re < 0} by
        ext z; simp only [V, Set.mem_ofPred, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ,
          and_true]]
      exact (Finset.univ.erase (0 : Fin 4)).finite_toSet.isOpen_biInter fun _ _ ↦
        isOpen_lt (by fun_prop) continuous_const
    have hcompl : 0 < μ S₀ᶜ := (properComplexGaussianMeasure_pos_of_isOpen_nonempty hVo
      ⟨fun i ↦ if i = 0 then 1 else 0, fun i hi ↦ by simp [hi]⟩).trans_le
      (measure_mono fun z hz ⟨i, hi, hgt⟩ ↦ by
        rw [mmseDenoiserGiven_gt_iff_symmetric hu hSig hSigma hi z] at hgt
        linarith [hz i hi, inv_pos.mpr (Real.sqrt_pos.mpr hu)])
    rw [prob_compl_eq_one_sub (isOpen_subblockMapStrictErrorSet 0 hSigma).measurableSet] at hcompl
    have hsub : 0 < (1 - μ S₀).toReal := ENNReal.toReal_pos hcompl.ne' (by simp)
    rw [ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ S₀)).trans_eq measure_univ)
      ENNReal.one_ne_top, ENNReal.toReal_one] at hsub; rw [measureReal_def]; linarith
  rw [decoupledPerUserErrorProb_def]
  change 1 - (1 - ∫ z, S₀.indicator 1 z ∂μ) ^ 42 ∈ Set.Ioo (0 : ℝ) 1
  rw [integral_indicator_one (isOpen_subblockMapStrictErrorSet 0 hSigma).measurableSet]
  exact ⟨by
      linarith [pow_lt_one₀ (by linarith : 0 ≤ 1 - μ.real S₀) (by linarith) (by norm_num : 42 ≠ 0)],
    by linarith [pow_pos (by linarith : 0 < 1 - μ.real S₀) 42]⟩

end MapErrorAndProposition2

end Papers.arxiv_2306_15193

end
