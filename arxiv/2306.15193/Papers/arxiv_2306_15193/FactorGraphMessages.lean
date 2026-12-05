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

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Factor-Graph Messages, Log-Likelihood Ratios, and Softmax Posteriors

Formalizes the scalar proper complex Gaussian density, Hybrid GAMP factor-to-variable belief
propagation messages, log-likelihood ratios, prior activation weights, and exact softmax / Bayes
posterior marginals from Section V.A of Jiang and Wang (`arXiv:2306.15193v1`).

## Main declarations

- `Papers.arxiv_2306_15193.complexGaussianScalarPDF`,
  `Papers.arxiv_2306_15193.complexGaussianScalarPDF_eq_properComplexGaussianPDFReal`: scalar
  proper complex Gaussian PDF and its 1D specialization of
  `TauCeti.Probability.properComplexGaussianPDFReal`.
- `Papers.arxiv_2306_15193.factorToVarMsgActive`,
  `Papers.arxiv_2306_15193.factorToVarMsgZero`,
  `Papers.arxiv_2306_15193.factorToVarMsgActive_eq`,
  `Papers.arxiv_2306_15193.factorToVarMsgZero_eq`: factor-to-variable messages under the
  uniform one-hot constraint factor $c_k(\mathbf{x}_k)$.
- `Papers.arxiv_2306_15193.hybridAmpLLR`,
  `Papers.arxiv_2306_15193.hybridAmpLLR_eq_log_factorMsg_ratio`: log-likelihood ratio and exact
  log-ratio identity of factor-to-variable messages.
- `Papers.arxiv_2306_15193.hybridAmpPriorProb`, `Papers.arxiv_2306_15193.hybridAmpPostProb`,
  `Papers.arxiv_2306_15193.hybridAmpPostMean`, `Papers.arxiv_2306_15193.hybridAmpPostVar`,
  `Papers.arxiv_2306_15193.hybridAmpPostMeasure`,
  `Papers.arxiv_2306_15193.hybridAmpPostProb_eq_softmax`,
  `Papers.arxiv_2306_15193.hybridAmpPostProb_eq_bayes_ratio`,
  `Papers.arxiv_2306_15193.hybridAmpPostMeasure_expectation_and_variance`: prior/posterior
  marginals, exact softmax and Bayes posterior equivalence on $(0, 1)$, and Bernoulli posterior
  measure expectation and variance identities.

## Source correspondence

From `a.tex` (`arXiv:2306.15193v1`):
- Section V.A, Eqs. (20)–(23): `complexGaussianScalarPDF`,
  `complexGaussianScalarPDF_eq_properComplexGaussianPDFReal`, `factorToVarMsgActive`,
  `factorToVarMsgZero`, `factorToVarMsgActive_eq`, `factorToVarMsgZero_eq`.
- Section V.A, Eq. (19): `hybridAmpLLR`, `hybridAmpLLR_eq_log_factorMsg_ratio`.
- Section V.A, Eqs. (24)–(25) and unnumbered $\hat{P}$:
  `hybridAmpPriorProb`, `hybridAmpPostProb`, `hybridAmpPostMean`, `hybridAmpPostVar`,
  `hybridAmpPostMeasure`, `hybridAmpPostProb_eq_softmax`, `hybridAmpPostProb_eq_bayes_ratio`,
  `hybridAmpPostMeasure_expectation_and_variance`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2306_15193

section FactorGraphMessages

/-- Scalar proper complex Gaussian density
$\mathcal{N}_{\mathbb{C}}(z; \mu, v) = (\pi v)^{-1} \exp(-|z - \mu|^2 / v)$ for $v > 0$,
and $0$ otherwise. -/
def complexGaussianScalarPDF (z μ : ℂ) (v : ℝ) : ℝ :=
  if 0 < v then Real.exp (-Complex.normSq (z - μ) / v) / (Real.pi * v) else 0

/-- Definitional unfolding of `complexGaussianScalarPDF`. -/
theorem complexGaussianScalarPDF_def (z μ : ℂ) (v : ℝ) : complexGaussianScalarPDF z μ v =
    if 0 < v then Real.exp (-Complex.normSq (z - μ) / v) / (Real.pi * v) else 0 := by rfl

/-- Evaluation of `complexGaussianScalarPDF` at positive variance $v > 0$. -/
@[simp, grind =]
theorem complexGaussianScalarPDF_of_pos (z μ : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussianScalarPDF z μ v =
      Real.exp (-Complex.normSq (z - μ) / v) / (Real.pi * v) := by exact ite_eq_left hv

/-- Evaluation of `complexGaussianScalarPDF` outside the positive variance range. -/
@[simp]
theorem complexGaussianScalarPDF_of_not_pos (z μ : ℂ) {v : ℝ} (hv : ¬ 0 < v) :
    complexGaussianScalarPDF z μ v = 0 := by exact ite_eq_right hv

/-- Strict positivity of `complexGaussianScalarPDF` when $v > 0$. -/
theorem complexGaussianScalarPDF_pos (z μ : ℂ) {v : ℝ} (hv : 0 < v) :
    0 < complexGaussianScalarPDF z μ v := by
  rw [complexGaussianScalarPDF_of_pos z μ hv]; positivity

/-- Nonnegativity of `complexGaussianScalarPDF` for all variance parameters. -/
theorem complexGaussianScalarPDF_nonneg (z μ : ℂ) (v : ℝ) :
    0 ≤ complexGaussianScalarPDF z μ v := by
  by_cases hv : 0 < v
  · exact (complexGaussianScalarPDF_pos z μ hv).le
  · rw [complexGaussianScalarPDF_of_not_pos z μ hv]

/-- Exact identification of `complexGaussianScalarPDF` with the 1D specialization of
`TauCeti.Probability.properComplexGaussianPDFReal` on `Fin 1`. -/
theorem complexGaussianScalarPDF_eq_properComplexGaussianPDFReal (z μ : ℂ) (v : ℝ) :
    complexGaussianScalarPDF z μ v =
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Fin 1 ↦ μ) ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun _ : Fin 1 ↦ z) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := (v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  change complexGaussianScalarPDF z μ v =
    TauCeti.Probability.properComplexGaussianPDFReal (fun _ ↦ μ) C (fun _ ↦ z)
  by_cases hv : 0 < v
  · have hC : C.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hv)
    rw [complexGaussianScalarPDF_of_pos z μ hv,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC]
    have hdet : C.det = (v : ℂ) := by simp [C]
    have hinv : C⁻¹ = ((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j; simp [C, hv.ne']
    have hquad :
        (star ((fun _ : Fin 1 ↦ z) - (fun _ : Fin 1 ↦ μ)) ⬝ᵥ
          C⁻¹ *ᵥ ((fun _ : Fin 1 ↦ z) - (fun _ : Fin 1 ↦ μ))).re =
          Complex.normSq (z - μ) / v := by
      rw [hinv]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Pi.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def]
      have hmul : starRingEnd ℂ (z - μ) * (((v⁻¹ : ℝ) : ℂ) * (z - μ)) =
          ((v⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (z - μ) * (z - μ)) := by ring
      rw [hmul, Complex.conj_mul']; norm_cast
      rw [Complex.normSq_eq_norm_sq, div_eq_mul_inv, mul_comm]
    rw [hquad, hdet, Complex.ofReal_re, Fintype.card_fin, pow_one, neg_div]
  · have hnot : ¬ C.PosDef := fun hC ↦ by
      have hpos : (0 : ℂ) < C.det := hC.det_pos
      have hdet : C.det = (v : ℂ) := by simp [C]
      rw [hdet] at hpos; exact hv (Complex.pos_iff.mp hpos).1
    rw [complexGaussianScalarPDF_of_not_pos z μ hv,
      TauCeti.Probability.properComplexGaussianPDFReal_of_not_posDef _ _ hnot]

/-- Factor-to-variable message $\nu_{x_{k,j} \leftarrow c_k}(x_{k,j} = \rho_k)$ for the active
hypothesis at coordinate $j$. -/
def factorToVarMsgActive (N : ℕ) (_ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∏ j' ∈ Finset.univ.erase j, complexGaussianScalarPDF (rHat j') 0 (Qr j')

/-- Definitional unfolding of `factorToVarMsgActive`. -/
theorem factorToVarMsgActive_def (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : factorToVarMsgActive N ρ rHat Qr j =
      (N : ℝ)⁻¹ * ∏ j' ∈ Finset.univ.erase j, complexGaussianScalarPDF (rHat j') 0 (Qr j') := by rfl

/-- Evaluation of `factorToVarMsgActive`. -/
@[simp, grind =]
theorem factorToVarMsgActive_apply (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : factorToVarMsgActive N ρ rHat Qr j =
      (N : ℝ)⁻¹ * ∏ j' ∈ Finset.univ.erase j, complexGaussianScalarPDF (rHat j') 0 (Qr j') := by rfl

/-- Factor-to-variable message $\nu_{x_{k,j} \leftarrow c_k}(x_{k,j} = 0)$ for the inactive
hypothesis at coordinate $j$. -/
def factorToVarMsgZero (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase j,
    complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
      ∏ j' ∈ (Finset.univ.erase j).erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j')

/-- Definitional unfolding of `factorToVarMsgZero`. -/
theorem factorToVarMsgZero_def (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : factorToVarMsgZero N ρ rHat Qr j = (N : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase j,
      complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
        ∏ j' ∈ (Finset.univ.erase j).erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j') := by rfl

/-- Evaluation of `factorToVarMsgZero`. -/
@[simp, grind =]
theorem factorToVarMsgZero_apply (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (j : Fin N) : factorToVarMsgZero N ρ rHat Qr j = (N : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase j,
      complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
        ∏ j' ∈ (Finset.univ.erase j).erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j') := by rfl

private lemma prod_complexGaussianScalarPDF_zero {N : ℕ} (s : Finset (Fin N))
    (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (hQr : ∀ i, 0 < Qr i) :
    (∏ j' ∈ s, complexGaussianScalarPDF (rHat j') 0 (Qr j')) =
      (∏ j' ∈ s, (Real.pi * Qr j')⁻¹) *
        Real.exp (-∑ j' ∈ s, Complex.normSq (rHat j') / Qr j') := by
  have h1 : (∏ j' ∈ s, complexGaussianScalarPDF (rHat j') 0 (Qr j')) =
      (∏ j' ∈ s, (Real.pi * Qr j')⁻¹) *
        ∏ j' ∈ s, Real.exp (-Complex.normSq (rHat j') / Qr j') := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j' _ ↦ ?_
    rw [complexGaussianScalarPDF_of_pos _ _ (hQr j'), sub_zero, div_eq_mul_inv, mul_comm]
  rw [h1, ← Real.exp_sum]; simp_rw [neg_div, Finset.sum_neg_distrib]

private lemma prod_pi_mul_inv_erase {N : ℕ} (Qr : Fin N → ℝ) (j : Fin N) :
    (∏ j' ∈ Finset.univ.erase j, (Real.pi * Qr j')⁻¹) =
      (Real.pi ^ (N - 1) * ∏ j' ∈ Finset.univ.erase j, Qr j')⁻¹ := by
  have hcard : (Finset.univ.erase j).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow,
    Finset.prod_inv_distrib]

/-- Explicit exponential-product form of `factorToVarMsgActive` when all $Q^r_{j'} > 0$. -/
theorem factorToVarMsgActive_eq {N : ℕ} (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (hQr : ∀ i, 0 < Qr i) (j : Fin N) :
    factorToVarMsgActive N ρ rHat Qr j =
      (N : ℝ)⁻¹ * (Real.pi ^ (N - 1) * ∏ j' ∈ Finset.univ.erase j, Qr j')⁻¹ *
        Real.exp (-∑ j' ∈ Finset.univ.erase j, Complex.normSq (rHat j') / Qr j') := by
  rw [factorToVarMsgActive_def, prod_complexGaussianScalarPDF_zero _ rHat Qr hQr,
    prod_pi_mul_inv_erase, mul_assoc]

/-- Explicit exponential-sum form of `factorToVarMsgZero` when all $Q^r_{j'} > 0$. -/
theorem factorToVarMsgZero_eq {N : ℕ} (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ)
    (hQr : ∀ i, 0 < Qr i) (j : Fin N) :
    factorToVarMsgZero N ρ rHat Qr j =
      (N : ℝ)⁻¹ * (Real.pi ^ (N - 1) * ∏ j' ∈ Finset.univ.erase j, Qr j')⁻¹ *
        ∑ i ∈ Finset.univ.erase j,
          Real.exp ((-∑ j' ∈ (Finset.univ.erase j).erase i, Complex.normSq (rHat j') / Qr j') -
            Complex.normSq (rHat i - (ρ : ℂ)) / Qr i) := by
  rw [factorToVarMsgZero_def]
  have hterm : ∀ i ∈ Finset.univ.erase j,
      complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
          (∏ j' ∈ (Finset.univ.erase j).erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j')) =
        (Real.pi ^ (N - 1) * ∏ j' ∈ Finset.univ.erase j, Qr j')⁻¹ *
          Real.exp ((-∑ j' ∈ (Finset.univ.erase j).erase i, Complex.normSq (rHat j') / Qr j') -
            Complex.normSq (rHat i - (ρ : ℂ)) / Qr i) := by
    intro i hi
    have hsplit : (∏ j' ∈ Finset.univ.erase j, (Real.pi * Qr j')⁻¹) =
        (Real.pi * Qr i)⁻¹ * ∏ j' ∈ (Finset.univ.erase j).erase i, (Real.pi * Qr j')⁻¹ :=
      (Finset.mul_prod_erase (Finset.univ.erase j) (fun j' ↦ (Real.pi * Qr j')⁻¹) hi).symm
    rw [complexGaussianScalarPDF_of_pos _ _ (hQr i),
      prod_complexGaussianScalarPDF_zero _ rHat Qr hQr, div_eq_mul_inv,
      ← prod_pi_mul_inv_erase Qr j, hsplit]
    have hexp : Real.exp (-Complex.normSq (rHat i - (ρ : ℂ)) / Qr i) *
        Real.exp (-∑ j' ∈ (Finset.univ.erase j).erase i, Complex.normSq (rHat j') / Qr j') =
        Real.exp ((-∑ j' ∈ (Finset.univ.erase j).erase i, Complex.normSq (rHat j') / Qr j') -
          Complex.normSq (rHat i - (ρ : ℂ)) / Qr i) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]

end FactorGraphMessages

section LLRAndPosteriors

/-- Log-likelihood ratio $\mathrm{LLR}_{k,j}$ comparing active vs. inactive component hypotheses
across competing coordinates $i \neq j$. -/
def hybridAmpLLR (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (j : Fin N) : ℝ :=
  -Real.log (∑ i ∈ Finset.univ.erase j,
    Real.exp (Complex.normSq (rHat i) / Qr i - Complex.normSq (rHat i - (ρ : ℂ)) / Qr i))

/-- Definitional unfolding of `hybridAmpLLR`. -/
theorem hybridAmpLLR_def (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (j : Fin N) :
    hybridAmpLLR N ρ rHat Qr j = -Real.log (∑ i ∈ Finset.univ.erase j,
      Real.exp (Complex.normSq (rHat i) / Qr i -
        Complex.normSq (rHat i - (ρ : ℂ)) / Qr i)) := by rfl

/-- Evaluation of `hybridAmpLLR`. -/
@[simp, grind =]
theorem hybridAmpLLR_apply (N : ℕ) (ρ : ℝ) (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (j : Fin N) :
    hybridAmpLLR N ρ rHat Qr j = -Real.log (∑ i ∈ Finset.univ.erase j,
      Real.exp (Complex.normSq (rHat i) / Qr i -
        Complex.normSq (rHat i - (ρ : ℂ)) / Qr i)) := by rfl

private lemma scalarPDF_active_eq_zero_mul_exp (rHat : ℂ) (ρ : ℝ) {Qr : ℝ} (hQr : 0 < Qr) :
    complexGaussianScalarPDF rHat (ρ : ℂ) Qr = complexGaussianScalarPDF rHat 0 Qr *
      Real.exp (Complex.normSq rHat / Qr - Complex.normSq (rHat - (ρ : ℂ)) / Qr) := by
  rw [complexGaussianScalarPDF_of_pos _ _ hQr, complexGaussianScalarPDF_of_pos _ _ hQr, sub_zero]
  have hexp : Real.exp (-Complex.normSq rHat / Qr) *
      Real.exp (Complex.normSq rHat / Qr - Complex.normSq (rHat - (ρ : ℂ)) / Qr) =
      Real.exp (-Complex.normSq (rHat - (ρ : ℂ)) / Qr) := by rw [← Real.exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div, hexp]

/-- Exact equality between `hybridAmpLLR` and the log-ratio of factor-to-variable messages when
$2 \le N$ and all $Q^r_i > 0$. -/
theorem hybridAmpLLR_eq_log_factorMsg_ratio {N : ℕ} (hN : 2 ≤ N) (ρ : ℝ)
    (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (hQr : ∀ i, 0 < Qr i) (j : Fin N) :
    hybridAmpLLR N ρ rHat Qr j =
      Real.log (factorToVarMsgActive N ρ rHat Qr j / factorToVarMsgZero N ρ rHat Qr j) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let p : Fin N → ℝ := fun i ↦ complexGaussianScalarPDF (rHat i) 0 (Qr i)
  let Pprod : ℝ := ∏ j' ∈ Finset.univ.erase j, p j'
  have hPprod_pos : 0 < Pprod :=
    Finset.prod_pos fun j' _ ↦ complexGaussianScalarPDF_pos _ _ (hQr j')
  let S : ℝ := ∑ i ∈ Finset.univ.erase j,
    Real.exp (Complex.normSq (rHat i) / Qr i - Complex.normSq (rHat i - (ρ : ℂ)) / Qr i)
  have hzero : factorToVarMsgZero N ρ rHat Qr j = (N : ℝ)⁻¹ * (Pprod * S) := by
    rw [factorToVarMsgZero_def]; congr 1
    have hterm : ∀ i ∈ Finset.univ.erase j, complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
        (∏ j' ∈ (Finset.univ.erase j).erase i, p j') = Pprod * Real.exp
          (Complex.normSq (rHat i) / Qr i - Complex.normSq (rHat i - (ρ : ℂ)) / Qr i) := by
      intro i hi
      have hsplit : Pprod = p i * ∏ j' ∈ (Finset.univ.erase j).erase i, p j' :=
        (Finset.mul_prod_erase (Finset.univ.erase j) p hi).symm
      rw [scalarPDF_active_eq_zero_mul_exp (rHat i) ρ (hQr i), hsplit]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hne : (Finset.univ.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hne
  have hdiv : factorToVarMsgActive N ρ rHat Qr j / factorToVarMsgZero N ρ rHat Qr j = S⁻¹ := by
    rw [factorToVarMsgActive_def, hzero]
    change (N : ℝ)⁻¹ * Pprod / ((N : ℝ)⁻¹ * (Pprod * S)) = S⁻¹
    have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN_pos.ne'
    have hP_ne : Pprod ≠ 0 := hPprod_pos.ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp
  rw [hdiv, Real.log_inv, hybridAmpLLR_def]

/-- Prior activation probability $\epsilon_{k,j} = (1 + \exp(-\mathrm{LLR}_{k,j}))^{-1}$. -/
def hybridAmpPriorProb (llr : ℝ) : ℝ := (1 + Real.exp (-llr))⁻¹

/-- Definitional unfolding of `hybridAmpPriorProb`. -/
theorem hybridAmpPriorProb_def (llr : ℝ) :
    hybridAmpPriorProb llr = (1 + Real.exp (-llr))⁻¹ := by rfl

/-- Evaluation of `hybridAmpPriorProb`. -/
@[simp, grind =]
theorem hybridAmpPriorProb_apply (llr : ℝ) :
    hybridAmpPriorProb llr = (1 + Real.exp (-llr))⁻¹ := by rfl

/-- For every real log-likelihood ratio, `hybridAmpPriorProb` lies strictly inside $(0, 1)$. -/
theorem hybridAmpPriorProb_mem_Ioo (llr : ℝ) :
    hybridAmpPriorProb llr ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hybridAmpPriorProb_def, Set.mem_Ioo]
  have hexp : 0 < Real.exp (-llr) := Real.exp_pos (-llr)
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Posterior active probability $\hat{P}(x_{k,j} = \rho_k)$ given prior activation weight
$\epsilon_{k,j}$ and GAMP Gaussian pseudo-observation $(\hat{r}_{k,j}, Q^r_{k,j})$. -/
def hybridAmpPostProb (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : ℝ :=
  (1 + ((1 - eps) / eps) *
    Real.exp (-Complex.normSq rHat / Qr + Complex.normSq (rHat - (ρ : ℂ)) / Qr))⁻¹

/-- Definitional unfolding of `hybridAmpPostProb`. -/
theorem hybridAmpPostProb_def (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostProb eps ρ rHat Qr = (1 + ((1 - eps) / eps) *
      Real.exp (-Complex.normSq rHat / Qr + Complex.normSq (rHat - (ρ : ℂ)) / Qr))⁻¹ := by rfl

/-- Evaluation of `hybridAmpPostProb`. -/
@[simp, grind =]
theorem hybridAmpPostProb_apply (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostProb eps ρ rHat Qr = (1 + ((1 - eps) / eps) *
      Real.exp (-Complex.normSq rHat / Qr + Complex.normSq (rHat - (ρ : ℂ)) / Qr))⁻¹ := by rfl

/-- Whenever $\epsilon \in (0, 1)$, `hybridAmpPostProb` lies strictly inside $(0, 1)$. -/
theorem hybridAmpPostProb_mem_Ioo {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostProb eps ρ rHat Qr ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hybridAmpPostProb_def, Set.mem_Ioo]
  rcases heps with ⟨heps0, heps1⟩
  have hprod : 0 < ((1 - eps) / eps) *
      Real.exp (-Complex.normSq rHat / Qr + Complex.normSq (rHat - (ρ : ℂ)) / Qr) :=
    mul_pos (div_pos (sub_pos.mpr heps1) heps0) (Real.exp_pos _)
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Posterior mean $\mathbb{E}[x_{k,j} \mid \mathbf{y}_j; \hat{r}_{k,j}, Q^r_{k,j}] =
\rho_k \hat{P}(x_{k,j} = \rho_k)$. -/
def hybridAmpPostMean (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : ℝ :=
  ρ * hybridAmpPostProb eps ρ rHat Qr

/-- Definitional unfolding of `hybridAmpPostMean`. -/
theorem hybridAmpPostMean_def (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostMean eps ρ rHat Qr = ρ * hybridAmpPostProb eps ρ rHat Qr := by rfl

/-- Evaluation of `hybridAmpPostMean`. -/
@[simp, grind =]
theorem hybridAmpPostMean_apply (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostMean eps ρ rHat Qr = ρ * hybridAmpPostProb eps ρ rHat Qr := by rfl

/-- Posterior variance $\mathrm{Var}[x_{k,j} \mid \mathbf{y}_j; \hat{r}_{k,j}, Q^r_{k,j}] =
\rho_k^2 (\hat{P}(x_{k,j} = \rho_k) - \hat{P}(x_{k,j} = \rho_k)^2)$. -/
def hybridAmpPostVar (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : ℝ :=
  ρ ^ 2 * (hybridAmpPostProb eps ρ rHat Qr - hybridAmpPostProb eps ρ rHat Qr ^ 2)

/-- Definitional unfolding of `hybridAmpPostVar`. -/
theorem hybridAmpPostVar_def (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : hybridAmpPostVar eps ρ rHat Qr =
    ρ ^ 2 * (hybridAmpPostProb eps ρ rHat Qr - hybridAmpPostProb eps ρ rHat Qr ^ 2) := by rfl

/-- Evaluation of `hybridAmpPostVar`. -/
@[simp, grind =]
theorem hybridAmpPostVar_apply (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : hybridAmpPostVar eps ρ rHat Qr =
    ρ ^ 2 * (hybridAmpPostProb eps ρ rHat Qr - hybridAmpPostProb eps ρ rHat Qr ^ 2) := by rfl

/-- When prior activation weights $\epsilon_{k,j}$ are updated via `hybridAmpPriorProb` and
`hybridAmpLLR` for $2 \le N$ and $Q^r_i > 0$, `hybridAmpPostProb` equals the exact normalized
softmax distribution over $i \in \mathrm{Fin}\, N$, matches the Bayes posterior of the Gaussian
factor-graph likelihoods, sums to $1$, and lies strictly inside $(0, 1)$. -/
theorem hybridAmpPostProb_eq_softmax {N : ℕ} (hN : 2 ≤ N) (ρ : ℝ)
    (rHat : Fin N → ℂ) (Qr : Fin N → ℝ) (hQr : ∀ i, 0 < Qr i) :
    let eps : Fin N → ℝ := fun j ↦ hybridAmpPriorProb (hybridAmpLLR N ρ rHat Qr j)
    let post : Fin N → ℝ := fun j ↦ hybridAmpPostProb (eps j) ρ (rHat j) (Qr j)
    let w : Fin N → ℝ := fun i ↦
      Real.exp (Complex.normSq (rHat i) / Qr i - Complex.normSq (rHat i - (ρ : ℂ)) / Qr i)
    let lik : Fin N → ℝ := fun i ↦
      complexGaussianScalarPDF (rHat i) (ρ : ℂ) (Qr i) *
        ∏ j' ∈ Finset.univ.erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j')
    (∀ j : Fin N, post j = w j / ∑ i : Fin N, w i) ∧
    (∀ j : Fin N, post j = lik j / ∑ i : Fin N, lik i) ∧
    (∑ j : Fin N, post j = 1) ∧
    (∀ j : Fin N, post j ∈ Set.Ioo (0 : ℝ) 1) := by
  intro eps post w lik
  have hw_pos : ∀ i : Fin N, 0 < w i := fun i ↦ Real.exp_pos _
  have hsum_pos : 0 < ∑ i : Fin N, w i :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsoft : ∀ j : Fin N, post j = w j / ∑ i : Fin N, w i := by
    intro j
    have hne : (Finset.univ.erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
    have hS_pos : 0 < ∑ i ∈ Finset.univ.erase j, w i := Finset.sum_pos (fun i _ ↦ hw_pos i) hne
    have hexp_neg_llr :
        Real.exp (-hybridAmpLLR N ρ rHat Qr j) = ∑ i ∈ Finset.univ.erase j, w i := by
      rw [hybridAmpLLR_def, neg_neg, Real.exp_log hS_pos]
    have heps_val : eps j = (1 + ∑ i ∈ Finset.univ.erase j, w i)⁻¹ := by
      simp only [eps, hybridAmpPriorProb_def, hexp_neg_llr]
    have hodds : (1 - eps j) / eps j = ∑ i ∈ Finset.univ.erase j, w i := by
      rw [heps_val]; have hden_ne : (1 + ∑ i ∈ Finset.univ.erase j, w i) ≠ 0 := by linarith
      field_simp; ring
    have hexp_neg_j :
        Real.exp (-Complex.normSq (rHat j) / Qr j + Complex.normSq (rHat j - (ρ : ℂ)) / Qr j) =
          (w j)⁻¹ := by dsimp [w]; rw [← Real.exp_neg]; congr 1; ring
    have hsplit : (∑ i : Fin N, w i) = w j + ∑ i ∈ Finset.univ.erase j, w i :=
      (Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)).symm
    simp only [post, hybridAmpPostProb_def, hodds, hexp_neg_j, hsplit]
    have hwj_ne : w j ≠ 0 := (hw_pos j).ne'
    have htot_ne : w j + ∑ i ∈ Finset.univ.erase j, w i ≠ 0 := by linarith
    field_simp
  let P0 : ℝ := ∏ j' : Fin N, complexGaussianScalarPDF (rHat j') 0 (Qr j')
  have hP0_pos : 0 < P0 := Finset.prod_pos fun j' _ ↦ complexGaussianScalarPDF_pos _ _ (hQr j')
  have hlik_eq : ∀ i : Fin N, lik i = P0 * w i := by
    intro i
    have hsplit : P0 = complexGaussianScalarPDF (rHat i) 0 (Qr i) *
        ∏ j' ∈ Finset.univ.erase i, complexGaussianScalarPDF (rHat j') 0 (Qr j') :=
      (Finset.mul_prod_erase Finset.univ
        (fun j' ↦ complexGaussianScalarPDF (rHat j') 0 (Qr j')) (Finset.mem_univ i)).symm
    dsimp [lik]; rw [scalarPDF_active_eq_zero_mul_exp (rHat i) ρ (hQr i), hsplit]; ring
  refine ⟨hsoft, ?_, ?_, ?_⟩
  · intro j; rw [hsoft j]; simp_rw [hlik_eq, ← Finset.mul_sum]
    have hP0_ne : P0 ≠ 0 := hP0_pos.ne'; field_simp
  · simp_rw [hsoft, ← Finset.sum_div, div_self hsum_pos.ne']
  · exact fun j ↦ hybridAmpPostProb_mem_Ioo (hybridAmpPriorProb_mem_Ioo _) ρ (rHat j) (Qr j)

/-- Bernoulli Bayes' rule deriving $\hat{P}(x_{k,j} = \rho_k)$ (`a.tex:486-487`) from the
scalar complex Gaussian likelihood `complexGaussianScalarPDF` under prior
$(1 - \epsilon)\delta_0 + \epsilon\delta_\rho$ for $\epsilon \in (0, 1)$ and $Q^r > 0$. -/
theorem hybridAmpPostProb_eq_bayes_ratio {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) (rHat : ℂ) {Qr : ℝ} (hQr : 0 < Qr) :
    (eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr) /
        (eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr +
          (1 - eps) * complexGaussianScalarPDF rHat 0 Qr) =
      hybridAmpPostProb eps ρ rHat Qr := by
  rcases heps with ⟨heps0, heps1⟩
  have hp_act : 0 < complexGaussianScalarPDF rHat (ρ : ℂ) Qr :=
    complexGaussianScalarPDF_pos rHat (ρ : ℂ) hQr
  have hnum_pos : 0 < eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr := mul_pos heps0 hp_act
  have hden_pos : 0 < eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr +
      (1 - eps) * complexGaussianScalarPDF rHat 0 Qr :=
    add_pos hnum_pos (mul_pos (sub_pos.mpr heps1) (complexGaussianScalarPDF_pos rHat 0 hQr))
  have hratio : complexGaussianScalarPDF rHat 0 Qr /
      complexGaussianScalarPDF rHat (ρ : ℂ) Qr =
      Real.exp (-Complex.normSq rHat / Qr + Complex.normSq (rHat - (ρ : ℂ)) / Qr) := by
    rw [complexGaussianScalarPDF_of_pos _ _ hQr, complexGaussianScalarPDF_of_pos _ _ hQr, sub_zero]
    have hpi : Real.pi * Qr ≠ 0 := (mul_pos Real.pi_pos hQr).ne'
    rw [div_div_div_cancel_right₀ hpi, ← Real.exp_sub]
    congr 1; ring
  rw [hybridAmpPostProb_def, ← hratio]
  have hp_ne : complexGaussianScalarPDF rHat (ρ : ℂ) Qr ≠ 0 := hp_act.ne'
  have heps_ne : eps ≠ 0 := heps0.ne'
  have hden_ne : eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr +
      (1 - eps) * complexGaussianScalarPDF rHat 0 Qr ≠ 0 := hden_pos.ne'
  field_simp

/-- Binary Bernoulli posterior measure $(1 - p)\delta_0 + p\delta_\rho$ supported on
$\{0, \rho\}$ with active posterior probability `p = hybridAmpPostProb eps ρ rHat Qr`. -/
def hybridAmpPostMeasure (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) : Measure ℝ :=
  let p := hybridAmpPostProb eps ρ rHat Qr
  (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac ρ

/-- Definitional unfolding of `hybridAmpPostMeasure`. -/
theorem hybridAmpPostMeasure_def (eps ρ : ℝ) (rHat : ℂ) (Qr : ℝ) :
    hybridAmpPostMeasure eps ρ rHat Qr =
      (ENNReal.ofReal (1 - hybridAmpPostProb eps ρ rHat Qr)) • Measure.dirac 0 +
        (ENNReal.ofReal (hybridAmpPostProb eps ρ rHat Qr)) • Measure.dirac ρ := by rfl

/-- For $\epsilon \in (0, 1)$ and $Q^r > 0$, `hybridAmpPostMeasure eps ρ rHat Qr` is a
probability measure equal to the Bernoulli Bayes posterior under the scalar complex Gaussian
likelihood `complexGaussianScalarPDF rHat · Qr`, with expectation `hybridAmpPostMean eps ρ rHat Qr`
and variance `hybridAmpPostVar eps ρ rHat Qr` (`a.tex:480-482`, Eqs. 24–25). -/
theorem hybridAmpPostMeasure_expectation_and_variance {eps : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) (ρ : ℝ) (rHat : ℂ) {Qr : ℝ} (hQr : 0 < Qr) :
    let μ := hybridAmpPostMeasure eps ρ rHat Qr
    let Z := eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr +
      (1 - eps) * complexGaussianScalarPDF rHat 0 Qr
    IsProbabilityMeasure μ ∧
      μ = (ENNReal.ofReal ((1 - eps) * complexGaussianScalarPDF rHat 0 Qr / Z)) •
          Measure.dirac 0 +
        (ENNReal.ofReal (eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr / Z)) •
          Measure.dirac ρ ∧
      (∫ x, x ∂μ = hybridAmpPostMean eps ρ rHat Qr) ∧
      (∫ x, (x - hybridAmpPostMean eps ρ rHat Qr) ^ 2 ∂μ =
        hybridAmpPostVar eps ρ rHat Qr) := by
  intro μ Z
  set p := hybridAmpPostProb eps ρ rHat Qr
  have hp_bayes : eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr / Z = p :=
    hybridAmpPostProb_eq_bayes_ratio heps ρ rHat hQr
  have hZ_pos : 0 < Z :=
    add_pos (mul_pos heps.1 (complexGaussianScalarPDF_pos rHat (ρ : ℂ) hQr))
      (mul_pos (sub_pos.mpr heps.2) (complexGaussianScalarPDF_pos rHat 0 hQr))
  have h1p_bayes : (1 - eps) * complexGaussianScalarPDF rHat 0 Qr / Z = 1 - p := by
    rw [← hp_bayes, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ_pos.ne']
    dsimp only [Z]; ring
  have hμ_bayes :
      μ = (ENNReal.ofReal ((1 - eps) * complexGaussianScalarPDF rHat 0 Qr / Z)) •
          Measure.dirac 0 +
        (ENNReal.ofReal (eps * complexGaussianScalarPDF rHat (ρ : ℂ) Qr / Z)) •
          Measure.dirac ρ := by
    rw [show μ = (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac ρ
      from hybridAmpPostMeasure_def eps ρ rHat Qr, hp_bayes, h1p_bayes]
  obtain ⟨hp0, hp1⟩ := Set.mem_Ioo.mp (hybridAmpPostProb_mem_Ioo heps ρ rHat Qr)
  have h1p0 : 0 ≤ 1 - p := (sub_pos.mpr hp1).le
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac ρ
      from hybridAmpPostMeasure_def eps ρ rHat Qr]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h1p0 hp0.le, sub_add_cancel, ENNReal.ofReal_one]
  have hint : ∀ f : ℝ → ℝ,
      (∫ x, f x ∂μ) = (1 - p) * f 0 + p * f ρ := fun f ↦ by
    have hf0 : Integrable f ((ENNReal.ofReal (1 - p)) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hf1 : Integrable f ((ENNReal.ofReal p) • Measure.dirac ρ) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    change (∫ x, f x ∂((ENNReal.ofReal (1 - p)) • Measure.dirac 0 +
        (ENNReal.ofReal p) • Measure.dirac ρ)) = _
    rw [integral_add_measure hf0 hf1, integral_smul_measure, integral_smul_measure,
      integral_dirac _ (0 : ℝ), integral_dirac _ ρ, ENNReal.toReal_ofReal h1p0,
      ENNReal.toReal_ofReal hp0.le, smul_eq_mul, smul_eq_mul]
  refine ⟨hμ_prob, hμ_bayes, ?_, ?_⟩
  · rw [hint (fun x ↦ x), hybridAmpPostMean_def]; ring
  · rw [hint (fun x ↦ (x - hybridAmpPostMean eps ρ rHat Qr) ^ 2), hybridAmpPostMean_def,
      hybridAmpPostVar_def]
    ring

end LLRAndPosteriors

end Papers.arxiv_2306_15193

end
