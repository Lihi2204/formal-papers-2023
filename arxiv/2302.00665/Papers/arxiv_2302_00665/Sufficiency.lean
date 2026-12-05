module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v1), https://arxiv.org/abs/2302.00665v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.CDF
public import Papers.arxiv_2302_00665.Defs

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sufficient Conditions for Posterior Propriety in Binomial and Poisson GLMMs

Formalizes the sufficient conditions for posterior propriety under an improper uniform prior on
the fixed effects $\beta$ and proper gamma priors on the variance-component precisions $\tau_j$
for binomial, binary, and Poisson generalized linear mixed models (GLMMs).

## Main declarations

* Logistic link CDF & Poisson-to-binomial dominance: `logisticStieltjes`, `logisticMeasure`,
  `cdf_logisticMeasure`, `integrable_abs_rpow_logisticMeasure`,
  `poissonCondLik_le_const_mul_binomialCondLik`.
* Binomial & binary GLMMs with gamma priors: `theosuf_binomial_gammaPrior`,
  `isProperPosterior_binomial_gammaPrior`, `corsuf_binary_gammaPrior`.
* Poisson GLMMs with gamma priors: `suf_poisson_gammaPrior`, `isProperPosterior_poisson_gammaPrior`.

## Source correspondence

From `glmmpropriety_final.tex` (arXiv:2302.00665v1):
Section 2.1, Section 2.1.1, Section 2.2, and Appendix proofs
(`\eqref{eq:binosuf}`–`\eqref{eq:cy_poisson3}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2302_00665

/-! ### 1. Binomial PMF Bounds and Latent-Threshold Representation -/

section LatentThresholds

private lemma binomialPMF_le_of_eq_zero {m y : ℕ} {p : ℝ} (hm : 0 < m) (hy : y = 0)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomialPMF m y p ≤ 1 - p := by
  subst hy
  simp only [binomialPMF_apply, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero]
  simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hm

private lemma binomialPMF_le_of_eq_trials {m y : ℕ} {p : ℝ} (hm : 0 < m) (hy : y = m)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binomialPMF m y p ≤ p := by
  subst hy
  simp only [binomialPMF_apply, Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, one_mul,
    mul_one]
  simpa using pow_le_pow_of_le_one hp0 hp1 hm

private lemma binomialPMF_le_of_mem_Ioo {m y : ℕ} {p : ℝ} (hy1 : 1 ≤ y) (hym : y ≤ m - 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialPMF m y p ≤ (Nat.choose m y : ℝ) * p * (1 - p) := by
  have hy_pow : p ^ y ≤ p := by simpa using pow_le_pow_of_le_one hp0 hp1 hy1
  have hm_pow : (1 - p) ^ (m - y) ≤ 1 - p := by
    simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
      (by omega : 1 ≤ m - y)
  rw [binomialPMF_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul hy_pow hm_pow (pow_nonneg (sub_nonneg.mpr hp1) _) hp0)
    (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- Row-wise augmented factor $F(\eta_\ell)$ on $I_2 \cup I_{3,\mathrm{dup}}$ and
$1 - F(\eta_\ell)$ on $I_1 \cup I_3$. -/
private def augBinomialFactor {n : ℕ} (m y : Fin n → ℕ) (F : ℝ → ℝ) (η : Fin n → ℝ)
    (ℓ : Fin (n + cardI3 m y)) : ℝ :=
  Fin.addCases (fun i ↦ if y i = m i then F (η i) else 1 - F (η i))
    (fun j ↦ F (η (augRowEquiv m y j).1)) ℓ

private lemma augBinomialFactor_castAdd {n : ℕ} (m y : Fin n → ℕ) (F : ℝ → ℝ) (η : Fin n → ℝ)
    (i : Fin n) :
    augBinomialFactor m y F η (Fin.castAdd (cardI3 m y) i) =
      if y i = m i then F (η i) else 1 - F (η i) :=
  Fin.addCases_left i

private lemma augBinomialFactor_natAdd {n : ℕ} (m y : Fin n → ℕ) (F : ℝ → ℝ) (η : Fin n → ℝ)
    (j : Fin (cardI3 m y)) :
    augBinomialFactor m y F η (Fin.natAdd n j) = F (η (augRowEquiv m y j).1) :=
  Fin.addCases_right j

private lemma augBinomialFactor_nonneg {n : ℕ} (m y : Fin n → ℕ) {F : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) (η : Fin n → ℝ) (ℓ : Fin (n + cardI3 m y)) :
    0 ≤ augBinomialFactor m y F η ℓ := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ℓ
  · rw [augBinomialFactor_castAdd]
    split_ifs
    · exact (hF _).1
    · exact sub_nonneg.mpr (hF _).2
  · rw [augBinomialFactor_natAdd]
    exact (hF _).1

private lemma binomialCondLik_le_augBinomialFactor {n p r : ℕ} {q : Fin r → ℕ} {F : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (RandomIdx q) ℝ) {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (hy : ∀ i, y i ≤ m i) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    binomialCondLik F X Z m y β u ≤
      (∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) *
        ∏ ℓ : Fin (n + cardI3 m y),
          augBinomialFactor m y F (fun i ↦ (X *ᵥ β) i + (Z *ᵥ u) i) ℓ := by
  classical
  let η : Fin n → ℝ := fun i ↦ (X *ᵥ β) i + (Z *ᵥ u) i
  have hprod_split :
      (∏ ℓ : Fin (n + cardI3 m y), augBinomialFactor m y F η ℓ) =
        (∏ i : Fin n, if y i = m i then F (η i) else 1 - F (η i)) *
          ∏ i ∈ idxSetI3 m y, F (η i) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact augBinomialFactor_castAdd m y F η i
    · have heq :
          (∏ j : Fin (cardI3 m y), augBinomialFactor m y F η (Fin.natAdd n j)) =
            ∏ x : idxSetI3 m y, F (η x.1) := by
        refine Fintype.prod_equiv (augRowEquiv m y) _ _ fun j ↦ ?_
        exact augBinomialFactor_natAdd m y F η j
      rw [heq, ← Finset.prod_coe_sort (idxSetI3 m y) (fun i ↦ F (η i))]
  have hcho_prod :
      (∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) =
        ∏ i : Fin n, if i ∈ idxSetI3 m y then (Nat.choose (m i) (y i) : ℝ) else 1 := by
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  have hF_prod :
      (∏ i ∈ idxSetI3 m y, F (η i)) =
        ∏ i : Fin n, if i ∈ idxSetI3 m y then F (η i) else 1 := by
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  rw [hprod_split, hcho_prod, hF_prod, ← mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, binomialCondLik_apply]
  have hterm : ∀ i : Fin n,
      binomialPMF (m i) (y i) (F (η i)) ≤
        (if i ∈ idxSetI3 m y then (Nat.choose (m i) (y i) : ℝ) else 1) *
          (if y i = m i then F (η i) else 1 - F (η i)) *
          (if i ∈ idxSetI3 m y then F (η i) else 1) := fun i ↦ by
    by_cases hy0 : y i = 0
    · have hne : y i ≠ m i := by have := hm i; omega
      have hnot : i ∉ idxSetI3 m y := by rw [mem_idxSetI3]; omega
      simp only [hne, hnot, ↓reduceIte, mul_one, one_mul]
      exact binomialPMF_le_of_eq_zero (hm i) hy0 (hF _).1 (hF _).2
    · by_cases hym : y i = m i
      · have hnot : i ∉ idxSetI3 m y := by rw [mem_idxSetI3]; omega
        simp only [hym, hnot, ↓reduceIte, mul_one, one_mul]
        exact binomialPMF_le_of_eq_trials (hm i) rfl (hF _).1 (hF _).2
      · have hin : i ∈ idxSetI3 m y := by
          rw [mem_idxSetI3]; exact ⟨by omega, by have := hy i; omega⟩
        simp only [hym, hin, ↓reduceIte]
        have hle := binomialPMF_le_of_mem_Ioo (m := m i) (y := y i) (p := F (η i))
          (by omega) (by have := hy i; omega) (hF _).1 (hF _).2
        calc
          binomialPMF (m i) (y i) (F (η i))
              ≤ (Nat.choose (m i) (y i) : ℝ) * F (η i) * (1 - F (η i)) := hle
          _ = (Nat.choose (m i) (y i) : ℝ) * (1 - F (η i)) * F (η i) := by ring
  exact Finset.prod_le_prod₀ (fun i _ ↦ binomialPMF_nonneg _ _ (hF _).1 (hF _).2)
    fun i _ ↦ hterm i

private lemma ofReal_augBinomialFactor_le_measure {n : ℕ} (m y : Fin n → ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (η : Fin n → ℝ) (ℓ : Fin (n + cardI3 m y)) :
    ENNReal.ofReal (augBinomialFactor m y (fun x ↦ ProbabilityTheory.cdf μ x) η ℓ) ≤
      μ {δ : ℝ | augSign m y ℓ * η (augSourceIdx m y ℓ) ≤ augSign m y ℓ * δ} := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ℓ
  · rw [augBinomialFactor_castAdd, augSign_castAdd, augSourceIdx_castAdd]
    by_cases hym : y i = m i
    · simp only [hym, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff]
      rw [ProbabilityTheory.ofReal_cdf]
      rfl
    · simp only [hym, ↓reduceIte, one_mul]
      have hcompl :
          ENNReal.ofReal (1 - ProbabilityTheory.cdf μ (η i)) = μ (Set.Ioi (η i)) := by
        rw [ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg μ (η i)), ENNReal.ofReal_one,
          ProbabilityTheory.ofReal_cdf, ← prob_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
      rw [hcompl]
      exact measure_mono Set.Ioi_subset_Ici_self
  · rw [augBinomialFactor_natAdd, augSign_natAdd, augSourceIdx_natAdd]
    simp only [neg_mul, one_mul, neg_le_neg_iff]
    rw [ProbabilityTheory.ofReal_cdf]
    rfl

private lemma ofReal_prod_augBinomialFactor_le_lintegral {n : ℕ} (m y : Fin n → ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (η : Fin n → ℝ) :
    ENNReal.ofReal (∏ ℓ : Fin (n + cardI3 m y),
        augBinomialFactor m y (fun x ↦ ProbabilityTheory.cdf μ x) η ℓ) ≤
      ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
        ({δ : Fin (n + cardI3 m y) → ℝ |
          ∀ ℓ, augSign m y ℓ * η (augSourceIdx m y ℓ) ≤ augSign m y ℓ * δ ℓ}).indicator 1 δ
        ∂(Measure.pi fun _ ↦ μ) := by
  have hF : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  rw [ENNReal.ofReal_prod_of_nonneg (fun ℓ _ ↦ augBinomialFactor_nonneg m y hF η ℓ)]
  let S : Fin (n + cardI3 m y) → Set ℝ :=
    fun ℓ ↦ {δ : ℝ | augSign m y ℓ * η (augSourceIdx m y ℓ) ≤ augSign m y ℓ * δ}
  have hS_meas : ∀ ℓ, MeasurableSet (S ℓ) := fun ℓ ↦
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have hpi_eq :
      {δ : Fin (n + cardI3 m y) → ℝ |
        ∀ ℓ, augSign m y ℓ * η (augSourceIdx m y ℓ) ≤ augSign m y ℓ * δ ℓ} =
        Set.pi Set.univ S := by
    ext δ; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
  calc
    (∏ ℓ : Fin (n + cardI3 m y),
        ENNReal.ofReal (augBinomialFactor m y (fun x ↦ ProbabilityTheory.cdf μ x) η ℓ))
        ≤ ∏ ℓ : Fin (n + cardI3 m y), μ (S ℓ) :=
      Finset.prod_le_prod fun ℓ _ ↦ ofReal_augBinomialFactor_le_measure m y μ η ℓ
    _ = (Measure.pi fun _ ↦ μ) (Set.pi Set.univ S) := (Measure.pi_pi _ S).symm
    _ = ∫⁻ δ : Fin (n + cardI3 m y) → ℝ, (Set.pi Set.univ S).indicator 1 δ
          ∂(Measure.pi fun _ ↦ μ) :=
      (lintegral_indicator_one (MeasurableSet.univ_pi hS_meas)).symm
    _ = _ := by rw [hpi_eq]

/-- Latent-threshold Lebesgue integral domination of the binomial conditional likelihood
$p(y \mid \beta, u)$ under a link distribution `μ`. -/
lemma ofReal_binomialCondLik_le_lintegral_indicator {n p r : ℕ} {q : Fin r → ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (β : Fin p → ℝ) (u : RandomIdx q → ℝ) :
    ENNReal.ofReal (binomialCondLik (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y β u) ≤
      ENNReal.ofReal (∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) *
        ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
          ({δ : Fin (n + cardI3 m y) → ℝ |
            ∀ ℓ, augSign m y ℓ * ((X *ᵥ β) (augSourceIdx m y ℓ) +
              (Z *ᵥ u) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * δ ℓ}).indicator 1 δ
          ∂(Measure.pi fun _ ↦ μ) := by
  have hF_Icc : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  calc
    ENNReal.ofReal (binomialCondLik (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y β u)
        ≤ ENNReal.ofReal ((∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) *
            ∏ ℓ : Fin (n + cardI3 m y),
              augBinomialFactor m y (fun x ↦ ProbabilityTheory.cdf μ x)
                (fun i ↦ (X *ᵥ β) i + (Z *ᵥ u) i) ℓ) :=
      ENNReal.ofReal_le_ofReal (binomialCondLik_le_augBinomialFactor hF_Icc X Z hm hy β u)
    _ = ENNReal.ofReal (∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) *
          ENNReal.ofReal (∏ ℓ : Fin (n + cardI3 m y),
            augBinomialFactor m y (fun x ↦ ProbabilityTheory.cdf μ x)
              (fun i ↦ (X *ᵥ β) i + (Z *ᵥ u) i) ℓ) :=
      ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ ≤ ENNReal.ofReal (∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)) *
          ∫⁻ δ : Fin (n + cardI3 m y) → ℝ,
            ({δ : Fin (n + cardI3 m y) → ℝ |
              ∀ ℓ, augSign m y ℓ * ((X *ᵥ β) (augSourceIdx m y ℓ) +
                (Z *ᵥ u) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * δ ℓ}).indicator 1 δ
            ∂(Measure.pi fun _ ↦ μ) :=
      mul_le_mul_right (ofReal_prod_augBinomialFactor_le_lintegral m y μ _) _

end LatentThresholds

/-! ### 2. Product-Measure and Norm-Bound Helpers -/

section ProductAndBounds

/-- Tonelli factorization of $\int_{\mathbb{R}_+^r} \prod_{j=1}^r f_j(\tau_j) \, d\tau$ into
the product of 1-dimensional integrals on $(0, \infty)$. -/
lemma setLIntegral_posOrthant_prod {r : ℕ} (f : Fin r → ℝ → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    (∫⁻ τ in posOrthant r, ∏ j : Fin r, f j (τ j)) =
      ∏ j : Fin r, ∫⁻ t in Set.Ioi (0 : ℝ), f j t := by
  induction r with
  | zero =>
    have huniv : posOrthant 0 = Set.univ := by ext τ; rw [mem_posOrthant]; simp
    have h1 : (fun x : Fin 0 → ℝ ↦ ∏ j : Fin 0, f j (x j)) = fun _ ↦ 1 := by ext x; simp
    rw [huniv, setLIntegral_univ, h1, lintegral_one, volume_pi, Measure.pi_univ]
    simp
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
    have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ posOrthant r) = posOrthant (r + 1) := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, mem_posOrthant, Fin.forall_fin_succ]
      rfl
    let g : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p ↦ f 0 p.1 * ∏ k : Fin r, f k.succ (p.2 k)
    have hg_comp : ∀ τ : Fin (r + 1) → ℝ, g (e τ) = ∏ j : Fin (r + 1), f j (τ j) := by
      intro τ
      rw [Fin.prod_univ_succ]
      rfl
    rw [← hpre]
    simp_rw [← hg_comp]
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
    rw [hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g
      (Set.Ioi (0 : ℝ) ×ˢ posOrthant r)]
    dsimp [g]
    have hprod_meas : Measurable (fun τ' : Fin r → ℝ ↦ ∏ k : Fin r, f k.succ (τ' k)) :=
      Finset.measurable_prod _ fun k _ ↦ (hf k.succ).comp (measurable_pi_apply k)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ), Fin.prod_univ_succ]

/-- Block-coordinate Fubini/Tonelli factorization over `RandomIdx q → ℝ` for products of
random-effect block functions. -/
lemma lintegral_fintype_prod_randomBlocks {r : ℕ} (q : Fin r → ℕ)
    (f : (j : Fin r) → (Fin (q j) → ℝ) → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ u : RandomIdx q → ℝ, ∏ j : Fin r, f j (randomBlock u j)) =
      ∏ j : Fin r, ∫⁻ u_j : Fin (q j) → ℝ, f j u_j := by
  induction r with
  | zero =>
    have hempty : IsEmpty (RandomIdx q) := ⟨fun idx ↦ Fin.elim0 idx.1⟩
    have h1 : (fun u : RandomIdx q → ℝ ↦ ∏ j : Fin 0, f j (randomBlock u j)) = fun _ ↦ 1 := by
      ext u; simp
    rw [h1, lintegral_one, volume_pi, Measure.pi_univ]
    simp
  | succ r ih =>
    let p : RandomIdx q → Prop := fun idx ↦ idx.1 = 0
    let e₀ : {idx : RandomIdx q // p idx} ≃ Fin (q 0) :=
      { toFun := fun x ↦ Fin.cast (congrArg q x.2) x.1.2
        invFun := fun k ↦ ⟨⟨0, k⟩, rfl⟩
        left_inv := fun ⟨⟨j, k⟩, hj⟩ ↦ by dsimp [p] at hj; subst hj; rfl
        right_inv := fun _ ↦ rfl }
    let q' : Fin r → ℕ := fun k ↦ q k.succ
    let e₁ : {idx : RandomIdx q // ¬ p idx} ≃ RandomIdx q' :=
      { toFun := fun x ↦ ⟨x.1.1.pred x.2, Fin.cast (by simp [q']) x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1.succ, y.2⟩, Fin.succ_ne_zero y.1⟩
        left_inv := fun ⟨⟨j, k⟩, hj⟩ ↦ by
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
          ext <;> simp [q']
        right_inv := fun ⟨i, k⟩ ↦ by ext <;> simp [q'] }
    let Φ : (RandomIdx q → ℝ) ≃ᵐ (Fin (q 0) → ℝ) × (RandomIdx q' → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RandomIdx q ↦ ℝ) p).trans
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₀).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₁))
    have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
      have h1 : MeasurePreserving
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RandomIdx q ↦ ℝ) p)
          volume (volume.prod volume) :=
        volume_preserving_piEquivPiSubtypeProd (fun _ : RandomIdx q ↦ ℝ) p
      have h2 := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e₀).prod
        (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e₁)
      exact h2.comp h1
    have hΦ_symm_val : ∀ z : (Fin (q 0) → ℝ) × (RandomIdx q' → ℝ),
        (∏ j : Fin (r + 1), f j (randomBlock (Φ.symm z) j)) =
          f 0 z.1 * ∏ k : Fin r, f k.succ (randomBlock z.2 k) := by
      intro ⟨u₀, u'⟩
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        congr 1
    rw [← hΦ_mp.symm.lintegral_comp_emb Φ.symm.measurableEmbedding]
    simp_rw [hΦ_symm_val]
    have hprod_meas :
        Measurable (fun u' : RandomIdx q' → ℝ ↦ ∏ k : Fin r, f k.succ (randomBlock u' k)) :=
      Finset.measurable_prod _ fun k _ ↦ (hf k.succ).comp (measurable_randomBlock k)
    rw [lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih q' (fun k ↦ f k.succ) (fun k ↦ hf k.succ), Fin.prod_univ_succ]

/-- Lebesgue volume `(2 * R) ^ m` of the hypercube `[-R, R] ^ m` for `0 ≤ R`. -/
lemma volume_box_pi {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-R) R)) = ENNReal.ofReal ((2 * R) ^ m) := by
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show R - -R = 2 * R by ring, ← ENNReal.ofReal_pow (by positivity)]

private lemma pow_add_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hab : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg ha p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hb p)
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (add_nonneg ha hb) hab p
    _ = 2 ^ p * (max a b) ^ p := mul_pow _ _ _
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Power-mean bound `(∑ i, x i) ^ s ≤ |ι| ^ s * ∑ i, (x i) ^ s` for nonnegative vectors and
`0 < s`. -/
lemma rpow_sum_nonneg_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {s : ℝ} (hs : 0 < s) :
    (∑ i : ι, x i) ^ s ≤ (Fintype.card ι : ℝ) ^ s * ∑ i : ι, (x i) ^ s := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp [Real.zero_rpow hs.ne']
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hsum_le : ∑ i : ι, x i ≤ (Fintype.card ι : ℝ) * x i₀ := by
      calc
        ∑ i : ι, x i ≤ ∑ _ : ι, x i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (Fintype.card ι : ℝ) * x i₀ := by simp
    calc
      (∑ i : ι, x i) ^ s ≤ ((Fintype.card ι : ℝ) * x i₀) ^ s :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hx i) hsum_le hs.le
      _ = (Fintype.card ι : ℝ) ^ s * (x i₀) ^ s :=
        Real.mul_rpow (Nat.cast_nonneg _) (hx i₀)
      _ ≤ (Fintype.card ι : ℝ) ^ s * ∑ i : ι, (x i) ^ s :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hx i) s) (Finset.mem_univ i₀))
          (Real.rpow_nonneg (Nat.cast_nonneg _) s)

private lemma abs_matStarDelta_mulVec_sum_le {n r : ℕ} {q : Fin r → ℕ}
    (m y : Fin n → ℕ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) :
    ∃ C_Z ≥ 0, ∀ u : RandomIdx q → ℝ,
      ∑ ℓ : Fin (n + cardI3 m y), |(matStarDelta m y Z *ᵥ u) ℓ| ≤
        C_Z * √(∑ j : Fin r, randomBlockNormSq u j) := by
  refine ⟨∑ ℓ : Fin (n + cardI3 m y), √(∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx ^ 2),
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, fun u ↦ ?_⟩
  rw [Finset.sum_mul, sum_randomBlockNormSq]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hcs :
      |(matStarDelta m y Z *ᵥ u) ℓ| ^ 2 ≤
        (∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx ^ 2) *
          (∑ idx : RandomIdx q, u idx ^ 2) := by
    calc
      |(matStarDelta m y Z *ᵥ u) ℓ| ^ 2
          = (∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx * u idx) ^ 2 := by
        rw [sq_abs]; rfl
      _ ≤ (∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx ^ 2) *
            (∑ idx : RandomIdx q, u idx ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc
    |(matStarDelta m y Z *ᵥ u) ℓ| = √(|(matStarDelta m y Z *ᵥ u) ℓ| ^ 2) :=
      (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ √((∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx ^ 2) *
          (∑ idx : RandomIdx q, u idx ^ 2)) :=
      Real.sqrt_le_sqrt hcs
    _ = √(∑ idx : RandomIdx q, matStarDelta m y Z ℓ idx ^ 2) *
          √(∑ idx : RandomIdx q, u idx ^ 2) :=
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

end ProductAndBounds

/-! ### 3. Logistic Link CDF and Poisson-to-Binomial Dominance -/

section LogisticAndPoisson

/-- The standard logistic cumulative distribution function $F_L(x) = (1 + e^{-x})^{-1}$ as a
`StieltjesFunction ℝ`. -/
def logisticStieltjes : StieltjesFunction ℝ where
  toFun := Real.sigmoid
  mono' := Real.sigmoid_monotone
  right_continuous' _ := by fun_prop

/-- The standard logistic probability measure on $\mathbb{R}$ associated with
`logisticStieltjes`. -/
def logisticMeasure : Measure ℝ := logisticStieltjes.measure

/-- Probability measure instance for `logisticMeasure`. -/
instance : IsProbabilityMeasure logisticMeasure := by
  unfold logisticMeasure
  refine ⟨?_⟩
  rw [logisticStieltjes.measure_univ Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop]
  simp

@[simp]
lemma cdf_logisticMeasure (x : ℝ) : ProbabilityTheory.cdf logisticMeasure x = Real.sigmoid x := by
  have h : ProbabilityTheory.cdf logisticMeasure = logisticStieltjes :=
    ProbabilityTheory.cdf_measure_stieltjesFunction logisticStieltjes
      Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop
  rw [h]; rfl

/-- All non-negative real moments $\mathbb{E}|X|^s$ ($s \ge 0$) of the standard logistic
distribution are finite. -/
theorem integrable_abs_rpow_logisticMeasure {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t : ℝ ↦ |t| ^ s) logisticMeasure := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [Real.rpow_zero]
    exact integrable_const 1
  · refine ⟨(by fun_prop : Measurable fun t : ℝ ↦ |t| ^ s).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg t) s)]
    have hlayer :
        (∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ s) ∂logisticMeasure) =
          ∫⁻ r in Set.Ioi (0 : ℝ),
            logisticMeasure {t : ℝ | r < |t|} * ENNReal.ofReal (s * r ^ (s - 1)) := by
      have heq :
          (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ s)) =
            fun t : ℝ ↦ ENNReal.ofReal (∫ r in (0 : ℝ)..|t|, s * r ^ (s - 1)) := by
        ext t; congr 1
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith), sub_zero, show s - 1 + 1 = s by ring,
          mul_div_cancel₀ _ hs_pos.ne']
      rw [heq]
      refine lintegral_comp_eq_lintegral_meas_lt_mul logisticMeasure
        (Filter.Eventually.of_forall fun t ↦ abs_nonneg t) (by fun_prop)
        (fun r _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
          mul_nonneg hs_pos.le (Real.rpow_nonneg hr.le _))
    have htail : ∀ r : ℝ, 0 < r →
        logisticMeasure {t : ℝ | r < |t|} ≤ ENNReal.ofReal (2 * Real.exp (-r)) := by
      intro r hr
      have hsub : {t : ℝ | r < |t|} ⊆ Set.Iic (-r) ∪ Set.Ioi r := by
        intro t ht
        rcases lt_or_ge t 0 with hneg | hnn
        · left; simp only [Set.mem_ofPred_eq, abs_of_neg hneg] at ht; exact le_neg.mp ht.le
        · right; simp only [Set.mem_ofPred_eq, abs_of_nonneg hnn] at ht; exact ht
      have h1 : logisticMeasure (Set.Iic (-r)) = ENNReal.ofReal (Real.sigmoid (-r)) := by
        rw [← ProbabilityTheory.ofReal_cdf logisticMeasure (-r), cdf_logisticMeasure]
      have h2 : logisticMeasure (Set.Ioi r) = ENNReal.ofReal (Real.sigmoid (-r)) := by
        rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
          ← ProbabilityTheory.ofReal_cdf logisticMeasure r, cdf_logisticMeasure,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.sigmoid_nonneg r), Real.sigmoid_neg]
      have hsig_le : Real.sigmoid (-r) ≤ Real.exp (-r) := by
        rw [Real.sigmoid_def, neg_neg]
        calc
          (1 + Real.exp r)⁻¹ ≤ (Real.exp r)⁻¹ :=
            inv_anti₀ (Real.exp_pos r) (by linarith)
          _ = Real.exp (-r) := (Real.exp_neg r).symm
      calc
        logisticMeasure {t : ℝ | r < |t|}
            ≤ logisticMeasure (Set.Iic (-r)) + logisticMeasure (Set.Ioi r) :=
          (measure_mono hsub).trans (measure_union_le _ _)
        _ = ENNReal.ofReal (2 * Real.sigmoid (-r)) := by
          rw [h1, h2, ← ENNReal.ofReal_add (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)]
          congr 1; ring
        _ ≤ ENNReal.ofReal (2 * Real.exp (-r)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
    rw [hlayer]
    calc
      (∫⁻ r in Set.Ioi (0 : ℝ),
          logisticMeasure {t : ℝ | r < |t|} * ENNReal.ofReal (s * r ^ (s - 1)))
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (2 * s) * ENNReal.ofReal (r ^ (s - 1) * Real.exp (-1 * r)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        calc
          logisticMeasure {t : ℝ | r < |t|} * ENNReal.ofReal (s * r ^ (s - 1))
              ≤ ENNReal.ofReal (2 * Real.exp (-r)) * ENNReal.ofReal (s * r ^ (s - 1)) :=
            mul_le_mul_left (htail r hr) _
          _ = ENNReal.ofReal (2 * s) * ENNReal.ofReal (r ^ (s - 1) * Real.exp (-1 * r)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              show (-r : ℝ) = -1 * r by ring]
            congr 1; ring
      _ = ENNReal.ofReal (2 * s) *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (s - 1) * Real.exp (-1 * r)) :=
        lintegral_const_mul _ (by fun_prop)
      _ < ⊤ := by
        rw [lintegral_rpow_mul_exp_neg_mul_Ioi_eq hs_pos zero_lt_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma one_add_exp_pow_le_exp_exp (M : ℕ) (w : ℝ) :
    (1 + Real.exp w) ^ M ≤ ((max M 1 : ℕ) : ℝ) ^ M * Real.exp (Real.exp w) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [Real.one_le_exp (Real.exp_pos w).le]
  · have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM)
    have hmax : max M 1 = M := Nat.max_eq_left (Nat.pos_of_ne_zero hM)
    rw [hmax]
    have hstep : 1 + Real.exp w ≤ (M : ℝ) * Real.exp (Real.exp w / M) := by
      calc
        1 + Real.exp w ≤ (M : ℝ) * (1 + Real.exp w / M) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
          linarith
        _ ≤ (M : ℝ) * Real.exp (Real.exp w / M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.add_one_le_exp (Real.exp w / M)]
    calc
      (1 + Real.exp w) ^ M ≤ ((M : ℝ) * Real.exp (Real.exp w / M)) ^ M :=
        pow_le_pow_left₀ (by positivity) hstep M
      _ = (M : ℝ) ^ M * (Real.exp (Real.exp w / M)) ^ M := mul_pow _ _ _
      _ = (M : ℝ) ^ M * Real.exp (Real.exp w) := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

/-- Pointwise domination of the log-link Poisson GLMM conditional likelihood by a nonnegative
constant times the logistic-link binomial GLMM conditional likelihood with pseudo-trial counts
`poissonPseudoTrials y`. -/
lemma poissonCondLik_le_const_mul_binomialCondLik {n p r : ℕ} {q : Fin r → ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ) :
    ∃ C ≥ 0, ∀ (β : Fin p → ℝ) (u : RandomIdx q → ℝ),
      poissonCondLik X Z y β u ≤
        C * binomialCondLik (fun x ↦ ProbabilityTheory.cdf logisticMeasure x)
          X Z (poissonPseudoTrials y) y β u := by
  let m := poissonPseudoTrials y
  let B : ℝ := ∏ i : Fin n, ((Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ))
  let D : ℝ := ∏ i : Fin n, ((m i : ℝ) ^ m i)
  refine ⟨B * D, mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _), fun β u ↦ ?_⟩
  rw [poissonCondLik_apply, binomialCondLik_apply, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin n,
      poissonPMF (y i) (Real.exp ((X *ᵥ β) i + (Z *ᵥ u) i)) ≤
        ((Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ)) *
          ((m i : ℝ) ^ m i) *
          binomialPMF (m i) (y i)
            (ProbabilityTheory.cdf logisticMeasure ((X *ᵥ β) i + (Z *ᵥ u) i)) := fun i ↦ by
    have hyi : y i ≤ m i := le_poissonPseudoTrials y i
    let η : ℝ := (X *ᵥ β) i + (Z *ᵥ u) i
    have hexp_bound : (1 + Real.exp η) ^ m i ≤ (m i : ℝ) ^ m i * Real.exp (Real.exp η) := by
      have h := one_add_exp_pow_le_exp_exp (max (Finset.univ.sup y) 1) η
      rwa [Nat.max_eq_left (le_max_right _ _)] at h
    have hcho :
        (Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ) *
            (Nat.choose (m i) (y i) : ℝ) =
          1 / (Nat.factorial (y i) : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hyi
      have h2 :
          (Nat.choose (m i) (y i) : ℝ) * (Nat.factorial (y i) : ℝ) *
            (Nat.factorial (m i - y i) : ℝ) = (Nat.factorial (m i) : ℝ) := by
        exact_mod_cast h1
      have hfy : (Nat.factorial (y i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : (Nat.factorial (m i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfy, hfm]
      linarith [h2]
    have hsig_pow :
        Real.sigmoid η ^ y i * (1 - Real.sigmoid η) ^ (m i - y i) =
          Real.exp (η * (y i : ℝ)) / (1 + Real.exp η) ^ m i := by
      have hsig1 : Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
        rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
      rw [hsig1, one_sub_div (by positivity), add_sub_cancel_right, div_pow, div_pow, one_pow,
        div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hyi, ← Real.exp_nat_mul,
        mul_comm (y i : ℝ) η]
    rw [poissonPMF_apply, binomialPMF_apply, cdf_logisticMeasure]
    change Real.exp (-Real.exp η) * Real.exp η ^ y i / (Nat.factorial (y i) : ℝ) ≤
      (Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ) * (m i : ℝ) ^ m i *
        ((Nat.choose (m i) (y i) : ℝ) * Real.sigmoid η ^ y i *
          (1 - Real.sigmoid η) ^ (m i - y i))
    rw [mul_assoc ((Nat.choose (m i) (y i) : ℝ)), hsig_pow]
    have h1 :
        Real.exp (-Real.exp η) * Real.exp η ^ y i / (Nat.factorial (y i) : ℝ) =
          (1 / (Nat.factorial (y i) : ℝ)) * (Real.exp (η * (y i : ℝ)) / Real.exp (Real.exp η)) := by
      rw [Real.exp_neg, ← Real.exp_nat_mul, mul_comm (y i : ℝ) η]; ring
    rw [h1, ← hcho]
    have h2 :
        (1 / (Nat.factorial (m i) : ℝ)) * (Nat.choose (m i) (y i) : ℝ) *
            (Nat.factorial (m i - y i) : ℝ) * (Real.exp (η * (y i : ℝ)) / Real.exp (Real.exp η)) ≤
          (1 / (Nat.factorial (m i) : ℝ)) * (Nat.choose (m i) (y i) : ℝ) *
            (Nat.factorial (m i - y i) : ℝ) *
            ((m i : ℝ) ^ m i * (Real.exp (η * (y i : ℝ)) / (1 + Real.exp η) ^ m i)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_div_assoc', div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      calc
        Real.exp (η * (y i : ℝ)) * (1 + Real.exp η) ^ m i
            ≤ Real.exp (η * (y i : ℝ)) * ((m i : ℝ) ^ m i * Real.exp (Real.exp η)) :=
          mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
        _ ≤ (m i : ℝ) ^ m i * Real.exp (η * (y i : ℝ)) * Real.exp (Real.exp η) :=
          le_of_eq (by ring)
    calc
      (Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ) *
          (Nat.choose (m i) (y i) : ℝ) * (Real.exp (η * (y i : ℝ)) / Real.exp (Real.exp η))
          = (1 / (Nat.factorial (m i) : ℝ)) * (Nat.choose (m i) (y i) : ℝ) *
              (Nat.factorial (m i - y i) : ℝ) *
              (Real.exp (η * (y i : ℝ)) / Real.exp (Real.exp η)) := by ring
      _ ≤ (1 / (Nat.factorial (m i) : ℝ)) * (Nat.choose (m i) (y i) : ℝ) *
            (Nat.factorial (m i - y i) : ℝ) *
            ((m i : ℝ) ^ m i * (Real.exp (η * (y i : ℝ)) / (1 + Real.exp η) ^ m i)) := h2
      _ = (Nat.factorial (m i - y i) : ℝ) / (Nat.factorial (m i) : ℝ) * (m i : ℝ) ^ m i *
            ((Nat.choose (m i) (y i) : ℝ) *
              (Real.exp (η * (y i : ℝ)) / (1 + Real.exp η) ^ m i)) := by
        ring
  dsimp only [m] at hterm ⊢
  exact Finset.prod_le_prod₀ (fun i _ ↦ poissonPMF_nonneg (y i) (Real.exp_pos _).le)
    fun i _ ↦ hterm i

end LogisticAndPoisson

/-! ### 4. Main Sufficiency Theorems -/

section MainSufficiency

/-- Three-fold Tonelli swap moving the innermost integral `∫⁻ c` past a set-restricted outer
integral `∫⁻ a in s` and middle integral `∫⁻ b`. -/
lemma lintegral_triple_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite κ] (s : Set α)
    (g : α → β → γ → ℝ≥0∞) (hg : Measurable (fun x : (α × β) × γ ↦ g x.1.1 x.1.2 x.2)) :
    (∫⁻ a in s, ∫⁻ b, ∫⁻ c, g a b c ∂κ ∂ν ∂μ) =
      ∫⁻ c, ∫⁻ a in s, ∫⁻ b, g a b c ∂ν ∂μ ∂κ := by
  have h1 : ∀ a : α, (∫⁻ b, ∫⁻ c, g a b c ∂κ ∂ν) = ∫⁻ c, ∫⁻ b, g a b c ∂ν ∂κ := fun a ↦ by
    have ha : Measurable (fun p : β × γ ↦ g a p.1 p.2) :=
      hg.comp (((measurable_const (a := a)).prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_lintegral_swap ha.aemeasurable
  simp_rw [h1]
  have hmid : Measurable (fun p : α × γ ↦ ∫⁻ b, g p.1 b p.2 ∂ν) := by
    let φ : (α × γ) × β → (α × β) × γ := fun z ↦ ((z.1.1, z.2), z.1.2)
    have hφ : Measurable φ :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    exact (hg.comp hφ).lintegral_prod_right' (ν := ν)
  have hmid' : Measurable (Function.uncurry fun x c ↦ ∫⁻ b, g x b c ∂ν) := hmid
  exact lintegral_lintegral_swap (μ := μ.restrict s) (ν := κ) hmid'.aemeasurable

/-- Joint measurability of `binomialCondLik F X Z m y` in `(β, u)` when `F` is measurable. -/
lemma measurable_binomialCondLik {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) :
    Measurable (Function.uncurry fun (β : Fin p → ℝ) (u : RandomIdx q → ℝ) ↦
      binomialCondLik F X Z m y β u) := by
  simp only [binomialCondLik_apply, binomialPMF_apply]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hFl : Measurable fun x : (Fin p → ℝ) × (RandomIdx q → ℝ) ↦
      F ((X *ᵥ x.1) i + (Z *ᵥ x.2) i) := by
    refine hF_meas.comp ?_
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun c _ ↦
        measurable_const.mul ((measurable_pi_apply c).comp measurable_fst)).add
      (Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp measurable_snd))
  fun_prop

private lemma marginalConstBinomialWithPrior_eq_lintegral_prod {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) {π : (Fin r → ℝ) → ℝ} (hπ_meas : Measurable π) :
    marginalConstBinomialWithPrior F X Z m y π =
      ∫⁻ u : RandomIdx q → ℝ,
        (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
          (∫⁻ τ in posOrthant r,
            ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
              π τ)) := by
  let gaussClosed (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
    (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
      ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)
  have hgauss_meas : Measurable (Function.uncurry gaussClosed) := by
    unfold Function.uncurry gaussClosed
    have hnorm := measurable_randomBlockNormSq (q := q)
    fun_prop
  have hlik_meas := measurable_binomialCondLik hF_meas X Z m y
  rw [marginalConstBinomialWithPrior_apply]
  have hg_meas : Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
      ENNReal.ofReal (binomialCondLik F X Z m y x.1.2 x.2 * gaussClosed x.1.1 x.2 * π x.1.1)) :=
    Measurable.ennreal_ofReal
      (((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (hπ_meas.comp (measurable_fst.comp measurable_fst)))
  have hg_eq :
      (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (binomialCondLik F X Z m y β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) =
        ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u * gaussClosed τ u * π τ) := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
    dsimp only [gaussClosed]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  rw [hg_eq, lintegral_triple_swap volume volume volume (posOrthant r)
    (fun τ β u ↦ ENNReal.ofReal (binomialCondLik F X Z m y β u * gaussClosed τ u * π τ)) hg_meas]
  refine lintegral_congr fun u ↦ ?_
  have hβ_lik_meas : Measurable fun β : Fin p → ℝ ↦
      ENNReal.ofReal (binomialCondLik F X Z m y β u) :=
    (hlik_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hrhs_u :
      (∫⁻ τ in posOrthant r,
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
          π τ)) =
        ∫⁻ τ in posOrthant r, ENNReal.ofReal (gaussClosed τ u * π τ) := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    dsimp only [gaussClosed]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  have htau_meas : Measurable fun τ : Fin r → ℝ ↦ ENNReal.ofReal (gaussClosed τ u * π τ) :=
    ((hgauss_meas.comp (measurable_id.prodMk measurable_const)).mul hπ_meas).ennreal_ofReal
  rw [hrhs_u, ← lintegral_const_mul _ htau_meas]
  refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
  rw [← lintegral_mul_const _ hβ_lik_meas]
  refine lintegral_congr fun β ↦ ?_
  have hlik_nn : 0 ≤ binomialCondLik F X Z m y β u :=
    binomialCondLik_nonneg hF_Icc X Z m y β u
  rw [mul_assoc (binomialCondLik F X Z m y β u), ENNReal.ofReal_mul hlik_nn]

private lemma lintegral_gauss_mul_gammaPowerPrior {r : ℕ} {q : Fin r → ℕ}
    {a b : Fin r → ℝ} (ha : ∀ j, 0 < a j + (q j : ℝ) / 2) (hb : ∀ j, 0 < b j)
    (u : RandomIdx q → ℝ) :
    (∫⁻ τ in posOrthant r,
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
        gammaPowerPrior a b τ)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
        ∏ j : Fin r, ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2) *
          (b j + randomBlockNormSq u j / 2) ^ (-(a j + (q j : ℝ) / 2))) := by
  let f_j (j : Fin r) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (t ^ (a j + (q j : ℝ) / 2 - 1) *
      Real.exp (-(b j + randomBlockNormSq u j / 2) * t))
  have hf_meas : ∀ j : Fin r, Measurable (f_j j) := fun j ↦
    ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  have hcongr :
      (∫⁻ τ in posOrthant r,
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
          gammaPowerPrior a b τ)) =
        ∫⁻ τ in posOrthant r,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
            ∏ j : Fin r, f_j j (τ j) := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    have hτj := (mem_posOrthant τ).mp hτ
    rw [multivariateGaussianPDFReal_blockDiagCov q hτj u, gammaPowerPrior_apply, mul_assoc,
      ← Finset.prod_mul_distrib,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _)))]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [f_j]; congr 1
    calc
      (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * (∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2) / 2) *
          ((τ j) ^ (a j - 1) * Real.exp (-τ j * b j))
          = ((τ j) ^ (a j - 1) * (τ j) ^ ((q j : ℝ) / 2)) *
              (Real.exp (-τ j * b j) *
                Real.exp (-τ j * (∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2) / 2)) := by ring
      _ = (τ j) ^ (a j + (q j : ℝ) / 2 - 1) *
            Real.exp (-(b j + (∑ k : Fin (q j), (u ⟨j, k⟩) ^ 2) / 2) * τ j) := by
        rw [← Real.rpow_add (hτj j), ← Real.exp_add]
        congr 2 <;> ring
  have hprod_f : Measurable (fun τ : Fin r → ℝ ↦ ∏ j : Fin r, f_j j (τ j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hf_meas j).comp (measurable_pi_apply j)
  rw [hcongr, lintegral_const_mul (ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)))
    hprod_f]
  congr 1
  rw [setLIntegral_posOrthant_prod f_j hf_meas]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hc : 0 < b j + randomBlockNormSq u j / 2 := by
    linarith [randomBlockNormSq_nonneg u j, hb j]
  dsimp only [f_j]
  rw [lintegral_rpow_mul_exp_neg_mul_Ioi_eq (ha j) hc, mul_comm]

private lemma lintegral_student_prod_moment_lt_top {p r : ℕ} {q : Fin r → ℕ}
    (hq : ∀ j, 0 < q j) {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j) :
    let kern : (j : Fin r) → (Fin (q j) → ℝ) → ℝ≥0∞ := fun j u_j ↦
      ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2) *
        (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)))
    (∫⁻ u : RandomIdx q → ℝ, ∏ j : Fin r, kern j (randomBlock u j)) < ⊤ ∧
      ∀ j₀ : Fin r,
        (∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
            ∏ j : Fin r, kern j (randomBlock u j)) < ⊤ := by
  intro kern
  have hsum_meas : ∀ j : Fin r,
      Measurable (fun u_j : Fin (q j) → ℝ ↦ ∑ k : Fin (q j), (u_j k) ^ 2) :=
    fun j ↦ Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
  have hkern_meas : ∀ j : Fin r, Measurable (kern j) := fun j ↦
    (measurable_const.mul ((measurable_const.add
      ((hsum_meas j).div_const 2)).pow_const _)).ennreal_ofReal
  have hkern_lt_top : ∀ j : Fin r, (∫⁻ u_j : Fin (q j) → ℝ, kern j u_j) < ⊤ := by
    intro j
    have ha0 : ((0 : ℕ) : ℝ) / 2 < a j := by
      have : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
      linarith [ha j]
    have hα : 0 < a j + (q j : ℝ) / 2 := by
      have hqj : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq j)
      linarith [ha0]
    have hΓ_nn : 0 ≤ Real.Gamma (a j + (q j : ℝ) / 2) := (Real.Gamma_pos_of_pos hα).le
    have hsub_meas : Measurable (fun u_j : Fin (q j) → ℝ ↦
        ENNReal.ofReal ((1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ (((0 : ℕ) : ℝ) / 2) *
          (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)))) :=
      (((measurable_const.add (hsum_meas j)).pow_const _).mul
        ((measurable_const.add ((hsum_meas j).div_const 2)).pow_const _)).ennreal_ofReal
    have heq : (∫⁻ u_j : Fin (q j) → ℝ, kern j u_j) =
        ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2)) *
          ∫⁻ u_j : Fin (q j) → ℝ,
            ENNReal.ofReal ((1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ (((0 : ℕ) : ℝ) / 2) *
              (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2))) := by
      rw [← lintegral_const_mul _ hsub_meas]
      refine lintegral_congr fun u_j ↦ ?_
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, kern]
      exact ENNReal.ofReal_mul hΓ_nn
    rw [heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_student_kernel_lt_top (p := 0) (hq j) (hb j) ha0)
  refine ⟨?_, ?_⟩
  · rw [lintegral_fintype_prod_randomBlocks q kern hkern_meas]
    exact ENNReal.prod_lt_top fun j _ ↦ hkern_lt_top j
  · intro j₀
    let kern' (j : Fin r) (u_j : Fin (q j) → ℝ) : ℝ≥0∞ :=
      if j = j₀ then ENNReal.ofReal ((∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2)) * kern j u_j
      else kern j u_j
    have hkern'_meas : ∀ j : Fin r, Measurable (kern' j) := fun j ↦ by
      dsimp [kern']; split_ifs
      · exact ((hsum_meas j).pow_const _).ennreal_ofReal.mul (hkern_meas j)
      · exact hkern_meas j
    have hmul_eq : ∀ u : RandomIdx q → ℝ,
        ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
            ∏ j : Fin r, kern j (randomBlock u j) =
          ∏ j : Fin r, kern' j (randomBlock u j) := fun u ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      dsimp [kern']
      simp only [↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)).symm
    simp_rw [hmul_eq]
    rw [lintegral_fintype_prod_randomBlocks q kern' hkern'_meas]
    refine ENNReal.prod_lt_top fun j _ ↦ ?_
    dsimp [kern']
    split_ifs with hjj
    · subst hjj
      have hα : 0 < a j + (q j : ℝ) / 2 := by
        have : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
        have hqj : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq j)
        linarith [ha j]
      have hΓ_nn : 0 ≤ Real.Gamma (a j + (q j : ℝ) / 2) := (Real.Gamma_pos_of_pos hα).le
      have hsub_meas : Measurable (fun u_j : Fin (q j) → ℝ ↦
          ENNReal.ofReal ((1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) *
            (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)))) :=
        (((measurable_const.add (hsum_meas j)).pow_const _).mul
          ((measurable_const.add ((hsum_meas j).div_const 2)).pow_const _)).ennreal_ofReal
      have hle_j :
          (∫⁻ u_j : Fin (q j) → ℝ,
            ENNReal.ofReal ((∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2)) * kern j u_j) ≤
            ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2)) *
              ∫⁻ u_j : Fin (q j) → ℝ,
                ENNReal.ofReal ((1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) *
                  (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2))) := by
        rw [← lintegral_const_mul _ hsub_meas]
        refine lintegral_mono fun u_j ↦ ?_
        dsimp [kern]
        have hsum_nn : 0 ≤ ∑ k : Fin (q j), (u_j k) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hpow_le : (∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) ≤
            (1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) :=
          Real.rpow_le_rpow hsum_nn (by linarith) (by positivity)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hsum_nn _), ← ENNReal.ofReal_mul hΓ_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac_nn : 0 ≤ Real.Gamma (a j + (q j : ℝ) / 2) *
            (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)) :=
          mul_nonneg hΓ_nn (Real.rpow_nonneg (by linarith [hb j]) _)
        calc
          (∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) *
              (Real.Gamma (a j + (q j : ℝ) / 2) *
                (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)))
              ≤ (1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) *
                  (Real.Gamma (a j + (q j : ℝ) / 2) *
                    (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right hpow_le hfac_nn
          _ = Real.Gamma (a j + (q j : ℝ) / 2) *
                ((1 + ∑ k : Fin (q j), (u_j k) ^ 2) ^ ((p : ℝ) / 2) *
                  (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2))) := by
            ring
      exact lt_of_le_of_lt hle_j (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_student_kernel_lt_top (hq j) (hb j) (ha j)))
    · exact hkern_lt_top j

/-- Sufficient conditions for posterior propriety for binomial GLMMs with an improper uniform
prior on $\beta$ and gamma priors on $\tau_j$. -/
theorem theosuf_binomial_gammaPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hX : Function.Injective X.mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y X = 0)
    {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ p) μ) :
    marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a b < ⊤ := by
  let F : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf μ x
  have hF_meas : Measurable F := (ProbabilityTheory.monotone_cdf μ).measurable
  have hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  let k := cardI3 m y
  let μ_aug : Measure (Fin (n + k) → ℝ) := Measure.pi fun _ ↦ μ
  obtain ⟨L, hL_pos, hL_bound⟩ :=
    chen_shao_norm_bound (matStarDelta m y X) (injective_mulVec_matStarDelta hX) he
  obtain ⟨C_Z, hCZ_nn, hCZ_bound⟩ := abs_matStarDelta_mulVec_sum_le m y Z
  let C_cho : ℝ := ∏ i ∈ idxSetI3 m y, (Nat.choose (m i) (y i) : ℝ)
  have hC_cho_nn : 0 ≤ C_cho := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let K₀ : ℝ := (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) * C_cho
  let R (u : RandomIdx q → ℝ) (δ : Fin (n + k) → ℝ) : ℝ :=
    L * ((∑ ℓ : Fin (n + k), |δ ℓ|) + C_Z * √(∑ j : Fin r, randomBlockNormSq u j))
  have hR_nn : ∀ u δ, 0 ≤ R u δ := fun u δ ↦ by dsimp [R]; positivity
  let E : Set (((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + k) → ℝ)) :=
    {x | ∀ ℓ : Fin (n + k), augSign m y ℓ * ((X *ᵥ x.1.1) (augSourceIdx m y ℓ) +
      (Z *ᵥ x.1.2) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * x.2 ℓ}
  have hE_meas : MeasurableSet E := by
    have hE_eq :
        E = ⋂ ℓ : Fin (n + k),
          {x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + k) → ℝ) |
            augSign m y ℓ * ((X *ᵥ x.1.1) (augSourceIdx m y ℓ) +
              (Z *ᵥ x.1.2) (augSourceIdx m y ℓ)) ≤ augSign m y ℓ * x.2 ℓ} := by
      ext x; simp [E]
    rw [hE_eq]
    refine MeasurableSet.iInter fun ℓ : Fin (n + k) ↦ measurableSet_le ?_ ?_
    · have hX_m : Measurable fun x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + k) → ℝ) ↦
          (X *ᵥ x.1.1) (augSourceIdx m y ℓ) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun c _ ↦
          measurable_const.mul ((@measurable_pi_apply (Fin p) (fun _ ↦ ℝ) _ c).comp
            (measurable_fst.comp measurable_fst))
      have hZ_m : Measurable fun x : ((Fin p → ℝ) × (RandomIdx q → ℝ)) × (Fin (n + k) → ℝ) ↦
          (Z *ᵥ x.1.2) (augSourceIdx m y ℓ) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul ((@measurable_pi_apply (RandomIdx q) (fun _ ↦ ℝ) _ idx).comp
            (measurable_snd.comp measurable_fst))
      exact measurable_const.mul (hX_m.add hZ_m)
    · exact measurable_const.mul
        ((@measurable_pi_apply (Fin (n + k)) (fun _ ↦ ℝ) _ ℓ).comp measurable_snd)
  have hbox_sub : ∀ (u : RandomIdx q → ℝ) (δ : Fin (n + k) → ℝ),
      {β : Fin p → ℝ | ((β, u), δ) ∈ E} ⊆
        Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (-R u δ) (R u δ)) := by
    intro u δ β hβ j _
    have hlin : ∀ ℓ : Fin (n + k),
        (matStarDelta m y X *ᵥ β) ℓ ≤ augSign m y ℓ * δ ℓ - (matStarDelta m y Z *ᵥ u) ℓ := by
      intro ℓ
      have hℓ := hβ ℓ
      rw [matStarDelta_mulVec_apply, matStarDelta_mulVec_apply]
      linarith
    have hβj := hL_bound β _ hlin j
    have hsum :
        (∑ ℓ : Fin (n + k), |augSign m y ℓ * δ ℓ - (matStarDelta m y Z *ᵥ u) ℓ|) ≤
          (∑ ℓ : Fin (n + k), |δ ℓ|) + C_Z * √(∑ j : Fin r, randomBlockNormSq u j) := by
      calc
        (∑ ℓ : Fin (n + k), |augSign m y ℓ * δ ℓ - (matStarDelta m y Z *ᵥ u) ℓ|)
            ≤ ∑ ℓ : Fin (n + k), (|δ ℓ| + |(matStarDelta m y Z *ᵥ u) ℓ|) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          calc
            |augSign m y ℓ * δ ℓ - (matStarDelta m y Z *ᵥ u) ℓ|
                ≤ |augSign m y ℓ * δ ℓ| + |(matStarDelta m y Z *ᵥ u) ℓ| := abs_sub _ _
            _ = |δ ℓ| + |(matStarDelta m y Z *ᵥ u) ℓ| := by rw [abs_mul, abs_augSign, one_mul]
        _ = (∑ ℓ : Fin (n + k), |δ ℓ|) + ∑ ℓ : Fin (n + k), |(matStarDelta m y Z *ᵥ u) ℓ| :=
          Finset.sum_add_distrib
        _ ≤ (∑ ℓ : Fin (n + k), |δ ℓ|) + C_Z * √(∑ j : Fin r, randomBlockNormSq u j) :=
          add_le_add le_rfl (hCZ_bound u)
    exact abs_le.mp (hβj.trans (mul_le_mul_of_nonneg_left hsum hL_pos.le))
  have hβ_bound : ∀ u : RandomIdx q → ℝ,
      (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) ≤
        ENNReal.ofReal C_cho * ∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal ((2 * R u δ) ^ p) ∂μ_aug := by
    intro u
    have hE_ind_meas :
        Measurable (fun q_pair : (Fin p → ℝ) × (Fin (n + k) → ℝ) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((q_pair.1, u), q_pair.2)) :=
      (measurable_const.indicator hE_meas).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    calc
      (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u))
          ≤ ∫⁻ β : Fin p → ℝ,
              ENNReal.ofReal C_cho *
                ∫⁻ δ : Fin (n + k) → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ) ∂μ_aug :=
        lintegral_mono fun β ↦ ofReal_binomialCondLik_le_lintegral_indicator μ X Z hm hy β u
      _ = ENNReal.ofReal C_cho *
            ∫⁻ β : Fin p → ℝ,
              ∫⁻ δ : Fin (n + k) → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ) ∂μ_aug :=
        lintegral_const_mul _ (hE_ind_meas.lintegral_prod_right' (ν := μ_aug))
      _ = ENNReal.ofReal C_cho *
            ∫⁻ δ : Fin (n + k) → ℝ,
              (∫⁻ β : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) ∂μ_aug := by
        rw [lintegral_lintegral_swap hE_ind_meas.aemeasurable]
      _ ≤ ENNReal.ofReal C_cho *
            ∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal ((2 * R u δ) ^ p) ∂μ_aug := by
        refine mul_le_mul_right (lintegral_mono fun δ ↦ ?_) _
        have hslice_meas : MeasurableSet {β : Fin p → ℝ | ((β, u), δ) ∈ E} :=
          hE_meas.preimage ((measurable_id.prodMk measurable_const).prodMk measurable_const)
        have hind_eq :
            (fun β : Fin p → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((β, u), δ)) =
              {β : Fin p → ℝ | ((β, u), δ) ∈ E}.indicator 1 := by
          ext β; by_cases h : ((β, u), δ) ∈ E <;> simp [h]
        rw [hind_eq, lintegral_indicator_one hslice_meas]
        exact (measure_mono (hbox_sub u δ)).trans_eq (volume_box_pi (hR_nn u δ))
  let M_δ : ℝ≥0∞ :=
    ∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal ((4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p) ∂μ_aug
  have hM_δ_lt_top : M_δ < ⊤ := by
    by_cases hp : p = 0
    · subst hp; simp only [pow_zero, ENNReal.ofReal_one, M_δ, lintegral_const, measure_univ,
        one_mul, ENNReal.one_lt_top]
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      let C_δ : ℝ := (4 * L * ((n + k : ℕ) : ℝ)) ^ p
      have hC_δ_nn : 0 ≤ C_δ := by positivity
      have hcoord_meas : ∀ ℓ : Fin (n + k),
          Measurable (fun δ : Fin (n + k) → ℝ ↦ ENNReal.ofReal (|δ ℓ| ^ p)) := fun ℓ ↦
        ((@measurable_pi_apply (Fin (n + k)) (fun _ ↦ ℝ) _ ℓ).norm.pow_const p).ennreal_ofReal
      have hcoord_lt_top : ∀ ℓ : Fin (n + k),
          (∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal (|δ ℓ| ^ p) ∂μ_aug) < ⊤ := by
        intro ℓ
        have heval :
            (∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal (|δ ℓ| ^ p) ∂μ_aug) =
              ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ p) ∂μ := by
          calc
            (∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal (|δ ℓ| ^ p) ∂μ_aug)
                = ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ p) ∂Measure.map (Function.eval ℓ) μ_aug :=
              (lintegral_map ((measurable_norm.pow_const p).ennreal_ofReal)
                (@measurable_pi_apply (Fin (n + k)) (fun _ ↦ ℝ) _ ℓ)).symm
            _ = ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ p) ∂μ := by
              rw [show Measure.map (Function.eval ℓ) μ_aug = μ from
                (measurePreserving_eval (fun _ : Fin (n + k) ↦ μ) ℓ).map_eq]
        rw [heval]
        exact hmom.lintegral_lt_top
      have hsum_le : ∀ δ : Fin (n + k) → ℝ,
          ENNReal.ofReal ((4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p) ≤
            ENNReal.ofReal C_δ * ∑ ℓ : Fin (n + k), ENNReal.ofReal (|δ ℓ| ^ p) := by
        intro δ
        have h1 :
            (∑ ℓ : Fin (n + k), |δ ℓ|) ^ p ≤
              ((n + k : ℕ) : ℝ) ^ p * ∑ ℓ : Fin (n + k), |δ ℓ| ^ p := by
          have h := rpow_sum_nonneg_le (fun ℓ : Fin (n + k) ↦ |δ ℓ|) (fun _ ↦ abs_nonneg _)
            (Nat.cast_pos.mpr hp_pos)
          simpa [Real.rpow_natCast] using h
        have h2 :
            (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p ≤ C_δ * ∑ ℓ : Fin (n + k), |δ ℓ| ^ p := by
          calc
            (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p
                = (4 * L) ^ p * (∑ ℓ : Fin (n + k), |δ ℓ|) ^ p := mul_pow _ _ _
            _ ≤ (4 * L) ^ p * (((n + k : ℕ) : ℝ) ^ p * ∑ ℓ : Fin (n + k), |δ ℓ| ^ p) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = C_δ * ∑ ℓ : Fin (n + k), |δ ℓ| ^ p := by
              dsimp [C_δ]; rw [← mul_assoc, ← mul_pow]
        refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
        rw [ENNReal.ofReal_mul hC_δ_nn,
          ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ pow_nonneg (abs_nonneg _) p)]
      calc
        M_δ ≤ ∫⁻ δ : Fin (n + k) → ℝ,
            ENNReal.ofReal C_δ * ∑ ℓ : Fin (n + k), ENNReal.ofReal (|δ ℓ| ^ p) ∂μ_aug :=
          lintegral_mono hsum_le
        _ = ENNReal.ofReal C_δ *
            ∑ ℓ : Fin (n + k), ∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal (|δ ℓ| ^ p) ∂μ_aug := by
          rw [lintegral_const_mul (ENNReal.ofReal C_δ)
                (Finset.measurable_sum _ fun ℓ _ ↦ hcoord_meas ℓ),
            lintegral_finsetSum _ fun ℓ _ ↦ hcoord_meas ℓ]
        _ < ⊤ :=
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.sum_lt_top.mpr fun ℓ _ ↦ hcoord_lt_top ℓ)
  let C_u : ℝ := (4 * L * C_Z) ^ p
  have hCu_nn : 0 ≤ C_u := by positivity
  have hR_pow_bound : ∀ u : RandomIdx q → ℝ,
      (∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal ((2 * R u δ) ^ p) ∂μ_aug) ≤
        M_δ + ENNReal.ofReal C_u *
          (1 + ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
            ∑ j : Fin r, ENNReal.ofReal ((randomBlockNormSq u j) ^ ((p : ℝ) / 2))) := by
    intro u
    have hsqrt_pow :
        (√(∑ j : Fin r, randomBlockNormSq u j)) ^ p ≤
          1 + (r : ℝ) ^ ((p : ℝ) / 2) *
            ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2) := by
      rcases eq_or_ne p 0 with rfl | hp
      · rw [pow_zero]
        exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)
          (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (randomBlockNormSq_nonneg u j) _))
      · have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
        have hS_nn : 0 ≤ ∑ j : Fin r, randomBlockNormSq u j :=
          Finset.sum_nonneg fun j _ ↦ randomBlockNormSq_nonneg u j
        have heq : (√(∑ j : Fin r, randomBlockNormSq u j)) ^ p =
            (∑ j : Fin r, randomBlockNormSq u j) ^ ((p : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_nn]
          congr 1; ring
        rw [heq]
        have hsum_rpow : (∑ j : Fin r, randomBlockNormSq u j) ^ ((p : ℝ) / 2) ≤
            (r : ℝ) ^ ((p : ℝ) / 2) * ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2) := by
          simpa only [Fintype.card_fin] using
            rpow_sum_nonneg_le (randomBlockNormSq u) (randomBlockNormSq_nonneg u) hp_pos
        linarith
    have hpt : ∀ δ : Fin (n + k) → ℝ,
        ENNReal.ofReal ((2 * R u δ) ^ p) ≤
          ENNReal.ofReal ((4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p) +
            ENNReal.ofReal (C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
              ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2))) := by
      intro δ
      have h1 : 2 * R u δ =
          2 * L * (∑ ℓ : Fin (n + k), |δ ℓ|) +
            2 * L * C_Z * √(∑ j : Fin r, randomBlockNormSq u j) := by
        dsimp [R]; ring
      have h2 : (2 * R u δ) ^ p ≤
          (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p +
            C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
              ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2)) := by
        rw [h1]
        calc
          (2 * L * (∑ ℓ : Fin (n + k), |δ ℓ|) +
              2 * L * C_Z * √(∑ j : Fin r, randomBlockNormSq u j)) ^ p
              ≤ 2 ^ p * ((2 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p +
                  (2 * L * C_Z * √(∑ j : Fin r, randomBlockNormSq u j)) ^ p) :=
            pow_add_le_two_pow
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) p
          _ = (2 * (2 * L * ∑ ℓ : Fin (n + k), |δ ℓ|)) ^ p +
                (2 * (2 * L * C_Z * √(∑ j : Fin r, randomBlockNormSq u j))) ^ p := by
            rw [mul_add, ← mul_pow, ← mul_pow]
          _ = (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p +
                C_u * (√(∑ j : Fin r, randomBlockNormSq u j)) ^ p := by
            dsimp only [C_u]
            rw [show 2 * (2 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) =
                  4 * L * ∑ ℓ : Fin (n + k), |δ ℓ| by ring,
              show 2 * (2 * L * C_Z * √(∑ j : Fin r, randomBlockNormSq u j)) =
                  (4 * L * C_Z) * √(∑ j : Fin r, randomBlockNormSq u j) by ring,
              mul_pow (4 * L * C_Z) _ p]
          _ ≤ (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p +
                C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
                  ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_pow hCu_nn)
      have hterm1_nn : 0 ≤ (4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p :=
        pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) p
      have hterm2_nn : 0 ≤ C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
          ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2)) :=
        mul_nonneg hCu_nn (add_nonneg zero_le_one (mul_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg r) _)
          (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (randomBlockNormSq_nonneg u j) _)))
      exact (ENNReal.ofReal_le_ofReal h2).trans_eq (ENNReal.ofReal_add hterm1_nn hterm2_nn)
    calc
      (∫⁻ δ : Fin (n + k) → ℝ, ENNReal.ofReal ((2 * R u δ) ^ p) ∂μ_aug)
          ≤ ∫⁻ δ : Fin (n + k) → ℝ,
              (ENNReal.ofReal ((4 * L * ∑ ℓ : Fin (n + k), |δ ℓ|) ^ p) +
                ENNReal.ofReal (C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
                  ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2)))) ∂μ_aug :=
        lintegral_mono hpt
      _ = M_δ + ENNReal.ofReal (C_u * (1 + (r : ℝ) ^ ((p : ℝ) / 2) *
            ∑ j : Fin r, (randomBlockNormSq u j) ^ ((p : ℝ) / 2))) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = M_δ + ENNReal.ofReal C_u *
            (1 + ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
              ∑ j : Fin r, ENNReal.ofReal ((randomBlockNormSq u j) ^ ((p : ℝ) / 2))) := by
        rw [ENNReal.ofReal_mul hCu_nn,
          ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (randomBlockNormSq_nonneg u j) _)),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg r) _),
          ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
            Real.rpow_nonneg (randomBlockNormSq_nonneg u j) _)]
  obtain ⟨hprod_base_lt_top, hprod_moment_lt_top⟩ :=
    lintegral_student_prod_moment_lt_top hq ha hb
  let kern (j : Fin r) (u_j : Fin (q j) → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2) *
      (b j + (∑ k : Fin (q j), (u_j k) ^ 2) / 2) ^ (-(a j + (q j : ℝ) / 2)))
  have hsum_u_meas : ∀ j : Fin r,
      Measurable (fun u_j : Fin (q j) → ℝ ↦ ∑ k : Fin (q j), (u_j k) ^ 2) :=
    fun j ↦ Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2
  have hkern_meas : ∀ j : Fin r, Measurable (kern j) := fun j ↦
    (measurable_const.mul ((measurable_const.add
      ((hsum_u_meas j).div_const 2)).pow_const _)).ennreal_ofReal
  have hprod_meas : Measurable fun u : RandomIdx q → ℝ ↦ ∏ j : Fin r, kern j (randomBlock u j) :=
    Finset.measurable_prod _ fun j _ ↦ (hkern_meas j).comp (measurable_randomBlock j)
  have hα_pos : ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 := fun j ↦ by
    have : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
    have hqj : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq j)
    linarith [ha j]
  rw [marginalConstBinomial_apply,
    marginalConstBinomialWithPrior_eq_lintegral_prod hF_meas hF_Icc X Z m y
      (measurable_gammaPowerPrior a b)]
  have h_outer :
      (∫⁻ u : RandomIdx q → ℝ,
        (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
          (∫⁻ τ in posOrthant r,
            ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
              gammaPowerPrior a b τ))) ≤
        ENNReal.ofReal K₀ *
          ((M_δ + ENNReal.ofReal C_u) *
              (∫⁻ u : RandomIdx q → ℝ, ∏ j : Fin r, kern j (randomBlock u j)) +
            ENNReal.ofReal C_u * ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
              ∑ j₀ : Fin r, ∫⁻ u : RandomIdx q → ℝ,
                ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
                  ∏ j : Fin r, kern j (randomBlock u j)) := by
    have hpt_u : ∀ u : RandomIdx q → ℝ,
        (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
          (∫⁻ τ in posOrthant r,
            ENNReal.ofReal (multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
              gammaPowerPrior a b τ)) ≤
          ENNReal.ofReal K₀ *
            ((M_δ + ENNReal.ofReal C_u) * (∏ j : Fin r, kern j (randomBlock u j)) +
              ENNReal.ofReal C_u * ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
                ∑ j₀ : Fin r, ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
                  ∏ j : Fin r, kern j (randomBlock u j)) := by
      intro u
      rw [lintegral_gauss_mul_gammaPowerPrior hα_pos hb u]
      have hkern_eq :
          (∏ j : Fin r, ENNReal.ofReal (Real.Gamma (a j + (q j : ℝ) / 2) *
            (b j + randomBlockNormSq u j / 2) ^ (-(a j + (q j : ℝ) / 2)))) =
            ∏ j : Fin r, kern j (randomBlock u j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [kern, randomBlockNormSq_apply]
      rw [hkern_eq]
      calc
        (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (binomialCondLik F X Z m y β u)) *
            (ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
              ∏ j : Fin r, kern j (randomBlock u j))
            ≤ (ENNReal.ofReal C_cho * (M_δ + ENNReal.ofReal C_u *
                (1 + ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
                  ∑ j : Fin r, ENNReal.ofReal ((randomBlockNormSq u j) ^ ((p : ℝ) / 2))))) *
                (ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
                  ∏ j : Fin r, kern j (randomBlock u j)) :=
          mul_le_mul_left ((hβ_bound u).trans (mul_le_mul_right (hR_pow_bound u) _)) _
        _ = ENNReal.ofReal K₀ *
              ((M_δ + ENNReal.ofReal C_u) * (∏ j : Fin r, kern j (randomBlock u j)) +
                ENNReal.ofReal C_u * ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
                  ∑ j₀ : Fin r, ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
                    ∏ j : Fin r, kern j (randomBlock u j)) := by
          have hK₀_eq :
              ENNReal.ofReal C_cho *
                ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) =
                ENNReal.ofReal K₀ := by
            dsimp [K₀]
            rw [← ENNReal.ofReal_mul hC_cho_nn, mul_comm]
          rw [mul_mul_mul_comm, hK₀_eq]
          congr 1
          rw [mul_add, mul_one, ← add_assoc, add_mul, mul_assoc, mul_assoc, Finset.sum_mul,
            ← mul_assoc]
    refine (lintegral_mono hpt_u).trans_eq ?_
    have hnorm_meas : ∀ j₀ : Fin r, Measurable fun u : RandomIdx q → ℝ ↦
        ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) := fun j₀ ↦
      ((measurable_randomBlockNormSq (q := q) j₀).pow_const _).ennreal_ofReal
    have hterm_meas : ∀ j₀ : Fin r, Measurable fun u : RandomIdx q → ℝ ↦
        ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
          ∏ j : Fin r, kern j (randomBlock u j) := fun j₀ ↦
      (hnorm_meas j₀).mul hprod_meas
    have hsum_meas : Measurable fun u : RandomIdx q → ℝ ↦
        ∑ j₀ : Fin r, ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
          ∏ j : Fin r, kern j (randomBlock u j) :=
      Finset.measurable_sum _ fun j₀ _ ↦ hterm_meas j₀
    have hinner_meas : Measurable fun u : RandomIdx q → ℝ ↦
        (M_δ + ENNReal.ofReal C_u) * (∏ j : Fin r, kern j (randomBlock u j)) +
          ENNReal.ofReal C_u * ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)) *
            ∑ j₀ : Fin r, ENNReal.ofReal ((randomBlockNormSq u j₀) ^ ((p : ℝ) / 2)) *
              ∏ j : Fin r, kern j (randomBlock u j) :=
      (hprod_meas.const_mul _).add (hsum_meas.const_mul _)
    rw [lintegral_const_mul (ENNReal.ofReal K₀) hinner_meas]
    congr 1
    rw [lintegral_add_left (hprod_meas.const_mul _),
      lintegral_const_mul (M_δ + ENNReal.ofReal C_u) hprod_meas,
      lintegral_const_mul (ENNReal.ofReal C_u * ENNReal.ofReal ((r : ℝ) ^ ((p : ℝ) / 2)))
        hsum_meas,
      lintegral_finsetSum _ fun j₀ _ ↦ hterm_meas j₀]
  refine lt_of_le_of_lt h_outer (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hM_δ_lt_top, ENNReal.ofReal_lt_top⟩)
        hprod_base_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.sum_lt_top.mpr fun j₀ _ ↦ hprod_moment_lt_top j₀)⟩

/-- Strict propriety $0 < c(y) < \infty$ of the binomial GLMM posterior under gamma priors when
the link cdf takes values in $(0, 1)$. -/
theorem isProperPosterior_binomial_gammaPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF_Ioo : ∀ x, ProbabilityTheory.cdf μ x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (hX : Function.Injective X.mulVec)
    (he : ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y X = 0)
    {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ p) μ) :
    IsProperPosterior (marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a b) :=
  ⟨marginalConstBinomial_pos_of_cdf_mem_Ioo (ProbabilityTheory.monotone_cdf μ).measurable
      hF_Ioo X Z hy a b,
    theosuf_binomial_gammaPrior hq μ X Z hm hy hX he ha hb hmom⟩

/-- Sufficient conditions for posterior propriety for binary GLMMs ($m_i = 1$) with an improper
uniform prior on $\beta$ and gamma priors on $\tau_j$. -/
theorem corsuf_binary_gammaPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) (hy : ∀ i, y i ≤ m i)
    (hX : Function.Injective X.mulVec)
    (he : ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* matStarBinary y X = 0)
    {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j)
    (hmom : Integrable (fun t : ℝ ↦ |t| ^ p) μ) :
    marginalConstBinomial (fun x ↦ ProbabilityTheory.cdf μ x) X Z m y a b < ⊤ :=
  theosuf_binomial_gammaPrior hq μ X Z (fun i ↦ by rw [hm i]; exact zero_lt_one) hy hX
    ((exists_pos_vecMul_matStarDelta_iff_binary hm hy X).mpr he) ha hb hmom

/-- Pointwise conditional-likelihood domination `lik₁ β u ≤ C * lik₂ β u` implies domination
of the corresponding GLMM marginal normalizing constants. -/
lemma marginalConst_le_of_condLik_le {p r : ℕ} {q : Fin r → ℕ}
    {lik₁ lik₂ : (Fin p → ℝ) → (RandomIdx q → ℝ) → ℝ}
    (hlik₂_meas : Measurable (Function.uncurry lik₂))
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ β u, lik₁ β u ≤ C * lik₂ β u)
    {π : (Fin r → ℝ) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ τ ∈ posOrthant r, 0 ≤ π τ) :
    (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
      ENNReal.ofReal (lik₁ β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) ≤
      ENNReal.ofReal C *
        (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (lik₂ β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) := by
  let gaussClosed (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
    (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
      ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)
  have hgauss_meas : Measurable (Function.uncurry gaussClosed) := by
    unfold Function.uncurry gaussClosed
    have hnorm := measurable_randomBlockNormSq (q := q)
    fun_prop
  let g₂ (τ : Fin r → ℝ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (lik₂ β u * gaussClosed τ u * π τ)
  have hg₂_meas : Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
      g₂ x.1.1 x.1.2 x.2) :=
    Measurable.ennreal_ofReal
      (((hlik₂_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (hπ_meas.comp (measurable_fst.comp measurable_fst)))
  have hmid_meas := hg₂_meas.lintegral_prod_right' (ν := volume)
  have hout_meas := hmid_meas.lintegral_prod_right' (ν := volume)
  have hrhs_eq :
      (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
        ENNReal.ofReal (lik₂ β u *
          multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ)) =
        ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, g₂ τ β u := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
    simp only [g₂, gaussClosed]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  rw [hrhs_eq, ← lintegral_const_mul _ hout_meas]
  refine setLIntegral_mono' (measurableSet_posOrthant r) fun τ hτ ↦ ?_
  have hτ_inner : Measurable (fun z : (Fin p → ℝ) × (RandomIdx q → ℝ) ↦ g₂ τ z.1 z.2) :=
    hg₂_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [← lintegral_const_mul _ (hτ_inner.lintegral_prod_right' (ν := volume))]
  refine lintegral_mono fun β ↦ ?_
  have hτβ_meas : Measurable (fun u : RandomIdx q → ℝ ↦ g₂ τ β u) :=
    hg₂_meas.comp ((measurable_const (a := (τ, β))).prodMk measurable_id)
  rw [← lintegral_const_mul (ENNReal.ofReal C) hτβ_meas]
  refine lintegral_mono fun u ↦ ?_
  have hτj := (mem_posOrthant τ).mp hτ
  have hgauss_nn : 0 ≤ gaussClosed τ u := by
    simp only [gaussClosed]
    rw [← multivariateGaussianPDFReal_blockDiagCov q hτj u]
    exact multivariateGaussianPDFReal_nonneg _ _ _
  have h1 :
      lik₁ β u * multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) * π τ ≤
        C * (lik₂ β u * gaussClosed τ u * π τ) := by
    rw [multivariateGaussianPDFReal_blockDiagCov q hτj u]
    calc
      lik₁ β u * gaussClosed τ u * π τ
          ≤ (C * lik₂ β u) * gaussClosed τ u * π τ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hle β u) hgauss_nn) (hπ_nn τ hτ)
      _ = C * (lik₂ β u * gaussClosed τ u * π τ) := by ring
  exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_mul hC)

/-- Sufficient conditions for posterior propriety for Poisson GLMMs with log link, an improper
uniform prior on $\beta$, and gamma priors on $\tau_j$. -/
theorem suf_poisson_gammaPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hX : Function.Injective X.mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta (poissonPseudoTrials y) y X = 0)
    {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j) :
    marginalConstPoisson X Z y a b < ⊤ := by
  obtain ⟨C, hC_nn, hC_le⟩ := poissonCondLik_le_const_mul_binomialCondLik X Z y
  have hmom : Integrable (fun t : ℝ ↦ |t| ^ p) logisticMeasure := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_logisticMeasure (Nat.cast_nonneg p)
  have hbin := theosuf_binomial_gammaPrior hq logisticMeasure X Z (poissonPseudoTrials_pos y)
    (le_poissonPseudoTrials y) hX he ha hb hmom
  have hlik_b :=
    measurable_binomialCondLik (ProbabilityTheory.monotone_cdf logisticMeasure).measurable
      X Z (poissonPseudoTrials y) y
  have hle : marginalConstPoisson X Z y a b ≤
      ENNReal.ofReal C * marginalConstBinomial
        (fun x ↦ ProbabilityTheory.cdf logisticMeasure x) X Z (poissonPseudoTrials y) y a b :=
    marginalConst_le_of_condLik_le hlik_b hC_nn hC_le
      (measurable_gammaPowerPrior a b) (fun _ hτ ↦ (gammaPowerPrior_pos a b hτ).le)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbin)

/-- Strict propriety $0 < c(y) < \infty$ of the Poisson GLMM posterior under gamma priors. -/
theorem isProperPosterior_poisson_gammaPrior {n p r : ℕ} {q : Fin r → ℕ} (hq : ∀ j, 0 < q j)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ) (y : Fin n → ℕ)
    (hX : Function.Injective X.mulVec)
    (he : ∃ e : Fin (n + cardI3 (poissonPseudoTrials y) y) → ℝ,
      (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta (poissonPseudoTrials y) y X = 0)
    {a b : Fin r → ℝ} (ha : ∀ j, (p : ℝ) / 2 < a j) (hb : ∀ j, 0 < b j) :
    IsProperPosterior (marginalConstPoisson X Z y a b) :=
  ⟨marginalConstPoisson_pos X Z y a b, suf_poisson_gammaPrior hq X Z y hX he ha hb⟩

end MainSufficiency

end Papers.arxiv_2302_00665

