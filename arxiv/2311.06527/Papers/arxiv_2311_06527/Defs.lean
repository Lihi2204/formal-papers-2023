module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Quétant, Yury Belousov, Vitaliy
   Kinakh, Slava Voloshynovskiy, "TURBO: The Swiss Knife of Auto-Encoders", arXiv:2311.06527
   (v1), https://arxiv.org/abs/2311.06527v1, DOI: https://doi.org/10.3390/e25101471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Notations, Information-Theoretic Functionals, and Auto-Encoder Densities

This module formalizes the probabilistic notations, information-theoretic functionals, and
encoder/decoder joint, marginal, and reverse-conditional density constructions from Section 2 and
Appendix A of Quétant, Belousov, Kinakh, and Voloshynovskiy (`arXiv:2311.06527v1`).

Reuses canonical `InformationTheory.densityKLDiv`
(`PaperLib.InformationTheory.KullbackLeibler.GreedyMixture`) and
`InformationTheory.densityDiffEntropy` (`PaperLib.InformationTheory.JaynesEntropy.Basic`).

## Main declarations

* `Papers.arxiv_2311_06527.densityCrossEntropy`,
  `Papers.arxiv_2311_06527.densityMutualInfo`: real-valued cross-entropy and mutual information
  of densities with respect to reference measures, together with support-inclusion Gibbs' inequality
  (`densityKLDiv_nonneg_of_support`, `densityKLDiv_eq_zero_iff_ae`) via
  `InformationTheory.densityRelEntropy_nonneg` / `densityRelEntropy_eq_zero_iff`, Gibbs'
  cross-entropy identity (`densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv`), and
  bridges to `InformationTheory.klDiv` and `InformationTheory.mutualInfo`.
* `Papers.arxiv_2311_06527.dataMarginalX`, `Papers.arxiv_2311_06527.dataMarginalZ`: data
  marginals $p(\mathbf{x})$ and $p(\mathbf{z})$ of a joint density $p(\mathbf{x},\mathbf{z})$.
* `Papers.arxiv_2311_06527.encoderJoint`, `Papers.arxiv_2311_06527.encoderLatentMarginal`,
  `Papers.arxiv_2311_06527.encoderReverseCond`, `Papers.arxiv_2311_06527.encoderReconMarginal`:
  encoder joint density
  $q_\phi(\mathbf{x},\mathbf{z}) = q_\phi(\mathbf{z}\mid\mathbf{x})p(\mathbf{x})$, synthetic
  latent marginal $\tilde{q}_\phi(\mathbf{z})$, reverse conditional
  $q_\phi(\mathbf{x}\mid\mathbf{z})$, and reconstructed latent marginal
  $\hat{q}_\phi(\mathbf{z})$.
* `Papers.arxiv_2311_06527.decoderJoint`, `Papers.arxiv_2311_06527.decoderDataMarginal`,
  `Papers.arxiv_2311_06527.decoderReverseCond`, `Papers.arxiv_2311_06527.decoderReconMarginal`:
  decoder joint density
  $p_\theta(\mathbf{x},\mathbf{z}) = p_\theta(\mathbf{x}\mid\mathbf{z})p(\mathbf{z})$, synthetic
  data marginal $\tilde{p}_\theta(\mathbf{x})$, reverse conditional
  $p_\theta(\mathbf{z}\mid\mathbf{x})$, and reconstructed data marginal
  $\hat{p}_\theta(\mathbf{x})$.

## Source correspondence

* `\label{sec:notations}` and `\label{app:notations}`
  (`tex/notations.tex`,
  `tex/appendix/notations.tex`): joint/conditional/marginal
  distributions, mutual information `\label{eq:mutual_information}`, KLD, entropy, and
  cross-entropy.
* `\label{eq:joint_encoder}` and `\label{eq:joint_decoder}` (`tex/notations.tex`): encoder and
  decoder joint factorizations and synthetic/reconstructed marginals.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_06527

section Functionals

variable {α : Type*} [MeasurableSpace α]

/-- Real-valued cross-entropy $H(p ; q) = -\int p \log q\,d\mu$ of densities
$p, q : \alpha \to \mathbb{R}$ with respect to a reference measure $\mu$. -/
@[expose] noncomputable def densityCrossEntropy (μ : Measure α) (p q : α → ℝ) : ℝ :=
  -∫ u, p u * Real.log (q u) ∂μ

/-- Definitional unfolding of `densityCrossEntropy`. -/
theorem densityCrossEntropy_def (μ : Measure α) (p q : α → ℝ) :
    densityCrossEntropy μ p q = -∫ u, p u * Real.log (q u) ∂μ :=
  rfl

/-- Cross-entropy of a density with itself equals its differential entropy:
$H(p ; p) = H(p)$. -/
@[simp, grind =]
theorem densityCrossEntropy_self (μ : Measure α) (p : α → ℝ) :
    densityCrossEntropy μ p p = densityDiffEntropy μ p := by
  rw [densityCrossEntropy_def, densityDiffEntropy_def]

/-- **Gibbs' inequality for densities** (support-inclusion form): if $p, q \ge 0$ integrate to $1$
under $\mu$ and $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, then
$0 \le D_{\mathrm{KL}}(p \Vert q)$. Derived from `InformationTheory.densityRelEntropy_nonneg`. -/
theorem densityKLDiv_nonneg_of_support {μ : Measure α} {p q : α → ℝ}
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ u, 0 ≤ q u)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp₁ : ∫ u, p u ∂μ = 1) (hq₁ : ∫ u, q u ∂μ = 1)
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hlog_int : Integrable (fun u ↦ p u * Real.log (p u / q u)) μ) :
    0 ≤ densityKLDiv μ p q := by
  have hrel : densityKLDiv μ p q = densityRelEntropy μ p q := by
    rw [densityKLDiv_def, densityRelEntropy_def]
  rw [hrel]
  exact densityRelEntropy_nonneg (ae_of_all _ hp₀) (ae_of_all _ hq₀)
    (ae_of_all _ fun u hq ↦ by_contra fun hp ↦ hsupp u hp hq)
    hp_int hq_int (hp₁.trans hq₁.symm) hlog_int

/-- **Equality case of Gibbs' inequality**: under `densityKLDiv_nonneg_of_support`,
$D_{\mathrm{KL}}(p \Vert q) = 0$ if and only if $p = q$ $\mu$-almost everywhere. Derived from
`InformationTheory.densityRelEntropy_eq_zero_iff`. -/
theorem densityKLDiv_eq_zero_iff_ae {μ : Measure α} {p q : α → ℝ}
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ u, 0 ≤ q u)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp₁ : ∫ u, p u ∂μ = 1) (hq₁ : ∫ u, q u ∂μ = 1)
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hlog_int : Integrable (fun u ↦ p u * Real.log (p u / q u)) μ) :
    densityKLDiv μ p q = 0 ↔ p =ᵐ[μ] q := by
  have hrel : densityKLDiv μ p q = densityRelEntropy μ p q := by
    rw [densityKLDiv_def, densityRelEntropy_def]
  rw [hrel]
  exact densityRelEntropy_eq_zero_iff (ae_of_all _ hp₀) (ae_of_all _ hq₀)
    (ae_of_all _ fun u hq ↦ by_contra fun hp ↦ hsupp u hp hq)
    hp_int hq_int (hp₁.trans hq₁.symm) hlog_int

/-- **Gibbs' cross-entropy decomposition**: $H(p ; q) = H(p) + D_{\mathrm{KL}}(p \Vert q)$
whenever $p \log p$ and $p \log q$ are integrable under $\mu$ and $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$. -/
theorem densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv {μ : Measure α} {p q : α → ℝ}
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hp_logp : Integrable (fun u ↦ p u * Real.log (p u)) μ)
    (hp_logq : Integrable (fun u ↦ p u * Real.log (q u)) μ) :
    densityCrossEntropy μ p q = densityDiffEntropy μ p + densityKLDiv μ p q := by
  rw [densityCrossEntropy_def, densityDiffEntropy_def, densityKLDiv_def]
  have hpt : (fun u ↦ p u * Real.log (p u / q u)) =
      fun u ↦ p u * Real.log (p u) - p u * Real.log (q u) := by
    ext u
    by_cases hp : p u = 0
    · simp [hp]
    · rw [Real.log_div hp (hsupp u hp), mul_sub]
  rw [hpt, integral_sub hp_logp hp_logq]
  ring

/-- Cross-entropy dominates differential entropy: $H(p) \le H(p ; q)$ for probability densities
with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem densityDiffEntropy_le_densityCrossEntropy {μ : Measure α} {p q : α → ℝ}
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ u, 0 ≤ q u)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp₁ : ∫ u, p u ∂μ = 1) (hq₁ : ∫ u, q u ∂μ = 1)
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hp_logp : Integrable (fun u ↦ p u * Real.log (p u)) μ)
    (hp_logq : Integrable (fun u ↦ p u * Real.log (q u)) μ) :
    densityDiffEntropy μ p ≤ densityCrossEntropy μ p q := by
  have hlog_int : Integrable (fun u ↦ p u * Real.log (p u / q u)) μ := by
    have hpt : (fun u ↦ p u * Real.log (p u / q u)) =
        fun u ↦ p u * Real.log (p u) - p u * Real.log (q u) := by
      ext u
      by_cases hp : p u = 0
      · simp [hp]
      · rw [Real.log_div hp (hsupp u hp), mul_sub]
    rw [hpt]
    exact hp_logp.sub hp_logq
  rw [densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp hp_logp hp_logq]
  linarith [densityKLDiv_nonneg_of_support hp₀ hq₀ hp_int hq_int hp₁ hq₁ hsupp hlog_int]

/-- **Discrete cross-entropy non-negativity** (`app:turbo_direct_encoder`, lines 56–57): for
densities $p \ge 0$ and $0 \le q \le 1$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$ and
$p \log q$ integrable, $0 \le H(p ; q)$. -/
theorem densityCrossEntropy_nonneg_of_le_one {μ : Measure α} {p q : α → ℝ}
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ u, 0 ≤ q u) (hq₁ : ∀ u, q u ≤ 1)
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hlog_int : Integrable (fun u ↦ p u * Real.log (q u)) μ) :
    0 ≤ densityCrossEntropy μ p q := by
  rw [densityCrossEntropy_def, ← integral_neg]
  have hnonneg : ∀ u, (0 : ℝ) ≤ -(p u * Real.log (q u)) := fun u ↦ by
    by_cases hp : p u = 0
    · simp [hp]
    · have hq_pos : 0 < q u := lt_of_le_of_ne (hq₀ u) (Ne.symm (hsupp u hp))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp₀ u)
        (Real.log_nonpos (le_of_lt hq_pos) (hq₁ u)))
  simpa using integral_mono (integrable_zero _ _ μ) hlog_int.neg hnonneg

/-- **Bridge to Mathlib `InformationTheory.klDiv`**: for measurable probability densities $p, q$
with respect to a $\sigma$-finite measure $\mu$ satisfying $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$ and $p \log(p / q)$ integrable, `densityKLDiv μ p q` equals
`(InformationTheory.klDiv P Q).toReal` where
$P = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ p)$ and
$Q = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ q)$. -/
theorem densityKLDiv_eq_toReal_klDiv {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ u, 0 ≤ q u)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp₁ : ∫ u, p u ∂μ = 1) (hq₁ : ∫ u, q u ∂μ = 1)
    (hsupp : ∀ u, p u ≠ 0 → q u ≠ 0)
    (hlog_int : Integrable (fun u ↦ p u * Real.log (p u / q u)) μ) :
    densityKLDiv μ p q =
      (InformationTheory.klDiv
        (μ.withDensity (fun u ↦ ENNReal.ofReal (p u)))
        (μ.withDensity (fun u ↦ ENNReal.ofReal (q u)))).toReal := by
  let P := μ.withDensity (fun u ↦ ENNReal.ofReal (p u))
  let Q := μ.withDensity (fun u ↦ ENNReal.ofReal (q u))
  have hP_univ : P Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp₀), hp₁, ENNReal.ofReal_one]
  have hQ_univ : Q Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq₀), hq₁, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hQ_prob : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hPQ : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [withDensity_apply _ hs] at hQs ⊢
    rw [lintegral_eq_zero_iff (f := fun u ↦ ENNReal.ofReal (q u))
      (ENNReal.measurable_ofReal.comp hq_meas)] at hQs
    rw [lintegral_eq_zero_iff (f := fun u ↦ ENNReal.ofReal (p u))
      (ENNReal.measurable_ofReal.comp hp_meas)]
    filter_upwards [hQs] with u hu
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hu ⊢
    by_contra hpos
    push Not at hpos
    exact hsupp u (ne_of_gt hpos) (le_antisymm hu (hq₀ u))
  have hQ_dens : Q.withDensity (fun u ↦ ENNReal.ofReal (p u / q u)) = P := by
    dsimp only [Q, P]
    rw [← withDensity_mul μ (f := fun u ↦ ENNReal.ofReal (q u))
      (g := fun u ↦ ENNReal.ofReal (p u / q u))
      (ENNReal.measurable_ofReal.comp hq_meas)
      (ENNReal.measurable_ofReal.comp (hp_meas.div hq_meas))]
    congr 1 with u
    simp only [Pi.mul_apply]
    by_cases hp0 : p u = 0
    · simp [hp0]
    · have hq_pos : 0 < q u := lt_of_le_of_ne (hq₀ u) (Ne.symm (hsupp u hp0))
      rw [← ENNReal.ofReal_mul (hq₀ u), mul_div_cancel₀ _ (ne_of_gt hq_pos)]
  have hrn_PQ_Q : P.rnDeriv Q =ᵐ[Q] fun u ↦ ENNReal.ofReal (p u / q u) := by
    rw [← hQ_dens]
    exact Measure.rnDeriv_withDensity Q (ENNReal.measurable_ofReal.comp (hp_meas.div hq_meas))
  have hrn_PQ_P : P.rnDeriv Q =ᵐ[P] fun u ↦ ENNReal.ofReal (p u / q u) :=
    hPQ.ae_eq hrn_PQ_Q
  have hllr_ae_P : llr P Q =ᵐ[P] fun u ↦ Real.log (p u / q u) := by
    filter_upwards [hrn_PQ_P] with u hu
    simp only [llr, hu, ENNReal.toReal_ofReal (div_nonneg (hp₀ u) (hq₀ u))]
  have hllr_int : Integrable (llr P Q) P := by
    refine (integrable_congr hllr_ae_P).mpr ?_
    dsimp only [P]
    rw [integrable_withDensity_iff_integrable_smul' (f := fun u ↦ ENNReal.ofReal (p u))
      (ENNReal.measurable_ofReal.comp hp_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hlog_int.congr (ae_of_all _ fun u ↦ by
      simp [ENNReal.toReal_ofReal (hp₀ u), smul_eq_mul])
  have hrn_PQ_supp :
      ∀ᵐ u ∂μ, ENNReal.ofReal (p u) ≠ 0 → P.rnDeriv Q u = ENNReal.ofReal (p u / q u) :=
    (ae_withDensity_iff (ENNReal.measurable_ofReal.comp hp_meas)).mp hrn_PQ_P
  have hint_P : ∫ u, llr P Q u ∂P = ∫ u, (ENNReal.ofReal (p u)).toReal • llr P Q u ∂μ :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hp_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (llr P Q)
  rw [toReal_klDiv hPQ hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    hint_P, densityKLDiv_def]
  refine integral_congr_ae ?_
  filter_upwards [hrn_PQ_supp] with u hu
  by_cases hp0 : p u = 0
  · simp [hp0]
  · have hp_ne : ENNReal.ofReal (p u) ≠ 0 := by
      simp [lt_of_le_of_ne (hp₀ u) (Ne.symm hp0)]
    simp only [llr, hu hp_ne, ENNReal.toReal_ofReal (hp₀ u),
      ENNReal.toReal_ofReal (div_nonneg (hp₀ u) (hq₀ u)), smul_eq_mul]

end Functionals

section JointAndMarginals

variable {X Z : Type*}

/-- Real-valued mutual information $I(\mathbf{X}; \mathbf{Z}) = \iint p(\mathbf{x},\mathbf{z})
\log\frac{p(\mathbf{x},\mathbf{z})}{p(\mathbf{x})p(\mathbf{z})}\,d\mu_X\,d\mu_Z$
(`eq:mutual_information`). -/
@[expose] noncomputable def densityMutualInfo [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) : ℝ :=
  densityKLDiv (μX.prod μZ) pXZ (fun xz ↦ pX xz.1 * pZ xz.2)

/-- Definitional unfolding of `densityMutualInfo`. -/
theorem densityMutualInfo_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) :
    densityMutualInfo μX μZ pXZ pX pZ =
      ∫ xz, pXZ xz * Real.log (pXZ xz / (pX xz.1 * pZ xz.2)) ∂(μX.prod μZ) := by
  rw [densityMutualInfo, densityKLDiv_def]

/-- Bridge to `InformationTheory.mutualInfo` (`PaperLib.InformationTheory.KullbackLeibler`):
when $p(\mathbf{x},\mathbf{z})$ has marginals $p(\mathbf{x})$ and $p(\mathbf{z})$ and finite
log-ratio integral, `densityMutualInfo μX μZ pXZ pX pZ` equals
`(InformationTheory.mutualInfo PXZ).toReal`. -/
theorem densityMutualInfo_eq_toReal_mutualInfo [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SigmaFinite μX] [SigmaFinite μZ]
    {pXZ : X × Z → ℝ} {pX : X → ℝ} {pZ : Z → ℝ}
    (hpXZ_meas : Measurable pXZ) (hpX_meas : Measurable pX) (hpZ_meas : Measurable pZ)
    (hpXZ₀ : ∀ xz, 0 ≤ pXZ xz) (hpX₀ : ∀ x, 0 ≤ pX x) (hpZ₀ : ∀ z, 0 ≤ pZ z)
    (hpXZ_int : Integrable pXZ (μX.prod μZ))
    (hpX_int : Integrable pX μX) (hpZ_int : Integrable pZ μZ)
    (hpXZ₁ : ∫ xz, pXZ xz ∂(μX.prod μZ) = 1)
    (hpX₁ : ∫ x, pX x ∂μX = 1) (hpZ₁ : ∫ z, pZ z ∂μZ = 1)
    (hfst : ∀ x, ∫ z, pXZ (x, z) ∂μZ = pX x)
    (hsnd : ∀ z, ∫ x, pXZ (x, z) ∂μX = pZ z)
    (hsupp : ∀ xz, pXZ xz ≠ 0 → pX xz.1 * pZ xz.2 ≠ 0)
    (hlog_int : Integrable
      (fun xz ↦ pXZ xz * Real.log (pXZ xz / (pX xz.1 * pZ xz.2))) (μX.prod μZ)) :
    densityMutualInfo μX μZ pXZ pX pZ =
      (InformationTheory.mutualInfo
        ((μX.prod μZ).withDensity (fun xz ↦ ENNReal.ofReal (pXZ xz)))).toReal := by
  let PXZ := (μX.prod μZ).withDensity (fun xz ↦ ENNReal.ofReal (pXZ xz))
  let PX := μX.withDensity (fun x ↦ ENNReal.ofReal (pX x))
  let PZ := μZ.withDensity (fun z ↦ ENNReal.ofReal (pZ z))
  have hfst_pre : ∀ s : Set X, Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Z) := by
    intro s
    ext ⟨x, z⟩
    simp
  have hsnd_pre : ∀ t : Set Z, Prod.snd ⁻¹' t = (Set.univ : Set X) ×ˢ t := by
    intro t
    ext ⟨x, z⟩
    simp
  have hPXZ_fst : PXZ.fst = PX := by
    ext s hs
    rw [Measure.fst_apply hs, hfst_pre s, withDensity_apply _ (hs.prod MeasurableSet.univ),
      withDensity_apply _ hs,
      setLIntegral_prod (f := fun xz ↦ ENNReal.ofReal (pXZ xz))
        (ENNReal.measurable_ofReal.comp hpXZ_meas).aemeasurable,
      ← lintegral_indicator hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [hpXZ_int.prod_right_ae] with x hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun z ↦ hpXZ₀ (x, z)), hfst x]
    · simp [hxs]
  have hPXZ_snd : PXZ.snd = PZ := by
    ext t ht
    rw [Measure.snd_apply ht, hsnd_pre t, withDensity_apply _ (MeasurableSet.univ.prod ht),
      withDensity_apply _ ht,
      setLIntegral_prod_symm (f := fun xz ↦ ENNReal.ofReal (pXZ xz))
        (ENNReal.measurable_ofReal.comp hpXZ_meas).aemeasurable,
      ← lintegral_indicator ht, ← lintegral_indicator ht]
    refine lintegral_congr_ae ?_
    filter_upwards [hpXZ_int.prod_left_ae] with z hz
    by_cases hzt : z ∈ t
    · simp only [Set.indicator_of_mem hzt, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun x ↦ hpXZ₀ (x, z)), hsnd z]
    · simp [hzt]
  have hPX_prob : IsProbabilityMeasure PX := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpX_int (ae_of_all _ hpX₀), hpX₁, ENNReal.ofReal_one]
  have hPZ_prob : IsProbabilityMeasure PZ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpZ_int (ae_of_all _ hpZ₀), hpZ₁, ENNReal.ofReal_one]
  have hprod_eq : PXZ.fst.prod PXZ.snd =
      (μX.prod μZ).withDensity (fun xz ↦ ENNReal.ofReal (pX xz.1 * pZ xz.2)) := by
    rw [hPXZ_fst, hPXZ_snd]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.prod_apply (hs.prod ht), withDensity_apply _ (hs.prod ht),
      setLIntegral_prod (f := fun xz ↦ ENNReal.ofReal (pX xz.1 * pZ xz.2))
        (ENNReal.measurable_ofReal.comp
          ((hpX_meas.comp measurable_fst).mul (hpZ_meas.comp measurable_snd))).aemeasurable]
    have hinner : ∀ x ∈ s,
        ∫⁻ z in t, ENNReal.ofReal (pX x * pZ z) ∂μZ = ENNReal.ofReal (pX x) * PZ t := by
      intro x _
      have hpt : (fun z ↦ ENNReal.ofReal (pX x * pZ z)) =
          fun z ↦ ENNReal.ofReal (pX x) * ENNReal.ofReal (pZ z) := by
        ext z
        exact ENNReal.ofReal_mul (hpX₀ x)
      rw [hpt, lintegral_const_mul (ENNReal.ofReal (pX x)) (f := fun z ↦ ENNReal.ofReal (pZ z))
        (ENNReal.measurable_ofReal.comp hpZ_meas), withDensity_apply _ ht]
    have hsec : (fun x ↦ PZ (Prod.mk x ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ PZ t) := by
      ext x
      by_cases hx : x ∈ s <;>
        simp [hx, Set.mk_preimage_prod_right, Set.mk_preimage_prod_right_eq_empty]
    dsimp only [PX]
    rw [setLIntegral_congr_fun hs hinner, hsec, ← lintegral_indicator hs,
      lintegral_withDensity_eq_lintegral_mul μX (f := fun x ↦ ENNReal.ofReal (pX x))
        (g := s.indicator fun _ ↦ PZ t)
        (ENNReal.measurable_ofReal.comp hpX_meas) (measurable_const.indicator hs)]
    congr 1 with x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [InformationTheory.mutualInfo_def, hprod_eq]
  refine densityKLDiv_eq_toReal_klDiv hpXZ_meas
    ((hpX_meas.comp measurable_fst).mul (hpZ_meas.comp measurable_snd))
    hpXZ₀ (fun xz ↦ mul_nonneg (hpX₀ xz.1) (hpZ₀ xz.2))
    hpXZ_int (hpX_int.mul_prod hpZ_int) hpXZ₁ ?_ hsupp hlog_int
  rw [integral_prod_mul, hpX₁, hpZ₁, mul_one]

/-- Data marginal density $p(\mathbf{x}) = \int p(\mathbf{x},\mathbf{z})\,d\mu_Z(\mathbf{z})$. -/
@[expose] noncomputable def dataMarginalX [MeasurableSpace Z]
    (μZ : Measure Z) (pXZ : X × Z → ℝ) (x : X) : ℝ :=
  ∫ z, pXZ (x, z) ∂μZ

/-- Evaluation lemma for `dataMarginalX`. -/
@[simp, grind =]
theorem dataMarginalX_apply [MeasurableSpace Z]
    (μZ : Measure Z) (pXZ : X × Z → ℝ) (x : X) :
    dataMarginalX μZ pXZ x = ∫ z, pXZ (x, z) ∂μZ :=
  rfl

/-- Data marginal density $p(\mathbf{z}) = \int p(\mathbf{x},\mathbf{z})\,d\mu_X(\mathbf{x})$. -/
@[expose] noncomputable def dataMarginalZ [MeasurableSpace X]
    (μX : Measure X) (pXZ : X × Z → ℝ) (z : Z) : ℝ :=
  ∫ x, pXZ (x, z) ∂μX

/-- Evaluation lemma for `dataMarginalZ`. -/
@[simp, grind =]
theorem dataMarginalZ_apply [MeasurableSpace X]
    (μX : Measure X) (pXZ : X × Z → ℝ) (z : Z) :
    dataMarginalZ μX pXZ z = ∫ x, pXZ (x, z) ∂μX :=
  rfl

/-- Encoder joint density
$q_\phi(\mathbf{x},\mathbf{z}) := q_\phi(\mathbf{z}\mid\mathbf{x})\,p(\mathbf{x})$
(`eq:joint_encoder`). -/
@[expose] def encoderJoint (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (xz : X × Z) : ℝ :=
  qZGivenX xz.1 xz.2 * pX xz.1

/-- Evaluation lemma for `encoderJoint`. -/
@[simp, grind =]
theorem encoderJoint_apply (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (xz : X × Z) :
    encoderJoint pX qZGivenX xz = qZGivenX xz.1 xz.2 * pX xz.1 :=
  rfl

/-- Decoder joint density
$p_\theta(\mathbf{x},\mathbf{z}) := p_\theta(\mathbf{x}\mid\mathbf{z})\,p(\mathbf{z})$
(`eq:joint_decoder`). -/
@[expose] def decoderJoint (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (xz : X × Z) : ℝ :=
  pXGivenZ xz.2 xz.1 * pZ xz.2

/-- Evaluation lemma for `decoderJoint`. -/
@[simp, grind =]
theorem decoderJoint_apply (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (xz : X × Z) :
    decoderJoint pZ pXGivenZ xz = pXGivenZ xz.2 xz.1 * pZ xz.2 :=
  rfl

/-- Approximated latent marginal density
$\tilde{q}_\phi(\mathbf{z}) := \int q_\phi(\mathbf{x},\mathbf{z})\,d\mu_X(\mathbf{x})$
(`sec:notations`, `tab:notations`). -/
@[expose] noncomputable def encoderLatentMarginal [MeasurableSpace X] (μX : Measure X)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) : ℝ :=
  ∫ x, encoderJoint pX qZGivenX (x, z) ∂μX

/-- Evaluation lemma for `encoderLatentMarginal`. -/
@[simp, grind =]
theorem encoderLatentMarginal_apply [MeasurableSpace X] (μX : Measure X)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) :
    encoderLatentMarginal μX pX qZGivenX z = ∫ x, qZGivenX x z * pX x ∂μX :=
  rfl

/-- Approximated data marginal density
$\tilde{p}_\theta(\mathbf{x}) := \int p_\theta(\mathbf{x},\mathbf{z})\,d\mu_Z(\mathbf{z})$
(`sec:notations`, `tab:notations`). -/
@[expose] noncomputable def decoderDataMarginal [MeasurableSpace Z] (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) : ℝ :=
  ∫ z, decoderJoint pZ pXGivenZ (x, z) ∂μZ

/-- Evaluation lemma for `decoderDataMarginal`. -/
@[simp, grind =]
theorem decoderDataMarginal_apply [MeasurableSpace Z] (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) :
    decoderDataMarginal μZ pZ pXGivenZ x = ∫ z, pXGivenZ z x * pZ z ∂μZ :=
  rfl

/-- Reverse encoder conditional density
$q_\phi(\mathbf{x}\mid\mathbf{z}) = q_\phi(\mathbf{x},\mathbf{z}) / \tilde{q}_\phi(\mathbf{z})$
(`eq:joint_encoder`). -/
@[expose] noncomputable def encoderReverseCond [MeasurableSpace X] (μX : Measure X)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) (x : X) : ℝ :=
  encoderJoint pX qZGivenX (x, z) / encoderLatentMarginal μX pX qZGivenX z

/-- Evaluation lemma for `encoderReverseCond`. -/
@[simp, grind =]
theorem encoderReverseCond_apply [MeasurableSpace X] (μX : Measure X)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) (x : X) :
    encoderReverseCond μX pX qZGivenX z x =
      (qZGivenX x z * pX x) / encoderLatentMarginal μX pX qZGivenX z :=
  rfl

/-- Reverse decoder conditional density
$p_\theta(\mathbf{z}\mid\mathbf{x}) = p_\theta(\mathbf{x},\mathbf{z}) /
\tilde{p}_\theta(\mathbf{x})$ (`eq:joint_decoder`). -/
@[expose] noncomputable def decoderReverseCond [MeasurableSpace Z] (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) (z : Z) : ℝ :=
  decoderJoint pZ pXGivenZ (x, z) / decoderDataMarginal μZ pZ pXGivenZ x

/-- Evaluation lemma for `decoderReverseCond`. -/
@[simp, grind =]
theorem decoderReverseCond_apply [MeasurableSpace Z] (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) (z : Z) :
    decoderReverseCond μZ pZ pXGivenZ x z =
      (pXGivenZ z x * pZ z) / decoderDataMarginal μZ pZ pXGivenZ x :=
  rfl

/-- Reconstructed latent marginal density
$\hat{q}_\phi(\mathbf{z}) := \int \tilde{p}_\theta(\mathbf{x})\,q_\phi(\mathbf{z}\mid\mathbf{x})
\,d\mu_X(\mathbf{x})$ (`sec:notations`, `tab:notations`). -/
@[expose] noncomputable def encoderReconMarginal [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) : ℝ :=
  ∫ x, decoderDataMarginal μZ pZ pXGivenZ x * qZGivenX x z ∂μX

/-- Evaluation lemma for `encoderReconMarginal`. -/
@[simp, grind =]
theorem encoderReconMarginal_apply [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) (qZGivenX : X → Z → ℝ) (z : Z) :
    encoderReconMarginal μX μZ pZ pXGivenZ qZGivenX z =
      ∫ x, decoderDataMarginal μZ pZ pXGivenZ x * qZGivenX x z ∂μX :=
  rfl

/-- Reconstructed data marginal density
$\hat{p}_\theta(\mathbf{x}) := \int \tilde{q}_\phi(\mathbf{z})\,p_\theta(\mathbf{x}\mid\mathbf{z})
\,d\mu_Z(\mathbf{z})$ (`sec:notations`, `tab:notations`). -/
@[expose] noncomputable def decoderReconMarginal [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) : ℝ :=
  ∫ z, encoderLatentMarginal μX pX qZGivenX z * pXGivenZ z x ∂μZ

/-- Evaluation lemma for `decoderReconMarginal`. -/
@[simp, grind =]
theorem decoderReconMarginal_apply [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (x : X) :
    decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x =
      ∫ z, encoderLatentMarginal μX pX qZGivenX z * pXGivenZ z x ∂μZ :=
  rfl

/-- Reverse factorization of the encoder joint density (`eq:joint_encoder`):
$q_\phi(\mathbf{x},\mathbf{z}) = q_\phi(\mathbf{x}\mid\mathbf{z})\,\tilde{q}_\phi(\mathbf{z})$
whenever $\tilde{q}_\phi(\mathbf{z}) = 0 \implies q_\phi(\mathbf{x},\mathbf{z}) = 0$. -/
theorem encoderJoint_eq_reverse [MeasurableSpace X] {μX : Measure X} {pX : X → ℝ}
    {qZGivenX : X → Z → ℝ}
    (hsupp : ∀ x z, encoderLatentMarginal μX pX qZGivenX z = 0 →
      encoderJoint pX qZGivenX (x, z) = 0)
    (xz : X × Z) :
    encoderJoint pX qZGivenX xz =
      encoderReverseCond μX pX qZGivenX xz.2 xz.1 *
        encoderLatentMarginal μX pX qZGivenX xz.2 := by
  by_cases hm : encoderLatentMarginal μX pX qZGivenX xz.2 = 0
  · have hz : encoderJoint pX qZGivenX xz = 0 := hsupp xz.1 xz.2 hm
    rw [hz, hm, mul_zero]
  · rw [encoderReverseCond_apply, ← encoderJoint_apply]
    exact (div_mul_cancel₀ _ hm).symm

/-- Reverse factorization of the decoder joint density (`eq:joint_decoder`):
$p_\theta(\mathbf{x},\mathbf{z}) = p_\theta(\mathbf{z}\mid\mathbf{x})\,\tilde{p}_\theta(\mathbf{x})$
whenever $\tilde{p}_\theta(\mathbf{x}) = 0 \implies p_\theta(\mathbf{x},\mathbf{z}) = 0$. -/
theorem decoderJoint_eq_reverse [MeasurableSpace Z] {μZ : Measure Z} {pZ : Z → ℝ}
    {pXGivenZ : Z → X → ℝ}
    (hsupp : ∀ x z, decoderDataMarginal μZ pZ pXGivenZ x = 0 →
      decoderJoint pZ pXGivenZ (x, z) = 0)
    (xz : X × Z) :
    decoderJoint pZ pXGivenZ xz =
      decoderReverseCond μZ pZ pXGivenZ xz.1 xz.2 *
        decoderDataMarginal μZ pZ pXGivenZ xz.1 := by
  by_cases hm : decoderDataMarginal μZ pZ pXGivenZ xz.1 = 0
  · have hz : decoderJoint pZ pXGivenZ xz = 0 := hsupp xz.1 xz.2 hm
    rw [hz, hm, mul_zero]
  · rw [decoderReverseCond_apply, ← decoderJoint_apply]
    exact (div_mul_cancel₀ _ hm).symm

/-- **Marginal consistency under perfect reverse decoding** (`app:turbo_direct_decoder`, line 143):
when $p_{\theta^*}(\mathbf{x}\mid\mathbf{z}) = q_\phi(\mathbf{x}\mid\mathbf{z})$, the
reconstructed data marginal recovers the true data marginal
$\hat{p}_{\theta^*}(\mathbf{x}) = p(\mathbf{x})$. -/
theorem decoderReconMarginal_eq_of_eq_reverse [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z}
    {pX : X → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ}
    (hq_norm : ∀ x, ∫ z, qZGivenX x z ∂μZ = 1)
    (hsupp : ∀ x z, encoderLatentMarginal μX pX qZGivenX z = 0 →
      encoderJoint pX qZGivenX (x, z) = 0)
    (hinv : ∀ x z, pXGivenZ z x = encoderReverseCond μX pX qZGivenX z x)
    (x : X) :
    decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x = pX x := by
  rw [decoderReconMarginal_apply]
  have hpt : (fun z ↦ encoderLatentMarginal μX pX qZGivenX z * pXGivenZ z x) =
      fun z ↦ qZGivenX x z * pX x := by
    ext z
    have hrev := encoderJoint_eq_reverse hsupp (x, z)
    rw [hinv x z, mul_comm]
    exact hrev.symm
  rw [hpt, integral_mul_const, hq_norm x, one_mul]

/-- **Marginal consistency under perfect reverse encoding** (`app:turbo_reverse_encoder`,
line 267): when $q_{\phi^\dagger}(\mathbf{z}\mid\mathbf{x}) = p_\theta(\mathbf{z}\mid\mathbf{x})$,
the reconstructed latent marginal recovers the true latent marginal
$\hat{q}_{\phi^\dagger}(\mathbf{z}) = p(\mathbf{z})$. -/
theorem encoderReconMarginal_eq_of_eq_reverse [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z}
    {pZ : Z → ℝ} {pXGivenZ : Z → X → ℝ} {qZGivenX : X → Z → ℝ}
    (hp_norm : ∀ z, ∫ x, pXGivenZ z x ∂μX = 1)
    (hsupp : ∀ x z, decoderDataMarginal μZ pZ pXGivenZ x = 0 →
      decoderJoint pZ pXGivenZ (x, z) = 0)
    (hinv : ∀ x z, qZGivenX x z = decoderReverseCond μZ pZ pXGivenZ x z)
    (z : Z) :
    encoderReconMarginal μX μZ pZ pXGivenZ qZGivenX z = pZ z := by
  rw [encoderReconMarginal_apply]
  have hpt : (fun x ↦ decoderDataMarginal μZ pZ pXGivenZ x * qZGivenX x z) =
      fun x ↦ pXGivenZ z x * pZ z := by
    ext x
    have hrev := decoderJoint_eq_reverse hsupp (x, z)
    rw [hinv x z, mul_comm]
    exact hrev.symm
  rw [hpt, integral_mul_const, hp_norm z, one_mul]

end JointAndMarginals

end Papers.arxiv_2311_06527
