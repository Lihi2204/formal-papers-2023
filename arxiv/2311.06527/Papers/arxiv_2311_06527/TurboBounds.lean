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

public import Papers.arxiv_2311_06527.Defs

/-!
# TURBO Variational Mutual Information Bounds, Master Identities, and Optimality

Formalizes the eight TURBO loss/divergence terms (`sec:turbo`), the four variational mutual
information lower bounds, their master decomposition identities, and their unique global
maximizers (`app:turbo`), plus the modified ALAE bound (`app:alae`) of Quétant, Belousov, Kinakh,
and Voloshynovskiy (`arXiv:2311.06527v1`).

## Main declarations

* `Papers.arxiv_2311_06527.lossZtilde`, `Papers.arxiv_2311_06527.divZtilde`,
  `Papers.arxiv_2311_06527.lossXhat`, `Papers.arxiv_2311_06527.divXhat`,
  `Papers.arxiv_2311_06527.lossXtilde`, `Papers.arxiv_2311_06527.divXtilde`,
  `Papers.arxiv_2311_06527.lossZhat`, `Papers.arxiv_2311_06527.divZhat`: eight TURBO loss
  and KLD terms (`sec:turbo`).
* `Papers.arxiv_2311_06527.miBoundDirectZ`, `Papers.arxiv_2311_06527.miBoundDirectX`,
  `Papers.arxiv_2311_06527.miBoundReverseX`, `Papers.arxiv_2311_06527.miBoundReverseZ`: four
  variational mutual information bounds (`app:turbo`).
* `Papers.arxiv_2311_06527.directEncoder_master_identity`,
  `Papers.arxiv_2311_06527.miBoundDirectZ_eq_sub_entropy_iff`,
  `Papers.arxiv_2311_06527.directDecoder_master_identity`,
  `Papers.arxiv_2311_06527.miBoundDirectX_eq_sub_entropy_iff`,
  `Papers.arxiv_2311_06527.miBoundDirectX_at_opt_decoder`,
  `Papers.arxiv_2311_06527.reverseDecoder_master_identity`,
  `Papers.arxiv_2311_06527.miBoundReverseX_eq_sub_entropy_iff`,
  `Papers.arxiv_2311_06527.reverseEncoder_master_identity`,
  `Papers.arxiv_2311_06527.miBoundReverseZ_eq_sub_entropy_iff`,
  `Papers.arxiv_2311_06527.miBoundReverseZ_at_opt_encoder`: master identities and global
  optimality characterizations (`app:turbo`).
* `Papers.arxiv_2311_06527.alaeDivZhat`, `Papers.arxiv_2311_06527.miBoundAlae`,
  `Papers.arxiv_2311_06527.alae_inject`,
  `Papers.arxiv_2311_06527.miBoundAlae_eq_sub_entropy_iff`: ALAE divergence and bound
  (`app:alae`).

## Source correspondence

* `\label{sec:turbo}` (`tex/turbo.tex`, lines 29--36)
* `\label{app:turbo_direct_encoder}`, `\label{app:turbo_reverse_encoder}`
  (`tex/appendix/turbo.tex`)
* `\label{app:alae}` (`tex/appendix/alae.tex`)

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2311_06527

section Definitions

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Direct-path encoder conditional cross-entropy $\mathcal{L}_{\tilde{\mathrm{z}}}$. -/
@[expose] noncomputable def lossZtilde (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ)
    (q : X → Z → ℝ) : ℝ := -∫ xz, pXZ xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ)

theorem lossZtilde_def (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ) (q : X → Z → ℝ) :
    lossZtilde μX μZ pXZ q = -∫ xz, pXZ xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ) := rfl

/-- Direct-path encoder latent marginal divergence $\mathcal{D}_{\tilde{\mathrm{z}}}$. -/
@[expose] noncomputable def divZtilde (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) : ℝ := densityKLDiv μZ pZ (encoderLatentMarginal μX pX q)

theorem divZtilde_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) :
    divZtilde μX μZ pX pZ q = densityKLDiv μZ pZ (encoderLatentMarginal μX pX q) := rfl

/-- Direct-path decoder conditional cross-entropy $\mathcal{L}_{\hat{\mathrm{x}}}$. -/
@[expose] noncomputable def lossXhat (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  -∫ xz, encoderJoint pX q xz * Real.log (p xz.2 xz.1) ∂(μX.prod μZ)

theorem lossXhat_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (q : X → Z → ℝ)
    (p : Z → X → ℝ) : lossXhat μX μZ pX q p =
      -∫ xz, encoderJoint pX q xz * Real.log (p xz.2 xz.1) ∂(μX.prod μZ) := rfl

/-- Direct-path decoder reconstructed data marginal divergence $\mathcal{D}_{\hat{\mathrm{x}}}$. -/
@[expose] noncomputable def divXhat (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (q : X → Z → ℝ)
    (p : Z → X → ℝ) : ℝ := densityKLDiv μX pX (decoderReconMarginal μX μZ pX q p)

theorem divXhat_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (q : X → Z → ℝ)
    (p : Z → X → ℝ) :
    divXhat μX μZ pX q p = densityKLDiv μX pX (decoderReconMarginal μX μZ pX q p) := rfl

/-- Reverse-path decoder conditional cross-entropy $\mathcal{L}_{\tilde{\mathrm{x}}}$. -/
@[expose] noncomputable def lossXtilde (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ)
    (p : Z → X → ℝ) : ℝ := -∫ xz, pXZ xz * Real.log (p xz.2 xz.1) ∂(μX.prod μZ)

theorem lossXtilde_def (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ) (p : Z → X → ℝ) :
    lossXtilde μX μZ pXZ p = -∫ xz, pXZ xz * Real.log (p xz.2 xz.1) ∂(μX.prod μZ) := rfl

/-- Reverse-path decoder synthetic data marginal divergence $\mathcal{D}_{\tilde{\mathrm{x}}}$. -/
@[expose] noncomputable def divXtilde (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (p : Z → X → ℝ) : ℝ := densityKLDiv μX pX (decoderDataMarginal μZ pZ p)

theorem divXtilde_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (p : Z → X → ℝ) :
    divXtilde μX μZ pX pZ p = densityKLDiv μX pX (decoderDataMarginal μZ pZ p) := rfl

/-- Reverse-path encoder conditional cross-entropy $\mathcal{L}_{\hat{\mathrm{z}}}$. -/
@[expose] noncomputable def lossZhat (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ)
    (p : Z → X → ℝ) (q : X → Z → ℝ) : ℝ :=
  -∫ xz, decoderJoint pZ p xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ)

theorem lossZhat_def (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (p : Z → X → ℝ)
    (q : X → Z → ℝ) : lossZhat μX μZ pZ p q =
      -∫ xz, decoderJoint pZ p xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ) := rfl

/-- Reverse-path encoder reconstructed latent marginal divergence
$\mathcal{D}_{\hat{\mathrm{z}}}$. -/
@[expose] noncomputable def divZhat (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (p : Z → X → ℝ)
    (q : X → Z → ℝ) : ℝ := densityKLDiv μZ pZ (encoderReconMarginal μX μZ pZ p q)

theorem divZhat_def (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (p : Z → X → ℝ)
    (q : X → Z → ℝ) :
    divZhat μX μZ pZ p q = densityKLDiv μZ pZ (encoderReconMarginal μX μZ pZ p q) := rfl

/-- Direct-path encoder variational bound $\mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z})$. -/
@[expose] noncomputable def miBoundDirectZ (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) : ℝ :=
  -lossZtilde μX μZ pXZ q - divZtilde μX μZ pX pZ q

theorem miBoundDirectZ_def (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ) (pX : X → ℝ)
    (pZ : Z → ℝ) (q : X → Z → ℝ) :
    miBoundDirectZ μX μZ pXZ pX pZ q = -lossZtilde μX μZ pXZ q - divZtilde μX μZ pX pZ q := rfl

/-- Direct-path decoder variational bound
$\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$. -/
@[expose] noncomputable def miBoundDirectX (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : ℝ := -lossXhat μX μZ pX q p - divXhat μX μZ pX q p

theorem miBoundDirectX_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (q : X → Z → ℝ)
    (p : Z → X → ℝ) :
    miBoundDirectX μX μZ pX q p = -lossXhat μX μZ pX q p - divXhat μX μZ pX q p := rfl

/-- Reverse-path decoder variational bound
$\mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z})$. -/
@[expose] noncomputable def miBoundReverseX (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ)
    (pX : X → ℝ) (pZ : Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  -lossXtilde μX μZ pXZ p - divXtilde μX μZ pX pZ p

theorem miBoundReverseX_def (μX : Measure X) (μZ : Measure Z) (pXZ : X × Z → ℝ) (pX : X → ℝ)
    (pZ : Z → ℝ) (p : Z → X → ℝ) :
    miBoundReverseX μX μZ pXZ pX pZ p = -lossXtilde μX μZ pXZ p - divXtilde μX μZ pX pZ p := rfl

/-- Reverse-path encoder variational bound
$\mathcal{I}_{\phi,\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$. -/
@[expose] noncomputable def miBoundReverseZ (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ)
    (p : Z → X → ℝ) (q : X → Z → ℝ) : ℝ := -lossZhat μX μZ pZ p q - divZhat μX μZ pZ p q

theorem miBoundReverseZ_def (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (p : Z → X → ℝ)
    (q : X → Z → ℝ) :
    miBoundReverseZ μX μZ pZ p q = -lossZhat μX μZ pZ p q - divZhat μX μZ pZ p q := rfl

/-- Modified ALAE adversarial divergence term $\bar{\mathcal{D}}_{\hat{\mathrm{z}}}$. -/
@[expose] noncomputable def alaeDivZhat (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  densityKLDiv μZ (encoderLatentMarginal μX pX q) (encoderReconMarginal μX μZ pZ p q)

theorem alaeDivZhat_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : alaeDivZhat μX μZ pX pZ q p =
      densityKLDiv μZ (encoderLatentMarginal μX pX q) (encoderReconMarginal μX μZ pZ p q) := rfl

/-- Variational bound associated with the ALAE decomposition (`app:alae`, line 32). -/
@[expose] noncomputable def miBoundAlae (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  (∫ xz, encoderJoint pX q xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ)) - alaeDivZhat μX μZ pX pZ q p

theorem miBoundAlae_def (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (q : X → Z → ℝ) (p : Z → X → ℝ) : miBoundAlae μX μZ pX pZ q p =
      (∫ xz, encoderJoint pX q xz * Real.log (q xz.1 xz.2) ∂(μX.prod μZ)) -
        alaeDivZhat μX μZ pX pZ q p := rfl

end Definitions

section InternalHelpers

private lemma integrable_mul_log_div {α : Type*} [MeasurableSpace α] {μ : Measure α} {p a b : α → ℝ}
    (ha : ∀ u, p u ≠ 0 → a u ≠ 0) (hb : ∀ u, p u ≠ 0 → b u ≠ 0)
    (hpa : Integrable (fun u ↦ p u * Real.log (a u)) μ)
    (hpb : Integrable (fun u ↦ p u * Real.log (b u)) μ) :
    Integrable (fun u ↦ p u * Real.log (a u / b u)) μ := by
  have hpt : (fun u ↦ p u * Real.log (a u / b u)) =
      fun u ↦ p u * Real.log (a u) - p u * Real.log (b u) := by
    ext u; by_cases hp : p u = 0 <;> simp [hp, Real.log_div, ha, hb, mul_sub]
  exact hpt ▸ hpa.sub hpb

private lemma integrable_marg_log_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μA : Measure α} {μB : Measure β} [SFinite μA] [SFinite μB]
    {pAB : α × β → ℝ} {pB f : β → ℝ} (hsnd : ∀ b, ∫ a, pAB (a, b) ∂μA = pB b)
    (hi : Integrable (fun ab ↦ pAB ab * Real.log (f ab.2)) (μA.prod μB)) :
    Integrable (fun b ↦ pB b * Real.log (f b)) μB := by
  simpa only [integral_mul_const, hsnd] using hi.integral_prod_right

private theorem densityMutualInfo_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [SFinite μA] [SFinite μB] (pAB : α × β → ℝ)
    (pA : α → ℝ) (pB : β → ℝ) :
    densityMutualInfo μA μB pAB pA pB = densityMutualInfo μB μA (pAB ∘ Prod.swap) pB pA := by
  rw [densityMutualInfo_def, densityMutualInfo_def,
    ← integral_prod_swap (fun ab ↦ pAB ab * Real.log (pAB ab / (pA ab.1 * pB ab.2)))]
  exact integral_congr_ae (ae_of_all _ fun ba ↦ by simp [mul_comm])

private theorem cond_inject_core {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [SFinite μA] [SFinite μB]
    {pAB : α × β → ℝ} {pA : α → ℝ} {pB : β → ℝ} {pG qG : α → β → ℝ}
    (hch : ∀ a b, pAB (a, b) = pG a b * pA a) (hpB : ∀ ab, pAB ab ≠ 0 → pB ab.2 ≠ 0)
    (hq : ∀ ab, pAB ab ≠ 0 → qG ab.1 ab.2 ≠ 0)
    (hi1 : Integrable (fun ab ↦ pAB ab * Real.log (qG ab.1 ab.2 / pB ab.2)) (μA.prod μB))
    (hi2 : Integrable (fun ab ↦ pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) (μA.prod μB)) :
    densityMutualInfo μA μB pAB pA pB =
      (∫ ab, pAB ab * Real.log (qG ab.1 ab.2 / pB ab.2) ∂(μA.prod μB)) +
        ∫ a, pA a * densityKLDiv μB (pG a) (qG a) ∂μA := by
  rw [densityMutualInfo_def]
  have hpt : (fun ab : α × β ↦ pAB ab * Real.log (pAB ab / (pA ab.1 * pB ab.2))) =
      fun ab ↦ pAB ab * Real.log (qG ab.1 ab.2 / pB ab.2) +
        pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2) := by
    ext ⟨a, b⟩; by_cases h0 : pAB (a, b) = 0
    · simp [h0]
    · have hc := hch a b
      have ha : pA a ≠ 0 := fun h ↦ h0 (by simp [hc, h])
      have hg : pG a b ≠ 0 := fun h ↦ h0 (by simp [hc, h])
      have hb := hpB (a, b) h0; have hqb := hq (a, b) h0
      have hf : pAB (a, b) / (pA a * pB b) = (qG a b / pB b) * (pG a b / qG a b) := by
        rw [hc]; field_simp [ha, hb, hqb]
      rw [hf, Real.log_mul (div_ne_zero hqb hb) (div_ne_zero hg hqb), mul_add]
  rw [hpt, integral_add hi1 hi2]; congr 1
  have hp : (fun ab : α × β ↦ pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) =
      fun ab ↦ pA ab.1 * (pG ab.1 ab.2 * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) := by
    ext ⟨a, b⟩; rw [hch a b]; ring
  rw [hp, integral_prod _ (hp ▸ hi2)]
  exact integral_congr_ae (ae_of_all _ fun a ↦ by
    dsimp only; rw [integral_const_mul, densityKLDiv_def])

private theorem marg_inject_core {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [SFinite μA] [SFinite μB]
    {pAB : α × β → ℝ} {pB : β → ℝ} {qG : α → β → ℝ} {qT : β → ℝ}
    (hsnd : ∀ b, ∫ a, pAB (a, b) ∂μA = pB b) (hpB : ∀ ab, pAB ab ≠ 0 → pB ab.2 ≠ 0)
    (hq : ∀ ab, pAB ab ≠ 0 → qG ab.1 ab.2 ≠ 0) (hqT : ∀ ab, pAB ab ≠ 0 → qT ab.2 ≠ 0)
    (hiq : Integrable (fun ab ↦ pAB ab * Real.log (qG ab.1 ab.2)) (μA.prod μB))
    (hir : Integrable (fun ab ↦ pAB ab * Real.log (pB ab.2 / qT ab.2)) (μA.prod μB))
    (hiT : Integrable (fun ab ↦ pAB ab * Real.log (qT ab.2)) (μA.prod μB)) :
    (∫ ab, pAB ab * Real.log (qG ab.1 ab.2 / pB ab.2) ∂(μA.prod μB)) =
      (∫ ab, pAB ab * Real.log (qG ab.1 ab.2) ∂(μA.prod μB)) -
        densityKLDiv μB pB qT + densityCrossEntropy μB pB qT := by
  have hpt : (fun ab : α × β ↦ pAB ab * Real.log (qG ab.1 ab.2 / pB ab.2)) =
      fun ab ↦ (pAB ab * Real.log (qG ab.1 ab.2) -
        pAB ab * Real.log (pB ab.2 / qT ab.2)) - pAB ab * Real.log (qT ab.2) := by
    ext ⟨a, b⟩; by_cases h0 : pAB (a, b) = 0
    · simp [h0]
    · have hb := hpB (a, b) h0; have hqb := hq (a, b) h0; have hTb := hqT (a, b) h0
      have hf : qG a b / pB b = qG a b / ((pB b / qT b) * qT b) := by field_simp [hb, hTb]
      rw [hf, Real.log_div hqb (mul_ne_zero (div_ne_zero hb hTb) hTb),
        Real.log_mul (div_ne_zero hb hTb) hTb]; ring
  rw [hpt,
    integral_sub (f := fun ab ↦ pAB ab * Real.log (qG ab.1 ab.2) -
      pAB ab * Real.log (pB ab.2 / qT ab.2))
      (g := fun ab ↦ pAB ab * Real.log (qT ab.2)) (hiq.sub hir) hiT,
    integral_sub (f := fun ab ↦ pAB ab * Real.log (qG ab.1 ab.2))
      (g := fun ab ↦ pAB ab * Real.log (pB ab.2 / qT ab.2)) hiq hir,
    integral_prod_symm _ hir, integral_prod_symm _ hiT, densityKLDiv_def, densityCrossEntropy_def]
  have hkl : (∫ b, ∫ a, pAB (a, b) * Real.log (pB b / qT b) ∂μA ∂μB) =
      ∫ b, pB b * Real.log (pB b / qT b) ∂μB :=
    integral_congr_ae (ae_of_all _ fun b ↦ by dsimp only; rw [integral_mul_const, hsnd b])
  have hce : (∫ b, ∫ a, pAB (a, b) * Real.log (qT b) ∂μA ∂μB) =
      ∫ b, pB b * Real.log (qT b) ∂μB :=
    integral_congr_ae (ae_of_all _ fun b ↦ by dsimp only; rw [integral_mul_const, hsnd b])
  rw [hkl, hce]; ring

private theorem ae_mul_klDiv_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [SFinite μA] [SFinite μB]
    {pAB : α × β → ℝ} {pA : α → ℝ} {pG qG : α → β → ℝ}
    (hpA₀ : ∀ a, 0 ≤ pA a) (hpG₀ : ∀ a b, 0 ≤ pG a b) (hqG₀ : ∀ a b, 0 ≤ qG a b)
    (hpG1 : ∀ a, 0 < pA a → ∫ b, pG a b ∂μB = 1) (hqG1 : ∀ a, ∫ b, qG a b ∂μB = 1)
    (hch : ∀ a b, pAB (a, b) = pG a b * pA a) (hsp : ∀ a b, pG a b ≠ 0 → qG a b ≠ 0)
    (hi2 : Integrable (fun ab ↦ pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) (μA.prod μB)) :
    0 ≤ᵐ[μA] fun a ↦ pA a * densityKLDiv μB (pG a) (qG a) := by
  filter_upwards [hi2.prod_right_ae] with a ha
  by_cases h0 : pA a = 0
  · simp [h0]
  · have hp := lt_of_le_of_ne (hpA₀ a) (Ne.symm h0)
    have hpt : (fun b ↦ pG a b * Real.log (pG a b / qG a b)) =
        fun b ↦ (pA a)⁻¹ * (pAB (a, b) * Real.log (pG a b / qG a b)) := by
      ext b; rw [hch a b]; field_simp [ne_of_gt hp]
    exact mul_nonneg (hpA₀ a) (densityKLDiv_nonneg_of_support (hpG₀ a) (hqG₀ a)
      (integrable_of_integral_eq_one (hpG1 a hp)) (integrable_of_integral_eq_one (hqG1 a))
      (hpG1 a hp) (hqG1 a) (hsp a) (hpt ▸ ha.const_mul (pA a)⁻¹))

private theorem ae_marginal_eq_of_cond_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [SFinite μA] [SFinite μB]
    {pAB : α × β → ℝ} {pA : α → ℝ} {pB : β → ℝ} {pG qG : α → β → ℝ}
    (hpA₀ : ∀ a, 0 ≤ pA a) (hch : ∀ a b, pAB (a, b) = pG a b * pA a)
    (hsnd : ∀ b, ∫ a, pAB (a, b) ∂μA = pB b)
    (hm : Measurable (fun ab : α × β ↦ |qG ab.1 ab.2 * pA ab.1 - pAB ab|))
    (hae : ∀ᵐ a ∂μA, 0 < pA a → qG a =ᵐ[μB] pG a) :
    (fun b ↦ ∫ a, qG a b * pA a ∂μA) =ᵐ[μB] pB := by
  let g : α × β → ℝ := fun ab ↦ |qG ab.1 ab.2 * pA ab.1 - pAB ab|
  have hgm : Measurable (fun ab ↦ ENNReal.ofReal (g ab)) := ENNReal.measurable_ofReal.comp hm
  have h1 : (∫⁻ a, ∫⁻ b, ENNReal.ofReal (g (a, b)) ∂μB ∂μA) = 0 := by
    rw [lintegral_eq_zero_iff hgm.lintegral_prod_right]
    filter_upwards [hae] with a ha; simp only [Pi.zero_apply]
    rw [lintegral_eq_zero_iff (f := fun y : β ↦ ENNReal.ofReal (g (a, y)))
      (hgm.comp measurable_prodMk_left)]
    by_cases h0 : pA a = 0
    · exact ae_of_all _ fun b ↦ by simp [g, h0, hch a b]
    · filter_upwards [ha (lt_of_le_of_ne (hpA₀ a) (Ne.symm h0))] with b hb
      simp [g, hb, hch a b]
  have h2 : (∫⁻ b, ∫⁻ a, ENNReal.ofReal (g (a, b)) ∂μA ∂μB) = 0 := by
    rw [← lintegral_prod_symm (fun ab ↦ ENNReal.ofReal (g ab)) hgm.aemeasurable,
      lintegral_prod (fun ab ↦ ENNReal.ofReal (g ab)) hgm.aemeasurable, h1]
  rw [lintegral_eq_zero_iff hgm.lintegral_prod_left] at h2
  filter_upwards [h2] with b hb; simp only [Pi.zero_apply] at hb
  rw [lintegral_eq_zero_iff (f := fun a : α ↦ ENNReal.ofReal (g (a, b)))
    (hgm.comp measurable_prodMk_right)] at hb
  have hbeq : (fun a ↦ qG a b * pA a) =ᵐ[μA] fun a ↦ pAB (a, b) := by
    filter_upwards [hb] with a ha
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at ha
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ha)
  rw [integral_congr_ae hbeq, hsnd b]

private lemma encoderReverseCond_integral_eq_one {X Z : Type*} [MeasurableSpace X]
    (μX : Measure X) {pX : X → ℝ} {q : X → Z → ℝ} {z : Z}
    (hz : encoderLatentMarginal μX pX q z ≠ 0) :
    ∫ x, encoderReverseCond μX pX q z x ∂μX = 1 := by
  simp only [encoderReverseCond_apply]
  rw [integral_div, ← encoderLatentMarginal_apply, div_self hz]

private lemma decoderReverseCond_integral_eq_one {X Z : Type*} [MeasurableSpace Z]
    (μZ : Measure Z) {pZ : Z → ℝ} {p : Z → X → ℝ} {x : X}
    (hx : decoderDataMarginal μZ pZ p x ≠ 0) :
    ∫ z, decoderReverseCond μZ pZ p x z ∂μZ = 1 := by
  simp only [decoderReverseCond_apply]; rw [integral_div, ← decoderDataMarginal_apply, div_self hx]

private theorem master_le_sub_entropy_core {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μA : Measure α} {μB : Measure β} [SFinite μA] [SFinite μB] {mi bound ent : ℝ}
    {pAB : α × β → ℝ} {pA : α → ℝ} {pG qG : α → β → ℝ} {pB qB : β → ℝ}
    (hm : mi = bound + ent + (∫ a, pA a * densityKLDiv μB (pG a) (qG a) ∂μA) +
      densityKLDiv μB pB qB)
    (hpA₀ : ∀ a, 0 ≤ pA a) (hpB₀ : ∀ b, 0 ≤ pB b) (hqB₀ : ∀ b, 0 ≤ qB b)
    (hpG₀ : ∀ a b, 0 ≤ pG a b) (hqG₀ : ∀ a b, 0 ≤ qG a b)
    (hpB1 : ∫ b, pB b ∂μB = 1) (hqB1 : ∫ b, qB b ∂μB = 1)
    (hpG1 : ∀ a, 0 < pA a → ∫ b, pG a b ∂μB = 1) (hqG1 : ∀ a, ∫ b, qG a b ∂μB = 1)
    (hch : ∀ a b, pAB (a, b) = pG a b * pA a)
    (hspB : ∀ b, pB b ≠ 0 → qB b ≠ 0) (hspG : ∀ a b, pG a b ≠ 0 → qG a b ≠ 0)
    (hi2 : Integrable (fun ab ↦ pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) (μA.prod μB))
    (hpBlp : Integrable (fun b ↦ pB b * Real.log (pB b)) μB)
    (hpBlq : Integrable (fun b ↦ pB b * Real.log (qB b)) μB) : bound ≤ mi - ent := by
  have h1 := integral_nonneg_of_ae (ae_mul_klDiv_nonneg μA μB hpA₀ hpG₀ hqG₀ hpG1 hqG1 hch hspG hi2)
  have h2 := densityKLDiv_nonneg_of_support hpB₀ hqB₀ (integrable_of_integral_eq_one hpB1)
    (integrable_of_integral_eq_one hqB1) hpB1 hqB1 hspB
    (integrable_mul_log_div (fun _ h ↦ h) hspB hpBlp hpBlq)
  linarith

private theorem master_eq_sub_entropy_iff_core {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μA : Measure α} {μB : Measure β} [SFinite μA] [SFinite μB] {mi bound ent : ℝ}
    {pAB : α × β → ℝ} {pA : α → ℝ} {pG qG : α → β → ℝ} {pB qB : β → ℝ}
    (hm : mi = bound + ent + (∫ a, pA a * densityKLDiv μB (pG a) (qG a) ∂μA) +
      densityKLDiv μB pB qB)
    (hpA₀ : ∀ a, 0 ≤ pA a) (hpB₀ : ∀ b, 0 ≤ pB b) (hqB₀ : ∀ b, 0 ≤ qB b)
    (hpG₀ : ∀ a b, 0 ≤ pG a b) (hqG₀ : ∀ a b, 0 ≤ qG a b)
    (hpB1 : ∫ b, pB b ∂μB = 1) (hqB1 : ∫ b, qB b ∂μB = 1)
    (hpG1 : ∀ a, 0 < pA a → ∫ b, pG a b ∂μB = 1) (hqG1 : ∀ a, ∫ b, qG a b ∂μB = 1)
    (hch : ∀ a b, pAB (a, b) = pG a b * pA a)
    (hspB : ∀ b, pB b ≠ 0 → qB b ≠ 0) (hspG : ∀ a b, pG a b ≠ 0 → qG a b ≠ 0)
    (hi2 : Integrable (fun ab ↦ pAB ab * Real.log (pG ab.1 ab.2 / qG ab.1 ab.2)) (μA.prod μB))
    (hpBlp : Integrable (fun b ↦ pB b * Real.log (pB b)) μB)
    (hpBlq : Integrable (fun b ↦ pB b * Real.log (qB b)) μB)
    (hmarg_imp : (∀ᵐ a ∂μA, 0 < pA a → qG a =ᵐ[μB] pG a) → qB =ᵐ[μB] pB) :
    (bound = mi - ent) ↔ ∀ᵐ a ∂μA, 0 < pA a → qG a =ᵐ[μB] pG a := by
  have hmkl := integrable_mul_log_div (fun _ h ↦ h) hspB hpBlp hpBlq
  have hnn := ae_mul_klDiv_nonneg μA μB hpA₀ hpG₀ hqG₀ hpG1 hqG1 hch hspG hi2
  have h1 := integral_nonneg_of_ae hnn
  have h2 := densityKLDiv_nonneg_of_support hpB₀ hqB₀ (integrable_of_integral_eq_one hpB1)
    (integrable_of_integral_eq_one hqB1) hpB1 hqB1 hspB hmkl
  have hout : Integrable (fun a ↦ pA a * densityKLDiv μB (pG a) (qG a)) μA := by
    have hpt : (fun a ↦ ∫ b, pAB (a, b) * Real.log (pG a b / qG a b) ∂μB) =
        fun a ↦ pA a * densityKLDiv μB (pG a) (qG a) := by
      ext a
      have hi : (fun b ↦ pAB (a, b) * Real.log (pG a b / qG a b)) =
          fun b ↦ pA a * (pG a b * Real.log (pG a b / qG a b)) := by ext b; rw [hch a b]; ring
      rw [hi, integral_const_mul, densityKLDiv_def]
    exact hpt ▸ hi2.integral_prod_left
  have hkl_iff : ∀ a, 0 < pA a → Integrable (fun b ↦ pG a b * Real.log (pG a b / qG a b)) μB →
      (densityKLDiv μB (pG a) (qG a) = 0 ↔ qG a =ᵐ[μB] pG a) := fun a hp hxi ↦ by
    rw [densityKLDiv_eq_zero_iff_ae (hpG₀ a) (hqG₀ a) (integrable_of_integral_eq_one (hpG1 a hp))
      (integrable_of_integral_eq_one (hqG1 a)) (hpG1 a hp) (hqG1 a) (hspG a) hxi]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  constructor
  · intro heq
    have hz1 : ∫ a, pA a * densityKLDiv μB (pG a) (qG a) ∂μA = 0 := by linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hout).mp hz1, hi2.prod_right_ae]
      with a hx hxi hp
    simp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.mp hx with h0 | hk
    · exact absurd h0 (ne_of_gt hp)
    · have hpt : (fun b ↦ pG a b * Real.log (pG a b / qG a b)) =
          fun b ↦ (pA a)⁻¹ * (pAB (a, b) * Real.log (pG a b / qG a b)) := by
        ext b; rw [hch a b]; field_simp [ne_of_gt hp]
      exact (hkl_iff a hp (hpt ▸ hxi.const_mul (pA a)⁻¹)).mp hk
  · intro hae
    have hz1 : ∫ a, pA a * densityKLDiv μB (pG a) (qG a) ∂μA = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, hi2.prod_right_ae] with a hx hxi; simp only [Pi.zero_apply]
      by_cases h0 : pA a = 0
      · simp [h0]
      · have hp := lt_of_le_of_ne (hpA₀ a) (Ne.symm h0)
        have hpt : (fun b ↦ pG a b * Real.log (pG a b / qG a b)) =
            fun b ↦ (pA a)⁻¹ * (pAB (a, b) * Real.log (pG a b / qG a b)) := by
          ext b; rw [hch a b]; field_simp [ne_of_gt hp]
        simp [(hkl_iff a hp (hpt ▸ hxi.const_mul (pA a)⁻¹)).mpr (hx hp)]
    have hz2 := (densityKLDiv_eq_zero_iff_ae hpB₀ hqB₀ (integrable_of_integral_eq_one hpB1)
      (integrable_of_integral_eq_one hqB1) hpB1 hqB1 hspB hmkl).mpr (hmarg_imp hae).symm
    linarith

end InternalHelpers

section DirectEncoder

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
variable {pXZ : X × Z → ℝ} {pX : X → ℝ} {pZ : Z → ℝ} {pZGivenX q : X → Z → ℝ}

/-- **Marginal consistency at the optimal encoder** (`app:turbo_direct_encoder`, line 80). -/
theorem encoderLatentMarginal_ae_eq_of_cond_ae_eq (hpX₀ : ∀ x, 0 ≤ pX x)
    (hp_chain : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x) (hsnd : ∀ z, ∫ x, pXZ (x, z) ∂μX = pZ z)
    (hmeas : Measurable (fun xz : X × Z ↦ |q xz.1 xz.2 * pX xz.1 - pXZ xz|))
    (hae : ∀ᵐ x ∂μX, 0 < pX x → q x =ᵐ[μZ] pZGivenX x) :
    encoderLatentMarginal μX pX q =ᵐ[μZ] pZ :=
  ae_marginal_eq_of_cond_ae_eq μX μZ hpX₀ hp_chain hsnd hmeas hae

section Core
variable (hsupp_pZ : ∀ xz, pXZ xz ≠ 0 → pZ xz.2 ≠ 0)
variable (hint_logpZ : Integrable (fun xz ↦ pXZ xz * Real.log (pZ xz.2)) (μX.prod μZ))
variable (hint_logq : Integrable (fun xz ↦ pXZ xz * Real.log (q xz.1 xz.2)) (μX.prod μZ))
include hsupp_pZ hint_logpZ hint_logq

/-- **Direct-path encoder conditional injection** (`eq:turbo_direct_encoder_inject1`). -/
theorem directEncoder_inject1 (hp_chain : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x)
    (hsupp_q : ∀ xz, pXZ xz ≠ 0 → q xz.1 xz.2 ≠ 0)
    (hint2 : Integrable (fun xz ↦ pXZ xz * Real.log (pZGivenX xz.1 xz.2 / q xz.1 xz.2))
      (μX.prod μZ)) :
    densityMutualInfo μX μZ pXZ pX pZ =
      (∫ xz, pXZ xz * Real.log (q xz.1 xz.2 / pZ xz.2) ∂(μX.prod μZ)) +
        ∫ x, pX x * densityKLDiv μZ (pZGivenX x) (q x) ∂μX :=
  cond_inject_core μX μZ hp_chain hsupp_pZ hsupp_q
    (integrable_mul_log_div hsupp_q hsupp_pZ hint_logq hint_logpZ) hint2

/-- **Direct-path encoder intermediate bound** (`eq:turbo_direct_encoder_bound1`). -/
theorem directEncoder_intermediate_bound (hpX₀ : ∀ x, 0 ≤ pX x)
    (hpG₀ : ∀ x z, 0 ≤ pZGivenX x z) (hqG₀ : ∀ x z, 0 ≤ q x z)
    (hpG_one : ∀ x, 0 < pX x → ∫ z, pZGivenX x z ∂μZ = 1) (hqG_one : ∀ x, ∫ z, q x z ∂μZ = 1)
    (hp_chain : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x)
    (hsupp_cond : ∀ x z, pZGivenX x z ≠ 0 → q x z ≠ 0)
    (hint2 : Integrable (fun xz ↦ pXZ xz * Real.log (pZGivenX xz.1 xz.2 / q xz.1 xz.2))
      (μX.prod μZ)) :
    (∫ xz, pXZ xz * Real.log (q xz.1 xz.2 / pZ xz.2) ∂(μX.prod μZ)) ≤
      densityMutualInfo μX μZ pXZ pX pZ := by
  have hid := directEncoder_inject1 (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq hp_chain
    (fun xz h0 ↦ hsupp_cond xz.1 xz.2 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])) hint2
  have hn := integral_nonneg_of_ae
    (ae_mul_klDiv_nonneg μX μZ hpX₀ hpG₀ hqG₀ hpG_one hqG_one hp_chain hsupp_cond hint2)
  linarith

section Marginal
variable (hsnd : ∀ z, ∫ x, pXZ (x, z) ∂μX = pZ z)
variable (hsupp_marg : ∀ z, pZ z ≠ 0 → encoderLatentMarginal μX pX q z ≠ 0)
variable (hint_logqTil : Integrable
  (fun xz ↦ pXZ xz * Real.log (encoderLatentMarginal μX pX q xz.2)) (μX.prod μZ))
include hsnd hsupp_marg hint_logqTil

/-- **Direct-path encoder marginal injection** (`eq:turbo_direct_encoder_inject2`). -/
theorem directEncoder_inject2 (hsupp_q : ∀ xz, pXZ xz ≠ 0 → q xz.1 xz.2 ≠ 0) :
    (∫ xz, pXZ xz * Real.log (q xz.1 xz.2 / pZ xz.2) ∂(μX.prod μZ)) =
      miBoundDirectZ μX μZ pXZ pX pZ q +
        densityCrossEntropy μZ pZ (encoderLatentMarginal μX pX q) := by
  have hqT : ∀ xz, pXZ xz ≠ 0 → encoderLatentMarginal μX pX q xz.2 ≠ 0 :=
    fun xz h0 ↦ hsupp_marg xz.2 (hsupp_pZ xz h0)
  rw [miBoundDirectZ_def, lossZtilde_def, divZtilde_def]
  have hid := marg_inject_core μX μZ hsnd hsupp_pZ hsupp_q hqT hint_logq
    (integrable_mul_log_div hsupp_pZ hqT hint_logpZ hint_logqTil) hint_logqTil
  linarith

section Full
variable (hp_chain : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x)
variable (hint2 : Integrable (fun xz ↦ pXZ xz * Real.log (pZGivenX xz.1 xz.2 / q xz.1 xz.2))
  (μX.prod μZ))
include hp_chain hint2

/-- **Direct-path encoder master decomposition identity**. -/
theorem directEncoder_master_identity (hsupp_q : ∀ xz, pXZ xz ≠ 0 → q xz.1 xz.2 ≠ 0) :
    densityMutualInfo μX μZ pXZ pX pZ =
      miBoundDirectZ μX μZ pXZ pX pZ q + densityDiffEntropy μZ pZ +
        (∫ x, pX x * densityKLDiv μZ (pZGivenX x) (q x) ∂μX) +
        densityKLDiv μZ pZ (encoderLatentMarginal μX pX q) := by
  have h1 := directEncoder_inject1 (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
    hp_chain hsupp_q hint2
  have h2 := directEncoder_inject2 (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
    hsnd hsupp_marg hint_logqTil hsupp_q
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqTil)
  linarith

section Bounded
variable (hpX₀ : ∀ x, 0 ≤ pX x) (hpG₀ : ∀ x z, 0 ≤ pZGivenX x z) (hqG₀ : ∀ x z, 0 ≤ q x z)
variable (hpG_one : ∀ x, 0 < pX x → ∫ z, pZGivenX x z ∂μZ = 1) (hqG_one : ∀ x, ∫ z, q x z ∂μZ = 1)
variable (hsupp_cond : ∀ x z, pZGivenX x z ≠ 0 → q x z ≠ 0)
include hpX₀ hpG₀ hqG₀ hpG_one hqG_one hsupp_cond

/-- **Direct-path encoder mutual information lower bound** (`eq:turbo_direct_encoder_bound2`). -/
theorem miBoundDirectZ_le_mutualInfo
    (hce_nonneg : 0 ≤ densityCrossEntropy μZ pZ (encoderLatentMarginal μX pX q)) :
    miBoundDirectZ μX μZ pXZ pX pZ q ≤ densityMutualInfo μX μZ pXZ pX pZ := by
  have hb := directEncoder_intermediate_bound (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
    hpX₀ hpG₀ hqG₀ hpG_one hqG_one hp_chain hsupp_cond hint2
  have h2 := directEncoder_inject2 (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
    hsnd hsupp_marg hint_logqTil
    (fun xz h0 ↦ hsupp_cond xz.1 xz.2 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h]))
  linarith

section Optimal
variable (hpZ₀ : ∀ z, 0 ≤ pZ z) (hpZ_one : ∫ z, pZ z ∂μZ = 1)
variable (hqTil_one : ∫ z, encoderLatentMarginal μX pX q z ∂μZ = 1)
include hpZ₀ hpZ_one hqTil_one

/-- **Unconditional upper bound on $\mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z})$**. -/
theorem miBoundDirectZ_le_sub_entropy :
    miBoundDirectZ μX μZ pXZ pX pZ q ≤
      densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μZ pZ :=
  master_le_sub_entropy_core
    (directEncoder_master_identity (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
      hsnd hsupp_marg hint_logqTil hp_chain hint2
      (fun xz h0 ↦ hsupp_cond xz.1 xz.2 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])))
    hpX₀ hpZ₀ (fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hqG₀ x z) (hpX₀ x)) hpG₀ hqG₀
    hpZ_one hqTil_one hpG_one hqG_one hp_chain hsupp_marg hsupp_cond hint2
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqTil)

/-- **Unique global maximizer of $\mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z})$**. -/
theorem miBoundDirectZ_eq_sub_entropy_iff
    (hmeas : Measurable (fun xz : X × Z ↦ |q xz.1 xz.2 * pX xz.1 - pXZ xz|)) :
    (miBoundDirectZ μX μZ pXZ pX pZ q =
      densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μZ pZ) ↔
      ∀ᵐ x ∂μX, 0 < pX x → q x =ᵐ[μZ] pZGivenX x :=
  master_eq_sub_entropy_iff_core
    (directEncoder_master_identity (μX := μX) (μZ := μZ) hsupp_pZ hint_logpZ hint_logq
      hsnd hsupp_marg hint_logqTil hp_chain hint2
      (fun xz h0 ↦ hsupp_cond xz.1 xz.2 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])))
    hpX₀ hpZ₀ (fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hqG₀ x z) (hpX₀ x)) hpG₀ hqG₀
    hpZ_one hqTil_one hpG_one hqG_one hp_chain hsupp_marg hsupp_cond hint2
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqTil)
    (fun hae ↦ encoderLatentMarginal_ae_eq_of_cond_ae_eq hpX₀ hp_chain hsnd hmeas hae)

end Optimal
end Bounded
end Full
end Marginal
end Core
end DirectEncoder

section DirectDecoder

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
variable {pX : X → ℝ} {q : X → Z → ℝ} {p : Z → X → ℝ}
variable (hint_logpX : Integrable (fun xz ↦ encoderJoint pX q xz * Real.log (pX xz.1)) (μX.prod μZ))
variable (hint_logp : Integrable (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1))
  (μX.prod μZ))
include hint_logpX hint_logp

/-- **Direct-path decoder conditional injection** (`eq:turbo_direct_x_bound1`). -/
theorem directDecoder_inject1
    (hsupp_qTil : ∀ x z, encoderLatentMarginal μX pX q z = 0 → encoderJoint pX q (x, z) = 0)
    (hsupp_p : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0)
    (hint2 : Integrable (fun xz ↦ encoderJoint pX q xz *
      Real.log (encoderReverseCond μX pX q xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ)) :
    densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) =
      (∫ xz, encoderJoint pX q xz * Real.log (p xz.2 xz.1 / pX xz.1) ∂(μX.prod μZ)) +
        ∫ z, encoderLatentMarginal μX pX q z *
          densityKLDiv μX (encoderReverseCond μX pX q z) (p z) ∂μZ := by
  rw [densityMutualInfo_swap,
    cond_inject_core μZ μX (pAB := encoderJoint pX q ∘ Prod.swap)
      (pG := encoderReverseCond μX pX q) (qG := p)
      (fun z x ↦ encoderJoint_eq_reverse hsupp_qTil (x, z))
      (fun zx h ↦ right_ne_zero_of_mul h) (fun zx h ↦ hsupp_p zx.swap h)
      (integrable_mul_log_div hsupp_p (fun _ h0 ↦ right_ne_zero_of_mul h0)
        hint_logp hint_logpX).swap hint2.swap]
  congr 1
  exact integral_prod_swap (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1 / pX xz.1))

section Marginal
variable (hq_norm : ∀ x, ∫ z, q x z ∂μZ = 1)
variable (hsupp_marg : ∀ x, pX x ≠ 0 → decoderReconMarginal μX μZ pX q p x ≠ 0)
variable (hint_logpHat : Integrable
  (fun xz ↦ encoderJoint pX q xz * Real.log (decoderReconMarginal μX μZ pX q p xz.1)) (μX.prod μZ))
include hq_norm hsupp_marg hint_logpHat

/-- **Direct-path decoder marginal injection** (`eq:turbo_direct_x_bound2`). -/
theorem directDecoder_inject2 (hsupp_p : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0) :
    (∫ xz, encoderJoint pX q xz * Real.log (p xz.2 xz.1 / pX xz.1) ∂(μX.prod μZ)) =
      miBoundDirectX μX μZ pX q p +
        densityCrossEntropy μX pX (decoderReconMarginal μX μZ pX q p) := by
  have hfst : ∀ x, ∫ z, encoderJoint pX q (x, z) ∂μZ = pX x := fun x ↦ by
    simp only [encoderJoint_apply, integral_mul_const, hq_norm x, one_mul]
  have hpX : ∀ xz, encoderJoint pX q xz ≠ 0 → pX xz.1 ≠ 0 := fun _ h0 ↦ right_ne_zero_of_mul h0
  have hpH : ∀ xz, encoderJoint pX q xz ≠ 0 → decoderReconMarginal μX μZ pX q p xz.1 ≠ 0 :=
    fun xz h0 ↦ hsupp_marg xz.1 (hpX xz h0)
  rw [miBoundDirectX_def, lossXhat_def, divXhat_def,
    ← integral_prod_swap (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1 / pX xz.1)),
    ← integral_prod_swap (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1))]
  have hid := marg_inject_core μZ μX (pAB := encoderJoint pX q ∘ Prod.swap) (qG := p)
    (qT := decoderReconMarginal μX μZ pX q p) hfst (fun zx h ↦ hpX zx.swap h)
    (fun zx h ↦ hsupp_p zx.swap h) (fun zx h ↦ hpH zx.swap h)
    hint_logp.swap (integrable_mul_log_div hpX hpH hint_logpX hint_logpHat).swap hint_logpHat.swap
  dsimp only [Function.comp, Prod.swap] at hid ⊢; linarith

section Full
variable (hsupp_qTil : ∀ x z, encoderLatentMarginal μX pX q z = 0 → encoderJoint pX q (x, z) = 0)
variable (hint2 : Integrable (fun xz ↦ encoderJoint pX q xz *
  Real.log (encoderReverseCond μX pX q xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ))
include hsupp_qTil hint2

/-- **Direct-path decoder master decomposition identity**. -/
theorem directDecoder_master_identity
    (hsupp_p : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0) :
    densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) =
      miBoundDirectX μX μZ pX q p + densityDiffEntropy μX pX +
        (∫ z, encoderLatentMarginal μX pX q z *
          densityKLDiv μX (encoderReverseCond μX pX q z) (p z) ∂μZ) +
        densityKLDiv μX pX (decoderReconMarginal μX μZ pX q p) := by
  have hfst : ∀ x, ∫ z, encoderJoint pX q (x, z) ∂μZ = pX x := fun x ↦ by
    simp only [encoderJoint_apply, integral_mul_const, hq_norm x, one_mul]
  have h1 := directDecoder_inject1 (μX := μX) (μZ := μZ) hint_logpX hint_logp
    hsupp_qTil hsupp_p hint2
  have h2 := directDecoder_inject2 (μX := μX) (μZ := μZ) hint_logpX hint_logp
    hq_norm hsupp_marg hint_logpHat hsupp_p
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpHat.swap)
  linarith

section Bounded
variable (hpX₀ : ∀ x, 0 ≤ pX x) (hqG₀ : ∀ x z, 0 ≤ q x z) (hpG₀ : ∀ z x, 0 ≤ p z x)
variable (hp_norm : ∀ z, ∫ x, p z x ∂μX = 1)
variable (hsupp_cond : ∀ z x, encoderReverseCond μX pX q z x ≠ 0 → p z x ≠ 0)
include hpX₀ hqG₀ hpG₀ hp_norm hsupp_cond

/-- **Direct-path decoder mutual information lower bound**. -/
theorem miBoundDirectX_le_evolvingMutualInfo
    (hce_nonneg : 0 ≤ densityCrossEntropy μX pX (decoderReconMarginal μX μZ pX q p)) :
    miBoundDirectX μX μZ pX q p ≤
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) := by
  have hsp : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond z x ?_
    rw [encoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_qTil x z hm)
  have h1 := directDecoder_inject1 (μX := μX) (μZ := μZ) hint_logpX hint_logp
    hsupp_qTil hsp hint2
  have h2 := directDecoder_inject2 (μX := μX) (μZ := μZ) hint_logpX hint_logp
    hq_norm hsupp_marg hint_logpHat hsp
  have hT : ∀ z, 0 ≤ encoderLatentMarginal μX pX q z :=
    fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hqG₀ x z) (hpX₀ x)
  have hn := integral_nonneg_of_ae (ae_mul_klDiv_nonneg μZ μX
    (pG := encoderReverseCond μX pX q) hT
    (fun z x ↦ div_nonneg (mul_nonneg (hqG₀ x z) (hpX₀ x)) (hT z)) hpG₀
    (fun z hz ↦ encoderReverseCond_integral_eq_one μX (ne_of_gt hz)) hp_norm
    (fun z x ↦ encoderJoint_eq_reverse hsupp_qTil (x, z)) hsupp_cond hint2.swap)
  linarith

section Optimal
variable (hpX_one : ∫ x, pX x ∂μX = 1)
variable (hpHat_one : ∫ x, decoderReconMarginal μX μZ pX q p x ∂μX = 1)
include hpX_one hpHat_one

/-- **Unconditional upper bound on
$\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$**. -/
theorem miBoundDirectX_le_sub_entropy :
    miBoundDirectX μX μZ pX q p ≤
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) -
        densityDiffEntropy μX pX := by
  have hsp : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond z x ?_
    rw [encoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_qTil x z hm)
  have hT : ∀ z, 0 ≤ encoderLatentMarginal μX pX q z :=
    fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hqG₀ x z) (hpX₀ x)
  have hfst : ∀ x, ∫ z, encoderJoint pX q (x, z) ∂μZ = pX x := fun x ↦ by
    simp only [encoderJoint_apply, integral_mul_const, hq_norm x, one_mul]
  exact master_le_sub_entropy_core
    (directDecoder_master_identity (μX := μX) (μZ := μZ) hint_logpX hint_logp
      hq_norm hsupp_marg hint_logpHat hsupp_qTil hint2 hsp)
    hT hpX₀ (fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hT z) (hpG₀ z x))
    (fun z x ↦ div_nonneg (mul_nonneg (hqG₀ x z) (hpX₀ x)) (hT z)) hpG₀
    hpX_one hpHat_one (fun z hz ↦ encoderReverseCond_integral_eq_one μX (ne_of_gt hz)) hp_norm
    (fun z x ↦ encoderJoint_eq_reverse hsupp_qTil (x, z)) hsupp_marg hsupp_cond hint2.swap
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpHat.swap)

/-- **Unique global maximizer of
$\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$** for fixed $\phi$. -/
theorem miBoundDirectX_eq_sub_entropy_iff
    (hmeas : Measurable (fun zx : Z × X ↦
      |p zx.1 zx.2 * encoderLatentMarginal μX pX q zx.1 - encoderJoint pX q zx.swap|)) :
    (miBoundDirectX μX μZ pX q p =
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) -
        densityDiffEntropy μX pX) ↔
      ∀ᵐ z ∂μZ, 0 < encoderLatentMarginal μX pX q z → p z =ᵐ[μX] encoderReverseCond μX pX q z := by
  have hsp : ∀ xz, encoderJoint pX q xz ≠ 0 → p xz.2 xz.1 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond z x ?_
    rw [encoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_qTil x z hm)
  have hT : ∀ z, 0 ≤ encoderLatentMarginal μX pX q z :=
    fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hqG₀ x z) (hpX₀ x)
  have hfst : ∀ x, ∫ z, encoderJoint pX q (x, z) ∂μZ = pX x := fun x ↦ by
    simp only [encoderJoint_apply, integral_mul_const, hq_norm x, one_mul]
  refine master_eq_sub_entropy_iff_core
    (directDecoder_master_identity (μX := μX) (μZ := μZ) hint_logpX hint_logp
      hq_norm hsupp_marg hint_logpHat hsupp_qTil hint2 hsp)
    hT hpX₀ (fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hT z) (hpG₀ z x))
    (fun z x ↦ div_nonneg (mul_nonneg (hqG₀ x z) (hpX₀ x)) (hT z)) hpG₀ hpX_one hpHat_one
    (fun z hz ↦ encoderReverseCond_integral_eq_one μX (ne_of_gt hz)) hp_norm
    (fun z x ↦ encoderJoint_eq_reverse hsupp_qTil (x, z)) hsupp_marg hsupp_cond hint2.swap
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpHat.swap) fun hae ↦ ?_
  filter_upwards [ae_marginal_eq_of_cond_ae_eq μZ μX hT
    (fun z x ↦ encoderJoint_eq_reverse hsupp_qTil (x, z)) hfst hmeas hae] with x hx
  simpa only [decoderReconMarginal_apply, mul_comm] using hx

/-- **Optimal value of $\mathcal{I}_{\phi,\theta^*}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$**
(`app:turbo_direct_decoder`, line 145). -/
theorem miBoundDirectX_at_opt_decoder
    (hmeas : Measurable (fun zx : Z × X ↦
      |p zx.1 zx.2 * encoderLatentMarginal μX pX q zx.1 - encoderJoint pX q zx.swap|))
    (hae : ∀ᵐ z ∂μZ, 0 < encoderLatentMarginal μX pX q z →
      p z =ᵐ[μX] encoderReverseCond μX pX q z) :
    miBoundDirectX μX μZ pX q p =
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) -
        densityDiffEntropy μX pX :=
  (miBoundDirectX_eq_sub_entropy_iff hint_logpX hint_logp hq_norm hsupp_marg hint_logpHat
    hsupp_qTil hint2 hpX₀ hqG₀ hpG₀ hp_norm hsupp_cond hpX_one hpHat_one hmeas).mpr hae

end Optimal
end Bounded
end Full
end Marginal
end DirectDecoder

section ReverseDecoder

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
variable {pXZ : X × Z → ℝ} {pX : X → ℝ} {pZ : Z → ℝ} {p₀ p : Z → X → ℝ}
variable (hsupp_pX : ∀ xz, pXZ xz ≠ 0 → pX xz.1 ≠ 0)
variable (hint_logpX : Integrable (fun xz ↦ pXZ xz * Real.log (pX xz.1)) (μX.prod μZ))
variable (hint_logp : Integrable (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1)) (μX.prod μZ))
include hsupp_pX hint_logpX hint_logp

/-- **Reverse-path decoder conditional injection** (`eq:turbo_reverse_x_bound1`). -/
theorem reverseDecoder_inject1 (hp_chain : ∀ x z, pXZ (x, z) = p₀ z x * pZ z)
    (hsupp_p : ∀ xz, pXZ xz ≠ 0 → p xz.2 xz.1 ≠ 0)
    (hint2 : Integrable (fun xz ↦ pXZ xz * Real.log (p₀ xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ)) :
    densityMutualInfo μX μZ pXZ pX pZ =
      (∫ xz, pXZ xz * Real.log (p xz.2 xz.1 / pX xz.1) ∂(μX.prod μZ)) +
        ∫ z, pZ z * densityKLDiv μX (p₀ z) (p z) ∂μZ := by
  rw [densityMutualInfo_swap,
    cond_inject_core μZ μX (pAB := pXZ ∘ Prod.swap) (pG := p₀) (qG := p)
      (fun z x ↦ hp_chain x z) (fun zx h ↦ hsupp_pX zx.swap h) (fun zx h ↦ hsupp_p zx.swap h)
      (integrable_mul_log_div hsupp_p hsupp_pX hint_logp hint_logpX).swap hint2.swap]
  congr 1; exact integral_prod_swap (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1 / pX xz.1))

section Marginal
variable (hfst : ∀ x, ∫ z, pXZ (x, z) ∂μZ = pX x)
variable (hsupp_marg : ∀ x, pX x ≠ 0 → decoderDataMarginal μZ pZ p x ≠ 0)
variable (hint_logpTil : Integrable
  (fun xz ↦ pXZ xz * Real.log (decoderDataMarginal μZ pZ p xz.1)) (μX.prod μZ))
include hfst hsupp_marg hint_logpTil

/-- **Reverse-path decoder marginal injection** (`eq:turbo_reverse_x_bound2`). -/
theorem reverseDecoder_inject2 (hsupp_p : ∀ xz, pXZ xz ≠ 0 → p xz.2 xz.1 ≠ 0) :
    (∫ xz, pXZ xz * Real.log (p xz.2 xz.1 / pX xz.1) ∂(μX.prod μZ)) =
      miBoundReverseX μX μZ pXZ pX pZ p +
        densityCrossEntropy μX pX (decoderDataMarginal μZ pZ p) := by
  have hpT : ∀ xz, pXZ xz ≠ 0 → decoderDataMarginal μZ pZ p xz.1 ≠ 0 :=
    fun xz h0 ↦ hsupp_marg xz.1 (hsupp_pX xz h0)
  rw [miBoundReverseX_def, lossXtilde_def, divXtilde_def,
    ← integral_prod_swap (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1 / pX xz.1)),
    ← integral_prod_swap (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1))]
  have hid := marg_inject_core μZ μX (pAB := pXZ ∘ Prod.swap) (qG := p)
    (qT := decoderDataMarginal μZ pZ p) hfst (fun zx h ↦ hsupp_pX zx.swap h)
    (fun zx h ↦ hsupp_p zx.swap h) (fun zx h ↦ hpT zx.swap h)
    hint_logp.swap (integrable_mul_log_div hsupp_pX hpT hint_logpX hint_logpTil).swap
    hint_logpTil.swap
  dsimp only [Function.comp, Prod.swap] at hid ⊢; linarith

section Full
variable (hp_chain : ∀ x z, pXZ (x, z) = p₀ z x * pZ z)
variable (hint2 : Integrable (fun xz ↦ pXZ xz * Real.log (p₀ xz.2 xz.1 / p xz.2 xz.1))
  (μX.prod μZ))
include hp_chain hint2

/-- **Reverse-path decoder master decomposition identity**. -/
theorem reverseDecoder_master_identity (hsupp_p : ∀ xz, pXZ xz ≠ 0 → p xz.2 xz.1 ≠ 0) :
    densityMutualInfo μX μZ pXZ pX pZ =
      miBoundReverseX μX μZ pXZ pX pZ p + densityDiffEntropy μX pX +
        (∫ z, pZ z * densityKLDiv μX (p₀ z) (p z) ∂μZ) +
        densityKLDiv μX pX (decoderDataMarginal μZ pZ p) := by
  have h1 := reverseDecoder_inject1 (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
    hp_chain hsupp_p hint2
  have h2 := reverseDecoder_inject2 (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
    hfst hsupp_marg hint_logpTil hsupp_p
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpTil.swap)
  linarith

section Bounded
variable (hpZ₀ : ∀ z, 0 ≤ pZ z) (hpG₀ : ∀ z x, 0 ≤ p₀ z x) (hqG₀ : ∀ z x, 0 ≤ p z x)
variable (hpG_one : ∀ z, 0 < pZ z → ∫ x, p₀ z x ∂μX = 1) (hqG_one : ∀ z, ∫ x, p z x ∂μX = 1)
variable (hsupp_cond : ∀ z x, p₀ z x ≠ 0 → p z x ≠ 0)
include hpZ₀ hpG₀ hqG₀ hpG_one hqG_one hsupp_cond

/-- **Reverse-path decoder mutual information lower bound**. -/
theorem miBoundReverseX_le_mutualInfo
    (hce_nonneg : 0 ≤ densityCrossEntropy μX pX (decoderDataMarginal μZ pZ p)) :
    miBoundReverseX μX μZ pXZ pX pZ p ≤ densityMutualInfo μX μZ pXZ pX pZ := by
  have hsp : ∀ xz, pXZ xz ≠ 0 → p xz.2 xz.1 ≠ 0 :=
    fun xz h0 ↦ hsupp_cond xz.2 xz.1 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])
  have h1 := reverseDecoder_inject1 (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
    hp_chain hsp hint2
  have h2 := reverseDecoder_inject2 (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
    hfst hsupp_marg hint_logpTil hsp
  have hn := integral_nonneg_of_ae (ae_mul_klDiv_nonneg μZ μX hpZ₀ hpG₀ hqG₀ hpG_one hqG_one
    (fun z x ↦ hp_chain x z) hsupp_cond hint2.swap)
  linarith

section Optimal
variable (hpX₀ : ∀ x, 0 ≤ pX x) (hpX_one : ∫ x, pX x ∂μX = 1)
variable (hpTil_one : ∫ x, decoderDataMarginal μZ pZ p x ∂μX = 1)
include hpX₀ hpX_one hpTil_one

/-- **Unconditional upper bound on $\mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z})$**. -/
theorem miBoundReverseX_le_sub_entropy :
    miBoundReverseX μX μZ pXZ pX pZ p ≤
      densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μX pX :=
  master_le_sub_entropy_core
    (reverseDecoder_master_identity (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
      hfst hsupp_marg hint_logpTil hp_chain hint2
      (fun xz h0 ↦ hsupp_cond xz.2 xz.1 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])))
    hpZ₀ hpX₀ (fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hqG₀ z x) (hpZ₀ z)) hpG₀ hqG₀
    hpX_one hpTil_one hpG_one hqG_one (fun z x ↦ hp_chain x z) hsupp_marg hsupp_cond hint2.swap
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpTil.swap)

/-- **Unique global maximizer of $\mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z})$**. -/
theorem miBoundReverseX_eq_sub_entropy_iff
    (hmeas : Measurable (fun zx : Z × X ↦ |p zx.1 zx.2 * pZ zx.1 - pXZ zx.swap|)) :
    (miBoundReverseX μX μZ pXZ pX pZ p =
      densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μX pX) ↔
      ∀ᵐ z ∂μZ, 0 < pZ z → p z =ᵐ[μX] p₀ z :=
  master_eq_sub_entropy_iff_core
    (reverseDecoder_master_identity (μX := μX) (μZ := μZ) hsupp_pX hint_logpX hint_logp
      hfst hsupp_marg hint_logpTil hp_chain hint2
      (fun xz h0 ↦ hsupp_cond xz.2 xz.1 fun h ↦ h0 (by simp [hp_chain xz.1 xz.2, h])))
    hpZ₀ hpX₀ (fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hqG₀ z x) (hpZ₀ z)) hpG₀ hqG₀
    hpX_one hpTil_one hpG_one hqG_one (fun z x ↦ hp_chain x z) hsupp_marg hsupp_cond hint2.swap
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpX.swap)
    (integrable_marg_log_right (μA := μZ) (μB := μX) hfst hint_logpTil.swap)
    (fun hae ↦ ae_marginal_eq_of_cond_ae_eq μZ μX hpZ₀ (fun z x ↦ hp_chain x z) hfst hmeas hae)

end Optimal
end Bounded
end Full
end Marginal
end ReverseDecoder

section ReverseEncoder

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
variable {pZ : Z → ℝ} {p : Z → X → ℝ} {q : X → Z → ℝ}
variable (hint_logpZ : Integrable (fun xz ↦ decoderJoint pZ p xz * Real.log (pZ xz.2)) (μX.prod μZ))
variable (hint_logq : Integrable (fun xz ↦ decoderJoint pZ p xz * Real.log (q xz.1 xz.2))
  (μX.prod μZ))
include hint_logpZ hint_logq

/-- **Reverse-path encoder conditional injection** (`eq:turbo_reverse_z_bound1`). -/
theorem reverseEncoder_inject1
    (hsupp_pTil : ∀ x z, decoderDataMarginal μZ pZ p x = 0 → decoderJoint pZ p (x, z) = 0)
    (hsupp_q : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0)
    (hint2 : Integrable (fun xz ↦ decoderJoint pZ p xz *
      Real.log (decoderReverseCond μZ pZ p xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ)) :
    densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ =
      (∫ xz, decoderJoint pZ p xz * Real.log (q xz.1 xz.2 / pZ xz.2) ∂(μX.prod μZ)) +
        ∫ x, decoderDataMarginal μZ pZ p x *
          densityKLDiv μZ (decoderReverseCond μZ pZ p x) (q x) ∂μX :=
  cond_inject_core μX μZ (fun x z ↦ decoderJoint_eq_reverse hsupp_pTil (x, z))
    (fun _ h0 ↦ right_ne_zero_of_mul h0) hsupp_q
    (integrable_mul_log_div hsupp_q (fun _ h0 ↦ right_ne_zero_of_mul h0) hint_logq hint_logpZ) hint2

section Marginal
variable (hp_norm : ∀ z, ∫ x, p z x ∂μX = 1)
variable (hsupp_marg : ∀ z, pZ z ≠ 0 → encoderReconMarginal μX μZ pZ p q z ≠ 0)
variable (hint_logqHat : Integrable
  (fun xz ↦ decoderJoint pZ p xz * Real.log (encoderReconMarginal μX μZ pZ p q xz.2)) (μX.prod μZ))
include hp_norm hsupp_marg hint_logqHat

/-- **Reverse-path encoder marginal injection** (`eq:turbo_reverse_z_bound2`). -/
theorem reverseEncoder_inject2 (hsupp_q : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0) :
    (∫ xz, decoderJoint pZ p xz * Real.log (q xz.1 xz.2 / pZ xz.2) ∂(μX.prod μZ)) =
      miBoundReverseZ μX μZ pZ p q +
        densityCrossEntropy μZ pZ (encoderReconMarginal μX μZ pZ p q) := by
  have hsnd : ∀ z, ∫ x, decoderJoint pZ p (x, z) ∂μX = pZ z := fun z ↦ by
    simp only [decoderJoint_apply, integral_mul_const, hp_norm z, one_mul]
  have hpZ : ∀ xz, decoderJoint pZ p xz ≠ 0 → pZ xz.2 ≠ 0 := fun _ h0 ↦ right_ne_zero_of_mul h0
  have hqH : ∀ xz, decoderJoint pZ p xz ≠ 0 → encoderReconMarginal μX μZ pZ p q xz.2 ≠ 0 :=
    fun xz h0 ↦ hsupp_marg xz.2 (hpZ xz h0)
  rw [miBoundReverseZ_def, lossZhat_def, divZhat_def]
  have hid := marg_inject_core μX μZ hsnd hpZ hsupp_q hqH hint_logq
    (integrable_mul_log_div hpZ hqH hint_logpZ hint_logqHat) hint_logqHat
  linarith

section Full
variable (hsupp_pTil : ∀ x z, decoderDataMarginal μZ pZ p x = 0 → decoderJoint pZ p (x, z) = 0)
variable (hint2 : Integrable (fun xz ↦ decoderJoint pZ p xz *
  Real.log (decoderReverseCond μZ pZ p xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ))
include hsupp_pTil hint2

/-- **Reverse-path encoder master decomposition identity**. -/
theorem reverseEncoder_master_identity
    (hsupp_q : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0) :
    densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ =
      miBoundReverseZ μX μZ pZ p q + densityDiffEntropy μZ pZ +
        (∫ x, decoderDataMarginal μZ pZ p x *
          densityKLDiv μZ (decoderReverseCond μZ pZ p x) (q x) ∂μX) +
        densityKLDiv μZ pZ (encoderReconMarginal μX μZ pZ p q) := by
  have hsnd : ∀ z, ∫ x, decoderJoint pZ p (x, z) ∂μX = pZ z := fun z ↦ by
    simp only [decoderJoint_apply, integral_mul_const, hp_norm z, one_mul]
  have h1 := reverseEncoder_inject1 (μX := μX) (μZ := μZ) hint_logpZ hint_logq
    hsupp_pTil hsupp_q hint2
  have h2 := reverseEncoder_inject2 (μX := μX) (μZ := μZ) hint_logpZ hint_logq
    hp_norm hsupp_marg hint_logqHat hsupp_q
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqHat)
  linarith

section Bounded
variable (hpZ₀ : ∀ z, 0 ≤ pZ z) (hpG₀ : ∀ z x, 0 ≤ p z x) (hqG₀ : ∀ x z, 0 ≤ q x z)
variable (hq_norm : ∀ x, ∫ z, q x z ∂μZ = 1)
variable (hsupp_cond : ∀ x z, decoderReverseCond μZ pZ p x z ≠ 0 → q x z ≠ 0)
include hpZ₀ hpG₀ hqG₀ hq_norm hsupp_cond

/-- **Reverse-path encoder mutual information lower bound**. -/
theorem miBoundReverseZ_le_evolvingMutualInfo
    (hce_nonneg : 0 ≤ densityCrossEntropy μZ pZ (encoderReconMarginal μX μZ pZ p q)) :
    miBoundReverseZ μX μZ pZ p q ≤
      densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ := by
  have hsq : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond x z ?_
    rw [decoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_pTil x z hm)
  have h1 := reverseEncoder_inject1 (μX := μX) (μZ := μZ) hint_logpZ hint_logq
    hsupp_pTil hsq hint2
  have h2 := reverseEncoder_inject2 (μX := μX) (μZ := μZ) hint_logpZ hint_logq
    hp_norm hsupp_marg hint_logqHat hsq
  have hT : ∀ x, 0 ≤ decoderDataMarginal μZ pZ p x :=
    fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hpG₀ z x) (hpZ₀ z)
  have hn := integral_nonneg_of_ae (ae_mul_klDiv_nonneg μX μZ
    (pG := decoderReverseCond μZ pZ p) hT
    (fun x z ↦ div_nonneg (mul_nonneg (hpG₀ z x) (hpZ₀ z)) (hT x)) hqG₀
    (fun x hx ↦ decoderReverseCond_integral_eq_one μZ (ne_of_gt hx)) hq_norm
    (fun x z ↦ decoderJoint_eq_reverse hsupp_pTil (x, z)) hsupp_cond hint2)
  linarith

section Optimal
variable (hpZ_one : ∫ z, pZ z ∂μZ = 1)
variable (hqHat_one : ∫ z, encoderReconMarginal μX μZ pZ p q z ∂μZ = 1)
include hpZ_one hqHat_one

/-- **Unconditional upper bound on
$\mathcal{I}_{\phi,\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$**. -/
theorem miBoundReverseZ_le_sub_entropy :
    miBoundReverseZ μX μZ pZ p q ≤
      densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ -
        densityDiffEntropy μZ pZ := by
  have hsq : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond x z ?_
    rw [decoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_pTil x z hm)
  have hT : ∀ x, 0 ≤ decoderDataMarginal μZ pZ p x :=
    fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hpG₀ z x) (hpZ₀ z)
  have hsnd : ∀ z, ∫ x, decoderJoint pZ p (x, z) ∂μX = pZ z := fun z ↦ by
    simp only [decoderJoint_apply, integral_mul_const, hp_norm z, one_mul]
  exact master_le_sub_entropy_core
    (reverseEncoder_master_identity (μX := μX) (μZ := μZ) hint_logpZ hint_logq
      hp_norm hsupp_marg hint_logqHat hsupp_pTil hint2 hsq)
    hT hpZ₀ (fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hT x) (hqG₀ x z))
    (fun x z ↦ div_nonneg (mul_nonneg (hpG₀ z x) (hpZ₀ z)) (hT x)) hqG₀
    hpZ_one hqHat_one (fun x hx ↦ decoderReverseCond_integral_eq_one μZ (ne_of_gt hx)) hq_norm
    (fun x z ↦ decoderJoint_eq_reverse hsupp_pTil (x, z)) hsupp_marg hsupp_cond hint2
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqHat)

/-- **Unique global maximizer of
$\mathcal{I}_{\phi,\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$** for fixed $\theta$. -/
theorem miBoundReverseZ_eq_sub_entropy_iff
    (hmeas : Measurable (fun xz : X × Z ↦
      |q xz.1 xz.2 * decoderDataMarginal μZ pZ p xz.1 - decoderJoint pZ p xz|)) :
    (miBoundReverseZ μX μZ pZ p q =
      densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ -
        densityDiffEntropy μZ pZ) ↔
      ∀ᵐ x ∂μX, 0 < decoderDataMarginal μZ pZ p x → q x =ᵐ[μZ] decoderReverseCond μZ pZ p x := by
  have hsq : ∀ xz, decoderJoint pZ p xz ≠ 0 → q xz.1 xz.2 ≠ 0 := by
    intro ⟨x, z⟩ h0; refine hsupp_cond x z ?_
    rw [decoderReverseCond_apply]; exact div_ne_zero h0 fun hm ↦ h0 (hsupp_pTil x z hm)
  have hT : ∀ x, 0 ≤ decoderDataMarginal μZ pZ p x :=
    fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hpG₀ z x) (hpZ₀ z)
  have hsnd : ∀ z, ∫ x, decoderJoint pZ p (x, z) ∂μX = pZ z := fun z ↦ by
    simp only [decoderJoint_apply, integral_mul_const, hp_norm z, one_mul]
  refine master_eq_sub_entropy_iff_core
    (reverseEncoder_master_identity (μX := μX) (μZ := μZ) hint_logpZ hint_logq
      hp_norm hsupp_marg hint_logqHat hsupp_pTil hint2 hsq)
    hT hpZ₀ (fun z ↦ integral_nonneg fun x ↦ mul_nonneg (hT x) (hqG₀ x z))
    (fun x z ↦ div_nonneg (mul_nonneg (hpG₀ z x) (hpZ₀ z)) (hT x)) hqG₀ hpZ_one hqHat_one
    (fun x hx ↦ decoderReverseCond_integral_eq_one μZ (ne_of_gt hx)) hq_norm
    (fun x z ↦ decoderJoint_eq_reverse hsupp_pTil (x, z)) hsupp_marg hsupp_cond hint2
    (integrable_marg_log_right hsnd hint_logpZ) (integrable_marg_log_right hsnd hint_logqHat)
    fun hae ↦ ?_
  filter_upwards [ae_marginal_eq_of_cond_ae_eq μX μZ hT
    (fun x z ↦ decoderJoint_eq_reverse hsupp_pTil (x, z)) hsnd hmeas hae] with z hz
  simpa only [encoderReconMarginal_apply, mul_comm] using hz

/-- **Optimal value of
$\mathcal{I}_{\phi^\dagger,\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$**
(`app:turbo_reverse_encoder`, line 267). -/
theorem miBoundReverseZ_at_opt_encoder
    (hmeas : Measurable (fun xz : X × Z ↦
      |q xz.1 xz.2 * decoderDataMarginal μZ pZ p xz.1 - decoderJoint pZ p xz|))
    (hae : ∀ᵐ x ∂μX, 0 < decoderDataMarginal μZ pZ p x →
      q x =ᵐ[μZ] decoderReverseCond μZ pZ p x) :
    miBoundReverseZ μX μZ pZ p q =
      densityMutualInfo μX μZ (decoderJoint pZ p) (decoderDataMarginal μZ pZ p) pZ -
        densityDiffEntropy μZ pZ :=
  (miBoundReverseZ_eq_sub_entropy_iff hint_logpZ hint_logq hp_norm hsupp_marg hint_logqHat
    hsupp_pTil hint2 hpZ₀ hpG₀ hqG₀ hq_norm hsupp_cond hpZ_one hqHat_one hmeas).mpr hae

end Optimal
end Bounded
end Full
end Marginal
end ReverseEncoder

section ALAE

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
variable {pX : X → ℝ} {pZ : Z → ℝ} {q : X → Z → ℝ} {p : Z → X → ℝ}
variable (hsupp_qTil : ∀ xz, encoderJoint pX q xz ≠ 0 → encoderLatentMarginal μX pX q xz.2 ≠ 0)
variable (hsupp_marg : ∀ z, encoderLatentMarginal μX pX q z ≠ 0 →
  encoderReconMarginal μX μZ pZ p q z ≠ 0)
variable (hint_logq : Integrable (fun xz ↦ encoderJoint pX q xz * Real.log (q xz.1 xz.2))
  (μX.prod μZ))
variable (hint_logqTil : Integrable
  (fun xz ↦ encoderJoint pX q xz * Real.log (encoderLatentMarginal μX pX q xz.2)) (μX.prod μZ))
variable (hint_logqHat : Integrable
  (fun xz ↦ encoderJoint pX q xz * Real.log (encoderReconMarginal μX μZ pZ p q xz.2)) (μX.prod μZ))
include hsupp_qTil hsupp_marg hint_logq hint_logqTil hint_logqHat

/-- **ALAE modified marginal injection** (`eq:alae_bound`). -/
theorem alae_inject :
    densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) =
      miBoundAlae μX μZ pX pZ q p +
        densityCrossEntropy μZ (encoderLatentMarginal μX pX q)
          (encoderReconMarginal μX μZ pZ p q) := by
  have hq_snd : ∀ z, ∫ x, encoderJoint pX q (x, z) ∂μX = encoderLatentMarginal μX pX q z :=
    fun _ ↦ rfl
  have hid := marg_inject_core μX μZ hq_snd hsupp_qTil (fun _ h0 ↦ left_ne_zero_of_mul h0)
    (fun xz h0 ↦ hsupp_marg xz.2 (hsupp_qTil xz h0)) hint_logq
    (integrable_mul_log_div hsupp_qTil (fun xz h0 ↦ hsupp_marg xz.2 (hsupp_qTil xz h0))
      hint_logqTil hint_logqHat)
    hint_logqHat
  have hmi : densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) =
      ∫ xz, encoderJoint pX q xz * Real.log (q xz.1 xz.2 / encoderLatentMarginal μX pX q xz.2)
        ∂(μX.prod μZ) := by
    rw [densityMutualInfo_def]; refine integral_congr_ae (ae_of_all _ fun ⟨x, z⟩ ↦ ?_); dsimp only
    by_cases h0 : encoderJoint pX q (x, z) = 0
    · rw [h0, zero_mul, zero_mul]
    · have hpX0 : pX x ≠ 0 := right_ne_zero_of_mul h0
      rw [encoderJoint_apply]
      have hfac : q x z * pX x / (pX x * encoderLatentMarginal μX pX q z) =
          q x z / encoderLatentMarginal μX pX q z := by field_simp [hpX0]
      rw [hfac]
  rw [miBoundAlae_def, alaeDivZhat_def, hmi]; linarith

/-- **ALAE variational mutual information lower bound** (`app:alae`, line 32). -/
theorem miBoundAlae_le_evolvingMutualInfo
    (hce_nonneg : 0 ≤ densityCrossEntropy μZ (encoderLatentMarginal μX pX q)
      (encoderReconMarginal μX μZ pZ p q)) :
    miBoundAlae μX μZ pX pZ q p ≤
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) := by
  have hid := alae_inject (pZ := pZ) (p := p)
    hsupp_qTil hsupp_marg hint_logq hint_logqTil hint_logqHat
  linarith

section Optimal
variable (hqTil₀ : ∀ z, 0 ≤ encoderLatentMarginal μX pX q z)
variable (hqHat₀ : ∀ z, 0 ≤ encoderReconMarginal μX μZ pZ p q z)
variable (hqTil_one : ∫ z, encoderLatentMarginal μX pX q z ∂μZ = 1)
variable (hqHat_one : ∫ z, encoderReconMarginal μX μZ pZ p q z ∂μZ = 1)
include hqTil₀ hqHat₀ hqTil_one hqHat_one

/-- **Unconditional upper bound on the ALAE objective**. -/
theorem miBoundAlae_le_sub_entropy :
    miBoundAlae μX μZ pX pZ q p ≤
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) -
        densityDiffEntropy μZ (encoderLatentMarginal μX pX q) := by
  have hid := alae_inject (pZ := pZ) (p := p)
    hsupp_qTil hsupp_marg hint_logq hint_logqTil hint_logqHat
  have hp := integrable_marg_log_right (fun _ ↦ rfl) hint_logqTil
  have hq := integrable_marg_log_right (fun _ ↦ rfl) hint_logqHat
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg hp hq
  have hkl := densityKLDiv_nonneg_of_support hqTil₀ hqHat₀ (integrable_of_integral_eq_one hqTil_one)
    (integrable_of_integral_eq_one hqHat_one) hqTil_one hqHat_one hsupp_marg
    (integrable_mul_log_div (fun _ h ↦ h) hsupp_marg hp hq)
  linarith

/-- **Optimality characterization for the ALAE variational bound**. -/
theorem miBoundAlae_eq_sub_entropy_iff :
    (miBoundAlae μX μZ pX pZ q p =
      densityMutualInfo μX μZ (encoderJoint pX q) pX (encoderLatentMarginal μX pX q) -
        densityDiffEntropy μZ (encoderLatentMarginal μX pX q)) ↔
      encoderLatentMarginal μX pX q =ᵐ[μZ] encoderReconMarginal μX μZ pZ p q := by
  have hid := alae_inject (pZ := pZ) (p := p)
    hsupp_qTil hsupp_marg hint_logq hint_logqTil hint_logqHat
  have hp := integrable_marg_log_right (fun _ ↦ rfl) hint_logqTil
  have hq := integrable_marg_log_right (fun _ ↦ rfl) hint_logqHat
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp_marg hp hq
  have hiff := densityKLDiv_eq_zero_iff_ae hqTil₀ hqHat₀ (integrable_of_integral_eq_one hqTil_one)
    (integrable_of_integral_eq_one hqHat_one) hqTil_one hqHat_one hsupp_marg
    (integrable_mul_log_div (fun _ h ↦ h) hsupp_marg hp hq)
  rw [← hiff]; constructor <;> (intro h; linarith)

end Optimal
end ALAE

end Papers.arxiv_2311_06527
