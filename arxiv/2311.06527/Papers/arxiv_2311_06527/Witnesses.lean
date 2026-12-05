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

public import Papers.arxiv_2311_06527.Framework

/-!
# Concrete Non-Vacuity Witnesses and Non-Coincidence of TURBO Maximizers

Formalizes concrete finite and continuous models witnessing joint non-vacuity of the standing
variational hypotheses and proving the strict non-coincidence of the separate direct-path and
reverse-path variational maximizers (`app:turbo_direct_decoder`, `app:turbo_reverse_encoder`) of
Quétant, Belousov, Kinakh, and Voloshynovskiy (`arXiv:2311.06527v1`).

## Main declarations

* `Papers.arxiv_2311_06527.corrJoint`, `Papers.arxiv_2311_06527.unifBool`,
  `Papers.arxiv_2311_06527.corrCond`, `Papers.arxiv_2311_06527.detCond`: correlated
  `Bool × Bool` model and deterministic bijection encoder/decoder.
* `Papers.arxiv_2311_06527.correlatedBool_joint_valid`: joint validity and strictly positive
  mutual information $I(\mathbf{X};\mathbf{Z}) > 0$.
* `Papers.arxiv_2311_06527.correlatedBool_noncoincidence_maximizers`: direct-path maximizer
  non-coincidence $\arg\max_\phi \mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z}) \ne
  \arg\max_\phi \mathcal{I}_{\phi,\theta^*(\phi)}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$
  (`app:turbo_direct_decoder`, line 148).
* `Papers.arxiv_2311_06527.correlatedBool_reverse_noncoincidence_maximizers`: symmetric
  reverse-path maximizer non-coincidence
  $\arg\max_\theta \mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z}) \ne$
  $\arg\max_\theta
  \mathcal{I}_{\phi^\dagger(\theta),\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$
  (`app:turbo_reverse_encoder`, line 269).
* `Papers.arxiv_2311_06527.correlatedBool_club_bounds_valid`,
  `Papers.arxiv_2311_06527.correlatedBool_turboLoss_bounds_valid`,
  `Papers.arxiv_2311_06527.affineGaussian_flow_valid`: joint non-vacuity witnesses for the
  CLUB sensitive-attribute bounds, connected TURBO loss bounds, and Normalizing Flow
  pushforward/change-of-variables equivalence.

## Source correspondence

* `\label{app:turbo_direct_decoder}` (line 148) and `\label{app:turbo_reverse_encoder}`
  (line 269) (`tex/appendix/turbo.tex`): non-coincidence of the
  separate variational maximizers.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_06527

section CorrelatedBoolModel

/-- Correlated joint density on `Bool × Bool` with diagonal mass $3/8$ and off-diagonal $1/8$. -/
@[expose] noncomputable def corrJoint (xz : Bool × Bool) : ℝ :=
  if xz.1 == xz.2 then (3 / 8 : ℝ) else (1 / 8 : ℝ)

/-- Uniform marginal density on `Bool`. -/
@[expose] noncomputable def unifBool (_ : Bool) : ℝ := (1 / 2 : ℝ)

/-- True conditional density $p(\mathbf{z}\mid\mathbf{x})$ for `corrJoint`. -/
@[expose] noncomputable def corrCond (x z : Bool) : ℝ :=
  if x == z then (3 / 4 : ℝ) else (1 / 4 : ℝ)

/-- Deterministic identity conditional density $\mathbf{1}_{\mathbf{z}=\mathbf{x}}$ on `Bool`. -/
@[expose] noncomputable def detCond (x z : Bool) : ℝ :=
  if x == z then (1 : ℝ) else (0 : ℝ)

/-- Exact CLUB sensitive attacker conditional $q_{\theta_s}(\mathbf{s}\mid\mathbf{z})$ for
`corrJoint` with encoder `corrCond`. -/
@[expose] noncomputable def corrClubAttacker (z s : Bool) : ℝ :=
  if z == s then (5 / 8 : ℝ) else (3 / 8 : ℝ)

private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂Measure.count = f false + f true := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [add_comm]

private lemma integral_count_bool_prod (f : Bool × Bool → ℝ) :
    ∫ xz : Bool × Bool, f xz ∂(Measure.count.prod Measure.count) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [integral_prod f Integrable.of_finite, integral_count_bool,
    integral_count_bool, integral_count_bool]
  ring

private lemma ae_count_bool {P : Bool → Prop} : (∀ᵐ b ∂Measure.count, P b) ↔ ∀ b, P b := by
  rw [ae_iff]
  constructor
  · intro h b
    by_contra hb
    have hle : Measure.count ({b} : Set Bool) ≤ Measure.count {x | ¬P x} :=
      measure_mono (Set.singleton_subset_iff.mpr hb)
    rw [h, nonpos_iff_eq_zero, Measure.count_singleton] at hle
    exact one_ne_zero hle
  · intro h
    have hempty : {x : Bool | ¬P x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (h x)
    rw [hempty, measure_empty]

private lemma corrCond_integral (x : Bool) :
    ∫ z, corrCond x z ∂Measure.count = 1 := by
  rw [integral_count_bool]
  cases x <;> norm_num [corrCond]

private lemma corrJoint_fst (x : Bool) :
    ∫ z, corrJoint (x, z) ∂Measure.count = unifBool x := by
  rw [integral_count_bool]
  cases x <;> norm_num [corrJoint, unifBool]

private lemma corrJoint_snd (z : Bool) :
    ∫ x, corrJoint (x, z) ∂Measure.count = unifBool z := by
  rw [integral_count_bool]
  cases z <;> norm_num [corrJoint, unifBool]

private lemma corrCond_latent_marg :
    encoderLatentMarginal Measure.count unifBool corrCond = unifBool := by
  ext z
  rw [encoderLatentMarginal_apply, integral_count_bool]
  cases z <;> norm_num [corrCond, unifBool]

private lemma corrCond_data_marg :
    decoderDataMarginal Measure.count unifBool corrCond = unifBool := by
  ext x
  rw [decoderDataMarginal_apply, integral_count_bool]
  cases x <;> norm_num [corrCond, unifBool]

private lemma detCond_latent_marg :
    encoderLatentMarginal Measure.count unifBool detCond = unifBool := by
  ext z
  rw [encoderLatentMarginal_apply, integral_count_bool]
  cases z <;> norm_num [detCond, unifBool]

private lemma detCond_data_marg :
    decoderDataMarginal Measure.count unifBool detCond = unifBool := by
  ext x
  rw [decoderDataMarginal_apply, integral_count_bool]
  cases x <;> norm_num [detCond, unifBool]

private lemma corrCond_enc_rev (z x : Bool) :
    encoderReverseCond Measure.count unifBool corrCond z x = corrCond z x := by
  rw [encoderReverseCond_apply, corrCond_latent_marg]
  cases z <;> cases x <;> norm_num [corrCond, unifBool]

private lemma corrCond_dec_rev (x z : Bool) :
    decoderReverseCond Measure.count unifBool corrCond x z = corrCond x z := by
  rw [decoderReverseCond_apply, corrCond_data_marg]
  cases x <;> cases z <;> norm_num [corrCond, unifBool]

private lemma detCond_enc_rev (z x : Bool) :
    encoderReverseCond Measure.count unifBool detCond z x = detCond z x := by
  rw [encoderReverseCond_apply, detCond_latent_marg]
  cases z <;> cases x <;> norm_num [detCond, unifBool]

private lemma detCond_dec_rev (x z : Bool) :
    decoderReverseCond Measure.count unifBool detCond x z = detCond x z := by
  rw [decoderReverseCond_apply, detCond_data_marg]
  cases x <;> cases z <;> norm_num [detCond, unifBool]

/-- **Joint satisfiability of the correlated `Bool × Bool` model**: `corrJoint` is a strictly
positive correlated joint density with uniform marginals, true conditional `corrCond`, and positive
mutual information $I(\mathbf{X};\mathbf{Z}) > 0$. -/
theorem correlatedBool_joint_valid :
    (∀ xz, 0 < corrJoint xz) ∧
    (∫ xz, corrJoint xz ∂(Measure.count.prod Measure.count) = 1) ∧
    (dataMarginalX Measure.count corrJoint = unifBool) ∧
    (dataMarginalZ Measure.count corrJoint = unifBool) ∧
    (∀ x z, corrJoint (x, z) = corrCond x z * unifBool x) ∧
    (0 < densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩; cases a <;> cases b <;> norm_num [corrJoint]
  · rw [integral_count_bool_prod]; norm_num [corrJoint]
  · ext x; rw [dataMarginalX_apply]; exact corrJoint_fst x
  · ext z; rw [dataMarginalZ_apply]; exact corrJoint_snd z
  · intro x z; cases x <;> cases z <;> norm_num [corrJoint, corrCond, unifBool]
  · rw [densityMutualInfo_def, integral_count_bool_prod]
    simp only [corrJoint, unifBool, beq_self_eq_true, Bool.false_beq, Bool.true_beq,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (3 / 8 : ℝ) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    have h2 : (1 / 8 : ℝ) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1, h2]
    have hlog : (3 / 8 : ℝ) * Real.log (3 / 2) + (1 / 8 : ℝ) * Real.log (1 / 2) +
        (1 / 8 : ℝ) * Real.log (1 / 2) + (3 / 8 : ℝ) * Real.log (3 / 2) =
        (1 / 4 : ℝ) * Real.log (27 / 16) := by
      have hlog3 : Real.log ((3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ)) =
          3 * Real.log (3 / 2) + Real.log (1 / 2) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      have h27 : (3 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) = 27 / 16 := by norm_num
      rw [h27] at hlog3
      linarith
    rw [hlog]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **Non-coincidence of the separate direct-path variational maximizers**
(`app:turbo_direct_decoder`, line 148): `corrCond` uniquely saturates
$\mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z})$ at
$I(\mathbf{X};\mathbf{Z}) - H(p(\mathbf{z}))$ (via `miBoundDirectZ_eq_sub_entropy_iff`), achieves
its optimal decoder value (via `miBoundDirectX_at_opt_decoder`), yet is strictly dominated on
$\mathcal{I}_{\phi,\theta^*(\phi)}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$ by the
deterministic bijection encoder `detCond`. -/
theorem correlatedBool_noncoincidence_maximizers :
    (∀ q : Bool → Bool → ℝ, (∀ x z, 0 ≤ q x z) →
      (∀ x, ∫ z, q x z ∂Measure.count = 1) →
      (∀ x z, corrCond x z ≠ 0 → q x z ≠ 0) →
      (∀ z, unifBool z ≠ 0 → encoderLatentMarginal Measure.count unifBool q z ≠ 0) →
      ((miBoundDirectZ Measure.count Measure.count corrJoint unifBool unifBool q =
        densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) ↔ q = corrCond)) ∧
    (miBoundDirectZ Measure.count Measure.count corrJoint unifBool unifBool corrCond =
      densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundDirectX Measure.count Measure.count unifBool corrCond corrCond =
      evolvingMutualInfoEncoder Measure.count Measure.count unifBool corrCond -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundDirectX Measure.count Measure.count unifBool detCond detCond =
      evolvingMutualInfoEncoder Measure.count Measure.count unifBool detCond -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundDirectX Measure.count Measure.count unifBool corrCond corrCond <
      miBoundDirectX Measure.count Measure.count unifBool detCond detCond) ∧
    (corrCond ≠ detCond) := by
  have hunif₀ : ∀ b, 0 ≤ unifBool b := fun _ ↦ by norm_num [unifBool]
  have hunif₁ : ∫ b, unifBool b ∂Measure.count = 1 := by
    rw [integral_count_bool]; norm_num [unifBool]
  have hcorr₀ : ∀ x z, 0 ≤ corrCond x z := fun x z ↦ by
    cases x <;> cases z <;> norm_num [corrCond]
  have hdet₀ : ∀ x z, 0 ≤ detCond x z := fun x z ↦ by
    cases x <;> cases z <;> norm_num [detCond]
  have hdet₁ : ∀ x, ∫ z, detCond x z ∂Measure.count = 1 := fun x ↦ by
    rw [integral_count_bool]; cases x <;> norm_num [detCond]
  have hchain : ∀ x z, corrJoint (x, z) = corrCond x z * unifBool x := fun x z ↦ by
    cases x <;> cases z <;> norm_num [corrJoint, corrCond, unifBool]
  have hsupp_pZ : ∀ xz, corrJoint xz ≠ 0 → unifBool xz.2 ≠ 0 :=
    fun _ _ ↦ by norm_num [unifBool]
  have huniq : ∀ q : Bool → Bool → ℝ, (∀ x z, 0 ≤ q x z) →
      (∀ x, ∫ z, q x z ∂Measure.count = 1) →
      (∀ x z, corrCond x z ≠ 0 → q x z ≠ 0) →
      (∀ z, unifBool z ≠ 0 → encoderLatentMarginal Measure.count unifBool q z ≠ 0) →
      ((miBoundDirectZ Measure.count Measure.count corrJoint unifBool unifBool q =
        densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) ↔ q = corrCond) := by
    intro q hq₀ hq₁ hsupp_q hsupp_qTil
    have hqTil₀ : ∀ z, 0 ≤ encoderLatentMarginal Measure.count unifBool q z := fun z ↦
      integral_nonneg fun x ↦ mul_nonneg (hq₀ x z) (hunif₀ x)
    have hqTil_int : Integrable (encoderLatentMarginal Measure.count unifBool q) Measure.count :=
      Integrable.of_finite
    have hqTil₁ : ∫ z, encoderLatentMarginal Measure.count unifBool q z ∂Measure.count = 1 := by
      simp_rw [encoderLatentMarginal_apply, integral_count_bool]
      have hf := hq₁ false
      have ht := hq₁ true
      rw [integral_count_bool] at hf ht
      simp only [unifBool]
      linarith
    have hiff := miBoundDirectZ_eq_sub_entropy_iff (μX := Measure.count) (μZ := Measure.count)
      hsupp_pZ Integrable.of_finite Integrable.of_finite corrJoint_snd hsupp_qTil
      Integrable.of_finite hchain Integrable.of_finite hunif₀ hcorr₀ hq₀
      (fun x _ ↦ corrCond_integral x) hq₁ hsupp_q hunif₀ hunif₁ hqTil₁
      Measurable.of_discrete
    rw [hiff, ae_count_bool]
    constructor
    · intro h
      ext x z
      have hx := h x (by norm_num [unifBool])
      rw [Filter.EventuallyEq, ae_count_bool] at hx
      exact hx z
    · intro h x _
      subst h
      exact Filter.EventuallyEq.rfl
  have hcorr_Z : miBoundDirectZ Measure.count Measure.count corrJoint unifBool unifBool corrCond =
      densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
        densityDiffEntropy Measure.count unifBool :=
    (huniq corrCond hcorr₀ corrCond_integral (fun _ _ h ↦ h)
      (fun z h ↦ by rw [corrCond_latent_marg]; exact h)).mpr rfl
  have hcorr_recon : decoderReconMarginal Measure.count Measure.count unifBool corrCond corrCond =
      unifBool := by
    ext x
    rw [decoderReconMarginal_apply, integral_count_bool, corrCond_latent_marg]
    cases x <;> norm_num [corrCond, unifBool]
  have hdet_recon : decoderReconMarginal Measure.count Measure.count unifBool detCond detCond =
      unifBool := by
    ext x
    rw [decoderReconMarginal_apply, integral_count_bool, detCond_latent_marg]
    cases x <;> norm_num [detCond, unifBool]
  have hcorr_X : miBoundDirectX Measure.count Measure.count unifBool corrCond corrCond =
      evolvingMutualInfoEncoder Measure.count Measure.count unifBool corrCond -
        densityDiffEntropy Measure.count unifBool := by
    refine miBoundDirectX_at_opt_decoder Integrable.of_finite Integrable.of_finite
      corrCond_integral (fun x h ↦ by rw [hcorr_recon]; exact h) Integrable.of_finite
      (fun _ _ h ↦ by rw [corrCond_latent_marg] at h; norm_num [unifBool] at h)
      Integrable.of_finite hunif₀ hcorr₀ hcorr₀ corrCond_integral
      (fun z x h ↦ by rw [corrCond_enc_rev] at h; exact h)
      hunif₁ (by rw [hcorr_recon]; exact hunif₁) Measurable.of_discrete ?_
    refine ae_of_all _ fun z _ ↦ ae_of_all _ fun x ↦ ?_
    rw [corrCond_enc_rev]
  have hdet_X : miBoundDirectX Measure.count Measure.count unifBool detCond detCond =
      evolvingMutualInfoEncoder Measure.count Measure.count unifBool detCond -
        densityDiffEntropy Measure.count unifBool := by
    refine miBoundDirectX_at_opt_decoder Integrable.of_finite Integrable.of_finite
      hdet₁ (fun x h ↦ by rw [hdet_recon]; exact h) Integrable.of_finite
      (fun _ _ h ↦ by rw [detCond_latent_marg] at h; norm_num [unifBool] at h)
      Integrable.of_finite hunif₀ hdet₀ hdet₀ hdet₁
      (fun z x h ↦ by rw [detCond_enc_rev] at h; exact h)
      hunif₁ (by rw [hdet_recon]; exact hunif₁) Measurable.of_discrete ?_
    refine ae_of_all _ fun z _ ↦ ae_of_all _ fun x ↦ ?_
    rw [detCond_enc_rev]
  have hlt : miBoundDirectX Measure.count Measure.count unifBool corrCond corrCond <
      miBoundDirectX Measure.count Measure.count unifBool detCond detCond := by
    have hdiv_corr : divXhat Measure.count Measure.count unifBool corrCond corrCond = 0 := by
      rw [divXhat_def, hcorr_recon, densityKLDiv_self]
    have hdiv_det : divXhat Measure.count Measure.count unifBool detCond detCond = 0 := by
      rw [divXhat_def, hdet_recon, densityKLDiv_self]
    rw [miBoundDirectX_def, miBoundDirectX_def, hdiv_corr, hdiv_det, sub_zero, sub_zero,
      lossXhat_def, lossXhat_def, integral_count_bool_prod, integral_count_bool_prod]
    simp only [encoderJoint_apply, unifBool, corrCond, detCond, beq_self_eq_true,
      Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Real.log_one]
    have hneg : (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) < 0 := by
      have h1 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have h2 : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    linarith
  have hne : corrCond ≠ detCond := fun h ↦ by
    have h0 := congr_fun (congr_fun h false) false
    norm_num [corrCond, detCond] at h0
  exact ⟨huniq, hcorr_Z, hcorr_X, hdet_X, hlt, hne⟩

/-- **Non-coincidence of the separate reverse-path variational maximizers**
(`app:turbo_reverse_encoder`, line 269): `corrCond` uniquely saturates
$\mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z})$ at
$I(\mathbf{X};\mathbf{Z}) - H(p(\mathbf{x}))$ (via `miBoundReverseX_eq_sub_entropy_iff`), achieves
its optimal encoder value (via `miBoundReverseZ_at_opt_encoder`), yet is strictly dominated on
$\mathcal{I}_{\phi^\dagger(\theta),\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$ by the
deterministic bijection decoder `detCond`. -/
theorem correlatedBool_reverse_noncoincidence_maximizers :
    (∀ p : Bool → Bool → ℝ, (∀ z x, 0 ≤ p z x) →
      (∀ z, ∫ x, p z x ∂Measure.count = 1) →
      (∀ z x, corrCond z x ≠ 0 → p z x ≠ 0) →
      (∀ x, unifBool x ≠ 0 → decoderDataMarginal Measure.count unifBool p x ≠ 0) →
      ((miBoundReverseX Measure.count Measure.count corrJoint unifBool unifBool p =
        densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) ↔ p = corrCond)) ∧
    (miBoundReverseX Measure.count Measure.count corrJoint unifBool unifBool corrCond =
      densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundReverseZ Measure.count Measure.count unifBool corrCond corrCond =
      evolvingMutualInfoDecoder Measure.count Measure.count unifBool corrCond -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundReverseZ Measure.count Measure.count unifBool detCond detCond =
      evolvingMutualInfoDecoder Measure.count Measure.count unifBool detCond -
        densityDiffEntropy Measure.count unifBool) ∧
    (miBoundReverseZ Measure.count Measure.count unifBool corrCond corrCond <
      miBoundReverseZ Measure.count Measure.count unifBool detCond detCond) ∧
    (corrCond ≠ detCond) := by
  have hunif₀ : ∀ b, 0 ≤ unifBool b := fun _ ↦ by norm_num [unifBool]
  have hunif₁ : ∫ b, unifBool b ∂Measure.count = 1 := by
    rw [integral_count_bool]; norm_num [unifBool]
  have hcorr₀ : ∀ z x, 0 ≤ corrCond z x := fun z x ↦ by
    cases z <;> cases x <;> norm_num [corrCond]
  have hdet₀ : ∀ z x, 0 ≤ detCond z x := fun z x ↦ by
    cases z <;> cases x <;> norm_num [detCond]
  have hdet₁ : ∀ z, ∫ x, detCond z x ∂Measure.count = 1 := fun z ↦ by
    rw [integral_count_bool]; cases z <;> norm_num [detCond]
  have hchain : ∀ x z, corrJoint (x, z) = corrCond z x * unifBool z := fun x z ↦ by
    cases x <;> cases z <;> norm_num [corrJoint, corrCond, unifBool]
  have hsupp_pX : ∀ xz, corrJoint xz ≠ 0 → unifBool xz.1 ≠ 0 :=
    fun _ _ ↦ by norm_num [unifBool]
  have huniq : ∀ p : Bool → Bool → ℝ, (∀ z x, 0 ≤ p z x) →
      (∀ z, ∫ x, p z x ∂Measure.count = 1) →
      (∀ z x, corrCond z x ≠ 0 → p z x ≠ 0) →
      (∀ x, unifBool x ≠ 0 → decoderDataMarginal Measure.count unifBool p x ≠ 0) →
      ((miBoundReverseX Measure.count Measure.count corrJoint unifBool unifBool p =
        densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) ↔ p = corrCond) := by
    intro p hp₀ hp₁ hsupp_p hsupp_pTil
    have hpTil₁ : ∫ x, decoderDataMarginal Measure.count unifBool p x ∂Measure.count = 1 := by
      simp_rw [decoderDataMarginal_apply, integral_count_bool]
      have hf := hp₁ false
      have ht := hp₁ true
      rw [integral_count_bool] at hf ht
      simp only [unifBool]
      linarith
    have hiff := miBoundReverseX_eq_sub_entropy_iff (μX := Measure.count) (μZ := Measure.count)
      hsupp_pX Integrable.of_finite Integrable.of_finite corrJoint_fst hsupp_pTil
      Integrable.of_finite hchain Integrable.of_finite hunif₀ hcorr₀ hp₀
      (fun z _ ↦ corrCond_integral z) hp₁ hsupp_p hunif₀ hunif₁ hpTil₁
      Measurable.of_discrete
    rw [hiff, ae_count_bool]
    constructor
    · intro h
      ext z x
      have hz := h z (by norm_num [unifBool])
      rw [Filter.EventuallyEq, ae_count_bool] at hz
      exact hz x
    · intro h z _
      subst h
      exact Filter.EventuallyEq.rfl
  have hcorr_X : miBoundReverseX Measure.count Measure.count corrJoint unifBool unifBool corrCond =
      densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
        densityDiffEntropy Measure.count unifBool :=
    (huniq corrCond hcorr₀ corrCond_integral (fun _ _ h ↦ h)
      (fun x h ↦ by rw [corrCond_data_marg]; exact h)).mpr rfl
  have hcorr_recon : encoderReconMarginal Measure.count Measure.count unifBool corrCond corrCond =
      unifBool := by
    ext z
    rw [encoderReconMarginal_apply, integral_count_bool, corrCond_data_marg]
    cases z <;> norm_num [corrCond, unifBool]
  have hdet_recon : encoderReconMarginal Measure.count Measure.count unifBool detCond detCond =
      unifBool := by
    ext z
    rw [encoderReconMarginal_apply, integral_count_bool, detCond_data_marg]
    cases z <;> norm_num [detCond, unifBool]
  have hcorr_Z : miBoundReverseZ Measure.count Measure.count unifBool corrCond corrCond =
      evolvingMutualInfoDecoder Measure.count Measure.count unifBool corrCond -
        densityDiffEntropy Measure.count unifBool := by
    refine miBoundReverseZ_at_opt_encoder Integrable.of_finite Integrable.of_finite
      corrCond_integral (fun z h ↦ by rw [hcorr_recon]; exact h) Integrable.of_finite
      (fun _ _ h ↦ by rw [corrCond_data_marg] at h; norm_num [unifBool] at h)
      Integrable.of_finite hunif₀ hcorr₀ hcorr₀ corrCond_integral
      (fun x z h ↦ by rw [corrCond_dec_rev] at h; exact h)
      hunif₁ (by rw [hcorr_recon]; exact hunif₁) Measurable.of_discrete ?_
    refine ae_of_all _ fun x _ ↦ ae_of_all _ fun z ↦ ?_
    rw [corrCond_dec_rev]
  have hdet_Z : miBoundReverseZ Measure.count Measure.count unifBool detCond detCond =
      evolvingMutualInfoDecoder Measure.count Measure.count unifBool detCond -
        densityDiffEntropy Measure.count unifBool := by
    refine miBoundReverseZ_at_opt_encoder Integrable.of_finite Integrable.of_finite
      hdet₁ (fun z h ↦ by rw [hdet_recon]; exact h) Integrable.of_finite
      (fun _ _ h ↦ by rw [detCond_data_marg] at h; norm_num [unifBool] at h)
      Integrable.of_finite hunif₀ hdet₀ hdet₀ hdet₁
      (fun x z h ↦ by rw [detCond_dec_rev] at h; exact h)
      hunif₁ (by rw [hdet_recon]; exact hunif₁) Measurable.of_discrete ?_
    refine ae_of_all _ fun x _ ↦ ae_of_all _ fun z ↦ ?_
    rw [detCond_dec_rev]
  have hlt : miBoundReverseZ Measure.count Measure.count unifBool corrCond corrCond <
      miBoundReverseZ Measure.count Measure.count unifBool detCond detCond := by
    have hdiv_corr : divZhat Measure.count Measure.count unifBool corrCond corrCond = 0 := by
      rw [divZhat_def, hcorr_recon, densityKLDiv_self]
    have hdiv_det : divZhat Measure.count Measure.count unifBool detCond detCond = 0 := by
      rw [divZhat_def, hdet_recon, densityKLDiv_self]
    rw [miBoundReverseZ_def, miBoundReverseZ_def, hdiv_corr, hdiv_det, sub_zero, sub_zero,
      lossZhat_def, lossZhat_def, integral_count_bool_prod, integral_count_bool_prod]
    simp only [decoderJoint_apply, unifBool, corrCond, detCond, beq_self_eq_true,
      Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Real.log_one]
    have hneg : (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) < 0 := by
      have h1 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have h2 : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    linarith
  have hne : corrCond ≠ detCond := fun h ↦ by
    have h0 := congr_fun (congr_fun h false) false
    norm_num [corrCond, detCond] at h0
  exact ⟨huniq, hcorr_X, hcorr_Z, hdet_Z, hlt, hne⟩

/-- **Joint non-vacuity of the CLUB sensitive-attribute upper bound and privacy-bottleneck loss
inequality**: on `X = S = Z = Bool` with `corrJoint`, `unifBool`, `corrCond`, and exact attacker
`corrClubAttacker`, both `evolvingMutualInfoSensitive_le_clubSensitiveInfoBound_of_exact_attacker`
and `bibaeLoss_add_evolvingMutualInfoSensitive_le_clubLoss` hold non-trivially. -/
theorem correlatedBool_club_bounds_valid :
    (∀ s z, corrClubAttacker z s * encoderLatentMarginal Measure.count unifBool corrCond z =
      sensitiveLatentJoint Measure.count corrJoint corrCond (s, z)) ∧
    (evolvingMutualInfoSensitive Measure.count Measure.count Measure.count
        unifBool unifBool corrJoint corrCond ≤
      clubSensitiveInfoBound Measure.count Measure.count Measure.count
        unifBool unifBool corrJoint corrCond corrClubAttacker) ∧
    (bibaeLoss Measure.count Measure.count unifBool corrCond corrCond 1 +
        (1 : ℝ) * evolvingMutualInfoSensitive Measure.count Measure.count Measure.count
          unifBool unifBool corrJoint corrCond ≤
      clubLoss Measure.count Measure.count Measure.count
        unifBool unifBool corrJoint corrCond corrCond corrClubAttacker 1 1) := by
  have hmargS : ∀ s, ∫ z, sensitiveLatentJoint Measure.count corrJoint corrCond (s, z)
      ∂Measure.count = unifBool s :=
    sensitiveLatentJoint_marginalS corrJoint_snd corrCond_integral (fun _ ↦ Integrable.of_finite)
  have hexact : ∀ s z,
      corrClubAttacker z s * encoderLatentMarginal Measure.count unifBool corrCond z =
        sensitiveLatentJoint Measure.count corrJoint corrCond (s, z) := by
    intro s z
    rw [corrCond_latent_marg, sensitiveLatentJoint_apply, integral_count_bool]
    cases s <;> cases z <;> norm_num [corrClubAttacker, corrJoint, corrCond, unifBool]
  have hqSZ₀ : ∀ sz : Bool × Bool, 0 ≤ sensitiveLatentJoint Measure.count corrJoint corrCond sz :=
    fun ⟨s, z⟩ ↦ by
      rw [sensitiveLatentJoint_apply, integral_count_bool]
      cases s <;> cases z <;> norm_num [corrJoint, corrCond]
  have hqSZ_ne : ∀ sz : Bool × Bool, sensitiveLatentJoint Measure.count corrJoint corrCond sz ≠ 0 :=
    fun ⟨s, z⟩ ↦ by
      rw [sensitiveLatentJoint_apply, integral_count_bool]
      cases s <;> cases z <;> norm_num [corrJoint, corrCond]
  have hunif₀ : ∀ b, 0 ≤ unifBool b := fun _ ↦ by norm_num [unifBool]
  have hunif₁ : ∫ b, unifBool b ∂Measure.count = 1 := by
    rw [integral_count_bool]; norm_num [unifBool]
  have hclub_le := evolvingMutualInfoSensitive_le_clubSensitiveInfoBound_of_exact_attacker
    (μX := Measure.count) (μS := Measure.count) (μZ := Measure.count)
    hunif₀ (fun z ↦ by rw [corrCond_latent_marg]; exact hunif₀ z) hqSZ₀
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    hunif₁ (by rw [corrCond_latent_marg]; exact hunif₁) hmargS hexact
    (fun _ _ ↦ by rw [corrCond_latent_marg]; norm_num [unifBool])
    (fun sz _ ↦ hqSZ_ne sz)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hclub_loss : bibaeLoss Measure.count Measure.count unifBool corrCond corrCond 1 +
      (1 : ℝ) * evolvingMutualInfoSensitive Measure.count Measure.count Measure.count
        unifBool unifBool corrJoint corrCond ≤
      clubLoss Measure.count Measure.count Measure.count
        unifBool unifBool corrJoint corrCond corrCond corrClubAttacker 1 1 := by
    rw [clubLoss_eq_bibaeLoss_add]
    linarith [hclub_le]
  exact ⟨hexact, hclub_le, hclub_loss⟩

/-- **Joint non-vacuity of the connected TURBO loss bounds**: on `(Bool, Measure.count)` with
`corrJoint`, `unifBool`, `corrCond`, and `λ_D = λ_R = λ_T = 1`, all density, chain-rule,
support, integrability, normalization, and cross-entropy non-negativity hypotheses of both
`neg_turboLoss_le_mutualInfo` and `neg_turboLoss_le_sub_entropy` hold jointly. -/
theorem correlatedBool_turboLoss_bounds_valid :
    (-turboLoss Measure.count Measure.count corrJoint unifBool unifBool corrCond corrCond 1 1 1 ≤
      densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool +
        (1 : ℝ) * evolvingMutualInfoEncoder Measure.count Measure.count unifBool corrCond +
        (1 : ℝ) * densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool +
        (1 : ℝ) * (1 : ℝ) *
          evolvingMutualInfoDecoder Measure.count Measure.count unifBool corrCond) ∧
    (-turboLoss Measure.count Measure.count corrJoint unifBool unifBool corrCond corrCond 1 1 1 ≤
      (densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) +
        (1 : ℝ) * (evolvingMutualInfoEncoder Measure.count Measure.count unifBool corrCond -
          densityDiffEntropy Measure.count unifBool) +
        (1 : ℝ) * (densityMutualInfo Measure.count Measure.count corrJoint unifBool unifBool -
          densityDiffEntropy Measure.count unifBool) +
        (1 : ℝ) * (1 : ℝ) *
          (evolvingMutualInfoDecoder Measure.count Measure.count unifBool corrCond -
            densityDiffEntropy Measure.count unifBool)) := by
  have hunif₀ : ∀ b, 0 ≤ unifBool b := fun _ ↦ by norm_num [unifBool]
  have hunif₁ : ∫ b, unifBool b ∂Measure.count = 1 := by
    rw [integral_count_bool]; norm_num [unifBool]
  have hunif_le1 : ∀ b, unifBool b ≤ 1 := fun _ ↦ by norm_num [unifBool]
  have hcorr₀ : ∀ a b, 0 ≤ corrCond a b := fun a b ↦ by cases a <;> cases b <;> norm_num [corrCond]
  have hchain : ∀ x z, corrJoint (x, z) = corrCond x z * unifBool x := fun x z ↦ by
    cases x <;> cases z <;> norm_num [corrJoint, corrCond, unifBool]
  have hchain_rev : ∀ x z, corrJoint (x, z) = corrCond z x * unifBool z := fun x z ↦ by
    cases x <;> cases z <;> norm_num [corrJoint, corrCond, unifBool]
  have hrecon_p : decoderReconMarginal Measure.count Measure.count unifBool corrCond corrCond =
      unifBool := by
    ext x; rw [decoderReconMarginal_apply, integral_count_bool, corrCond_latent_marg]
    cases x <;> norm_num [corrCond, unifBool]
  have hrecon_q : encoderReconMarginal Measure.count Measure.count unifBool corrCond corrCond =
      unifBool := by
    ext z; rw [encoderReconMarginal_apply, integral_count_bool, corrCond_data_marg]
    cases z <;> norm_num [corrCond, unifBool]
  have hce : 0 ≤ densityCrossEntropy Measure.count unifBool unifBool :=
    densityCrossEntropy_nonneg_of_le_one hunif₀ hunif₀ hunif_le1 (fun _ h ↦ h) Integrable.of_finite
  refine ⟨?_, ?_⟩
  · exact neg_turboLoss_le_mutualInfo (μX := Measure.count) (μZ := Measure.count)
      zero_le_one zero_le_one zero_le_one hunif₀ hunif₀ hcorr₀ hcorr₀ hcorr₀ hcorr₀
      (fun x _ ↦ corrCond_integral x) (fun z _ ↦ corrCond_integral z)
      corrCond_integral corrCond_integral hchain hchain_rev corrJoint_fst corrJoint_snd
      (fun _ _ h ↦ h)
      (fun z x _ ↦ by cases z <;> cases x <;> norm_num [corrCond])
      (fun _ _ h ↦ h)
      (fun x z _ ↦ by cases x <;> cases z <;> norm_num [corrCond])
      (fun z h ↦ by rw [corrCond_latent_marg]; exact h)
      (fun _ _ h ↦ by rw [corrCond_latent_marg] at h; norm_num [unifBool] at h)
      (fun x h ↦ by rw [hrecon_p]; exact h)
      (fun x h ↦ by rw [corrCond_data_marg]; exact h)
      (fun _ _ h ↦ by rw [corrCond_data_marg] at h; norm_num [unifBool] at h)
      (fun z h ↦ by rw [hrecon_q]; exact h)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      (by rw [corrCond_latent_marg]; exact hce) (by rw [hrecon_p]; exact hce)
      (by rw [corrCond_data_marg]; exact hce) (by rw [hrecon_q]; exact hce)
  · exact neg_turboLoss_le_sub_entropy (μX := Measure.count) (μZ := Measure.count)
      zero_le_one zero_le_one zero_le_one hunif₀ hunif₀ hcorr₀ hcorr₀ hcorr₀ hcorr₀
      hunif₁ hunif₁ (by rw [corrCond_latent_marg]; exact hunif₁) (by rw [hrecon_p]; exact hunif₁)
      (by rw [corrCond_data_marg]; exact hunif₁) (by rw [hrecon_q]; exact hunif₁)
      (fun x _ ↦ corrCond_integral x) (fun z _ ↦ corrCond_integral z)
      corrCond_integral corrCond_integral hchain hchain_rev corrJoint_fst corrJoint_snd
      (fun _ _ h ↦ h)
      (fun z x _ ↦ by cases z <;> cases x <;> norm_num [corrCond])
      (fun _ _ h ↦ h)
      (fun x z _ ↦ by cases x <;> cases z <;> norm_num [corrCond])
      (fun z h ↦ by rw [corrCond_latent_marg]; exact h)
      (fun _ _ h ↦ by rw [corrCond_latent_marg] at h; norm_num [unifBool] at h)
      (fun x h ↦ by rw [hrecon_p]; exact h)
      (fun x h ↦ by rw [corrCond_data_marg]; exact h)
      (fun _ _ h ↦ by rw [corrCond_data_marg] at h; norm_num [unifBool] at h)
      (fun z h ↦ by rw [hrecon_q]; exact h)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite

end CorrelatedBoolModel

section NormalizingFlowWitness

/-- Scaling bijection $T(z) = 2z$ on $\mathbb{R}$ with inverse $T^{-1}(x) = \frac{1}{2}x$. -/
@[expose] noncomputable def scaleTwoEquiv : ℝ ≃ᵐ ℝ where
  toFun z := (2 : ℝ) * z
  invFun x := (2⁻¹ : ℝ) * x
  left_inv z := by ring
  right_inv x := by ring
  measurable_toFun := measurable_const_mul (2 : ℝ)
  measurable_invFun := measurable_const_mul (2⁻¹ : ℝ)

/-- Jacobian linear map of $x \mapsto \frac{1}{2} x$ on $\mathbb{R}$. -/
@[expose] noncomputable def scaleHalfDeriv : ℝ → ℝ →L[ℝ] ℝ :=
  fun _ ↦ (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- **Joint non-vacuity of the Normalizing Flow change-of-variables and KLD-vs-MLE theorems**:
for the scaling map $T(z) = 2z$ mapping standard normal $\mathcal{N}(0, 1)$ to
$\mathcal{N}(0, 4)$, `flowPushforwardMeasure` equals the $\mathcal{N}(0, 4)$ weighted Haar measure,
`flowMeasLoss` equals `flowLoss`, and `flowLoss` decomposes as
$-h(\mathcal{N}(0, 4)) - \mathbb{E}_{p}[\log p_Z(T^{-1}(x)) + \log \lvert\det J_{T^{-1}}\rvert]$. -/
theorem affineGaussian_flow_valid :
    flowPushforwardMeasure (volume : Measure ℝ)
        (ProbabilityTheory.gaussianPDFReal 0 1) scaleTwoEquiv =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal
        (flowPushforwardDensity (ProbabilityTheory.gaussianPDFReal 0 1)
          scaleTwoEquiv.symm scaleHalfDeriv x)) ∧
    flowMeasLoss (volume : Measure ℝ) (volume : Measure ℝ)
        (ProbabilityTheory.gaussianPDFReal 0 4) (ProbabilityTheory.gaussianPDFReal 0 1)
        scaleTwoEquiv =
      flowLoss (volume : Measure ℝ) (ProbabilityTheory.gaussianPDFReal 0 4)
        (ProbabilityTheory.gaussianPDFReal 0 1) scaleTwoEquiv.symm scaleHalfDeriv ∧
    flowLoss (volume : Measure ℝ) (ProbabilityTheory.gaussianPDFReal 0 4)
        (ProbabilityTheory.gaussianPDFReal 0 1) scaleTwoEquiv.symm scaleHalfDeriv =
      -densityDiffEntropy volume (ProbabilityTheory.gaussianPDFReal 0 4) -
        ∫ x, ProbabilityTheory.gaussianPDFReal 0 4 x *
          (Real.log (ProbabilityTheory.gaussianPDFReal 0 1 (scaleTwoEquiv.symm x)) +
            Real.log |(scaleHalfDeriv x).det|) ∂volume := by
  have hderiv : ∀ x : ℝ, HasFDerivAt scaleTwoEquiv.symm (scaleHalfDeriv x) x := fun x ↦
    ((hasFDerivAt_id x).const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [scaleTwoEquiv])
  have hdet : ∀ x : ℝ, |(scaleHalfDeriv x).det| = (2⁻¹ : ℝ) := fun x ↦ by
    have hd : (scaleHalfDeriv x).det = (2⁻¹ : ℝ) := by
      simp [scaleHalfDeriv, ContinuousLinearMap.det]
    rw [hd]
    norm_num
  have hpf_eq : flowPushforwardDensity (ProbabilityTheory.gaussianPDFReal 0 1)
      scaleTwoEquiv.symm scaleHalfDeriv = ProbabilityTheory.gaussianPDFReal 0 4 := by
    ext x
    rw [flowPushforwardDensity_apply, hdet x]
    change ProbabilityTheory.gaussianPDFReal 0 1 (2⁻¹ * x) * 2⁻¹ =
      ProbabilityTheory.gaussianPDFReal 0 (4 : ℝ≥0) x
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have h4 : (2 * Real.pi * ((4 : ℝ≥0) : ℝ)) = 4 * (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      norm_num; ring
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    have hsqrt : √(2 * Real.pi * ((4 : ℝ≥0) : ℝ)) =
        2 * √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      rw [h4, Real.sqrt_mul (by norm_num), hsqrt4]
    have hexp : -(2⁻¹ * x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) =
        -(x - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ)) := by
      norm_num; ring
    rw [hsqrt, hexp]
    have hsqrt1_ne : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≠ 0 := by positivity
    field_simp [hsqrt1_ne]
  have hmeas_jac := flowPushforwardMeasure_eq_withDensity_jacobian (volume : Measure ℝ)
    scaleTwoEquiv (fun z ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1) hderiv
  have hsupp : ∀ x, ProbabilityTheory.gaussianPDFReal 0 4 x ≠ 0 →
      flowPushforwardDensity (ProbabilityTheory.gaussianPDFReal 0 1)
        scaleTwoEquiv.symm scaleHalfDeriv x ≠ 0 := fun x hx ↦ by
    rwa [hpf_eq]
  have hlog_zero : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
      Real.log (ProbabilityTheory.gaussianPDFReal 0 4 x /
        flowPushforwardDensity (ProbabilityTheory.gaussianPDFReal 0 1)
          scaleTwoEquiv.symm scaleHalfDeriv x)) = 0 := by
    ext x
    rw [hpf_eq]
    by_cases hx : ProbabilityTheory.gaussianPDFReal 0 4 x = 0
    · simp [hx]
    · simp [div_self hx]
  have hmeas_loss := flowMeasLoss_eq_flowLoss (volume : Measure ℝ) scaleTwoEquiv
    (ProbabilityTheory.measurable_gaussianPDFReal 0 4)
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1)
    (ProbabilityTheory.gaussianPDFReal_nonneg 0 4)
    (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)
    (ProbabilityTheory.integrable_gaussianPDFReal 0 4)
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num))
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num))
    hderiv hsupp (hlog_zero ▸ integrable_zero ℝ ℝ volume)
  have hlog4 : Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
      Real.log (ProbabilityTheory.gaussianPDFReal 0 4 x)) :=
    gaussianPDFReal_integrable_mul_log 0 (by norm_num)
  have hlogdet : Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
      Real.log |(scaleHalfDeriv x).det|) := by
    have hconst : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
        Real.log |(scaleHalfDeriv x).det|) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal 0 4 x * Real.log (2⁻¹ : ℝ) := by
      ext x; rw [hdet x]
    rw [hconst]
    exact (ProbabilityTheory.integrable_gaussianPDFReal 0 4).mul_const _
  have hlogpZ : Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
      Real.log (ProbabilityTheory.gaussianPDFReal 0 1 (scaleTwoEquiv.symm x))) := by
    have hpt : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
        Real.log (ProbabilityTheory.gaussianPDFReal 0 1 (scaleTwoEquiv.symm x))) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal 0 4 x *
            Real.log (ProbabilityTheory.gaussianPDFReal 0 4 x) -
          ProbabilityTheory.gaussianPDFReal 0 4 x * Real.log (2⁻¹ : ℝ) := by
      ext x
      have hpos1 : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (scaleTwoEquiv.symm x) := by
        change 0 < ProbabilityTheory.gaussianPDFReal 0 1 (2⁻¹ * x)
        rw [ProbabilityTheory.gaussianPDFReal_def]
        positivity
      have hmul : ProbabilityTheory.gaussianPDFReal 0 4 x =
          ProbabilityTheory.gaussianPDFReal 0 1 (scaleTwoEquiv.symm x) * (2⁻¹ : ℝ) := by
        rw [← hpf_eq, flowPushforwardDensity_apply, hdet x]
      rw [hmul, Real.log_mul hpos1.ne' (by norm_num), mul_add]
      ring
    rw [hpt]
    exact hlog4.sub
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 4).mul_const (Real.log (2⁻¹ : ℝ)))
  exact ⟨hmeas_jac, hmeas_loss,
    flowLoss_eq_neg_entropy_sub_expected_log volume hsupp hlog4 hlogpZ hlogdet⟩

end NormalizingFlowWitness

end Papers.arxiv_2311_06527
