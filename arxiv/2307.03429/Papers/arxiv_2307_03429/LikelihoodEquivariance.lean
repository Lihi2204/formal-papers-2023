
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Simos Meintanis,
   "Mle-equivariance, data transformations and invariant tests of fit", arXiv:2307.03429,
   https://arxiv.org/abs/2307.03429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03429.ScaleShapeFamily

/-!
# Likelihood Transformation Identity and MLE Equivariance

This module formalizes the scale–shape likelihood function, the Jacobian transformation identity
under root-type sample transformations, and Proposition 2.1 (MLE equivariance) from Section 2 of
Matsui and Meintanis (`arXiv:2307.03429v1`).

## Main declarations

* `sampleRootTransform`, `sampleInvRootTransform`: coordinatewise application of `rootTransform`
  and `invRootTransform` to a sample `x : Fin n → ℝ`.
* `scaleShapeLikelihood`: the likelihood function `\mathcal{L}(X_1, \dots, X_n; c, \kappa)`
  (Eq. (2.3)), together with `scaleShapeLikelihood_eq_prod_pdf`.
* `likelihoodJacobian` and `scaleShapeLikelihood_sampleRootTransform`: exact identity
  `\mathcal{L}(a X_1^{1/b}, \dots, a X_n^{1/b}; a c^{1/b}, b \kappa) = J(X; a, b) \cdot
  \mathcal{L}(X_1, \dots, X_n; c, \kappa)`.
* `IsScaleShapeMLE` and `IsUniqueScaleShapeMLE`: maximum likelihood estimator predicates on
  `(0, ∞) × (0, ∞)`.
* `isScaleShapeMLE_sampleRootTransform_iff`, `isScaleShapeMLE_paramAction`,
  `likelihood_eq_of_isScaleShapeMLE`, and `eq_paramAction_of_isUniqueScaleShapeMLE`:
  set-level equivariance of the MLE argmax set, preservation of MLEs under `paramAction`, the
  likelihood equality at line 204 of the paper, and pointwise equality of MLEs under uniqueness
  (see `README.md` `## Formalization Notes` and `Counterexamples.lean` for the role of uniqueness
  in Proposition 2.1).

## Source correspondence

`GOF_Weibull_arxiv.tex` (`arXiv:2307.03429v1`):
* Eq. (2.3) (Section 2, lines 178–180): `scaleShapeLikelihood`,
  `scaleShapeLikelihood_eq_prod_pdf`.
* Section 2 likelihood chain (lines 188–201): `likelihoodJacobian`,
  `scaleShapeLikelihood_sampleRootTransform`, `scaleShapeLikelihood_sampleRootTransform_inv`.
* Proposition 2.1 (Section 2, lines 155–206):
  `isScaleShapeMLE_sampleRootTransform_iff`, `isScaleShapeMLE_paramAction`,
  `likelihood_eq_of_isScaleShapeMLE`, `eq_paramAction_of_isUniqueScaleShapeMLE`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2307_03429

/-! ### Sample Root Transformations and Scale–Shape Likelihood -/

/-- Coordinatewise root-type sample transformation
`(X_1, …, X_n) ↦ (a X_1^{1/b}, …, a X_n^{1/b})`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleRootTransform {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ rootTransform a b (x j)

theorem sampleRootTransform_apply {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    sampleRootTransform a b x j = a * (x j) ^ b⁻¹ := by
  unfold sampleRootTransform
  exact rootTransform_def a b (x j)

/-- Coordinatewise inverse root-type sample transformation
`(Y_1, …, Y_n) ↦ ((Y_1 / a)^b, …, (Y_n / a)^b)`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleInvRootTransform {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ invRootTransform a b (y j)

theorem sampleInvRootTransform_apply {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    sampleInvRootTransform a b y j = (y j / a) ^ b := by
  unfold sampleInvRootTransform
  exact invRootTransform_def a b (y j)

/-- `sampleRootTransform a b` preserves strict positivity of all sample coordinates. -/
theorem sampleRootTransform_pos {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (ha : 0 < a) (hx : ∀ j, 0 < x j) (j : Fin n) :
    0 < sampleRootTransform a b x j :=
  rootTransform_pos ha (hx j)

/-- Left inverse property of `sampleInvRootTransform` on positive samples. -/
theorem sampleInvRootTransform_sampleRootTransform {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hx : ∀ j, 0 < x j) :
    sampleInvRootTransform a b (sampleRootTransform a b x) = x := by
  ext j
  exact invRootTransform_rootTransform ha hb (hx j)

/-- Right inverse property of `sampleInvRootTransform` on positive samples. -/
theorem sampleRootTransform_sampleInvRootTransform {n : ℕ} {a b : ℝ} {y : Fin n → ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hy : ∀ j, 0 < y j) :
    sampleRootTransform a b (sampleInvRootTransform a b y) = y := by
  ext j
  exact rootTransform_invRootTransform ha hb (hy j)

/-- The scale–shape likelihood function (Eq. (2.3)):
`\mathcal{L}(X_1, …, X_n; c, \kappa) =
(\kappa^n / \prod_j X_j) \prod_j (X_j / c)^\kappa f_0((X_j / c)^\kappa)`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleShapeLikelihood {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (c κ : ℝ) : ℝ :=
  (κ ^ n / ∏ j, x j) * ∏ j, ((x j / c) ^ κ * f₀ ((x j / c) ^ κ))

theorem scaleShapeLikelihood_def {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (c κ : ℝ) :
    scaleShapeLikelihood f₀ x c κ =
      (κ ^ n / ∏ j, x j) * ∏ j, ((x j / c) ^ κ * f₀ ((x j / c) ^ κ)) := by
  unfold scaleShapeLikelihood; rfl

/-- On positive samples with `c > 0`, `scaleShapeLikelihood` equals the product of the densities
`scaleShapePDF f₀ c κ (x j)`. -/
theorem scaleShapeLikelihood_eq_prod_pdf {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ} {c κ : ℝ}
    (hc : 0 < c) (hx : ∀ j, 0 < x j) :
    scaleShapeLikelihood f₀ x c κ = ∏ j, scaleShapePDF f₀ c κ (x j) := by
  rw [scaleShapeLikelihood_def]
  have hterm : ∀ j : Fin n,
      scaleShapePDF f₀ c κ (x j) = (κ / x j) * ((x j / c) ^ κ * f₀ ((x j / c) ^ κ)) := by
    intro j
    rw [scaleShapePDF_def]
    have hxj : 0 < x j := hx j
    have hdiv : 0 < x j / c := div_pos hxj hc
    have hpow : (x j / c) ^ (κ - 1) = (x j / c) ^ κ * (x j / c)⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hdiv, rpow_neg_one]
    rw [hpow]
    have halg : (κ / c) * ((x j / c) ^ κ * (x j / c)⁻¹) = (κ / x j) * (x j / c) ^ κ := by
      field_simp [hc.ne', hxj.ne']
    calc
      (κ / c) * ((x j / c) ^ κ * (x j / c)⁻¹) * f₀ ((x j / c) ^ κ)
        = ((κ / c) * ((x j / c) ^ κ * (x j / c)⁻¹)) * f₀ ((x j / c) ^ κ) := by ring
      _ = (κ / x j) * ((x j / c) ^ κ * f₀ ((x j / c) ^ κ)) := by rw [halg]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### Jacobian Identity for the Root-Type Sample Transformation -/

/-- The Jacobian factor `J(X; a, b) = \prod_{j=1}^n (b X_j^{1 - 1/b} / a)` connecting the
likelihood of `Y_j = a X_j^{1/b}` to that of `X_j`. -/
@[nolint defsWithUnderscore]
noncomputable def likelihoodJacobian {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j, (b * (x j) ^ (1 - b⁻¹) / a)

theorem likelihoodJacobian_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    likelihoodJacobian a b x = ∏ j, (b * (x j) ^ (1 - b⁻¹) / a) := by
  unfold likelihoodJacobian; rfl

/-- The likelihood Jacobian is strictly positive whenever `a, b > 0` and all `x j > 0`. -/
theorem likelihoodJacobian_pos {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j) :
    0 < likelihoodJacobian a b x := by
  rw [likelihoodJacobian_def]
  exact Finset.prod_pos fun j _ ↦ div_pos (mul_pos hb (rpow_pos_of_pos (hx j) _)) ha

/-- **Likelihood transformation identity** (Section 2, lines 189–193):
for `a, b, c > 0` and `x j > 0`,
`\mathcal{L}(a X_1^{1/b}, …, a X_n^{1/b}; a c^{1/b}, b \kappa) = J(X; a, b) \cdot
\mathcal{L}(X_1, …, X_n; c, \kappa)`. -/
theorem scaleShapeLikelihood_sampleRootTransform {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b c κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : ∀ j, 0 < x j) :
    scaleShapeLikelihood f₀ (sampleRootTransform a b x) (a * c ^ b⁻¹) (b * κ) =
      likelihoodJacobian a b x * scaleShapeLikelihood f₀ x c κ := by
  rw [scaleShapeLikelihood_def, scaleShapeLikelihood_def, likelihoodJacobian_def]
  have harg : ∀ j : Fin n,
      (sampleRootTransform a b x j / (a * c ^ b⁻¹)) ^ (b * κ) = (x j / c) ^ κ := by
    intro j
    rw [sampleRootTransform_apply, mul_div_mul_left _ _ ha.ne',
      ← div_rpow (hx j).le hc.le, ← rpow_mul (div_nonneg (hx j).le hc.le) b⁻¹ (b * κ),
      inv_mul_cancel_left₀ hb.ne']
  simp_rw [harg]
  have hy_prod : (∏ j : Fin n, sampleRootTransform a b x j) =
      a ^ n * ∏ j : Fin n, (x j) ^ b⁻¹ := by
    simp_rw [sampleRootTransform_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hjac_prod : (∏ j : Fin n, (b * (x j) ^ (1 - b⁻¹) / a)) =
      (b ^ n / a ^ n) * ∏ j : Fin n, (x j) ^ (1 - b⁻¹) := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hx_pow_rel : (∏ j : Fin n, (x j) ^ (1 - b⁻¹)) * (∏ j : Fin n, (x j) ^ b⁻¹) =
      ∏ j : Fin n, x j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← rpow_add (hx j), sub_add_cancel, rpow_one]
  have hxb_ne : (∏ j : Fin n, (x j) ^ b⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (rpow_pos_of_pos (hx j) _).ne'
  have hpow_ne : (∏ j : Fin n, (x j) ^ (1 - b⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (rpow_pos_of_pos (hx j) _).ne'
  rw [hy_prod, hjac_prod, mul_pow]
  have hpref :
      (b ^ n * κ ^ n) / (a ^ n * ∏ j, (x j) ^ b⁻¹) =
        ((b ^ n / a ^ n) * ∏ j, (x j) ^ (1 - b⁻¹)) * (κ ^ n / ∏ j, x j) := by
    have hpow_ne' : (∏ j : Fin n, (x j) ^ ((b - 1) / b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (rpow_pos_of_pos (hx j) _).ne'
    rw [← hx_pow_rel]
    field_simp [ha.ne', hxb_ne, hpow_ne, hpow_ne']
  calc
    (b ^ n * κ ^ n) / (a ^ n * ∏ j, (x j) ^ b⁻¹) * ∏ j, ((x j / c) ^ κ * f₀ ((x j / c) ^ κ))
      = (((b ^ n / a ^ n) * ∏ j, (x j) ^ (1 - b⁻¹)) * (κ ^ n / ∏ j, x j)) *
          ∏ j, ((x j / c) ^ κ * f₀ ((x j / c) ^ κ)) := by rw [hpref]
    _ = ((b ^ n / a ^ n) * ∏ j, (x j) ^ (1 - b⁻¹)) *
          ((κ ^ n / ∏ j, x j) * ∏ j, ((x j / c) ^ κ * f₀ ((x j / c) ^ κ))) := by ring

/-- Inverse-parameter form of the likelihood transformation identity (Section 2, lines 195–199):
`\mathcal{L}(a X_1^{1/b}, …, a X_n^{1/b}; d, \eta) = J(X; a, b) \cdot
\mathcal{L}(X_1, …, X_n; (d/a)^b, \eta/b)`. -/
theorem scaleShapeLikelihood_sampleRootTransform_inv {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b d η : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hx : ∀ j, 0 < x j) :
    scaleShapeLikelihood f₀ (sampleRootTransform a b x) d η =
      likelihoodJacobian a b x * scaleShapeLikelihood f₀ x ((d / a) ^ b) (η / b) := by
  have hc_pos : 0 < (d / a) ^ b := by
    rw [← invRootTransform_def a b d]
    exact invRootTransform_pos ha hd
  have h1 := scaleShapeLikelihood_sampleRootTransform f₀ (c := (d / a) ^ b) (κ := η / b)
    ha hb hc_pos hx
  have hparam := paramAction_invParamAction (d := d) (η := η) ha hb.ne' hd
  rw [paramAction_def, invParamAction_def] at hparam
  have hd_eq : a * ((d / a) ^ b) ^ b⁻¹ = d := congrArg Prod.fst hparam
  have hη_eq : b * (η / b) = η := congrArg Prod.snd hparam
  rw [hd_eq, hη_eq] at h1
  exact h1

/-! ### Proposition 2.1: Maximum Likelihood Estimator Equivariance -/

/-- `IsScaleShapeMLE f₀ x θ` asserts that `θ = (c, κ) ∈ (0, ∞) × (0, ∞)` maximizes
`scaleShapeLikelihood f₀ x` over `(0, ∞) × (0, ∞)`. -/
@[nolint defsWithUnderscore]
def IsScaleShapeMLE {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ × ℝ) : Prop :=
  0 < θ.1 ∧ 0 < θ.2 ∧
    ∀ c κ : ℝ, 0 < c → 0 < κ → scaleShapeLikelihood f₀ x c κ ≤ scaleShapeLikelihood f₀ x θ.1 θ.2

theorem isScaleShapeMLE_iff {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ × ℝ) :
    IsScaleShapeMLE f₀ x θ ↔
      0 < θ.1 ∧ 0 < θ.2 ∧
        ∀ c κ : ℝ, 0 < c → 0 < κ →
          scaleShapeLikelihood f₀ x c κ ≤ scaleShapeLikelihood f₀ x θ.1 θ.2 := by
  unfold IsScaleShapeMLE; rfl

/-- `IsUniqueScaleShapeMLE f₀ x θ` asserts that `θ` is the unique global maximizer of
`scaleShapeLikelihood f₀ x` on `(0, ∞) × (0, ∞)`. -/
@[nolint defsWithUnderscore]
def IsUniqueScaleShapeMLE {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ × ℝ) : Prop :=
  IsScaleShapeMLE f₀ x θ ∧ ∀ θ' : ℝ × ℝ, IsScaleShapeMLE f₀ x θ' → θ' = θ

theorem isUniqueScaleShapeMLE_iff {n : ℕ} (f₀ : ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ × ℝ) :
    IsUniqueScaleShapeMLE f₀ x θ ↔
      IsScaleShapeMLE f₀ x θ ∧ ∀ θ' : ℝ × ℝ, IsScaleShapeMLE f₀ x θ' → θ' = θ := by
  unfold IsUniqueScaleShapeMLE; rfl

/-- **Set-level MLE equivariance** (Proposition 2.1):
`(d, η) ∈ (0, ∞)^2` is an MLE for `(a X_1^{1/b}, …, a X_n^{1/b})` if and only if
`((d/a)^b, η/b)` is an MLE for `(X_1, …, X_n)`. -/
theorem isScaleShapeMLE_sampleRootTransform_iff {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b d η : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hη : 0 < η) (hx : ∀ j, 0 < x j) :
    IsScaleShapeMLE f₀ (sampleRootTransform a b x) (d, η) ↔
      IsScaleShapeMLE f₀ x (invParamAction a b (d, η)) := by
  have hJ : 0 < likelihoodJacobian a b x := likelihoodJacobian_pos ha hb hx
  have hinv_pos := invParamAction_pos ha hb hd hη
  constructor
  · rintro ⟨_, _, hmax⟩
    refine ⟨hinv_pos.1, hinv_pos.2, fun c κ hc hκ ↦ ?_⟩
    rw [invParamAction_def]
    have hpos := paramAction_pos ha hb hc hκ
    rw [paramAction_def] at hpos
    have hle := hmax (a * c ^ b⁻¹) (b * κ) hpos.1 hpos.2
    rw [scaleShapeLikelihood_sampleRootTransform f₀ ha hb hc hx,
      scaleShapeLikelihood_sampleRootTransform_inv f₀ ha hb hd hx] at hle
    exact (mul_le_mul_iff_right₀ hJ).mp hle
  · rintro ⟨_, _, hmax⟩
    refine ⟨hd, hη, fun d' η' hd' hη' ↦ ?_⟩
    have hpos' := invParamAction_pos ha hb hd' hη'
    rw [invParamAction_def] at hpos'
    have hle := hmax ((d' / a) ^ b) (η' / b) hpos'.1 hpos'.2
    rw [invParamAction_def] at hle
    rw [scaleShapeLikelihood_sampleRootTransform_inv f₀ ha hb hd' hx,
      scaleShapeLikelihood_sampleRootTransform_inv f₀ ha hb hd hx]
    exact mul_le_mul_of_nonneg_left hle hJ.le

/-- **Existence / image equivariance of the MLE** (Proposition 2.1): if `(ĉ, κ̂)` is an MLE
for `(X_1, …, X_n)`, then `(a ĉ^{1/b}, b κ̂)` is an MLE for `(a X_1^{1/b}, …, a X_n^{1/b})`. -/
theorem isScaleShapeMLE_paramAction {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b cHat kappaHat : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j)
    (hmle : IsScaleShapeMLE f₀ x (cHat, kappaHat)) :
    IsScaleShapeMLE f₀ (sampleRootTransform a b x) (paramAction a b (cHat, kappaHat)) := by
  have hpos := paramAction_pos ha hb hmle.1 hmle.2.1
  have hinv := invParamAction_paramAction (a := a) (b := b) (c := cHat) (κ := kappaHat)
    ha hb.ne' hmle.1
  rw [paramAction_def] at hpos ⊢
  rw [isScaleShapeMLE_sampleRootTransform_iff f₀ ha hb hpos.1 hpos.2 hx,
    ← paramAction_def, hinv]
  exact hmle

/-- **Likelihood equality at the transformed MLE** (Section 2, line 204):
if `(ĉ, κ̂)` is an MLE for `X` and `(d̂, η̂)` is an MLE for `a X^{1/b}`, then
`\mathcal{L}(X; ĉ, κ̂) = \mathcal{L}(X; (d̂/a)^b, η̂/b)`. -/
theorem likelihood_eq_of_isScaleShapeMLE {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b cHat kappaHat dHat etaHat : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j)
    (hmleX : IsScaleShapeMLE f₀ x (cHat, kappaHat))
    (hmleY : IsScaleShapeMLE f₀ (sampleRootTransform a b x) (dHat, etaHat)) :
    scaleShapeLikelihood f₀ x cHat kappaHat =
      scaleShapeLikelihood f₀ x ((dHat / a) ^ b) (etaHat / b) := by
  have hinv_mle : IsScaleShapeMLE f₀ x (invParamAction a b (dHat, etaHat)) :=
    (isScaleShapeMLE_sampleRootTransform_iff f₀ ha hb hmleY.1 hmleY.2.1 hx).mp hmleY
  rw [invParamAction_def] at hinv_mle
  exact le_antisymm
    (hinv_mle.2.2 cHat kappaHat hmleX.1 hmleX.2.1)
    (hmleX.2.2 ((dHat / a) ^ b) (etaHat / b) hinv_mle.1 hinv_mle.2.1)

/-- **Proposition 2.1 (Pointwise MLE equivariance under uniqueness)** (Section 2,
line 206): if `(ĉ, κ̂)` is the unique MLE for `(X_1, …, X_n)` and `(d̂, η̂)`
is an MLE for `(a X_1^{1/b}, …, a X_n^{1/b})`, then `(d̂, η̂) = (a ĉ^{1/b}, b κ̂)`. -/
theorem eq_paramAction_of_isUniqueScaleShapeMLE {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b cHat kappaHat dHat etaHat : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j)
    (huniqX : IsUniqueScaleShapeMLE f₀ x (cHat, kappaHat))
    (hmleY : IsScaleShapeMLE f₀ (sampleRootTransform a b x) (dHat, etaHat)) :
    (dHat, etaHat) = paramAction a b (cHat, kappaHat) := by
  have hinv_mle : IsScaleShapeMLE f₀ x (invParamAction a b (dHat, etaHat)) :=
    (isScaleShapeMLE_sampleRootTransform_iff f₀ ha hb hmleY.1 hmleY.2.1 hx).mp hmleY
  have heq_inv : invParamAction a b (dHat, etaHat) = (cHat, kappaHat) :=
    huniqX.2 _ hinv_mle
  calc
    (dHat, etaHat) = paramAction a b (invParamAction a b (dHat, etaHat)) :=
      (paramAction_invParamAction ha hb.ne' hmleY.1).symm
    _ = paramAction a b (cHat, kappaHat) := by rw [heq_inv]

/-- Uniqueness is preserved by `sampleRootTransform`: if `(ĉ, κ̂)` is the unique MLE for `X`,
then `(a ĉ^{1/b}, b κ̂)` is the unique MLE for `a X^{1/b}`. -/
theorem isUniqueScaleShapeMLE_paramAction {n : ℕ} (f₀ : ℝ → ℝ) {x : Fin n → ℝ}
    {a b cHat kappaHat : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j)
    (huniqX : IsUniqueScaleShapeMLE f₀ x (cHat, kappaHat)) :
    IsUniqueScaleShapeMLE f₀ (sampleRootTransform a b x) (paramAction a b (cHat, kappaHat)) := by
  refine ⟨isScaleShapeMLE_paramAction f₀ ha hb hx huniqX.1, ?_⟩
  rintro ⟨dHat, etaHat⟩ hmleY
  exact eq_paramAction_of_isUniqueScaleShapeMLE f₀ ha hb hx huniqX hmleY

end Papers.arxiv_2307_03429
